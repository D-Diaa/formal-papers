module

public import PaperLib.Analysis.PDE.EricksenLeslie.TangentialCalculus

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Sobolev Sphere Maps, Bogomol'nyi–Wirtinger Energies, and Weak $H^1$ Convergence

Sobolev spaces $H^1(\mathbb{S}^2; \mathbb{R}^3)$ and $H^1(\mathbb{S}^2; \mathbb{S}^2)$, weak
gradient uniqueness via Stone–Weierstrass, Bogomol'nyi–Wirtinger decomposition, filter-polymorphic
weak-to-strong gradient upgrade, bounded-energy weak $H^1$ convergence, classical-weak tension
consistency, and concrete harmonic-map and convergence witnesses under standard Lean axioms.

## Main declarations

- `PaperLib.EricksenLeslie.crossProd3`, `PaperLib.EricksenLeslie.IsWeakSphereGrad`,
  `PaperLib.EricksenLeslie.MemSphereH1`, `PaperLib.EricksenLeslie.weakSphereGrad`,
  `PaperLib.EricksenLeslie.MemSphereMapH1`, `PaperLib.EricksenLeslie.sphereAngDeriv`,
  `PaperLib.EricksenLeslie.sphereDirichletEnergy`, `PaperLib.EricksenLeslie.sphereHolEnergy`,
  `PaperLib.EricksenLeslie.sphereAntiHolEnergy`,
  `PaperLib.EricksenLeslie.sphereJacobianIntegral`,
  `PaperLib.EricksenLeslie.TendstoWeakSphereH1`,
  `PaperLib.EricksenLeslie.HasWeakSphereTension`,
  `PaperLib.EricksenLeslie.IsSmoothSphereHarmonic`,
  `PaperLib.EricksenLeslie.sphereIdMap`, `PaperLib.EricksenLeslie.rotZMap`
- `PaperLib.EricksenLeslie.isWeakSphereGrad_ae_eq`,
  `PaperLib.EricksenLeslie.sphereDirichletEnergy_eq_hol_add_antiHol`,
  `PaperLib.EricksenLeslie.sphereJacobianIntegral_eq_hol_sub_antiHol`,
  `PaperLib.EricksenLeslie.tendsto_weakSphereGrad_L2_of_weak_and_energy`,
  `PaperLib.EricksenLeslie.tendstoWeakSphereH1_of_bounded_energy_and_L2`,
  `PaperLib.EricksenLeslie.hasWeakSphereTension_of_contDiffOn`

## References

- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer
  New York, 2010, doi:10.1007/978-0-387-70914-7.
- H. Brezis & L. Nirenberg, *Degree theory and BMO; part I: Compact manifolds without
  boundaries*, Selecta Math. **1** (1995), no. 2, 197–263, doi:10.1007/bf01671566.
- J. Eells & J. H. Sampson, *Harmonic Mappings of Riemannian Manifolds*, Amer. J. Math. **86**
  (1964), no. 1, 109, doi:10.2307/2373037.
- J. Eells & C. Wood, *Harmonic maps from surfaces to complex projective spaces*, Adv. Math.
  **49** (1983), no. 3, 217–263, doi:10.1016/0001-8708(83)90062-2.
- F. Hélein, *Regularity of weakly harmonic maps from a surface into a manifold with symmetries*,
  Manuscripta Math. **70** (1991), no. 1, 203–218, doi:10.1007/bf02568371.
- F. Hélein, *Harmonic Maps, Conservation Laws and Moving Frames*, Cambridge University Press,
  2002, doi:10.1017/cbo9780511543036.
- V. G. Maz’ja, *Sobolev Spaces*, Springer Berlin Heidelberg, 1985,
  doi:10.1007/978-3-662-09922-3.
- R. Schoen & K. Uhlenbeck, *A regularity theory for harmonic maps*, J. Differential Geom. **17**
  (1982), no. 2, 307–335, doi:10.4310/jdg/1214436923.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-! ### Core definitions -/

/-- Three-dimensional Euclidean cross product $u \times v$ in `Vec3`. -/
noncomputable def crossProd3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma crossProd3_def (u v : Vec3) : crossProd3 u v =
    WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by rfl

@[simp, grind =] lemma crossProd3_apply_zero (u v : Vec3) :
    crossProd3 u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =] lemma crossProd3_apply_one (u v : Vec3) :
    crossProd3 u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =] lemma crossProd3_apply_two (u v : Vec3) :
    crossProd3 u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp] lemma crossProd3_zero_left (v : Vec3) : crossProd3 0 v = 0 := by ext i; fin_cases i <;> simp

@[simp] lemma crossProd3_zero_right (u : Vec3) : crossProd3 u 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp] lemma crossProd3_self (u : Vec3) : crossProd3 u u = 0 := by
  ext i; fin_cases i <;> simp [mul_comm]

private lemma norm_sq_crossProd3 (u v : Vec3) :
    ‖crossProd3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, Real.norm_eq_abs,
    sq_abs, RCLike.inner_apply, conj_trivial, crossProd3_apply_zero, crossProd3_apply_one,
    crossProd3_apply_two]; ring

private lemma inner_crossProd3_swap (a b c : Vec3) : ⟪a, crossProd3 b c⟫ = ⟪b, crossProd3 c a⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two]; ring

/-- Weak tangential gradient family $G = (G_0, G_1, G_2)$ of $d$ on $\mathbb{S}^2$. -/
def IsWeakSphereGrad (d : Vec3 → Vec3) (G : Fin 3 → Vec3 → Vec3) : Prop :=
  MemLp (fun z ↦ d z.1) 2 sphereMeasure2 ∧ (∀ i : Fin 3, MemLp (fun z ↦ G i z.1) 2 sphereMeasure2) ∧
  (∀ᵐ z ∂sphereMeasure2, (∑ i : Fin 3, z.1 i • G i z.1) = 0) ∧
  ∀ (i α : Fin 3) (φ : Vec3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
    (∫ z, G i z.1 α * φ z.1 ∂sphereMeasure2) =
      -(∫ z, d z.1 α * sphereGrad φ z.1 i ∂sphereMeasure2) +
        2 * ∫ z, z.1 i * d z.1 α * φ z.1 ∂sphereMeasure2

lemma isWeakSphereGrad_def (d : Vec3 → Vec3) (G : Fin 3 → Vec3 → Vec3) : IsWeakSphereGrad d G ↔
    MemLp (fun z ↦ d z.1) 2 sphereMeasure2 ∧
    (∀ i : Fin 3, MemLp (fun z ↦ G i z.1) 2 sphereMeasure2) ∧
    (∀ᵐ z ∂sphereMeasure2, (∑ i : Fin 3, z.1 i • G i z.1) = 0) ∧
    ∀ (i α : Fin 3) (φ : Vec3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      (∫ z, G i z.1 α * φ z.1 ∂sphereMeasure2) =
        -(∫ z, d z.1 α * sphereGrad φ z.1 i ∂sphereMeasure2) +
          2 * ∫ z, z.1 i * d z.1 α * φ z.1 ∂sphereMeasure2 := by rfl

/-- Membership in the spherical Sobolev space $H^1(\mathbb{S}^2; \mathbb{R}^3)$. -/
def MemSphereH1 (d : Vec3 → Vec3) : Prop := ∃ G, IsWeakSphereGrad d G

lemma memSphereH1_def (d : Vec3 → Vec3) : MemSphereH1 d ↔ ∃ G, IsWeakSphereGrad d G := by rfl

/-- Canonical weak tangential gradient $\nabla_{\mathbb{S}^2}^{\mathrm{wk}} d$, zero off $H^1$. -/
noncomputable def weakSphereGrad (d : Vec3 → Vec3) (i : Fin 3) (x : Vec3) : Vec3 :=
  @dite _ (MemSphereH1 d) (Classical.propDecidable _)
    (fun h ↦ Classical.choose ((memSphereH1_def d).mp h) i x) (fun _ ↦ 0)

lemma weakSphereGrad_def (d : Vec3 → Vec3) (i : Fin 3) (x : Vec3) : weakSphereGrad d i x =
    @dite _ (MemSphereH1 d) (Classical.propDecidable _)
      (fun h ↦ Classical.choose ((memSphereH1_def d).mp h) i x) (fun _ ↦ 0) := by rfl

/-- Whenever `d` satisfies `MemSphereH1`, `weakSphereGrad d` is a weak tangential gradient
family of `d` on $\mathbb{S}^2$. -/
lemma isWeakSphereGrad_weakSphereGrad {d : Vec3 → Vec3} (hd : MemSphereH1 d) :
    IsWeakSphereGrad d (weakSphereGrad d) := by
  rw [show weakSphereGrad d = Classical.choose ((memSphereH1_def d).mp hd) from
    funext fun _ ↦ funext fun _ ↦ by simp [weakSphereGrad_def, hd]]
  exact Classical.choose_spec ((memSphereH1_def d).mp hd)

/-- Off `MemSphereH1`, the canonical weak tangential gradient `weakSphereGrad d` vanishes
identically. -/
lemma weakSphereGrad_of_not_memSphereH1 {d : Vec3 → Vec3} (hd : ¬ MemSphereH1 d) (i : Fin 3)
    (x : Vec3) : weakSphereGrad d i x = 0 := by simp [weakSphereGrad_def, hd]

/-- Membership in the nonlinear Sobolev sphere-map space $H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
def MemSphereMapH1 (d : Vec3 → Vec3) : Prop :=
  MemSphereH1 d ∧ (∀ᵐ z ∂sphereMeasure2, ‖d z.1‖ = 1) ∧
  ∀ i : Fin 3, ∀ᵐ z ∂sphereMeasure2, ⟪d z.1, weakSphereGrad d i z.1⟫ = 0

lemma memSphereMapH1_def (d : Vec3 → Vec3) : MemSphereMapH1 d ↔
    MemSphereH1 d ∧ (∀ᵐ z ∂sphereMeasure2, ‖d z.1‖ = 1) ∧
    ∀ i : Fin 3, ∀ᵐ z ∂sphereMeasure2, ⟪d z.1, weakSphereGrad d i z.1⟫ = 0 := by rfl

/-- Angular derivative components $\omega_i(d)(x)$ built from `weakSphereGrad d`. -/
noncomputable def sphereAngDeriv (d : Vec3 → Vec3) (i : Fin 3) (x : Vec3) : Vec3 :=
  match i with
  | 0 => x 2 • weakSphereGrad d 1 x - x 1 • weakSphereGrad d 2 x
  | 1 => x 0 • weakSphereGrad d 2 x - x 2 • weakSphereGrad d 0 x
  | 2 => x 1 • weakSphereGrad d 0 x - x 0 • weakSphereGrad d 1 x

lemma sphereAngDeriv_def (d : Vec3 → Vec3) (i : Fin 3) (x : Vec3) : sphereAngDeriv d i x =
    match i with
    | 0 => x 2 • weakSphereGrad d 1 x - x 1 • weakSphereGrad d 2 x
    | 1 => x 0 • weakSphereGrad d 2 x - x 2 • weakSphereGrad d 0 x
    | 2 => x 1 • weakSphereGrad d 0 x - x 0 • weakSphereGrad d 1 x := by rfl

@[simp, grind =] lemma sphereAngDeriv_zero (d : Vec3 → Vec3) (x : Vec3) :
    sphereAngDeriv d 0 x = x 2 • weakSphereGrad d 1 x - x 1 • weakSphereGrad d 2 x := by rfl

@[simp, grind =] lemma sphereAngDeriv_one (d : Vec3 → Vec3) (x : Vec3) :
    sphereAngDeriv d 1 x = x 0 • weakSphereGrad d 2 x - x 2 • weakSphereGrad d 0 x := by rfl

@[simp, grind =] lemma sphereAngDeriv_two (d : Vec3 → Vec3) (x : Vec3) :
    sphereAngDeriv d 2 x = x 1 • weakSphereGrad d 0 x - x 0 • weakSphereGrad d 1 x := by rfl

/-- Spherical Dirichlet energy $E(d) = \frac{1}{2}\int_{\mathbb{S}^2} \sum_i \|G_i\|^2\,dv_0$. -/
noncomputable def sphereDirichletEnergy (d : Vec3 → Vec3) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, (∑ i : Fin 3, ‖weakSphereGrad d i z.1‖ ^ 2) ∂sphereMeasure2

lemma sphereDirichletEnergy_def (d : Vec3 → Vec3) : sphereDirichletEnergy d =
    (1 / 2 : ℝ) * ∫ z, (∑ i : Fin 3, ‖weakSphereGrad d i z.1‖ ^ 2) ∂sphereMeasure2 := by rfl

/-- Holomorphic ($\partial$-) Wirtinger conformal energy $E_\partial(d)$. -/
noncomputable def sphereHolEnergy (d : Vec3 → Vec3) : ℝ :=
  (1 / 8 : ℝ) * ∫ z, (∑ i : Fin 3,
    ‖weakSphereGrad d i z.1 - crossProd3 (d z.1) (sphereAngDeriv d i z.1)‖ ^ 2) ∂sphereMeasure2

lemma sphereHolEnergy_def (d : Vec3 → Vec3) : sphereHolEnergy d = (1 / 8 : ℝ) * ∫ z, (∑ i : Fin 3,
    ‖weakSphereGrad d i z.1 - crossProd3 (d z.1) (sphereAngDeriv d i z.1)‖ ^ 2)
    ∂sphereMeasure2 := by rfl

/-- Anti-holomorphic ($\bar{\partial}$-) Wirtinger conformal energy $E_{\bar{\partial}}(d)$. -/
noncomputable def sphereAntiHolEnergy (d : Vec3 → Vec3) : ℝ :=
  (1 / 8 : ℝ) * ∫ z, (∑ i : Fin 3,
    ‖weakSphereGrad d i z.1 + crossProd3 (d z.1) (sphereAngDeriv d i z.1)‖ ^ 2) ∂sphereMeasure2

lemma sphereAntiHolEnergy_def (d : Vec3 → Vec3) : sphereAntiHolEnergy d = (1 / 8 : ℝ) * ∫ z,
    (∑ i : Fin 3, ‖weakSphereGrad d i z.1 + crossProd3 (d z.1) (sphereAngDeriv d i z.1)‖ ^ 2)
    ∂sphereMeasure2 := by rfl

/-- Pullback Jacobian / area integral $\mathcal{J}_{\mathbb{S}^2}(d)$. -/
noncomputable def sphereJacobianIntegral (d : Vec3 → Vec3) : ℝ :=
  ∫ z, ⟪d z.1, z.1 0 • crossProd3 (weakSphereGrad d 1 z.1) (weakSphereGrad d 2 z.1) +
    z.1 1 • crossProd3 (weakSphereGrad d 2 z.1) (weakSphereGrad d 0 z.1) +
    z.1 2 • crossProd3 (weakSphereGrad d 0 z.1) (weakSphereGrad d 1 z.1)⟫ ∂sphereMeasure2

lemma sphereJacobianIntegral_def (d : Vec3 → Vec3) : sphereJacobianIntegral d =
    ∫ z, ⟪d z.1, z.1 0 • crossProd3 (weakSphereGrad d 1 z.1) (weakSphereGrad d 2 z.1) +
      z.1 1 • crossProd3 (weakSphereGrad d 2 z.1) (weakSphereGrad d 0 z.1) +
      z.1 2 • crossProd3 (weakSphereGrad d 0 z.1) (weakSphereGrad d 1 z.1)⟫
        ∂sphereMeasure2 := by rfl

/-- Weak $H^1(\mathbb{S}^2)$ convergence $d_\iota \rightharpoonup d_\infty$ along a filter `l`. -/
def TendstoWeakSphereH1 {ι : Type*} (d : ι → Vec3 → Vec3) (dInf : Vec3 → Vec3)
    (l : Filter ι) : Prop :=
  (∀ Ψ : Vec3 → Vec3, MemLp (fun z ↦ Ψ z.1) 2 sphereMeasure2 →
    Tendsto (fun n ↦ ∫ z, ⟪d n z.1, Ψ z.1⟫ ∂sphereMeasure2) l
      (𝓝 (∫ z, ⟪dInf z.1, Ψ z.1⟫ ∂sphereMeasure2))) ∧
  (∀ (i : Fin 3) (Ψ : Vec3 → Vec3), MemLp (fun z ↦ Ψ z.1) 2 sphereMeasure2 →
    Tendsto (fun n ↦ ∫ z, ⟪weakSphereGrad (d n) i z.1, Ψ z.1⟫ ∂sphereMeasure2) l
      (𝓝 (∫ z, ⟪weakSphereGrad dInf i z.1, Ψ z.1⟫ ∂sphereMeasure2)))

lemma tendstoWeakSphereH1_def {ι : Type*} (d : ι → Vec3 → Vec3) (dInf : Vec3 → Vec3)
    (l : Filter ι) : TendstoWeakSphereH1 d dInf l ↔
      (∀ Ψ : Vec3 → Vec3, MemLp (fun z ↦ Ψ z.1) 2 sphereMeasure2 →
        Tendsto (fun n ↦ ∫ z, ⟪d n z.1, Ψ z.1⟫ ∂sphereMeasure2) l
          (𝓝 (∫ z, ⟪dInf z.1, Ψ z.1⟫ ∂sphereMeasure2))) ∧
      (∀ (i : Fin 3) (Ψ : Vec3 → Vec3), MemLp (fun z ↦ Ψ z.1) 2 sphereMeasure2 →
        Tendsto (fun n ↦ ∫ z, ⟪weakSphereGrad (d n) i z.1, Ψ z.1⟫ ∂sphereMeasure2) l
          (𝓝 (∫ z, ⟪weakSphereGrad dInf i z.1, Ψ z.1⟫ ∂sphereMeasure2))) := by rfl

/-- Weak spherical harmonic-map tension field predicate on $\mathbb{S}^2$. -/
def HasWeakSphereTension (d τ : Vec3 → Vec3) : Prop :=
  MemSphereMapH1 d ∧ MemLp (fun z ↦ τ z.1) 2 sphereMeasure2 ∧
  (∀ᵐ z ∂sphereMeasure2, ⟪d z.1, τ z.1⟫ = 0) ∧
  ∀ Φ : Vec3 → Vec3, ContDiff ℝ (⊤ : ℕ∞) Φ → (∫ z, ⟪τ z.1, Φ z.1⟫ ∂sphereMeasure2) =
    ∫ z, (-(∑ i : Fin 3, ⟪weakSphereGrad d i z.1, sphereVecGrad i Φ z.1⟫) +
      (∑ i : Fin 3, ‖weakSphereGrad d i z.1‖ ^ 2) * ⟪d z.1, Φ z.1⟫) ∂sphereMeasure2

lemma hasWeakSphereTension_def (d τ : Vec3 → Vec3) : HasWeakSphereTension d τ ↔
    MemSphereMapH1 d ∧ MemLp (fun z ↦ τ z.1) 2 sphereMeasure2 ∧
    (∀ᵐ z ∂sphereMeasure2, ⟪d z.1, τ z.1⟫ = 0) ∧
    ∀ Φ : Vec3 → Vec3, ContDiff ℝ (⊤ : ℕ∞) Φ → (∫ z, ⟪τ z.1, Φ z.1⟫ ∂sphereMeasure2) =
      ∫ z, (-(∑ i : Fin 3, ⟪weakSphereGrad d i z.1, sphereVecGrad i Φ z.1⟫) +
        (∑ i : Fin 3, ‖weakSphereGrad d i z.1‖ ^ 2) * ⟪d z.1, Φ z.1⟫) ∂sphereMeasure2 := by rfl

/-- Smooth spherical harmonic map $\omega : \mathbb{S}^2 \to \mathbb{S}^2$. -/
def IsSmoothSphereHarmonic (ω : Vec3 → Vec3) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) ω ({(0 : Vec3)}ᶜ : Set Vec3) ∧
  (∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖ω z‖ = 1) ∧
  ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereTension ω z = 0

lemma isSmoothSphereHarmonic_def (ω : Vec3 → Vec3) : IsSmoothSphereHarmonic ω ↔
    ContDiffOn ℝ (⊤ : ℕ∞) ω ({(0 : Vec3)}ᶜ : Set Vec3) ∧
    (∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖ω z‖ = 1) ∧
    ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereTension ω z = 0 := by rfl

/-- Identity map $\omega_{\mathrm{id}}(x) = x$ on $\mathbb{R}^3$. -/
def sphereIdMap (x : Vec3) : Vec3 := x

lemma sphereIdMap_def : sphereIdMap = fun x : Vec3 ↦ x := by rfl

@[grind =] lemma sphereIdMap_apply (x : Vec3) : sphereIdMap x = x := by rfl

/-- Rotation $R_z(\theta)(x)$ about the $x_3$-axis by angle $\theta \in \mathbb{R}$. -/
noncomputable def rotZMap (θ : ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

lemma rotZMap_def (θ : ℝ) (x : Vec3) : rotZMap θ x = WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2] := by rfl

@[simp, grind =] lemma rotZMap_apply_zero (θ : ℝ) (x : Vec3) :
    rotZMap θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by rfl

@[simp, grind =] lemma rotZMap_apply_one (θ : ℝ) (x : Vec3) :
    rotZMap θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

@[simp, grind =] lemma rotZMap_apply_two (θ : ℝ) (x : Vec3) : rotZMap θ x 2 = x 2 := by rfl

@[simp] lemma rotZMap_zero (x : Vec3) : rotZMap 0 x = x := by ext i; fin_cases i <;> simp

/-! ### Private $L^2(\mathbb{S}^2)$ and Stone–Weierstrass helpers -/

section Helpers
variable {E : Type*} [NormedAddCommGroup E] {f g h : Metric.sphere (0 : Vec3) 1 → ℝ}
  {u v : Metric.sphere (0 : Vec3) 1 → Vec3} {p q : Metric.sphere (0 : Vec3) 1 → E}

private lemma proj_cd {W : Set Vec3} {n : ℕ∞} {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ n ψ W)
    (α : Fin 3) : ContDiffOn ℝ n (fun y ↦ ψ y α) W :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hψ (Set.mapsTo_univ _ _)

private lemma cont_vec3 {X : Type*} [TopologicalSpace X] {F : X → Vec3}
    (hF : ∀ α : Fin 3, Continuous fun x ↦ F x α) : Continuous F :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi hF)

private lemma cont_svg {W : Set Vec3} (hW : IsOpen W) (hWs : Metric.sphere (0 : Vec3) 1 ⊆ W)
    {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 1 ψ W) (i : Fin 3) :
    Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereVecGrad i ψ z.1) :=
  cont_vec3 fun α ↦ by
    simpa [sphereVecGrad_apply] using continuous_sphereGrad_on_sphere hW hWs (proj_cd hψ α) i

private lemma int_cont (hf : Continuous f) : Integrable f sphereMeasure2 :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma lp_cont (hp : Continuous p) : MemLp p 2 sphereMeasure2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
  exact .of_bound hp.aestronglyMeasurable C (.of_forall fun z ↦ hC z (Set.mem_univ _))

private lemma lp_comp {F : Vec3 → E} (hF : Continuous F) :
    MemLp (fun z ↦ F z.1) 2 sphereMeasure2 := lp_cont (hF.comp continuous_subtype_val)

private lemma lp_sub (hp : MemLp p 2 sphereMeasure2) (hq : MemLp q 2 sphereMeasure2) :
    MemLp (fun z ↦ p z - q z) 2 sphereMeasure2 := hp.sub hq

private lemma lp_coord (hu : MemLp u 2 sphereMeasure2) (α : Fin 3) :
    MemLp (fun z ↦ u z α) 2 sphereMeasure2 :=
  hu.norm.mono' ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp_aestronglyMeasurable
    hu.aestronglyMeasurable) (.of_forall fun z ↦ PiLp.norm_apply_le (u z) α)

private lemma int_mul (hf : MemLp f 2 sphereMeasure2) (hg : MemLp g 2 sphereMeasure2) :
    Integrable (fun z ↦ f z * g z) sphereMeasure2 := hf.integrable_mul hg

private lemma int_add (hf : Integrable f sphereMeasure2) (hg : Integrable g sphereMeasure2) :
    Integrable (fun z ↦ f z + g z) sphereMeasure2 := hf.add hg

private lemma int_inner (hu : MemLp u 2 sphereMeasure2) (hv : MemLp v 2 sphereMeasure2) :
    Integrable (fun z ↦ ⟪u z, v z⟫) sphereMeasure2 :=
  (int_mul hu.norm hv.norm).mono' (continuous_inner.comp_aestronglyMeasurable
    (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u z) (v z))

private lemma int_norm_sq (hp : MemLp p 2 sphereMeasure2) :
    Integrable (fun z ↦ ‖p z‖ ^ 2) sphereMeasure2 := by simpa [sq] using int_mul hp.norm hp.norm

private lemma int_sq (hf : MemLp f 2 sphereMeasure2) :
    Integrable (fun z ↦ f z ^ 2) sphereMeasure2 := by simpa [sq] using int_mul hf hf

private lemma int_sub_mul (hf : MemLp f 2 sphereMeasure2) (hg : MemLp g 2 sphereMeasure2)
    (hh : MemLp h 2 sphereMeasure2) : (∫ z, (f z - g z) * h z ∂sphereMeasure2) =
      (∫ z, f z * h z ∂sphereMeasure2) - ∫ z, g z * h z ∂sphereMeasure2 := by
  simp_rw [sub_mul]; exact integral_sub (int_mul hf hh) (int_mul hg hh)

private lemma int_mul_sub (hf : MemLp f 2 sphereMeasure2) (hg : MemLp g 2 sphereMeasure2)
    (hh : MemLp h 2 sphereMeasure2) : (∫ z, f z * (g z - h z) ∂sphereMeasure2) =
      (∫ z, f z * g z ∂sphereMeasure2) - ∫ z, f z * h z ∂sphereMeasure2 := by
  simp_rw [mul_sub]; exact integral_sub (int_mul hf hg) (int_mul hf hh)

private lemma int_norm_mul_le (hp : MemLp p 2 sphereMeasure2) (hq : MemLp q 2 sphereMeasure2) :
    (∫ z, ‖p z‖ * ‖q z‖ ∂sphereMeasure2) ≤
      Real.sqrt (∫ z, ‖p z‖ ^ 2 ∂sphereMeasure2) * Real.sqrt (∫ z, ‖q z‖ ^ 2 ∂sphereMeasure2) := by
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa [ENNReal.ofReal_ofNat] using hp) (by simpa [ENNReal.ofReal_ofNat] using hq)

private lemma abs_int_mul_le (hf : MemLp f 2 sphereMeasure2) (hg : MemLp g 2 sphereMeasure2) :
    |∫ z, f z * g z ∂sphereMeasure2| ≤
      Real.sqrt (∫ z, f z ^ 2 ∂sphereMeasure2) * Real.sqrt (∫ z, g z ^ 2 ∂sphereMeasure2) := by
  have h1 : |∫ z, f z * g z ∂sphereMeasure2| ≤ ∫ z, ‖f z‖ * ‖g z‖ ∂sphereMeasure2 := by
    simpa only [Real.norm_eq_abs, norm_mul] using norm_integral_le_integral_norm (fun z ↦ f z * g z)
  simpa only [Real.norm_eq_abs, sq_abs] using h1.trans (int_norm_mul_le hf hg)

private lemma abs_int_inner_le (hu : MemLp u 2 sphereMeasure2) (hv : MemLp v 2 sphereMeasure2) :
    |∫ z, ⟪u z, v z⟫ ∂sphereMeasure2| ≤
      Real.sqrt (∫ z, ‖u z‖ ^ 2 ∂sphereMeasure2) * Real.sqrt (∫ z, ‖v z‖ ^ 2 ∂sphereMeasure2) :=
  ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono (int_inner hu hv).norm (int_mul hu.norm hv.norm) fun z ↦
      Real.norm_eq_abs _ ▸ abs_real_inner_le_norm (u z) (v z))).trans (int_norm_mul_le hu hv)

private lemma int_congr_d {d₁ d₂ : Vec3 → Vec3}
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] fun z ↦ d₂ z.1)
    (F : Metric.sphere (0 : Vec3) 1 → Vec3 → ℝ) :
    (∫ z, F z (d₁ z.1) ∂sphereMeasure2) = ∫ z, F z (d₂ z.1) ∂sphereMeasure2 :=
  integral_congr_ae (hae.mono fun _ hz ↦ by dsimp at hz ⊢; rw [hz])
end Helpers

private lemma exists_contDiff_L2_approx {g : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hg : MemLp g 2 sphereMeasure2) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Vec3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∫ z, (g z - φ z.1) ^ 2 ∂sphereMeasure2) ≤ ε := by
  obtain ⟨ψ, -, hψ_le, hψ_c, -⟩ :=
    (show MemLp g (ENNReal.ofReal 2) sphereMeasure2 by simpa [ENNReal.ofReal_ofNat] using hg)
      |>.exists_hasCompactSupport_integral_rpow_sub_le two_pos (by positivity : 0 < ε / 4)
  have hψ_sq : (∫ z, (g z - ψ z) ^ 2 ∂sphereMeasure2) ≤ ε / 4 := by
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hψ_le
  let A : Subalgebra ℝ C(Metric.sphere (0 : Vec3) 1, ℝ) :=
    { carrier := {f | ∃ φ : Vec3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ ∀ z, f z = φ z.1}
      mul_mem' := fun ⟨_, h₁, r1⟩ ⟨_, h₂, r2⟩ ↦ ⟨_, h₁.mul h₂, fun _ ↦ by simp [r1, r2]⟩
      add_mem' := fun ⟨_, h₁, r1⟩ ⟨_, h₂, r2⟩ ↦ ⟨_, h₁.add h₂, fun _ ↦ by simp [r1, r2]⟩
      algebraMap_mem' := fun r ↦ ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩ }
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, x.1 k ≠ y.1 k := by
      by_contra h; push Not at h; exact hxy (Subtype.ext (by ext k; exact h k))
    exact ⟨(⟨fun z ↦ z.1 k, (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        continuous_subtype_val⟩ : C(Metric.sphere (0 : Vec3) 1, ℝ)),
      ⟨_, ⟨fun v ↦ v k, (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff, fun _ ↦ rfl⟩, rfl⟩, hk⟩
  set δ := ε / (4 * (4 * Real.pi + 1))
  obtain ⟨⟨_, φ, hφ, hf⟩, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep ψ hψ_c
      (Real.sqrt δ) (Real.sqrt_pos.mpr (by positivity))
  have hφ_m := lp_comp hφ.continuous; have hψ_m := lp_cont hψ_c
  have hi2 := (int_sq (lp_sub hg hψ_m)).const_mul 2
  have hi3 := (int_sq (lp_sub hψ_m hφ_m)).const_mul 2
  have h3 : (∫ z, (ψ z - φ z.1) ^ 2 ∂sphereMeasure2) ≤ ε / 4 :=
    ((integral_mono (int_sq (lp_sub hψ_m hφ_m)) (integrable_const _) fun z ↦
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_sub_comm]; simpa [Real.norm_eq_abs, hf z] using (hnear z).le) 2)).trans_eq
        (Real.sq_sqrt (by positivity))).trans_eq (integral_sphereMeasure2_const _)).trans
      (by dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos])
  exact ⟨φ, hφ, ((integral_mono (int_sq (lp_sub hg hφ_m)) (int_add hi2 hi3) fun z ↦ by
    nlinarith [sq_nonneg ((g z - ψ z) - (ψ z - φ z.1))]).trans_eq
    (by rw [integral_add hi2 hi3, integral_const_mul, integral_const_mul])).trans (by linarith)⟩

/-! ### Part (1): Weak-gradient uniqueness and classical $C^1$ consistency -/

/-- Uniqueness of weak tangential gradients on $\mathbb{S}^2$ up to $dv_0$-a.e. equality. -/
theorem isWeakSphereGrad_ae_eq {d₁ d₂ : Vec3 → Vec3} {G₁ G₂ : Fin 3 → Vec3 → Vec3}
    (h₁ : IsWeakSphereGrad d₁ G₁) (h₂ : IsWeakSphereGrad d₂ G₂)
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) (i : Fin 3) :
    (fun z ↦ G₁ i z.1) =ᵐ[sphereMeasure2] (fun z ↦ G₂ i z.1) := by
  refine (ae_all_iff.mpr fun α ↦ ?_).mono fun _ hz ↦ by ext α; exact sub_eq_zero.mp (hz α)
  let g : Metric.sphere (0 : Vec3) 1 → ℝ := fun z ↦ G₁ i z.1 α - G₂ i z.1 α
  have hg : MemLp g 2 sphereMeasure2 := lp_sub (lp_coord (h₁.2.1 i) α) (lp_coord (h₂.2.1 i) α)
  have horth : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → (∫ z, g z * φ z.1 ∂sphereMeasure2) = 0 := fun φ hφ ↦ by
    rw [int_sub_mul (lp_coord (h₁.2.1 i) α) (lp_coord (h₂.2.1 i) α) (lp_comp hφ.continuous),
      h₁.2.2.2 i α φ hφ, h₂.2.2.2 i α φ hφ, int_congr_d hae (fun z v ↦ v α * sphereGrad φ z.1 i),
      int_congr_d hae (fun z v ↦ z.1 i * v α * φ z.1), sub_self]
  have hsq0 : (∫ z, g z ^ 2 ∂sphereMeasure2) = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]; obtain ⟨φ, hφ, hφ_le⟩ := exists_contDiff_L2_approx hg hε
      have hi1 := (int_mul hg (lp_comp hφ.continuous)).const_mul 2
      have hi2 := int_sq (lp_sub hg (lp_comp hφ.continuous))
      exact ((integral_mono (int_sq hg) (int_add hi1 hi2) fun z ↦ by
        nlinarith [sq_nonneg (φ z.1)]).trans_eq (by rw [integral_add hi1 hi2, integral_const_mul,
        horth φ hφ, mul_zero, zero_add])).trans hφ_le) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (int_sq hg)).mp hsq0).mono
    fun _ hz ↦ sq_eq_zero_iff.mp hz

private lemma isWeakSphereGrad_of_ae_eq {d₁ d₂ : Vec3 → Vec3} {G : Fin 3 → Vec3 → Vec3}
    (h : IsWeakSphereGrad d₁ G) (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) :
    IsWeakSphereGrad d₂ G :=
  ⟨h.1.ae_eq hae, h.2.1, h.2.2.1, fun i α φ hφ ↦ by
    rw [h.2.2.2 i α φ hφ, int_congr_d hae (fun z v ↦ v α * sphereGrad φ z.1 i),
      int_congr_d hae (fun z v ↦ z.1 i * v α * φ z.1)]⟩

/-- Invariance of `weakSphereGrad` under $dv_0$-a.e. modification on $\mathbb{S}^2$. -/
theorem weakSphereGrad_ae_eq_of_ae_eq {d₁ d₂ : Vec3 → Vec3}
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) (i : Fin 3) :
    (fun z ↦ weakSphereGrad d₁ i z.1) =ᵐ[sphereMeasure2] (fun z ↦ weakSphereGrad d₂ i z.1) := by
  by_cases h₁ : MemSphereH1 d₁
  · obtain ⟨G, hG⟩ := h₁
    exact isWeakSphereGrad_ae_eq (isWeakSphereGrad_weakSphereGrad ⟨G, hG⟩)
      (isWeakSphereGrad_weakSphereGrad ⟨G, isWeakSphereGrad_of_ae_eq hG hae⟩) hae i
  · have h₂ : ¬ MemSphereH1 d₂ := fun ⟨G, hG⟩ ↦ h₁ ⟨G, isWeakSphereGrad_of_ae_eq hG hae.symm⟩
    exact .of_forall fun _ ↦ by
      simp only [weakSphereGrad_of_not_memSphereH1 h₁, weakSphereGrad_of_not_memSphereH1 h₂]

private lemma weakGrad_ang_ae_eq {d₁ d₂ : Vec3 → Vec3}
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) :
    ∀ᵐ z ∂sphereMeasure2, d₁ z.1 = d₂ z.1 ∧
      (∀ i : Fin 3, weakSphereGrad d₁ i z.1 = weakSphereGrad d₂ i z.1) ∧
      (∀ i : Fin 3, sphereAngDeriv d₁ i z.1 = sphereAngDeriv d₂ i z.1) :=
  (hae.and (ae_all_iff.mpr fun i ↦ weakSphereGrad_ae_eq_of_ae_eq hae i)).mono fun _ ⟨hd, hG⟩ ↦
    ⟨hd, hG, fun i ↦ by dsimp at hG; fin_cases i <;> simp [hG]⟩

/-- Invariance of `sphereDirichletEnergy` under $dv_0$-a.e. modification on $\mathbb{S}^2$. -/
theorem sphereDirichletEnergy_congr_ae {d₁ d₂ : Vec3 → Vec3}
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) :
    sphereDirichletEnergy d₁ = sphereDirichletEnergy d₂ :=
  congrArg ((1 / 2 : ℝ) * ·) (integral_congr_ae ((weakGrad_ang_ae_eq hae).mono fun _ ⟨_, hG, _⟩ ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hG i]))

/-- Invariance of `sphereHolEnergy` under $dv_0$-a.e. modification on $\mathbb{S}^2$. -/
theorem sphereHolEnergy_congr_ae {d₁ d₂ : Vec3 → Vec3}
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) :
    sphereHolEnergy d₁ = sphereHolEnergy d₂ :=
  congrArg ((1 / 8 : ℝ) * ·) (integral_congr_ae ((weakGrad_ang_ae_eq hae).mono fun _ ⟨hd, hG, hω⟩ ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hd, hG i, hω i]))

/-- Invariance of `sphereAntiHolEnergy` under $dv_0$-a.e. modification on $\mathbb{S}^2$. -/
theorem sphereAntiHolEnergy_congr_ae {d₁ d₂ : Vec3 → Vec3}
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) :
    sphereAntiHolEnergy d₁ = sphereAntiHolEnergy d₂ :=
  congrArg ((1 / 8 : ℝ) * ·) (integral_congr_ae ((weakGrad_ang_ae_eq hae).mono fun _ ⟨hd, hG, hω⟩ ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hd, hG i, hω i]))

/-- Invariance of `sphereJacobianIntegral` under $dv_0$-a.e. modification on $\mathbb{S}^2$. -/
theorem sphereJacobianIntegral_congr_ae {d₁ d₂ : Vec3 → Vec3}
    (hae : (fun z ↦ d₁ z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ z.1)) :
    sphereJacobianIntegral d₁ = sphereJacobianIntegral d₂ :=
  integral_congr_ae ((weakGrad_ang_ae_eq hae).mono fun _ ⟨hd, hG, _⟩ ↦ by
    dsimp only; rw [hd, hG 0, hG 1, hG 2])

private lemma isWeakSphereGrad_svg_of_cd {W : Set Vec3} (hW : IsOpen W)
    (hWs : Metric.sphere (0 : Vec3) 1 ⊆ W) {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 1 ψ W) :
    IsWeakSphereGrad ψ (fun i x ↦ sphereVecGrad i ψ x) := by
  have hψ_c : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ ψ z.1) :=
    hψ.continuousOn.comp_continuous continuous_subtype_val fun z ↦ hWs z.2
  refine ⟨lp_cont hψ_c, fun i ↦ lp_cont (cont_svg hW hWs hψ i), .of_forall fun z ↦ ?_,
    fun i α φ hφ ↦ ?_⟩
  · ext α; have h0 := sphereGrad_inner_self (fun y ↦ ψ y α) z.2; rw [PiLp.inner_apply] at h0
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, sphereVecGrad_apply, PiLp.zero_apply] at h0 ⊢; linarith
  · have hφ1 : ContDiffOn ℝ 1 φ W := (hφ.of_le (by simp)).contDiffOn
    have hibp := integral_sphereGrad_eq_two_mul i hW hWs ((proj_cd hψ α).mul hφ1)
    simp_rw [fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereGrad_mul (((proj_cd hψ α).contDiffAt
      (hW.mem_nhds (hWs z.2))).differentiableAt one_ne_zero)
      (hφ.differentiable (by simp) z.1) i, sphereVecGrad_apply] at hibp ⊢
    rw [integral_add (int_mul (lp_coord (lp_cont hψ_c) α)
        (lp_cont (continuous_sphereGrad_on_sphere hW hWs hφ1 i)))
      (int_mul (lp_comp hφ.continuous)
        (lp_cont (continuous_sphereGrad_on_sphere hW hWs (proj_cd hψ α) i)))] at hibp
    simp_rw [mul_comm (sphereGrad (fun y ↦ ψ y α) _ _), ← mul_assoc] at hibp ⊢; linarith

/-- Every $C^1(W; \mathbb{R}^3)$ map on open $W \supseteq \mathbb{S}^2$ lies in $H^1$. -/
theorem memSphereH1_of_contDiffOn {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 1 ψ W) :
    MemSphereH1 ψ := ⟨_, isWeakSphereGrad_svg_of_cd hW_open hW_sub hψ⟩

/-- For $\psi \in C^1(W; \mathbb{R}^3)$, `weakSphereGrad ψ` agrees a.e. with `sphereVecGrad`. -/
theorem weakSphereGrad_ae_eq_sphereVecGrad {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 1 ψ W)
    (i : Fin 3) : (fun z ↦ weakSphereGrad ψ i z.1) =ᵐ[sphereMeasure2]
      (fun z ↦ sphereVecGrad i ψ z.1) :=
  isWeakSphereGrad_ae_eq (isWeakSphereGrad_weakSphereGrad
    (memSphereH1_of_contDiffOn hW_open hW_sub hψ))
    (isWeakSphereGrad_svg_of_cd hW_open hW_sub hψ) EventuallyEq.rfl i

private lemma inner_svg_eq_zero_of_cd {W : Set Vec3} (hW : IsOpen W)
    (hWs : Metric.sphere (0 : Vec3) 1 ⊆ W) {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 1 ψ W)
    (hnorm : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖ψ z‖ = 1) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) (i : Fin 3) : ⟪ψ z, sphereVecGrad i ψ z⟫ = 0 := by
  have hg0 := sphereGrad_eq_zero_on_sphere hW hWs ((ContDiffOn.sum (s := Finset.univ) fun α _ ↦
    (proj_cd hψ α).pow 2).sub (contDiffOn_const (c := (1 : ℝ)))) (fun y hy ↦ by
      have h2 := congrArg (· ^ 2) (hnorm y hy)
      rw [EuclideanSpace.norm_sq_eq] at h2; simp only [Real.norm_eq_abs, sq_abs] at h2; linarith)
    hz i
  have hd := fun α ↦ ((proj_cd hψ α).contDiffAt (hW.mem_nhds (hWs hz))).differentiableAt one_ne_zero
  simp only [sphereGrad_apply, coordPartialDeriv_apply, fderiv_sub_const] at hg0
  simp_rw [← coordPartialDeriv_apply] at hg0
  rw [← sphereGrad_apply, sphereGrad_finset_sum_apply Finset.univ (f := fun α y ↦ ψ y α ^ 2)
    (fun α _ ↦ (hd α).pow 2) i] at hg0
  simp_rw [fun α : Fin 3 ↦ (show sphereGrad (fun y ↦ ψ y α ^ 2) z i =
      2 * (sphereVecGrad i ψ z α * ψ z α) by
    rw [show (fun y ↦ ψ y α ^ 2) = fun y ↦ ψ y α * ψ y α from funext fun _ ↦ sq _,
      sphereGrad_mul (hd α) (hd α) i, sphereVecGrad_apply]; ring), ← Finset.mul_sum] at hg0
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; linarith

/-- Every unit-norm $C^1(W; \mathbb{R}^3)$ map lies in $H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
theorem memSphereMapH1_of_contDiffOn {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 1 ψ W)
    (hnorm : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖ψ z‖ = 1) : MemSphereMapH1 ψ :=
  ⟨memSphereH1_of_contDiffOn hW_open hW_sub hψ, .of_forall fun z ↦ hnorm z.1 z.2,
    fun i ↦ (weakSphereGrad_ae_eq_sphereVecGrad hW_open hW_sub hψ i).mono fun z hz ↦ by
      dsimp at hz; rw [hz]; exact inner_svg_eq_zero_of_cd hW_open hW_sub hψ hnorm z.2 i⟩

/-- Every smooth spherical harmonic map belongs to $H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
theorem IsSmoothSphereHarmonic.memSphereMapH1 {ω : Vec3 → Vec3} (hω : IsSmoothSphereHarmonic ω) :
    MemSphereMapH1 ω :=
  memSphereMapH1_of_contDiffOn isClosed_singleton.isOpen_compl sphere_subset_compl_zero
    (hω.1.of_le (by simp)) hω.2.1

/-! ### Part (2): Nonnegativity and Bogomol'nyi–Wirtinger decomposition -/

/-- Nonnegativity of `sphereDirichletEnergy`. -/
theorem sphereDirichletEnergy_nonneg (d : Vec3 → Vec3) : 0 ≤ sphereDirichletEnergy d :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `sphereHolEnergy`. -/
theorem sphereHolEnergy_nonneg (d : Vec3 → Vec3) : 0 ≤ sphereHolEnergy d :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `sphereAntiHolEnergy`. -/
theorem sphereAntiHolEnergy_nonneg (d : Vec3 → Vec3) : 0 ≤ sphereAntiHolEnergy d :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma lp_cross_ang {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) (i : Fin 3) :
    MemLp (fun z ↦ crossProd3 (d z.1) (sphereAngDeriv d i z.1)) 2 sphereMeasure2 := by
  have hG := (isWeakSphereGrad_weakSphereGrad hd.1).2.1
  have hsm : ∀ a b : Fin 3, MemLp (fun z ↦ z.1 a • weakSphereGrad d b z.1) 2 sphereMeasure2 :=
    fun a b ↦ (hG b).norm.mono' ((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
        continuous_subtype_val).aestronglyMeasurable).smul (hG b).aestronglyMeasurable)
      (.of_forall fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _)
          ((PiLp.norm_apply_le z.1 a).trans (mem_sphere_zero_iff_norm.mp z.2).le))
  have hω : MemLp (fun z ↦ sphereAngDeriv d i z.1) 2 sphereMeasure2 := by
    fin_cases i; exacts [(hsm 2 1).sub (hsm 1 2), (hsm 0 2).sub (hsm 2 0), (hsm 1 0).sub (hsm 0 1)]
  have hc : Continuous (fun p : Vec3 × Vec3 ↦ crossProd3 p.1 p.2) := cont_vec3 fun α ↦ by
    have p1 := fun k : Fin 3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      (continuous_fst (Y := Vec3))
    have p2 := fun k : Fin 3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      (continuous_snd (X := Vec3))
    fin_cases α; exacts [((p1 1).mul (p2 2)).sub ((p1 2).mul (p2 1)),
      ((p1 2).mul (p2 0)).sub ((p1 0).mul (p2 2)), ((p1 0).mul (p2 1)).sub ((p1 1).mul (p2 0))]
  refine hω.norm.mono' (hc.comp_aestronglyMeasurable
    ((isWeakSphereGrad_weakSphereGrad hd.1).1.aestronglyMeasurable.prodMk hω.aestronglyMeasurable))
    (hd.2.1.mono fun z hz ↦ ?_)
  have hsq : ‖crossProd3 (d z.1) (sphereAngDeriv d i z.1)‖ ^ 2 ≤ ‖sphereAngDeriv d i z.1‖ ^ 2 := by
    rw [norm_sq_crossProd3, hz, one_pow, one_mul]
    nlinarith [sq_nonneg ⟪d z.1, sphereAngDeriv d i z.1⟫]
  nlinarith [norm_nonneg (crossProd3 (d z.1) (sphereAngDeriv d i z.1)),
    norm_nonneg (sphereAngDeriv d i z.1)]

private lemma int_hol_anti {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    Integrable (fun z ↦ ∑ i : Fin 3,
      ‖weakSphereGrad d i z.1 - crossProd3 (d z.1) (sphereAngDeriv d i z.1)‖ ^ 2) sphereMeasure2 ∧
    Integrable (fun z ↦ ∑ i : Fin 3,
      ‖weakSphereGrad d i z.1 + crossProd3 (d z.1) (sphereAngDeriv d i z.1)‖ ^ 2) sphereMeasure2 :=
  let hG := (isWeakSphereGrad_weakSphereGrad hd.1).2.1
  ⟨integrable_finsetSum _ fun i _ ↦ int_norm_sq ((hG i).sub (lp_cross_ang hd i)),
   integrable_finsetSum _ fun i _ ↦ int_norm_sq ((hG i).add (lp_cross_ang hd i))⟩

/-- Bogomol'nyi energy decomposition $E(d) = E_\partial(d) + E_{\bar{\partial}}(d)$. -/
theorem sphereDirichletEnergy_eq_hol_add_antiHol {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    sphereDirichletEnergy d = sphereHolEnergy d + sphereAntiHolEnergy d := by
  have ⟨hi_h, hi_a⟩ := int_hol_anti hd
  rw [sphereDirichletEnergy_def, sphereHolEnergy_def, sphereAntiHolEnergy_def, ← mul_add,
    ← integral_add hi_h hi_a, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ((hd.2.1.and ((isWeakSphereGrad_weakSphereGrad hd.1).2.2.1.and
    (ae_all_iff.mpr hd.2.2))).mono fun z ⟨hd1, htz, hoz⟩ ↦ ?_)
  dsimp only; set G := weakSphereGrad d; set ω := sphereAngDeriv d
  have hpar : ∀ i, ‖G i z.1 - crossProd3 (d z.1) (ω i z.1)‖ ^ 2 +
      ‖G i z.1 + crossProd3 (d z.1) (ω i z.1)‖ ^ 2 =
      2 * (‖G i z.1‖ ^ 2 + ‖ω i z.1‖ ^ 2) := fun i ↦ by
    have hdw : ⟪d z.1, ω i z.1⟫ = 0 := by
      dsimp only [ω]; dsimp only [G] at hoz
      fin_cases i <;> simp [inner_sub_right, real_inner_smul_right, hoz]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_sq_crossProd3, hd1, hdw]; ring
  have hω_sum : (∑ i : Fin 3, ‖ω i z.1‖ ^ 2) = ∑ i : Fin 3, ‖G i z.1‖ ^ 2 := by
    have hz1 := (mem_sphere_zero_one_three_iff z.1).mp z.2
    have htc : ∀ α : Fin 3, z.1 0 * G 0 z.1 α + z.1 1 * G 1 z.1 α + z.1 2 * G 2 z.1 α = 0 :=
      fun α ↦ by simpa [Fin.sum_univ_three, G] using congrArg (fun v : Vec3 ↦ v α) htz
    simp only [ω, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      sphereAngDeriv_zero, sphereAngDeriv_one, sphereAngDeriv_two, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination (G 0 z.1 0 ^ 2 + G 1 z.1 0 ^ 2 + G 2 z.1 0 ^ 2 + G 0 z.1 1 ^ 2 +
        G 1 z.1 1 ^ 2 + G 2 z.1 1 ^ 2 + G 0 z.1 2 ^ 2 + G 1 z.1 2 ^ 2 + G 2 z.1 2 ^ 2) * hz1 -
      (z.1 0 * G 0 z.1 0 + z.1 1 * G 1 z.1 0 + z.1 2 * G 2 z.1 0) * htc 0 -
      (z.1 0 * G 0 z.1 1 + z.1 1 * G 1 z.1 1 + z.1 2 * G 2 z.1 1) * htc 1 -
      (z.1 0 * G 0 z.1 2 + z.1 1 * G 1 z.1 2 + z.1 2 * G 2 z.1 2) * htc 2
  rw [← Finset.sum_add_distrib]; simp_rw [hpar, ← Finset.mul_sum, Finset.sum_add_distrib, hω_sum]
  ring

/-- Bogomol'nyi Jacobian identity $\mathcal{J}_{\mathbb{S}^2}(d) = E_\partial(d) -
E_{\bar\partial}(d)$. -/
theorem sphereJacobianIntegral_eq_hol_sub_antiHol {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    sphereJacobianIntegral d = sphereHolEnergy d - sphereAntiHolEnergy d := by
  have ⟨hi_h, hi_a⟩ := int_hol_anti hd
  rw [sphereJacobianIntegral_def, sphereHolEnergy_def, sphereAntiHolEnergy_def, ← mul_sub,
    ← integral_sub hi_h hi_a, ← integral_const_mul]
  congr 1; funext z; set G := weakSphereGrad d; set ω := sphereAngDeriv d
  have htrip : ∀ i, -⟪G i z.1, crossProd3 (d z.1) (ω i z.1)⟫ =
      ⟪d z.1, crossProd3 (G i z.1) (ω i z.1)⟫ := fun i ↦ by
    rw [inner_crossProd3_swap, show crossProd3 (ω i z.1) (G i z.1) = -crossProd3 (G i z.1) (ω i z.1)
      by ext α; fin_cases α <;> simp <;> ring, inner_neg_right, neg_neg]
  have hcr : (∑ i : Fin 3, crossProd3 (G i z.1) (ω i z.1)) =
      (2 : ℝ) • (z.1 0 • crossProd3 (G 1 z.1) (G 2 z.1) + z.1 1 • crossProd3 (G 2 z.1) (G 0 z.1) +
        z.1 2 • crossProd3 (G 0 z.1) (G 1 z.1)) := by
    ext α; dsimp only [ω, G]; fin_cases α <;>
      simp [Fin.sum_univ_three, sphereAngDeriv_zero, sphereAngDeriv_one,
        sphereAngDeriv_two] <;> ring
  rw [← Finset.sum_sub_distrib, show (∑ i : Fin 3, (‖G i z.1 - crossProd3 (d z.1) (ω i z.1)‖ ^ 2 -
      ‖G i z.1 + crossProd3 (d z.1) (ω i z.1)‖ ^ 2)) =
      4 * ∑ i : Fin 3, -⟪G i z.1, crossProd3 (d z.1) (ω i z.1)⟫ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real, norm_add_sq_real]; ring]
  simp_rw [htrip, ← inner_sum, hcr, real_inner_smul_right]; ring

/-- Bogomol'nyi Jacobian-energy bound $|\mathcal{J}_{\mathbb{S}^2}(d)| \le E(d)$. -/
theorem abs_sphereJacobianIntegral_le_dirichlet {d : Vec3 → Vec3} (hd : MemSphereMapH1 d) :
    |sphereJacobianIntegral d| ≤ sphereDirichletEnergy d := by
  rw [sphereJacobianIntegral_eq_hol_sub_antiHol hd, sphereDirichletEnergy_eq_hol_add_antiHol hd,
    abs_le]; constructor <;> linarith [sphereHolEnergy_nonneg d, sphereAntiHolEnergy_nonneg d]

/-! ### Part (3): Hilbert polarization upgrade and weak $H^1(\mathbb{S}^2)$ limit identification -/

/-- Weak $H^1(\mathbb{S}^2)$ convergence with energy convergence upgrades to strong $L^2$ gradient
convergence along any filter `l`. -/
theorem tendsto_weakSphereGrad_L2_of_weak_and_energy {ι : Type*} {d : ι → Vec3 → Vec3}
    {dInf : Vec3 → Vec3} {l : Filter ι}
    (hd : ∀ᶠ n in l, MemSphereH1 (d n)) (hdInf : MemSphereH1 dInf)
    (hweak : TendstoWeakSphereH1 d dInf l)
    (hE : Tendsto (fun n ↦ sphereDirichletEnergy (d n)) l (𝓝 (sphereDirichletEnergy dInf))) :
    Tendsto (fun n ↦ ∑ i : Fin 3,
      sphereL2NormSq (fun x ↦ weakSphereGrad (d n) i x - weakSphereGrad dInf i x)) l (𝓝 0) := by
  set G := weakSphereGrad; have hGi := (isWeakSphereGrad_weakSphereGrad hdInf).2.1
  have hEs : ∀ {u}, MemSphereH1 u → (∑ i : Fin 3, ∫ z, ‖G u i z.1‖ ^ 2 ∂sphereMeasure2) =
      2 * sphereDirichletEnergy u := fun hu ↦ by
    rw [sphereDirichletEnergy_def, ← integral_finsetSum _ fun i _ ↦
      int_norm_sq ((isWeakSphereGrad_weakSphereGrad hu).2.1 i)]; ring
  have hin := tendsto_finsetSum Finset.univ fun i _ ↦ hweak.2 i (G dInf i) (hGi i)
  rw [show (∑ i : Fin 3, ∫ z, ⟪G dInf i z.1, G dInf i z.1⟫ ∂sphereMeasure2) =
      2 * sphereDirichletEnergy dInf by
    simp_rw [real_inner_self_eq_norm_sq]; exact hEs hdInf] at hin
  have h0 : 2 * sphereDirichletEnergy dInf + 2 * sphereDirichletEnergy dInf -
      2 * (2 * sphereDirichletEnergy dInf) = 0 := by ring
  refine (h0 ▸ ((hE.const_mul 2).add (tendsto_const_nhds (x := 2 * sphereDirichletEnergy dInf))).sub
    (hin.const_mul 2)).congr' (hd.mono fun n hn ↦ ?_)
  have hGn := (isWeakSphereGrad_weakSphereGrad hn).2.1
  simp_rw [fun i : Fin 3 ↦ (show sphereL2NormSq (fun x ↦ G (d n) i x - G dInf i x) =
      (∫ z, ‖G (d n) i z.1‖ ^ 2 ∂sphereMeasure2) + (∫ z, ‖G dInf i z.1‖ ^ 2 ∂sphereMeasure2) -
      2 * ∫ z, ⟪G (d n) i z.1, G dInf i z.1⟫ ∂sphereMeasure2 by
    have ha := int_norm_sq (hGn i); have hb := int_norm_sq (hGi i)
    rw [sphereL2NormSq_apply, show (fun z : Metric.sphere (0 : Vec3) 1 ↦
        ‖G (d n) i z.1 - G dInf i z.1‖ ^ 2) = fun z ↦ (‖G (d n) i z.1‖ ^ 2 + ‖G dInf i z.1‖ ^ 2) -
        2 * ⟪G (d n) i z.1, G dInf i z.1⟫ from funext fun _ ↦ by rw [norm_sub_sq_real]; ring,
      integral_sub (int_add ha hb) ((int_inner (hGn i) (hGi i)).const_mul 2),
      integral_add ha hb, integral_const_mul]),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hEs hn, hEs hdInf]; rfl

private lemma sqrt_wg_le {u : Vec3 → Vec3} (hu : MemSphereH1 u) (i α : Fin 3) :
    Real.sqrt (∫ z, weakSphereGrad u i z.1 α ^ 2 ∂sphereMeasure2) ≤
      Real.sqrt (2 * sphereDirichletEnergy u) := by
  have hG := (isWeakSphereGrad_weakSphereGrad hu).2.1
  have hle := integral_mono (int_sq (lp_coord (hG i) α))
    (integrable_finsetSum _ fun j _ ↦ int_norm_sq (hG j)) fun z ↦
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        (PiLp.norm_apply_le (weakSphereGrad u i z.1) α) 2)).trans (Finset.single_le_sum
          (f := fun j ↦ ‖weakSphereGrad u j z.1‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact Real.sqrt_le_sqrt (by rw [sphereDirichletEnergy_def]; linarith)

private lemma tendsto_wg_smooth {ι : Type*} {d : ι → Vec3 → Vec3} {dInf : Vec3 → Vec3}
    {l : Filter ι} (hd : ∀ᶠ n in l, MemSphereH1 (d n)) (hdInf : MemSphereH1 dInf)
    (hsqrt : Tendsto (fun n ↦ Real.sqrt (sphereL2NormSq (fun x ↦ d n x - dInf x))) l (𝓝 0))
    (i α : Fin 3) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Tendsto (fun n ↦ ∫ z, (weakSphereGrad (d n) i z.1 α - weakSphereGrad dInf i z.1 α) * φ z.1
      ∂sphereMeasure2) l (𝓝 0) := by
  have hwi := isWeakSphereGrad_weakSphereGrad hdInf
  have hg := lp_cont (continuous_sphereGrad_on_sphere isOpen_univ (Set.subset_univ _)
    (hφ.of_le (by simp)).contDiffOn i)
  have hzf : MemLp (fun z ↦ z.1 i * φ z.1) 2 sphereMeasure2 := lp_cont
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
      (hφ.continuous.comp continuous_subtype_val))
  let K := Real.sqrt (∫ z, sphereGrad φ z.1 i ^ 2 ∂sphereMeasure2) +
    2 * Real.sqrt (∫ z, (z.1 i * φ z.1) ^ 2 ∂sphereMeasure2) + 1
  have hK : 0 < K := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(hsqrt.eventually (gt_mem_nhds (div_pos hε hK))).and hd] with n ⟨hs, hn⟩
  have hwn := isWeakSphereGrad_weakSphereGrad hn
  set r := Real.sqrt (sphereL2NormSq (fun x ↦ d n x - dInf x))
  set I₁ := ∫ z, (d n z.1 α - dInf z.1 α) * sphereGrad φ z.1 i ∂sphereMeasure2
  set I₂ := ∫ z, (d n z.1 α - dInf z.1 α) * (z.1 i * φ z.1) ∂sphereMeasure2
  have hd_α := lp_sub (lp_coord hwn.1 α) (lp_coord hwi.1 α)
  have hα : Real.sqrt (∫ z, (d n z.1 α - dInf z.1 α) ^ 2 ∂sphereMeasure2) ≤ r := by
    dsimp only [r]; rw [sphereL2NormSq_apply]
    exact Real.sqrt_le_sqrt (integral_mono (int_sq hd_α) (int_norm_sq (lp_sub hwn.1 hwi.1)) fun z ↦
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (d n z.1 - dInf z.1) α) 2))
  have h1 := (abs_int_mul_le hd_α hg).trans (mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg _))
  have h2 := (abs_int_mul_le hd_α hzf).trans (mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg _))
  rw [Real.dist_eq, sub_zero, show (∫ z, (weakSphereGrad (d n) i z.1 α -
      weakSphereGrad dInf i z.1 α) * φ z.1 ∂sphereMeasure2) = -I₁ + 2 * I₂ by
    have hrew : ∀ u : Vec3 → Vec3, (∫ z, u z.1 α * (z.1 i * φ z.1) ∂sphereMeasure2) =
        ∫ z, z.1 i * u z.1 α * φ z.1 ∂sphereMeasure2 := fun _ ↦
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [int_sub_mul (lp_coord (hwn.2.1 i) α) (lp_coord (hwi.2.1 i) α) (lp_comp hφ.continuous),
      hwn.2.2.2 i α φ hφ, hwi.2.2.2 i α φ hφ, show I₁ = _ from int_sub_mul (lp_coord hwn.1 α)
        (lp_coord hwi.1 α) hg, show I₂ = _ from int_sub_mul (lp_coord hwn.1 α) (lp_coord hwi.1 α)
        hzf, hrew (d n), hrew dInf]; ring]
  exact (show |-I₁ + 2 * I₂| ≤ r * K by
    have htri : |-I₁ + 2 * I₂| ≤ |I₁| + 2 * |I₂| := by
      simpa [abs_neg, abs_mul] using abs_add_le (-I₁) (2 * I₂)
    have : 0 ≤ r := Real.sqrt_nonneg _; change _ ≤ _ * (_ + 2 * _ + 1); nlinarith).trans_lt
    ((mul_lt_mul_of_pos_right hs hK).trans_eq (div_mul_cancel₀ ε hK.ne'))

/-- Bounded Dirichlet energy with strong $L^2(\mathbb{S}^2)$ convergence implies weak $H^1$
convergence along any filter `l`. -/
theorem tendstoWeakSphereH1_of_bounded_energy_and_L2 {ι : Type*} {d : ι → Vec3 → Vec3}
    {dInf : Vec3 → Vec3} {l : Filter ι} {M : ℝ}
    (hd : ∀ᶠ n in l, MemSphereH1 (d n)) (hdInf : MemSphereH1 dInf)
    (hbdd : ∀ᶠ n in l, sphereDirichletEnergy (d n) ≤ M)
    (hL2 : Tendsto (fun n ↦ sphereL2NormSq (fun x ↦ d n x - dInf x)) l (𝓝 0)) :
    TendstoWeakSphereH1 d dInf l := by
  have hwi := isWeakSphereGrad_weakSphereGrad hdInf
  have hsq : Tendsto (fun n ↦ Real.sqrt (sphereL2NormSq (fun x ↦ d n x - dInf x))) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hL2
  refine ⟨fun Ψ hΨ ↦ ?_, fun i Ψ hΨ ↦ ?_⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    let C := Real.sqrt (∫ z, ‖Ψ z.1‖ ^ 2 ∂sphereMeasure2) + 1; have hC : 0 < C := by positivity
    filter_upwards [(hsq.eventually (gt_mem_nhds (div_pos hε hC))).and hd] with n ⟨hs, hn⟩
    rw [sphereL2NormSq_apply] at hs
    have hwn := isWeakSphereGrad_weakSphereGrad hn
    rw [Real.dist_eq, ← integral_sub (int_inner hwn.1 hΨ) (int_inner hwi.1 hΨ)]
    simp_rw [← inner_sub_left]
    exact (((abs_int_inner_le (lp_sub hwn.1 hwi.1) hΨ).trans
      (mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (Real.sqrt_nonneg _))).trans_lt
      (mul_lt_mul_of_pos_right hs hC)).trans_eq (div_mul_cancel₀ ε hC.ne')
  · have hcoord : ∀ (α : Fin 3) (ψ : Metric.sphere (0 : Vec3) 1 → ℝ), MemLp ψ 2 sphereMeasure2 →
        Tendsto (fun n ↦ ∫ z, weakSphereGrad (d n) i z.1 α * ψ z ∂sphereMeasure2) l
          (𝓝 (∫ z, weakSphereGrad dInf i z.1 α * ψ z ∂sphereMeasure2)) := fun α ψ hψ ↦ by
      set B₁ := Real.sqrt (2 * max M 0); set B₂ := Real.sqrt (2 * sphereDirichletEnergy dInf)
      let B := B₁ + B₂ + 1; have hB : 0 < B := by positivity
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨φ, hφ, hφ_sq⟩ := exists_contDiff_L2_approx hψ (by positivity : 0 < (ε / (2 * B)) ^ 2)
      have hφ_lp := lp_comp hφ.continuous
      have hφ_rt := (Real.sqrt_le_sqrt hφ_sq).trans_eq (Real.sqrt_sq (by positivity))
      filter_upwards [(tendsto_wg_smooth hd hdInf hsq i α hφ).eventually
        (Metric.ball_mem_nhds 0 (half_pos hε)), hd, hbdd] with n hsm hn hMn
      have hGn := lp_coord ((isWeakSphereGrad_weakSphereGrad hn).2.1 i) α
      have hGi := lp_coord (hwi.2.1 i) α
      set S := ∫ z, (weakSphereGrad (d n) i z.1 α - weakSphereGrad dInf i z.1 α) * φ z.1
        ∂sphereMeasure2
      set Rn := ∫ z, weakSphereGrad (d n) i z.1 α * (ψ z - φ z.1) ∂sphereMeasure2
      set Ri := ∫ z, weakSphereGrad dInf i z.1 α * (ψ z - φ z.1) ∂sphereMeasure2
      have hS : |S| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq, S] using hsm
      have hRn : |Rn| ≤ B₁ * (ε / (2 * B)) := (abs_int_mul_le hGn (lp_sub hψ hφ_lp)).trans
        (mul_le_mul ((sqrt_wg_le hn i α).trans (Real.sqrt_le_sqrt (by linarith [le_max_left M 0])))
          hφ_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hRi : |Ri| ≤ B₂ * (ε / (2 * B)) := (abs_int_mul_le hGi (lp_sub hψ hφ_lp)).trans
        (mul_le_mul (sqrt_wg_le hdInf i α) hφ_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hbd : (B₁ + B₂) * (ε / (2 * B)) < ε / 2 := (mul_lt_mul_of_pos_right
        (show B₁ + B₂ < B by dsimp [B]; linarith) (by positivity)).trans_eq (by field_simp)
      rw [Real.dist_eq, show (∫ z, weakSphereGrad (d n) i z.1 α * ψ z ∂sphereMeasure2) -
          (∫ z, weakSphereGrad dInf i z.1 α * ψ z ∂sphereMeasure2) = S + Rn - Ri by
        dsimp only [S, Rn, Ri]
        rw [int_sub_mul hGn hGi hφ_lp, int_mul_sub hGn hψ hφ_lp, int_mul_sub hGi hψ hφ_lp]; ring]
      rw [add_mul] at hbd; linarith [abs_sub (S + Rn) Ri, abs_add_le S Rn]
    have hsum := tendsto_finsetSum Finset.univ fun α _ ↦ hcoord α (fun z ↦ Ψ z.1 α) (lp_coord hΨ α)
    have hin : ∀ {u}, MemSphereH1 u → (∑ α : Fin 3, ∫ z, weakSphereGrad u i z.1 α * Ψ z.1 α
        ∂sphereMeasure2) = ∫ z, ⟪weakSphereGrad u i z.1, Ψ z.1⟫ ∂sphereMeasure2 := fun hu ↦ by
      rw [← integral_finsetSum _ fun α _ ↦ int_mul
        (lp_coord ((isWeakSphereGrad_weakSphereGrad hu).2.1 i) α) (lp_coord hΨ α)]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm])
    rw [hin hdInf] at hsum; exact hsum.congr' (hd.mono fun _ hn ↦ hin hn)

/-! ### Part (4): Classical-weak spherical tension consistency -/

/-- Orthogonality $\langle \psi(z), \tau_{\mathbb{S}^2}(\psi)(z)\rangle = 0$ on $\mathbb{S}^2$
for unit-norm $\psi \in C^2(W; \mathbb{R}^3)$. -/
theorem inner_sphereTension_eq_zero_of_contDiffOn {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 2 ψ W)
    (hnorm : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖ψ z‖ = 1) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) : ⟪ψ z, sphereTension ψ z⟫ = 0 := by
  have hψ1 : ContDiffOn ℝ 1 ψ W := hψ.of_le (by norm_num)
  set g : Fin 3 → Fin 3 → Vec3 → ℝ := fun α i y ↦ sphereGrad (fun x ↦ ψ x α) y i
  have hsum0 : (∑ i : Fin 3, sphereGrad (fun y ↦ ∑ α : Fin 3, ψ y α * g α i y) z i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sphereGrad_eq_zero_on_sphere hW_open hW_sub
      (ContDiffOn.sum (s := Finset.univ) fun α _ ↦
        (proj_cd hψ1 α).mul (contDiffOn_sphereGrad_c1 hW_open (proj_cd hψ α) i))
      (fun y hy ↦ by
        have h0 := inner_svg_eq_zero_of_cd hW_open hW_sub hψ1 hnorm hy i
        rw [PiLp.inner_apply] at h0
        simpa only [RCLike.inner_apply, conj_trivial, sphereVecGrad_apply, mul_comm, g] using h0)
      hz i
  simp_rw [fun i : Fin 3 ↦ (show sphereGrad (fun y ↦ ∑ α : Fin 3, ψ y α * g α i y) z i =
      ∑ α : Fin 3, (ψ z α * sphereGrad (g α i) z i + g α i z ^ 2) by
    have hd1 := fun α ↦ ((proj_cd hψ1 α).contDiffAt (hW_open.mem_nhds (hW_sub hz))).differentiableAt
      one_ne_zero
    have hd2 := fun α ↦ ((contDiffOn_sphereGrad_c1 hW_open (proj_cd hψ α) i).contDiffAt
      (hW_open.mem_nhds (hW_sub hz))).differentiableAt one_ne_zero
    rw [sphereGrad_finset_sum_apply Finset.univ (f := fun α y ↦ ψ y α * g α i y)
      (fun α _ ↦ (hd1 α).fun_mul (hd2 α)) i]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [sphereGrad_mul (hd1 α) (hd2 α) i]; ring),
    Finset.sum_add_distrib] at hsum0
  rw [Finset.sum_comm, show (∑ α : Fin 3, ∑ i : Fin 3, ψ z α * sphereGrad (g α i) z i) =
      ⟪ψ z, sphereVecLaplacian ψ z⟫ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun α _ ↦ by
      rw [← Finset.mul_sum, sphereLaplacian_eq_sum_sphereGrad_on_sphere hW_open (proj_cd hψ α)
        (hW_sub hz) hz, RCLike.inner_apply, conj_trivial, sphereVecLaplacian_apply, mul_comm],
    show (∑ i : Fin 3, ∑ α : Fin 3, g α i z ^ 2) = sphereVecGradNormSq ψ z by
      simp_rw [sphereVecGradNormSq_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        sphereVecGrad_apply, g]] at hsum0
  rw [sphereTension_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hnorm z hz, one_pow, mul_one]; exact hsum0

/-- Every unit-norm $\psi \in C^2(W; \mathbb{R}^3)$ admits weak spherical tension
$\tau_{\mathbb{S}^2}(\psi)$ on $\mathbb{S}^2$. -/
theorem hasWeakSphereTension_of_contDiffOn {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {ψ : Vec3 → Vec3} (hψ : ContDiffOn ℝ 2 ψ W)
    (hnorm : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ‖ψ z‖ = 1) :
    HasWeakSphereTension ψ (sphereTension ψ) := by
  have hψ1 : ContDiffOn ℝ 1 ψ W := hψ.of_le (by norm_num)
  have hψ_c : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ ψ z.1) :=
    hψ1.continuousOn.comp_continuous continuous_subtype_val fun z ↦ hW_sub z.2
  have hGψ_c := cont_svg hW_open hW_sub hψ1
  have hlap_c : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereVecLaplacian ψ z.1) :=
    cont_vec3 fun α ↦ by
      rw [show (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereVecLaplacian ψ z.1 α) =
          fun z ↦ ∑ i : Fin 3, sphereGrad (fun y ↦ sphereGrad (fun x ↦ ψ x α) y i) z.1 i from
        funext fun z ↦ by rw [sphereVecLaplacian_apply,
          ← sphereLaplacian_eq_sum_sphereGrad_on_sphere hW_open (proj_cd hψ α) (hW_sub z.2) z.2]]
      exact continuous_finsetSum _ fun i _ ↦ continuous_sphereGrad_on_sphere hW_open hW_sub
        (contDiffOn_sphereGrad_c1 hW_open (proj_cd hψ α) i) i
  have hgsq_c : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereVecGradNormSq ψ z.1) := by
    simp_rw [sphereVecGradNormSq_apply]; exact continuous_finsetSum _ fun i _ ↦ (hGψ_c i).norm.pow 2
  refine ⟨memSphereMapH1_of_contDiffOn hW_open hW_sub hψ1 hnorm, lp_cont (by
      simp_rw [sphereTension_apply]; exact hlap_c.add (hgsq_c.smul hψ_c)),
    .of_forall fun z ↦ inner_sphereTension_eq_zero_of_contDiffOn hW_open hW_sub hψ hnorm z.2,
    fun Φ hΦ ↦ ?_⟩
  have hΦ_c : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ Φ z.1) :=
    hΦ.continuous.comp continuous_subtype_val
  have hΦα : ∀ α, ContDiffOn ℝ 1 (fun y ↦ Φ y α) W := fun α ↦
    proj_cd (hΦ.of_le (by simp)).contDiffOn α
  have hGΦ_c := cont_svg hW_open hW_sub (hΦ.of_le (by simp)).contDiffOn
  have hi_gsq : Integrable (fun z ↦ sphereVecGradNormSq ψ z.1 * ⟪ψ z.1, Φ z.1⟫) sphereMeasure2 :=
    int_cont (hgsq_c.mul (hψ_c.inner (𝕜 := ℝ) hΦ_c))
  have hi_ng : Integrable (fun z ↦ -(∑ i : Fin 3,
      ⟪sphereVecGrad i ψ z.1, sphereVecGrad i Φ z.1⟫)) sphereMeasure2 :=
    int_cont ((continuous_finsetSum _ fun i _ ↦ (hGψ_c i).inner (𝕜 := ℝ) (hGΦ_c i)).neg)
  rw [show (∫ z, (-(∑ i : Fin 3, ⟪weakSphereGrad ψ i z.1, sphereVecGrad i Φ z.1⟫) +
        (∑ i : Fin 3, ‖weakSphereGrad ψ i z.1‖ ^ 2) * ⟪ψ z.1, Φ z.1⟫) ∂sphereMeasure2) =
      ∫ z, (-(∑ i : Fin 3, ⟪sphereVecGrad i ψ z.1, sphereVecGrad i Φ z.1⟫) +
        sphereVecGradNormSq ψ z.1 * ⟪ψ z.1, Φ z.1⟫) ∂sphereMeasure2 from
      integral_congr_ae ((ae_all_iff.mpr fun i ↦
        weakSphereGrad_ae_eq_sphereVecGrad hW_open hW_sub hψ1 i).mono fun _ hz ↦ by
        dsimp at hz ⊢; simp_rw [hz, sphereVecGradNormSq_apply]),
    show (∫ z, ⟪sphereTension ψ z.1, Φ z.1⟫ ∂sphereMeasure2) =
      (∫ z, ⟪sphereVecLaplacian ψ z.1, Φ z.1⟫ ∂sphereMeasure2) +
      ∫ z, sphereVecGradNormSq ψ z.1 * ⟪ψ z.1, Φ z.1⟫ ∂sphereMeasure2 by
      simp_rw [sphereTension_apply, inner_add_left, real_inner_smul_left]
      exact integral_add (int_cont (hlap_c.inner (𝕜 := ℝ) hΦ_c)) hi_gsq,
    integral_add hi_ng hi_gsq, integral_neg]; congr 1
  have hgreen : (∫ z, (∑ i : Fin 3, ⟪sphereVecGrad i ψ z.1, sphereVecGrad i Φ z.1⟫)
      ∂sphereMeasure2) = -(∫ z, ⟪sphereVecLaplacian ψ z.1, Φ z.1⟫ ∂sphereMeasure2) := by
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sphereVecGrad_apply,
      mul_comm (sphereGrad (fun y ↦ Φ y _) _ _), mul_comm (Φ _ _)]
    rw [show (fun z : Metric.sphere (0 : Vec3) 1 ↦ ∑ i : Fin 3, ∑ α : Fin 3,
        sphereGrad (fun y ↦ ψ y α) z.1 i * sphereGrad (fun y ↦ Φ y α) z.1 i) =
      fun z ↦ ∑ α : Fin 3, ∑ i : Fin 3, sphereGrad (fun y ↦ ψ y α) z.1 i *
        sphereGrad (fun y ↦ Φ y α) z.1 i from funext fun _ ↦ Finset.sum_comm,
      integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun i _ ↦ int_mul
        (lp_cont (continuous_sphereGrad_on_sphere hW_open hW_sub (proj_cd hψ1 α) i))
        (lp_cont (continuous_sphereGrad_on_sphere hW_open hW_sub (hΦα α) i)),
      integral_finsetSum _ fun α _ ↦ int_mul (lp_coord (lp_cont hlap_c) α)
        (lp_coord (lp_cont hΦ_c) α), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      simp_rw [sphereVecLaplacian_apply]
      exact integral_sum_sphereGrad_mul_eq_neg_laplacian hW_open hW_sub (proj_cd hψ α) (hΦα α)
  linarith

/-! ### Part (5): Identity harmonic map, constant north pole, and vertical-axis rotations -/

private lemma hasWeakTension_zero_of_harm {ω : Vec3 → Vec3} (hω : IsSmoothSphereHarmonic ω) :
    HasWeakSphereTension ω (fun _ ↦ 0) := by
  have h := hasWeakSphereTension_of_contDiffOn isClosed_singleton.isOpen_compl
    sphere_subset_compl_zero (hω.1.of_le (by simp)) hω.2.1
  refine ⟨h.1, lp_cont continuous_const, .of_forall fun _ ↦ by simp, fun Φ hΦ ↦ ?_⟩
  rw [← h.2.2.2 Φ hΦ]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [hω.2.2 z.1 z.2])

private lemma wg_ae_univ {ψ : Vec3 → Vec3} (h : ContDiff ℝ 1 ψ) :
    ∀ᵐ z ∂sphereMeasure2, ∀ i : Fin 3, weakSphereGrad ψ i z.1 = sphereVecGrad i ψ z.1 :=
  ae_all_iff.mpr fun i ↦
    weakSphereGrad_ae_eq_sphereVecGrad isOpen_univ (Set.subset_univ _) h.contDiffOn i

private lemma dirichlet_eq_of_ae {d : Vec3 → Vec3} {c : ℝ}
    (h : ∀ᵐ z ∂sphereMeasure2, (∑ i : Fin 3, ‖weakSphereGrad d i z.1‖ ^ 2) = c) :
    sphereDirichletEnergy d = 2 * Real.pi * c := by
  rw [sphereDirichletEnergy_def, integral_congr_ae h, integral_sphereMeasure2_const]; ring

private lemma not_ae_false : ¬ (∀ᵐ _ ∂sphereMeasure2, False) :=
  fun h ↦ sphereMeasure2_univ_pos.ne' (by simpa [ae_iff] using h)

private lemma svg_const (c : Vec3) (i : Fin 3) (z : Vec3) :
    sphereVecGrad i (fun _ ↦ c) z = 0 := by ext β; simp [sphereVecGrad_apply]

/-- The identity map `sphereIdMap` is a smooth spherical harmonic map. -/
theorem isSmoothSphereHarmonic_sphereIdMap : IsSmoothSphereHarmonic sphereIdMap :=
  ⟨contDiff_id.contDiffOn, fun _ hz ↦ mem_sphere_zero_iff_norm.mp hz,
    fun _ hz ↦ sphereTension_id_eq_zero hz⟩

/-- The identity map `sphereIdMap` is nonconstant on $\mathbb{S}^2$. -/
theorem sphereIdMap_nonconst : sphereIdMap northPole ≠ sphereIdMap (-northPole) := fun h ↦ by
  have h2 := congrArg (fun v : Vec3 ↦ v 2) h; simp [sphereIdMap_apply] at h2; norm_num at h2

/-- Pointwise gradient-squared norm $|\nabla_{\mathbb{S}^2} \omega_{\mathrm{id}}(z)|^2 = 2$. -/
theorem sphereVecGradNormSq_sphereIdMap {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereVecGradNormSq sphereIdMap z = 2 := by
  have hn := (mem_sphere_zero_one_three_iff z).mp hz
  simp only [sphereVecGradNormSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs, sphereVecGrad_apply, sphereIdMap_apply, sphereGrad_coord,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  linear_combination (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - 1) * hn

/-- The identity map has vanishing anti-holomorphic energy $E_{\bar\partial} = 0$. -/
theorem sphereAntiHolEnergy_sphereIdMap : sphereAntiHolEnergy sphereIdMap = 0 := by
  rw [sphereAntiHolEnergy_def, integral_congr_ae ((wg_ae_univ (ψ := sphereIdMap) contDiff_id).mono
    fun z hz ↦ Finset.sum_eq_zero fun i _ ↦ ?_), integral_zero, mul_zero]
  have hn := (mem_sphere_zero_one_three_iff z.1).mp z.2
  rw [show weakSphereGrad sphereIdMap i z.1 +
      crossProd3 (sphereIdMap z.1) (sphereAngDeriv sphereIdMap i z.1) = 0 by
    ext α; (fin_cases i <;> fin_cases α <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        sphereIdMap_apply, sphereAngDeriv_zero, sphereAngDeriv_one, sphereAngDeriv_two,
        crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two, hz, sphereVecGrad_apply,
        sphereGrad_coord, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        Fin.reduceEq] <;> ring_nf) <;> linarith, norm_zero, zero_pow two_ne_zero]

/-- The identity map has Dirichlet energy $E(\omega_{\mathrm{id}}) = 4\pi$. -/
theorem sphereDirichletEnergy_sphereIdMap : sphereDirichletEnergy sphereIdMap = 4 * Real.pi := by
  rw [dirichlet_eq_of_ae (c := 2) ((wg_ae_univ (ψ := sphereIdMap) contDiff_id).mono fun z hz ↦ by
    simp_rw [hz, ← sphereVecGradNormSq_apply]; exact sphereVecGradNormSq_sphereIdMap z.2)]; ring

/-- The identity map has holomorphic energy $E_\partial(\omega_{\mathrm{id}}) = 4\pi$. -/
theorem sphereHolEnergy_sphereIdMap : sphereHolEnergy sphereIdMap = 4 * Real.pi := by
  linarith [sphereDirichletEnergy_eq_hol_add_antiHol
    isSmoothSphereHarmonic_sphereIdMap.memSphereMapH1, sphereDirichletEnergy_sphereIdMap,
    sphereAntiHolEnergy_sphereIdMap]

/-- The identity map has Jacobian integral $\mathcal{J}_{\mathbb{S}^2} = 4\pi$. -/
theorem sphereJacobianIntegral_sphereIdMap : sphereJacobianIntegral sphereIdMap = 4 * Real.pi := by
  rw [sphereJacobianIntegral_eq_hol_sub_antiHol isSmoothSphereHarmonic_sphereIdMap.memSphereMapH1,
    sphereHolEnergy_sphereIdMap, sphereAntiHolEnergy_sphereIdMap, sub_zero]

/-- The identity map has vanishing weak spherical tension on $\mathbb{S}^2$. -/
theorem hasWeakSphereTension_sphereIdMap_zero : HasWeakSphereTension sphereIdMap (fun _ ↦ 0) :=
  hasWeakTension_zero_of_harm isSmoothSphereHarmonic_sphereIdMap

/-- The constant north pole map is a smooth spherical harmonic map. -/
theorem isSmoothSphereHarmonic_const_northPole :
    IsSmoothSphereHarmonic (fun _ : Vec3 ↦ northPole) :=
  ⟨contDiffOn_const, fun _ _ ↦ norm_northPole, fun z _ ↦ by
    ext α; simp [sphereTension_apply, sphereVecGradNormSq_apply, svg_const,
      sphereVecLaplacian_apply, sphereLaplacian_const]⟩

/-- The constant north pole map has Dirichlet energy $0$. -/
theorem sphereDirichletEnergy_const_northPole :
    sphereDirichletEnergy (fun _ : Vec3 ↦ northPole) = 0 := by
  rw [dirichlet_eq_of_ae (c := 0) ((wg_ae_univ contDiff_const).mono fun z hz ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [hz i, svg_const]; simp), mul_zero]

/-- The constant north pole map has holomorphic energy $0$. -/
theorem sphereHolEnergy_const_northPole : sphereHolEnergy (fun _ : Vec3 ↦ northPole) = 0 := by
  linarith [sphereDirichletEnergy_eq_hol_add_antiHol
    isSmoothSphereHarmonic_const_northPole.memSphereMapH1, sphereDirichletEnergy_const_northPole,
    sphereHolEnergy_nonneg (fun _ ↦ northPole), sphereAntiHolEnergy_nonneg (fun _ ↦ northPole)]

/-- The constant north pole map has anti-holomorphic energy $0$. -/
theorem sphereAntiHolEnergy_const_northPole :
    sphereAntiHolEnergy (fun _ : Vec3 ↦ northPole) = 0 := by
  linarith [sphereDirichletEnergy_eq_hol_add_antiHol
    isSmoothSphereHarmonic_const_northPole.memSphereMapH1, sphereDirichletEnergy_const_northPole,
    sphereHolEnergy_const_northPole]

/-- The constant north pole map has Jacobian integral $0$. -/
theorem sphereJacobianIntegral_const_northPole :
    sphereJacobianIntegral (fun _ : Vec3 ↦ northPole) = 0 := by
  rw [sphereJacobianIntegral_eq_hol_sub_antiHol
    isSmoothSphereHarmonic_const_northPole.memSphereMapH1,
    sphereHolEnergy_const_northPole, sphereAntiHolEnergy_const_northPole, sub_zero]

/-- The constant north pole map has vanishing weak spherical tension on $\mathbb{S}^2$. -/
theorem hasWeakSphereTension_const_northPole_zero :
    HasWeakSphereTension (fun _ : Vec3 ↦ northPole) (fun _ ↦ 0) :=
  hasWeakTension_zero_of_harm isSmoothSphereHarmonic_const_northPole

/-- Negative witness: $\tau \equiv e_3$ is not a weak spherical tension of $d \equiv e_3$. -/
theorem not_hasWeakSphereTension_const_northPole_northPole :
    ¬ HasWeakSphereTension (fun _ : Vec3 ↦ northPole) (fun _ ↦ northPole) := fun h ↦
  not_ae_false (h.2.2.1.mono fun _ hz ↦ by
    rw [real_inner_self_eq_norm_sq, norm_northPole, one_pow] at hz; exact one_ne_zero hz)

/-- Negative witness: the zero map does not belong to $H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
theorem not_memSphereMapH1_zero : ¬ MemSphereMapH1 (fun _ : Vec3 ↦ (0 : Vec3)) := fun h ↦
  not_ae_false (h.2.1.mono fun _ hz ↦ by simp at hz)

/-- Negative witness: the zero map is not a smooth spherical harmonic map. -/
theorem not_isSmoothSphereHarmonic_zero :
    ¬ IsSmoothSphereHarmonic (fun _ : Vec3 ↦ (0 : Vec3)) := fun h ↦ by
  have h1 := h.2.1 northPole northPole_mem_sphere; simp at h1

private noncomputable def rotZCLM (θ : ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotZMap θ, map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma norm_rotZMap (θ : ℝ) (x : Vec3) : ‖rotZMap θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotZMap_apply_zero, rotZMap_apply_one,
    rotZMap_apply_two]; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Every vertical-axis rotation $R_z(\theta)$ belongs to $H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
theorem memSphereMapH1_rotZMap (θ : ℝ) : MemSphereMapH1 (rotZMap θ) :=
  memSphereMapH1_of_contDiffOn isOpen_univ (Set.subset_univ _)
    (show ContDiffOn ℝ 1 (rotZMap θ) Set.univ from (rotZCLM θ).contDiff.contDiffOn)
    fun z hz ↦ by rw [norm_rotZMap, mem_sphere_zero_iff_norm.mp hz]

/-- Separation witness: $R_z(1)(e_1) \ne \omega_{\mathrm{id}}(e_1)$ on $\mathbb{S}^2$. -/
theorem rotZMap_one_ne_sphereIdMap : rotZMap 1 eastPole ≠ sphereIdMap eastPole := fun h ↦ by
  have h1 := congrArg (fun v : Vec3 ↦ v 1) h
  simp only [rotZMap_apply_one, eastPole_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero, sphereIdMap_apply] at h1
  linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])]

private lemma dirichlet_rotZMap (θ : ℝ) : sphereDirichletEnergy (rotZMap θ) = 4 * Real.pi := by
  have hcp : ∀ (j α : Fin 3) (z : Vec3), coordPartialDeriv j (fun y ↦ rotZMap θ y α) z =
      rotZMap θ (EuclideanSpace.single j 1) α := fun j α z ↦ by
    rw [coordPartialDeriv_apply, show (fun y ↦ rotZMap θ y α) =
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) α).comp (rotZCLM θ)) from rfl,
      ContinuousLinearMap.fderiv]; rfl
  have hgr : ∀ (i : Fin 3) (z : Vec3),
      sphereVecGrad i (rotZMap θ) z = rotZMap θ (sphereVecGrad i sphereIdMap z) := fun i z ↦ by
    ext α; rw [sphereVecGrad_apply, sphereGrad_apply]; simp only [hcp]
    fin_cases α <;> fin_cases i <;>
      simp [rotZMap_apply_zero, rotZMap_apply_one, rotZMap_apply_two, sphereVecGrad_apply,
        sphereIdMap_apply, coordPartialDeriv_coord_eq, Fin.sum_univ_three] <;> ring
  rw [dirichlet_eq_of_ae (c := 2) ((wg_ae_univ (ψ := rotZMap θ) (rotZCLM θ).contDiff).mono
    fun z hz ↦ by simp_rw [hz, hgr, norm_rotZMap, ← sphereVecGradNormSq_apply]
                  exact sphereVecGradNormSq_sphereIdMap z.2)]; ring

/-- Weak $H^1(\mathbb{S}^2)$ convergence $R_z((n+1)^{-1}) \rightharpoonup \omega_{\mathrm{id}}$. -/
theorem tendstoWeakSphereH1_rotZMap :
    TendstoWeakSphereH1 (fun n : ℕ ↦ rotZMap (1 / ((n : ℝ) + 1))) sphereIdMap atTop := by
  refine tendstoWeakSphereH1_of_bounded_energy_and_L2 (M := 4 * Real.pi)
    (.of_forall fun _ ↦ (memSphereMapH1_rotZMap _).1)
    isSmoothSphereHarmonic_sphereIdMap.memSphereMapH1.1
    (.of_forall fun _ ↦ (dirichlet_rotZMap _).le) ?_
  have hup : Tendsto (fun n : ℕ ↦ 8 * Real.pi * (1 - Real.cos (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) :=
    by simpa using (((show Tendsto (fun n : ℕ ↦ Real.cos (1 / ((n : ℝ) + 1))) atTop (𝓝 1) by
      simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).const_sub 1).const_mul (8 * Real.pi))
  refine squeeze_zero (fun _ ↦ sphereL2NormSq_nonneg _) (fun n ↦ ?_) hup
  set θ : ℝ := 1 / ((n : ℝ) + 1); rw [sphereL2NormSq_apply]
  have hcont : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦
      ‖rotZMap θ z.1 - sphereIdMap z.1‖ ^ 2) :=
    (((rotZCLM θ).continuous.comp continuous_subtype_val).sub continuous_subtype_val).norm.pow 2
  exact (integral_mono (int_cont hcont) (integrable_const (2 * (1 - Real.cos θ))) fun z ↦ by
    have hz1 := (mem_sphere_zero_one_three_iff z.1).mp z.2; rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, rotZMap_apply_zero,
      rotZMap_apply_one, rotZMap_apply_two, sphereIdMap_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hid : (Real.cos θ * z.1 0 - Real.sin θ * z.1 1 - z.1 0) ^ 2 +
        (Real.sin θ * z.1 0 + Real.cos θ * z.1 1 - z.1 1) ^ 2 =
        2 * (1 - Real.cos θ) * (z.1 0 ^ 2 + z.1 1 ^ 2) := by
      linear_combination (z.1 0 ^ 2 + z.1 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    rw [hid]; nlinarith [sq_nonneg (z.1 2), Real.cos_le_one θ]).trans_eq
    (by rw [integral_sphereMeasure2_const]; ring)

/-- Every constant family converges weakly in $H^1(\mathbb{S}^2)$ to itself along any filter. -/
theorem tendstoWeakSphereH1_const {ι : Type*} (d : Vec3 → Vec3) (l : Filter ι) :
    TendstoWeakSphereH1 (fun _ ↦ d) d l :=
  ⟨fun _ _ ↦ tendsto_const_nhds, fun _ _ _ ↦ tendsto_const_nhds⟩

/-- Negative witness: constant zero does not converge weakly in $H^1$ to `northPole`. -/
theorem not_tendstoWeakSphereH1_zero_northPole :
    ¬ TendstoWeakSphereH1 (fun _ : ℕ ↦ (fun _ : Vec3 ↦ (0 : Vec3)))
      (fun _ : Vec3 ↦ northPole) atTop := fun h ↦ by
  have ht := h.1 (fun _ ↦ northPole) (lp_cont continuous_const)
  simp only [inner_zero_left, integral_zero, real_inner_self_eq_norm_sq, norm_northPole, one_pow,
    integral_sphereMeasure2_const, mul_one] at ht
  linarith [tendsto_nhds_unique tendsto_const_nhds ht, Real.pi_pos]

end PaperLib.EricksenLeslie
