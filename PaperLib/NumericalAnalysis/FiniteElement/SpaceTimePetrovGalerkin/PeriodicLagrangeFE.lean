module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePetrovGalerkin.PeriodicCalculus
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Conforming Periodic Simplicial Lagrange Finite Element Spaces

Finite simplicial triangulations of $[0, 1]^d$ and conforming periodic Lagrange FE spaces
$\mathcal{V}_h(\mathcal{T}_h, \ell)$, $\mathcal{X}_h(\mathcal{T}_h, r)$, and
$\mathcal{Q}_h(\mathcal{T}_h, \ell)$ on `Module.polyFunSubmodule`, with global Lipschitz gluing,
$W^{1,\infty}(\Omega_d) \subset H^1(\Omega_d)$ conformity, bounded discrete divergence, exact
periodic integration by parts, and an explicit four-triangle periodic witness on $[0, 1]^2$.

## Main declarations

All declarations below belong to `PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin`:

- `PeriodicSimplicialTriangulation`, `PeriodicSimplicialTriangulation.meshSize`,
  `PeriodicSimplicialTriangulation.meshSize_pos`, `periodicScalarFESubmodule`,
  `periodicVectorFESubmodule`, `periodicZeroMeanFESubmodule`: triangulations and FE submodules.
- `lipschitzWith_of_lipschitzOnWith_closedUnitCube_periodic`,
  `lipschitzWith_of_mem_periodicScalarFESubmodule_sup`,
  `lipschitz_of_mem_periodicScalarFESubmodule`, `lipschitz_of_mem_periodicVectorFESubmodule`:
  global Lipschitz continuity by finite closed-cover gluing.
- `memLp_of_mem_periodicScalarFESubmodule`, `memLp_partialDeriv_of_mem_periodicScalarFESubmodule`,
  `hasWeakFDerivOn_of_mem_periodicScalarFESubmodule`, `exists_w1p_of_mem_periodicScalarFESubmodule`,
  `integral_mul_partialDeriv_testFun_of_mem_periodicScalarFESubmodule`, `ae_abs_spatialDiv_le`,
  `eLpNorm_spatialDiv_le`, `integral_spatialDiv_mul_eq_neg_integral_inner_grad_of_mem_fe`,
  `integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq_of_mem_fe`,
  `integral_mul_inner_grad_le_essSup_of_mem_fe`, `integral_inner_divMatrix_outer_eq_of_mem_fe`:
  $W^{1,p}(\Omega_d)$ conformity, $L^\infty$ divergence bounds, and periodic FE IBP.
- `fourTriangleTriangulation`, `fourTriangleTriangulation_meshSize`,
  `fourTriangleTriangulation_periodic_face_to_face`, `tentWitness2D`, `tentWitnessZeroMean2D`,
  `tentVectorWitness2D`: four-triangle periodic triangulation ($h = 1$) and tent witnesses.

## References

- Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Texts in Applied Mathematics **15**, Springer, New York, 2007,
  `doi:10.1007/978-0-387-75934-0`.
- Vidar Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, Springer Series in
  Computational Mathematics **25**, Springer, 1997, `doi:10.1007/978-3-662-03359-3`.
- Masayuki Yano, *A Space-Time Petrov--Galerkin Certified Reduced Basis Method: Application to
  the Boussinesq Equations*, SIAM J. Sci. Comput. **36** (2014), no. 1, A232–A266,
  `doi:10.1137/120903300`.
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Finite Simplicial Triangulations of the Closed Unit Cube -/

section Triangulation

/-- A finite simplicial triangulation $\mathcal{T}_h$ of the closed unit cube
$\overline{\Omega}_d = [0, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure PeriodicSimplicialTriangulation (d : ℕ) where
  /-- The finite nonempty family of closed non-degenerate $d$-simplices. -/
  simplices : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
  /-- The triangulation contains at least one simplex. -/
  nonempty : simplices.Nonempty
  /-- The closed simplices cover `closedUnitCube d`. -/
  cover : (⋃ K ∈ simplices, K.closedInterior) = closedUnitCube d
  /-- Distinct simplices have pairwise disjoint topological interiors. -/
  disjoint_interior : ∀ K₁ ∈ simplices, ∀ K₂ ∈ simplices, K₁ ≠ K₂ →
    Disjoint (interior K₁.closedInterior) (interior K₂.closedInterior)

namespace PeriodicSimplicialTriangulation

variable {d : ℕ}

/-- Every simplex cell in `T` lies inside `closedUnitCube d`. -/
theorem closedInterior_subset_closedUnitCube (T : PeriodicSimplicialTriangulation d)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ T.simplices) :
    K.closedInterior ⊆ closedUnitCube d := by
  rw [← T.cover]; exact subset_biUnion_of_mem (u := fun S ↦ S.closedInterior) hK

/-- `closedUnitCube d` is covered by the finite family of simplex cells in `T`. -/
theorem closedUnitCube_subset_iUnion_simplices (T : PeriodicSimplicialTriangulation d) :
    closedUnitCube d ⊆ ⋃ K ∈ T.simplices, K.closedInterior := by rw [T.cover]

/-- Mesh size $h(\mathcal{T}_h) = \max_{K \in \mathcal{T}_h} \mathrm{diam}(K)$. -/
def meshSize (T : PeriodicSimplicialTriangulation d) : ℝ :=
  T.simplices.sup' T.nonempty fun K ↦ Metric.diam K.closedInterior

theorem meshSize_def (T : PeriodicSimplicialTriangulation d) :
    T.meshSize = T.simplices.sup' T.nonempty fun K ↦ Metric.diam K.closedInterior := by rfl

/-- The diameter of every simplex in `T` is bounded by `T.meshSize`. -/
theorem diam_le_meshSize (T : PeriodicSimplicialTriangulation d)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ T.simplices) :
    Metric.diam K.closedInterior ≤ T.meshSize :=
  Finset.le_sup' (f := fun S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d ↦
    Metric.diam S.closedInterior) hK

/-- The mesh size of any triangulation is nonnegative. -/
theorem meshSize_nonneg (T : PeriodicSimplicialTriangulation d) : 0 ≤ T.meshSize :=
  let ⟨_, hK⟩ := T.nonempty; Metric.diam_nonneg.trans (T.diam_le_meshSize hK)

@[grind =] theorem meshSize_le_iff (T : PeriodicSimplicialTriangulation d) {h : ℝ} :
    T.meshSize ≤ h ↔ ∀ K ∈ T.simplices, Metric.diam K.closedInterior ≤ h :=
  Finset.sup'_le_iff T.nonempty fun K ↦ Metric.diam K.closedInterior

/-- For ambient dimension `1 ≤ d`, every triangulation `T` has strictly positive mesh size. -/
theorem meshSize_pos (hd : 1 ≤ d) (T : PeriodicSimplicialTriangulation d) : 0 < T.meshSize := by
  obtain ⟨K, hK⟩ := T.nonempty
  let i0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩; let i1 : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  exact (dist_pos.mpr <| K.independent.injective.ne (by simp [Fin.ext_iff, i0, i1])).trans_le <|
    (Metric.dist_le_diam_of_mem K.isCompact_closedInterior.isBounded
      (K.point_mem_closedInterior i0) (K.point_mem_closedInterior i1)).trans (T.diam_le_meshSize hK)

end PeriodicSimplicialTriangulation

end Triangulation

/-! ### 2. Periodic Scalar, Vector, and Zero-Mean Lagrange Finite Element Spaces -/

section FiniteElementSubmodules

variable {d : ℕ}

/-- Every polynomial function in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k` is `C^∞`. -/
theorem contDiff_of_mem_polyFunSubmodule {k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) : ContDiff ℝ ⊤ p := by
  obtain ⟨q, _, hq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  have hq_cd : ∀ r : MvPolynomial (Fin d) ℝ,
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp r) := fun r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add _ _ ha hb => simp_rw [map_add]; exact ha.add hb
    | mul_X _ i ha =>
      simp_rw [map_mul, MvPolynomial.eval_X]
      exact ha.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (funext hq).symm ▸ hq_cd q

/-- Every polynomial function in `Module.polyFunSubmodule _ k` is continuous. -/
theorem continuous_of_mem_polyFunSubmodule {k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) : Continuous p :=
  (contDiff_of_mem_polyFunSubmodule hp).continuous

/-- Every constant function lies in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
theorem const_mem_polyFunSubmodule (k : ℕ) (c : ℝ) : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((MvPolynomial.totalDegree_C c).le.trans (Nat.zero_le k)), fun _ ↦ by simp⟩

private lemma integrableOn_openUnitCube_of_continuous {F : Type*}
    [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Continuous f) : IntegrableOn f (openUnitCube d) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedUnitCube d)).mono_set
    (openUnitCube_subset_closedUnitCube d)

/-- Conforming periodic scalar Lagrange finite element space $\mathcal{V}_h(\mathcal{T}_h,\ell)$. -/
def periodicScalarFESubmodule (T : PeriodicSimplicialTriangulation d) (ℓ : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {v | Continuous v ∧ IsUnitCubePeriodic v ∧
    ∀ K ∈ T.simplices, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) ℓ,
      Set.EqOn v p K.closedInterior}
  zero_mem' := ⟨continuous_const, isUnitCubePeriodic_const 0,
    fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun {_ _} ⟨hc₁, hp₁, hpoly₁⟩ ⟨hc₂, hp₂, hpoly₂⟩ ↦
    ⟨hc₁.add hc₂, hp₁.add hp₂, fun K hK ↦
      let ⟨p₁, hp₁_m, hvp₁⟩ := hpoly₁ K hK; let ⟨p₂, hp₂_m, hvp₂⟩ := hpoly₂ K hK
      ⟨p₁ + p₂, Submodule.add_mem _ hp₁_m hp₂_m, fun _ hx ↦ congrArg₂ (· + ·) (hvp₁ hx) (hvp₂ hx)⟩⟩
  smul_mem' := fun c {_} ⟨hc, hp, hpoly⟩ ↦
    ⟨continuous_const.mul hc, (isUnitCubePeriodic_const c).smul hp, fun K hK ↦
      let ⟨p, hp_m, hvp⟩ := hpoly K hK
      ⟨c • p, Submodule.smul_mem _ c hp_m, fun _ hx ↦ congrArg (c * ·) (hvp hx)⟩⟩

theorem periodicScalarFESubmodule_def (T : PeriodicSimplicialTriangulation d) (ℓ : ℕ) :
    (periodicScalarFESubmodule T ℓ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) =
      {v | Continuous v ∧ IsUnitCubePeriodic v ∧
        ∀ K ∈ T.simplices, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) ℓ,
          Set.EqOn v p K.closedInterior} := by rfl

@[grind =]
theorem mem_periodicScalarFESubmodule_iff {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ periodicScalarFESubmodule T ℓ ↔ Continuous v ∧ IsUnitCubePeriodic v ∧
      ∀ K ∈ T.simplices, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) ℓ,
        Set.EqOn v p K.closedInterior := by exact Iff.rfl

/-- Every function in `periodicScalarFESubmodule T ℓ` is globally continuous. -/
theorem continuous_of_mem_periodicScalarFESubmodule {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ periodicScalarFESubmodule T ℓ) : Continuous v :=
  hv.1

/-- Every function in `periodicScalarFESubmodule T ℓ` is unit-cube periodic. -/
theorem isUnitCubePeriodic_of_mem_periodicScalarFESubmodule {T : PeriodicSimplicialTriangulation d}
    {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ periodicScalarFESubmodule T ℓ) :
    IsUnitCubePeriodic v := hv.2.1

/-- Monotonicity of `periodicScalarFESubmodule T` in the polynomial degree `ℓ`. -/
theorem periodicScalarFESubmodule_mono (T : PeriodicSimplicialTriangulation d) :
    Monotone (periodicScalarFESubmodule T) := fun _ _ h _ ⟨hc, hp, hpoly⟩ ↦
  ⟨hc, hp, fun K hK ↦ let ⟨p, hp_mem, hvp⟩ := hpoly K hK
    ⟨p, Module.polyFunSubmodule_mono h hp_mem, hvp⟩⟩

/-- Constant scalar functions lie in `periodicScalarFESubmodule T ℓ` for every `T` and `ℓ`. -/
theorem const_mem_periodicScalarFESubmodule (T : PeriodicSimplicialTriangulation d) (ℓ : ℕ)
    (c : ℝ) : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ periodicScalarFESubmodule T ℓ :=
  ⟨continuous_const, isUnitCubePeriodic_const c,
    fun _ _ ↦ ⟨fun _ ↦ c, const_mem_polyFunSubmodule ℓ c, fun _ _ ↦ rfl⟩⟩

/-- Every scalar finite element function is integrable on `openUnitCube d`. -/
theorem integrableOn_openUnitCube_of_mem_periodicScalarFESubmodule
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ) : IntegrableOn v (openUnitCube d) volume :=
  integrableOn_openUnitCube_of_continuous hv.1

/-- Conforming periodic vector Lagrange finite element space $\mathcal{X}_h(\mathcal{T}_h, r)$. -/
def periodicVectorFESubmodule (T : PeriodicSimplicialTriangulation d) (r : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) where
  carrier := {u | ∀ j : Fin d, (fun x ↦ u x j) ∈ periodicScalarFESubmodule T r}
  zero_mem' := fun _ ↦ Submodule.zero_mem _
  add_mem' := fun {_ _} hu hv j ↦ Submodule.add_mem _ (hu j) (hv j)
  smul_mem' := fun c {_} hu j ↦ Submodule.smul_mem _ c (hu j)

theorem periodicVectorFESubmodule_def (T : PeriodicSimplicialTriangulation d) (r : ℕ) :
    (periodicVectorFESubmodule T r : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) =
      {u | ∀ j : Fin d, (fun x ↦ u x j) ∈ periodicScalarFESubmodule T r} := by rfl

@[grind =]
theorem mem_periodicVectorFESubmodule_iff {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    u ∈ periodicVectorFESubmodule T r ↔
      ∀ j : Fin d, (fun x ↦ u x j) ∈ periodicScalarFESubmodule T r := by exact Iff.rfl

/-- Every vector finite element field is globally continuous. -/
theorem continuous_of_mem_periodicVectorFESubmodule {T : PeriodicSimplicialTriangulation d}
    {r : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) : Continuous u :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun j ↦ (hu j).1)

/-- Every vector finite element field is unit-cube periodic. -/
theorem isUnitCubePeriodic_of_mem_periodicVectorFESubmodule
    {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) : IsUnitCubePeriodic u :=
  isUnitCubePeriodic_iff.mpr fun k x ↦ by ext j; exact (hu j).2.1.periodic k x

/-- Monotonicity of `periodicVectorFESubmodule T` in the polynomial degree `r`. -/
theorem periodicVectorFESubmodule_mono (T : PeriodicSimplicialTriangulation d) :
    Monotone (periodicVectorFESubmodule T) := fun _ _ h _ hu j ↦
  periodicScalarFESubmodule_mono T h (hu j)

/-- Constant vector fields lie in `periodicVectorFESubmodule T r` for every `T` and `r`. -/
theorem const_mem_periodicVectorFESubmodule (T : PeriodicSimplicialTriangulation d) (r : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ periodicVectorFESubmodule T r :=
  fun j ↦ const_mem_periodicScalarFESubmodule T r (c j)

/-- Conforming zero-mean periodic scalar FE space $\mathcal{Q}_h(\mathcal{T}_h, \ell)$. -/
def periodicZeroMeanFESubmodule (T : PeriodicSimplicialTriangulation d) (ℓ : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {q | q ∈ periodicScalarFESubmodule T ℓ ∧ ∫ x in openUnitCube d, q x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := fun {q₁ q₂} ⟨hq₁, hi₁⟩ ⟨hq₂, hi₂⟩ ↦ ⟨Submodule.add_mem _ hq₁ hq₂, by
    change ∫ x in openUnitCube d, (q₁ x + q₂ x) = 0
    rw [integral_add (integrableOn_openUnitCube_of_mem_periodicScalarFESubmodule hq₁)
      (integrableOn_openUnitCube_of_mem_periodicScalarFESubmodule hq₂), hi₁, hi₂, add_zero]⟩
  smul_mem' := fun c {q} ⟨hq, hi⟩ ↦ ⟨Submodule.smul_mem _ c hq, by
    change ∫ x in openUnitCube d, c • q x = 0; rw [integral_smul, hi, smul_zero]⟩

theorem periodicZeroMeanFESubmodule_def (T : PeriodicSimplicialTriangulation d) (ℓ : ℕ) :
    (periodicZeroMeanFESubmodule T ℓ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) =
      {q | q ∈ periodicScalarFESubmodule T ℓ ∧ ∫ x in openUnitCube d, q x = 0} := by rfl

@[grind =]
theorem mem_periodicZeroMeanFESubmodule_iff {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} : q ∈ periodicZeroMeanFESubmodule T ℓ ↔
      q ∈ periodicScalarFESubmodule T ℓ ∧ ∫ x in openUnitCube d, q x = 0 := by exact Iff.rfl

/-- Inclusion of `periodicZeroMeanFESubmodule T ℓ` into `periodicScalarFESubmodule T ℓ`. -/
theorem periodicZeroMeanFESubmodule_le (T : PeriodicSimplicialTriangulation d) (ℓ : ℕ) :
    periodicZeroMeanFESubmodule T ℓ ≤ periodicScalarFESubmodule T ℓ := fun _ hq ↦ hq.1

/-- Monotonicity of `periodicZeroMeanFESubmodule T` in the polynomial degree `ℓ`. -/
theorem periodicZeroMeanFESubmodule_mono (T : PeriodicSimplicialTriangulation d) :
    Monotone (periodicZeroMeanFESubmodule T) := fun _ _ h _ ⟨hq, hint⟩ ↦
  ⟨periodicScalarFESubmodule_mono T h hq, hint⟩

/-- Subtracting the unit-cube mean of `v ∈ periodicScalarFESubmodule T ℓ` lies in
`periodicZeroMeanFESubmodule T ℓ`. -/
theorem sub_mean_mem_periodicZeroMeanFESubmodule {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ periodicScalarFESubmodule T ℓ) :
    (fun x ↦ v x - ∫ y in openUnitCube d, v y) ∈ periodicZeroMeanFESubmodule T ℓ := by
  refine ⟨Submodule.sub_mem _ hv (const_mem_periodicScalarFESubmodule T ℓ _), ?_⟩
  rw [integral_sub (integrableOn_openUnitCube_of_mem_periodicScalarFESubmodule hv)
    (integrableOn_openUnitCube_of_continuous continuous_const)]
  simp [Measure.real, volume_openUnitCube]

end FiniteElementSubmodules

/-! ### 3. Closed-Cover Lipschitz Gluing and Global Lipschitz Continuity -/

section LipschitzContinuity

variable {d : ℕ}

private lemma sum_smul_single_apply (c : Fin d → ℝ) (i : Fin d) :
    (∑ k : Fin d, c k • EuclideanSpace.single k (1 : ℝ)) i = c i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [EuclideanSpace.single]

private lemma convex_closedUnitCube (d : ℕ) : Convex ℝ (closedUnitCube d) :=
  fun _ hx _ hy _ _ ha hb hab ↦ mem_closedUnitCube_iff.mpr fun i ↦ by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    exact convex_Icc (0 : ℝ) 1 (mem_closedUnitCube_iff.mp hx i)
      (mem_closedUnitCube_iff.mp hy i) ha hb hab

/-- A `IsUnitCubePeriodic` function that is `L`-Lipschitz on `closedUnitCube d` is globally
`L`-Lipschitz on `EuclideanSpace ℝ (Fin d)` (by covering any segment `[x, y]` with finitely many
closed integer-translated unit cubes via `Convex.lipschitzOnWith_of_finite_closed_cover`). -/
theorem lipschitzWith_of_lipschitzOnWith_closedUnitCube_periodic {L : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hcube : LipschitzOnWith L v (closedUnitCube d))
    (hper : IsUnitCubePeriodic v) : LipschitzWith L v := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc ⌊min (x i) (y i)⌋ ⌊max (x i) (y i)⌋
  let shift : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ ∑ k : Fin d, (m k : ℝ) • EuclideanSpace.single k 1
  let cell : box → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ (fun z ↦ z - shift m.1) ⁻¹' closedUnitCube d
  have hcover : segment ℝ x y ⊆ ⋃ m : box, cell m := by
    rintro z hz; rw [segment_eq_image] at hz; obtain ⟨t, ht, rfl⟩ := hz
    let m : Fin d → ℤ := fun i ↦ ⌊((1 - t) • x + t • y) i⌋
    have hm : m ∈ box := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <| by
      have hcoord : ((1 - t) • x + t • y) i = (1 - t) * x i + t * y i := by simp
      refine ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
      · nlinarith [min_le_left (x i) (y i), min_le_right (x i) (y i), ht.1, ht.2, hcoord]
      · nlinarith [le_max_left (x i) (y i), le_max_right (x i) (y i), ht.1, ht.2, hcoord]
    refine mem_iUnion.mpr ⟨⟨m, hm⟩, mem_closedUnitCube_iff.mpr fun i ↦ ?_⟩
    rw [PiLp.sub_apply, sum_smul_single_apply]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),
      by linarith [Int.lt_floor_add_one (((1 - t) • x + t • y) i)]⟩
  have hcell_lip : ∀ m : box, LipschitzOnWith L v (segment ℝ x y ∩ cell m) := fun m ↦
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
      have hv : ∀ z, v z = v (z - shift m.1) := fun z ↦ by
        conv_lhs => rw [show z = (z - shift m.1) + shift m.1 by abel]
        exact hper.add_zsmul m.1 _
      rw [hv z₁, hv z₂, ← show dist (z₁ - shift m.1) (z₂ - shift m.1) = dist z₁ z₂ by
        simp [dist_eq_norm]]
      exact hcube.dist_le_mul _ hz₁.2 _ hz₂.2
  exact ((convex_segment x y).lipschitzOnWith_of_finite_closed_cover cell
    (fun _ ↦ (isClosed_closedUnitCube d).preimage (continuous_id.sub continuous_const))
    hcover hcell_lip).dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)

/-- Nonnegative supremum of `‖PaperLib.Analysis.PDE.spatialGrad p z‖₊` over `K.closedInterior`. -/
def simplexGradSup (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0 :=
  sSup ((fun z ↦ ‖PaperLib.Analysis.PDE.spatialGrad p z‖₊) '' K.closedInterior)

theorem simplexGradSup_def (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : simplexGradSup K p =
      sSup ((fun z ↦ ‖PaperLib.Analysis.PDE.spatialGrad p z‖₊) '' K.closedInterior) := by rfl

private lemma nnnorm_fderiv_eq_nnnorm_spatialGrad (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ p z‖₊ = ‖PaperLib.Analysis.PDE.spatialGrad p z‖₊ := by
  ext; rw [coe_nnNorm, coe_nnNorm, PaperLib.Analysis.PDE.spatialGrad_eq_gradient, gradient,
    LinearIsometryEquiv.norm_map]

/-- On any simplex `K`, a polynomial function `p ∈ Module.polyFunSubmodule _ ℓ` is Lipschitz on
`K.closedInterior` with constant `simplexGradSup K p`. -/
theorem lipschitzOnWith_closedInterior_of_mem_polyFunSubmodule {ℓ : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) ℓ) :
    LipschitzOnWith (simplexGradSup K p) p K.closedInterior := by
  have hp_cd := contDiff_of_mem_polyFunSubmodule hp
  have hgrad_cont : Continuous (fun z ↦ ‖PaperLib.Analysis.PDE.spatialGrad p z‖₊) := by
    simpa only [← nnnorm_fderiv_eq_nnnorm_spatialGrad] using
      (hp_cd.continuous_fderiv (by simp)).nnNorm
  have hbdd := (K.isCompact_closedInterior.image hgrad_cont).bddAbove
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z _ ↦ hp_cd.differentiable (by simp) z)
    (fun z hz ↦ by rw [nnnorm_fderiv_eq_nnnorm_spatialGrad]; exact le_csSup hbdd ⟨z, hz, rfl⟩)
    (K.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _)

/-- Explicit global Lipschitz constant `max_{K ∈ T.simplices} sup_{z ∈ K} ‖∇ p_K(z)‖` for
`v ∈ periodicScalarFESubmodule T ℓ`. -/
theorem lipschitzWith_of_mem_periodicScalarFESubmodule_sup
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ)
    {p : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_mem : ∀ K ∈ T.simplices, p K ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) ℓ)
    (hp_eq : ∀ K ∈ T.simplices, Set.EqOn v (p K) K.closedInterior) :
    LipschitzWith (T.simplices.sup' T.nonempty fun K ↦ simplexGradSup K (p K)) v := by
  let L : ℝ≥0 := T.simplices.sup' T.nonempty fun K ↦ simplexGradSup K (p K)
  refine lipschitzWith_of_lipschitzOnWith_closedUnitCube_periodic
    ((convex_closedUnitCube d).lipschitzOnWith_of_finite_closed_cover
      (fun K : T.simplices ↦ K.1.closedInterior) (fun K ↦ K.1.isClosed_closedInterior)
      (fun x hx ↦ let ⟨K, hK, hxK⟩ := mem_iUnion₂.mp (T.closedUnitCube_subset_iUnion_simplices hx)
        mem_iUnion.mpr ⟨⟨K, hK⟩, hxK⟩) fun K ↦ ?_) hv.2.1
  have hK_lip := (lipschitzOnWith_closedInterior_of_mem_polyFunSubmodule K.1
    (hp_mem K.1 K.2)).weaken (Finset.le_sup'
      (fun S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d ↦ simplexGradSup S (p S)) K.2)
  have hvK : LipschitzOnWith L v K.1.closedInterior := fun x hx y hy ↦ by
    rw [hp_eq K.1 K.2 hx, hp_eq K.1 K.2 hy]; exact hK_lip hx hy
  exact hvK.mono Set.inter_subset_right

/-- Every scalar FE function `v ∈ periodicScalarFESubmodule T ℓ` is globally Lipschitz. -/
theorem lipschitz_of_mem_periodicScalarFESubmodule {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ periodicScalarFESubmodule T ℓ) :
    ∃ L : ℝ≥0, LipschitzWith L v := by
  classical
  have hpoly : ∀ K, ∃ p, K ∈ T.simplices →
      p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) ℓ ∧ Set.EqOn v p K.closedInterior :=
    fun K ↦ if hK : K ∈ T.simplices then let ⟨p, hp⟩ := hv.2.2 K hK; ⟨p, fun _ ↦ hp⟩
      else ⟨0, fun h ↦ (hK h).elim⟩
  choose p hp using hpoly
  exact ⟨_, lipschitzWith_of_mem_periodicScalarFESubmodule_sup hv
    (fun K hK ↦ (hp K hK).1) (fun K hK ↦ (hp K hK).2)⟩

/-- Componentwise global Lipschitz bounds `L j` on `u : ℝ^d → ℝ^d` yield a global Euclidean
Lipschitz constant `NNReal.sqrt (∑ j, L j ^ 2)`. -/
theorem lipschitzWith_of_component_lipschitzWith
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ≥0}
    (hL : ∀ j : Fin d, LipschitzWith (L j) (fun x ↦ u x j)) :
    LipschitzWith (NNReal.sqrt (∑ j : Fin d, L j ^ 2)) u := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_sqrt, NNReal.coe_sum]
  have hsq : ‖u x - u y‖ ^ 2 ≤ (∑ j : Fin d, (L j : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin d, ‖(u x - u y) j‖ ^ 2
        ≤ ∑ j : Fin d, ((L j : ℝ) * dist x y) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs, ← Real.dist_eq]
            exact pow_le_pow_left₀ dist_nonneg ((hL j).dist_le_mul x y) 2
      _ = (∑ j : Fin d, (L j : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul, dist_eq_norm]
  calc ‖u x - u y‖ = √(‖u x - u y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((∑ j : Fin d, (L j : ℝ) ^ 2) * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(∑ j : Fin d, (L j : ℝ) ^ 2) * ‖x - y‖ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Explicit global Lipschitz constant `(∑ j, L_j^2)^{1/2}` for
`u ∈ periodicVectorFESubmodule T r` from componentwise Lipschitz constants `L j`. -/
theorem lipschitzWith_of_mem_periodicVectorFESubmodule
    {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) :
    ∃ L : Fin d → ℝ≥0, (∀ j, LipschitzWith (L j) (fun x ↦ u x j)) ∧
      LipschitzWith (NNReal.sqrt (∑ j : Fin d, L j ^ 2)) u := by
  choose L hL using fun j ↦ lipschitz_of_mem_periodicScalarFESubmodule (hu j)
  exact ⟨L, hL, lipschitzWith_of_component_lipschitzWith hL⟩

/-- Every vector FE field `u ∈ periodicVectorFESubmodule T r` is globally Lipschitz. -/
theorem lipschitz_of_mem_periodicVectorFESubmodule {T : PeriodicSimplicialTriangulation d}
    {r : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) : ∃ L : ℝ≥0, LipschitzWith L u :=
  let ⟨_, _, hLu⟩ := lipschitzWith_of_mem_periodicVectorFESubmodule hu; ⟨_, hLu⟩

end LipschitzContinuity

/-! ### 4. Sobolev $H^1(\Omega_d)$ Conformity, Bounded Divergence, and Periodic FE IBP -/

section SobolevAndIBP

variable {d : ℕ}

private lemma fact_volume_openUnitCube_lt_top (d : ℕ) : Fact (volume (openUnitCube d) < ⊤) :=
  ⟨by simp [volume_openUnitCube]⟩

private lemma partialDeriv_eq_ae_lineDeriv {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f) (j : Fin d) :
    PaperLib.Analysis.PDE.partialDeriv j f =ᵐ[volume]
      fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single j 1) := by
  filter_upwards [hf.ae_differentiableAt] with x hx
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hx.lineDeriv_eq_fderiv]

private lemma aestronglyMeasurable_partialDeriv_of_lipschitz {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f) (j : Fin d) :
    AEStronglyMeasurable (PaperLib.Analysis.PDE.partialDeriv j f) volume :=
  (aestronglyMeasurable_lineDeriv hf.continuous volume).congr
    (partialDeriv_eq_ae_lineDeriv hf j).symm

private lemma memLp_openUnitCube_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (openUnitCube d)) := by
  have : Fact (volume (openUnitCube d) < ⊤) := fact_volume_openUnitCube_lt_top d
  obtain ⟨M, hM⟩ := (isCompact_closedUnitCube d).exists_bound_of_continuousOn hf.continuousOn
  refine (memLp_top_of_bound hf.aestronglyMeasurable.restrict M ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem (isOpen_openUnitCube d).measurableSet] with x hx
  exact hM x (openUnitCube_subset_closedUnitCube d hx)

/-- For a globally Lipschitz scalar function `f`, `|PaperLib.Analysis.PDE.partialDeriv j f x| ≤ L`
holds pointwise everywhere. -/
theorem abs_partialDeriv_le_of_lipschitz {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |PaperLib.Analysis.PDE.partialDeriv j f x| ≤ L := by
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖
      ≤ ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ f x).le_opNorm _
    _ ≤ L := by
        rw [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
        exact norm_fderiv_le_of_lipschitzOn ℝ univ_mem (lipschitzOnWith_univ.2 hf)

/-- Every scalar FE function lies in $L^p(\Omega_d)$ for every `p : ℝ≥0∞`. -/
theorem memLp_of_mem_periodicScalarFESubmodule {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ periodicScalarFESubmodule T ℓ) (p : ℝ≥0∞) :
    MemLp v p (volume.restrict (openUnitCube d)) := memLp_openUnitCube_of_continuous hv.1 p

/-- Every coordinate partial derivative of `v ∈ periodicScalarFESubmodule T ℓ` lies in $L^p$. -/
theorem memLp_partialDeriv_of_mem_periodicScalarFESubmodule
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ) (j : Fin d) (p : ℝ≥0∞) :
    MemLp (PaperLib.Analysis.PDE.partialDeriv j v) p (volume.restrict (openUnitCube d)) := by
  have : Fact (volume (openUnitCube d) < ⊤) := fact_volume_openUnitCube_lt_top d
  obtain ⟨L, hL⟩ := lipschitz_of_mem_periodicScalarFESubmodule hv
  exact (((hL.memLp_lineDeriv (EuclideanSpace.single j 1)).restrict (openUnitCube d)).ae_eq
    (ae_restrict_of_ae (partialDeriv_eq_ae_lineDeriv hL j).symm)).mono_exponent le_top

/-- The spatial gradient of `v ∈ periodicScalarFESubmodule T ℓ` lies in $L^p(\Omega_d)$. -/
theorem memLp_spatialGrad_of_mem_periodicScalarFESubmodule
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ) (p : ℝ≥0∞) :
    MemLp (PaperLib.Analysis.PDE.spatialGrad v) p (volume.restrict (openUnitCube d)) := by
  have : Fact (volume (openUnitCube d) < ⊤) := fact_volume_openUnitCube_lt_top d
  obtain ⟨L, hL⟩ := lipschitz_of_mem_periodicScalarFESubmodule hv
  have hmeas : AEStronglyMeasurable (PaperLib.Analysis.PDE.spatialGrad v)
      (volume.restrict (openUnitCube d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun j ↦
        (aestronglyMeasurable_partialDeriv_of_lipschitz hL j).restrict.aemeasurable
      ).aestronglyMeasurable
  refine (memLp_top_of_bound hmeas L (Eventually.of_forall fun x ↦ ?_)).mono_exponent le_top
  rw [← coe_nnNorm, ← nnnorm_fderiv_eq_nnnorm_spatialGrad, coe_nnNorm]
  exact norm_fderiv_le_of_lipschitzOn ℝ univ_mem (lipschitzOnWith_univ.2 hL)

/-- Every `v ∈ periodicScalarFESubmodule T ℓ` has weak Fréchet derivative `fderiv ℝ v`. -/
theorem hasWeakFDerivOn_of_mem_periodicScalarFESubmodule
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ) :
    TauCeti.HasWeakFDerivOn volume (openUnitCubeOpens d) v (fderiv ℝ v) :=
  let ⟨_, hL⟩ := lipschitz_of_mem_periodicScalarFESubmodule hv
  hL.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv

/-- Every `v ∈ periodicScalarFESubmodule T ℓ` has weak directional derivative `partialDeriv j v`. -/
theorem hasWeakLineDerivOn_partialDeriv_of_mem_periodicScalarFESubmodule
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ) (j : Fin d) :
    TauCeti.HasWeakLineDerivOn volume (openUnitCubeOpens d) v
      (PaperLib.Analysis.PDE.partialDeriv j v) (EuclideanSpace.single j 1) :=
  (hasWeakFDerivOn_of_mem_periodicScalarFESubmodule hv).hasWeakLineDerivOn
    (EuclideanSpace.single j 1)

/-- **Sobolev $W^{1,p}(\Omega_d)$ conformity** (`1 ≤ p`, including $p = \infty$ and $H^1$ at
$p = 2$) with weak gradient `spatialGrad v`. -/
theorem exists_w1p_of_mem_periodicScalarFESubmodule {T : PeriodicSimplicialTriangulation d}
    {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ periodicScalarFESubmodule T ℓ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : ∃ w : TauCeti.W1p volume (openUnitCubeOpens d) p,
      TauCeti.W1p.value w =ᵐ[volume.restrict (openUnitCube d)] v ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict (openUnitCube d)]
          PaperLib.Analysis.PDE.spatialGrad v := by
  have hgrad := memLp_spatialGrad_of_mem_periodicScalarFESubmodule hv p
  have hfderiv : MemLp (fderiv ℝ v) p (volume.restrict (openUnitCube d)) := by
    rw [show fderiv ℝ v = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ∘
          PaperLib.Analysis.PDE.spatialGrad v from
      funext fun x ↦ by
        rw [Function.comp_apply, PaperLib.Analysis.PDE.spatialGrad_eq_gradient, gradient,
          LinearIsometryEquiv.apply_symm_apply]]
    exact hgrad.of_le ((InnerProductSpace.toDual ℝ _).continuous.comp_aestronglyMeasurable
      hgrad.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by simp)
  obtain ⟨w, hval, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_of_mem_periodicScalarFESubmodule hv p) hfderiv
    (hasWeakFDerivOn_of_mem_periodicScalarFESubmodule hv)
  exact ⟨w, hval, hg.mono fun _ hx ↦ by
    rw [hx, PaperLib.Analysis.PDE.spatialGrad_eq_gradient, gradient]⟩

/-- **Weak-derivative IBP** for `v ∈ periodicScalarFESubmodule T ℓ` against Lipschitz `φ` vanishing
on `frontier (closedUnitCube d)`. -/
theorem integral_mul_partialDeriv_testFun_of_mem_periodicScalarFESubmodule
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ) (j : Fin d) {Lφ : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : LipschitzWith Lφ φ)
    (hbdy : ∀ x ∈ frontier (closedUnitCube d), φ x = 0) :
    ∫ x in openUnitCube d, v x * PaperLib.Analysis.PDE.partialDeriv j φ x =
      -∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv j v x * φ x := by
  obtain ⟨_, hLv⟩ := lipschitz_of_mem_periodicScalarFESubmodule hv
  let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ φ x • EuclideanSpace.single j (1 : ℝ)
  have hu_lip : LipschitzWith Lφ u := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, show u a - u b = (φ a - φ b) • EuclideanSpace.single j (1 : ℝ) by
      simp [u, sub_smul], norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one, ← Real.dist_eq]; exact hφ.dist_le_mul a b
  have hibp := integral_spatialDiv_mul_eq_neg_integral_inner_grad_of_eq_zero_frontier hu_lip hLv
    (fun x hx ↦ by simp [u, hbdy x hx]) (q := v)
  have hdiv : ∀ x, PaperLib.Analysis.PDE.spatialDiv u x =
      PaperLib.Analysis.PDE.partialDeriv j φ x := fun x ↦ by
    rw [PaperLib.Analysis.PDE.spatialDiv_apply]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ j)).elim)).trans ?_
    · rw [show (fun y ↦ u y i) = 0 from funext fun y ↦ by simp [u, EuclideanSpace.single, hij],
        PaperLib.Analysis.PDE.partialDeriv_zero]
    · rw [show (fun y ↦ u y j) = φ from funext fun y ↦ by simp [u, EuclideanSpace.single]]
  have hgrad : ∀ x, ⟪u x, PaperLib.Analysis.PDE.spatialGrad v x⟫_ℝ =
      PaperLib.Analysis.PDE.partialDeriv j v x * φ x :=
    fun x ↦ by simp [u, real_inner_smul_left, EuclideanSpace.inner_single_left,
      PaperLib.Analysis.PDE.spatialGrad_apply, mul_comm]
  simp_rw [hdiv, hgrad, mul_comm (PaperLib.Analysis.PDE.partialDeriv j φ _) (v _)] at hibp
  exact hibp

/-- Weak-derivative IBP against smooth test functions `φ : 𝓓(openUnitCubeOpens d, ℝ)`. -/
theorem integral_mul_partialDeriv_testFunction_of_mem_periodicScalarFESubmodule
    {T : PeriodicSimplicialTriangulation d} {ℓ : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ periodicScalarFESubmodule T ℓ) (j : Fin d) (φ : 𝓓(openUnitCubeOpens d, ℝ)) :
    ∫ x in openUnitCube d, v x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x =
      -∫ x in openUnitCube d, PaperLib.Analysis.PDE.partialDeriv j v x * (φ : _ → ℝ) x := by
  obtain ⟨_, hLφ⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  refine integral_mul_partialDeriv_testFun_of_mem_periodicScalarFESubmodule hv j hLφ fun x hx ↦ ?_
  by_contra hne; exact hx.2 <| (openUnitCube_eq_interior_closedUnitCube d) ▸
    φ.tsupport_subset (subset_tsupport _ hne)

/-- Every vector FE field `u ∈ periodicVectorFESubmodule T r` lies in $L^p(\Omega_d)$. -/
theorem memLp_of_mem_periodicVectorFESubmodule {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) (p : ℝ≥0∞) :
    MemLp u p (volume.restrict (openUnitCube d)) :=
  memLp_openUnitCube_of_continuous (continuous_of_mem_periodicVectorFESubmodule hu) p

/-- Every vector FE field `u ∈ periodicVectorFESubmodule T r` has weak derivative `fderiv ℝ u`. -/
theorem hasWeakFDerivOn_of_mem_periodicVectorFESubmodule {T : PeriodicSimplicialTriangulation d}
    {r : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) :
    TauCeti.HasWeakFDerivOn volume (openUnitCubeOpens d) u (fderiv ℝ u) :=
  let ⟨_, hL⟩ := lipschitz_of_mem_periodicVectorFESubmodule hu
  hL.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv

/-- `PaperLib.Analysis.PDE.spatialDiv u` is a.e.-strongly-measurable on `openUnitCube d`. -/
theorem aestronglyMeasurable_spatialDiv_of_mem_periodicVectorFESubmodule
    {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) :
    AEStronglyMeasurable (PaperLib.Analysis.PDE.spatialDiv u)
      (volume.restrict (openUnitCube d)) := by
  obtain ⟨_, hL, _⟩ := lipschitzWith_of_mem_periodicVectorFESubmodule hu
  rw [show PaperLib.Analysis.PDE.spatialDiv u =
      ∑ j : Fin d, PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u y j) from
    funext fun x ↦ by rw [PaperLib.Analysis.PDE.spatialDiv_apply, Finset.sum_apply]]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
    (aestronglyMeasurable_partialDeriv_of_lipschitz (hL j) j).restrict

/-- Pointwise bound on `|PaperLib.Analysis.PDE.spatialDiv u x|` from component bounds. -/
theorem abs_spatialDiv_le_of_component_lipschitzWith
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : Fin d → ℝ≥0}
    (hL : ∀ j : Fin d, LipschitzWith (L j) (fun x ↦ u x j)) (x : EuclideanSpace ℝ (Fin d)) :
    |PaperLib.Analysis.PDE.spatialDiv u x| ≤ ∑ j : Fin d, (L j : ℝ) := by
  rw [PaperLib.Analysis.PDE.spatialDiv_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun j _ ↦ abs_partialDeriv_le_of_lipschitz (hL j) j x

/-- A.e. bound on `|PaperLib.Analysis.PDE.spatialDiv u x|` from componentwise Lipschitz bounds. -/
theorem ae_abs_spatialDiv_le {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : Fin d → ℝ≥0} (hL : ∀ j : Fin d, LipschitzWith (L j) (fun x ↦ u x j)) :
    ∀ᵐ x ∂(volume.restrict (openUnitCube d)),
      |PaperLib.Analysis.PDE.spatialDiv u x| ≤ ∑ j : Fin d, (L j : ℝ) :=
  Eventually.of_forall fun x ↦ abs_spatialDiv_le_of_component_lipschitzWith hL x

/-- $L^\infty$ bound on `PaperLib.Analysis.PDE.spatialDiv u` from componentwise Lipschitz bounds. -/
theorem eLpNorm_spatialDiv_le {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) {L : Fin d → ℝ≥0}
    (hL : ∀ j : Fin d, LipschitzWith (L j) (fun x ↦ u x j)) :
    eLpNorm (PaperLib.Analysis.PDE.spatialDiv u) ⊤ (volume.restrict (openUnitCube d)) ≤
      ENNReal.ofReal (∑ j : Fin d, (L j : ℝ)) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_spatialDiv_of_mem_periodicVectorFESubmodule hu)]
  exact eLpNormEssSup_le_of_ae_bound <|
    (ae_abs_spatialDiv_le hL).mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx

/-- `PaperLib.Analysis.PDE.spatialDiv u` is in $L^\infty(\Omega_d)$ for vector FE field `u`. -/
theorem memLp_spatialDiv_top_of_mem_periodicVectorFESubmodule
    {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) :
    MemLp (PaperLib.Analysis.PDE.spatialDiv u) ⊤ (volume.restrict (openUnitCube d)) :=
  let ⟨_, hL, _⟩ := lipschitzWith_of_mem_periodicVectorFESubmodule hu
  memLp_iff.mpr <| (eLpNorm_spatialDiv_le hu hL).trans_lt ENNReal.ofReal_lt_top

/-- `PaperLib.Analysis.PDE.spatialDiv u` is integrable on `openUnitCube d` for vector FE `u`. -/
theorem integrableOn_spatialDiv_of_mem_periodicVectorFESubmodule
    {T : PeriodicSimplicialTriangulation d} {r : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ periodicVectorFESubmodule T r) :
    IntegrableOn (PaperLib.Analysis.PDE.spatialDiv u) (openUnitCube d) volume :=
  have : Fact (volume (openUnitCube d) < ⊤) := fact_volume_openUnitCube_lt_top d
  (memLp_spatialDiv_top_of_mem_periodicVectorFESubmodule hu).integrable le_top

/-- **Periodic FE scalar--vector IBP**:
$\langle \mathrm{div}\,u_h, q_h \rangle = -\langle u_h, \nabla q_h \rangle$. -/
theorem integral_spatialDiv_mul_eq_neg_integral_inner_grad_of_mem_fe
    {T : PeriodicSimplicialTriangulation d} {r ℓ : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ periodicVectorFESubmodule T r) (hq : q ∈ periodicScalarFESubmodule T ℓ) :
    ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * q x =
      -∫ x in openUnitCube d, ⟪u x, PaperLib.Analysis.PDE.spatialGrad q x⟫_ℝ :=
  let ⟨_, hLu⟩ := lipschitz_of_mem_periodicVectorFESubmodule hu
  let ⟨_, hLq⟩ := lipschitz_of_mem_periodicScalarFESubmodule hq
  integral_spatialDiv_mul_eq_neg_integral_inner_grad hLu hLq
    (isUnitCubePeriodic_of_mem_periodicVectorFESubmodule hu) hq.2.1

/-- **Periodic FE quadratic advection IBP**:
$\langle z_h u_h, \nabla z_h \rangle = -\frac{1}{2}\langle \mathrm{div}\,u_h, z_h^2 \rangle$. -/
theorem integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq_of_mem_fe
    {T : PeriodicSimplicialTriangulation d} {r ℓ : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ periodicVectorFESubmodule T r) (hz : z ∈ periodicScalarFESubmodule T ℓ) :
    ∫ x in openUnitCube d, z x * ⟪u x, PaperLib.Analysis.PDE.spatialGrad z x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * (z x) ^ 2 :=
  let ⟨_, hLu⟩ := lipschitz_of_mem_periodicVectorFESubmodule hu
  let ⟨_, hLz⟩ := lipschitz_of_mem_periodicScalarFESubmodule hz
  integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq hLu hLz
    (isUnitCubePeriodic_of_mem_periodicVectorFESubmodule hu) hz.2.1

/-- **Periodic FE quadratic advection $L^\infty$–$L^2$ dissipation bound**. -/
theorem integral_mul_inner_grad_le_essSup_of_mem_fe
    {T : PeriodicSimplicialTriangulation d} {r ℓ : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ periodicVectorFESubmodule T r) (hz : z ∈ periodicScalarFESubmodule T ℓ) :
    ∫ x in openUnitCube d, z x * ⟪u x, PaperLib.Analysis.PDE.spatialGrad z x⟫_ℝ ≤
      (1 / 2 : ℝ) * (eLpNorm (PaperLib.Analysis.PDE.spatialDiv u) ⊤
        (volume.restrict (openUnitCube d))).toReal * ∫ x in openUnitCube d, (z x) ^ 2 := by
  rw [integral_mul_inner_grad_eq_neg_half_integral_spatialDiv_mul_sq_of_mem_fe hu hz]
  have habs := abs_integral_mul_sq_le_essSup
    (memLp_spatialDiv_top_of_mem_periodicVectorFESubmodule hu).eLpNorm_ne_top
    (integrableOn_openUnitCube_of_continuous (hz.1.pow 2))
    (aestronglyMeasurable_spatialDiv_of_mem_periodicVectorFESubmodule hu)
  linarith [neg_le_abs (∫ x in openUnitCube d, PaperLib.Analysis.PDE.spatialDiv u x * (z x) ^ 2)]

private lemma exists_bound_of_periodic {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hf_per : IsUnitCubePeriodic f) : ∃ M : ℝ≥0, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedUnitCube d).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M.toNNReal, fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ Int.fract (x k)
  have hx : x = y + ∑ k : Fin d, ((⌊x k⌋ : ℤ) : ℝ) • EuclideanSpace.single k 1 := by
    ext i; rw [PiLp.add_apply, sum_smul_single_apply]
    change x i = Int.fract (x i) + (⌊x i⌋ : ℝ); linarith [Int.floor_add_fract (x i)]
  rw [hx, hf_per.add_zsmul (fun k ↦ ⌊x k⌋) y]
  exact (by simpa [Real.norm_eq_abs] using hM y <| mem_closedUnitCube_iff.mpr fun k ↦
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : |f y| ≤ M).trans (Real.le_coe_toNNReal M)

private lemma lipschitzWith_periodic_mul {L₁ L₂ : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L₁ f) (hg : LipschitzWith L₂ g)
    (hf_per : IsUnitCubePeriodic f) (hg_per : IsUnitCubePeriodic g) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ f x * g x) := by
  obtain ⟨Mf, hMf⟩ := exists_bound_of_periodic hf.continuous hf_per
  obtain ⟨Mg, hMg⟩ := exists_bound_of_periodic hg.continuous hg_per
  refine ⟨L₁ * Mg + Mf * L₂, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  have h1 := hf.dist_le_mul x y; have h2 := hg.dist_le_mul x y; rw [Real.dist_eq] at h1 h2
  calc |(f x - f y) * g x + f y * (g x - g y)| ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
        simpa only [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
    _ ≤ (L₁ * dist x y) * Mg + Mf * (L₂ * dist x y) :=
        add_le_add (mul_le_mul h1 (hMg x) (abs_nonneg _) (mul_nonneg L₁.coe_nonneg dist_nonneg))
          (mul_le_mul (hMf y) h2 (abs_nonneg _) Mf.coe_nonneg)
    _ = ((L₁ * Mg + Mf * L₂ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma lipschitzWith_periodic_coord {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : LipschitzWith L u) (i : Fin d) : LipschitzWith L (fun x ↦ u x i) :=
  LipschitzWith.of_dist_le_mul fun a b ↦
    calc dist (u a i) (u b i) = ‖(u a - u b) i‖ := by
          rw [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖u a - u b‖ := PiLp.norm_apply_le (u a - u b) i
      _ ≤ (L : ℝ) * dist a b := by rw [← dist_eq_norm]; exact hu.dist_le_mul a b

private lemma integrableOn_partialDeriv_mul_of_lipschitz_cont {L₁ L₂ : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L₁ f) (hg : LipschitzWith L₂ g)
    (j : Fin d) : IntegrableOn (fun x ↦ PaperLib.Analysis.PDE.partialDeriv j f x * g x)
      (openUnitCube d) volume := by
  have : Fact (volume (openUnitCube d) < ⊤) := fact_volume_openUnitCube_lt_top d
  obtain ⟨Mg, hMg⟩ := (isCompact_closedUnitCube d).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine (memLp_top_of_bound ((aestronglyMeasurable_partialDeriv_of_lipschitz hf j).restrict.mul
    hg.continuous.aestronglyMeasurable.restrict) ((L₁ : ℝ) * Mg) ?_).integrable le_top
  filter_upwards [ae_restrict_mem (isOpen_openUnitCube d).measurableSet] with x hx
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact mul_le_mul (abs_partialDeriv_le_of_lipschitz hf j x)
    (by simpa [Real.norm_eq_abs] using hMg x (openUnitCube_subset_closedUnitCube d hx))
    (abs_nonneg _) L₁.coe_nonneg

private lemma inner_directionalConvection_eq_sum_of_diff {w u v : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d,
        w x j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u y i) x * v x i := by
  have hconv : TauCeti.PDE.directionalConvection w u x =
      ∑ j : Fin d, w x j • PaperLib.Analysis.PDE.partialDeriv j u x := by
    have hwx : w x = ∑ j : Fin d, w x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; exact (sum_smul_single_apply (fun j ↦ w x j) k).symm
    rw [TauCeti.PDE.directionalConvection_apply]; conv_lhs => arg 2; rw [hwx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, PaperLib.Analysis.PDE.partialDeriv_apply]
  rw [hconv, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v x i * (∑ j : Fin d, w x j • PaperLib.Analysis.PDE.partialDeriv j u x) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, ← PaperLib.Analysis.PDE.partialDeriv_proj j i hu]; ring

/-- **Lipschitz periodic momentum outer-product divergence identity**: generalizes
`PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin.integral_inner_divMatrix_outer_eq` from
$C^1$ fields to globally Lipschitz `IsUnitCubePeriodic` fields. -/
theorem integral_inner_divMatrix_outer_eq_of_lipschitz {Lϱ Lu Lv : ℝ≥0}
    {ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hϱ : LipschitzWith Lϱ ϱ) (hu : LipschitzWith Lu u) (hv : LipschitzWith Lv v)
    (hϱ_per : IsUnitCubePeriodic ϱ) (hu_per : IsUnitCubePeriodic u)
    (hv_per : IsUnitCubePeriodic v) : ∫ x in openUnitCube d,
        ⟪PaperLib.Analysis.PDE.divMatrix (fun y ↦ ϱ y • outerProd (u y) (u y)) x, v x⟫_ℝ =
      ((1 / 2 : ℝ) * ∫ x in openUnitCube d,
            PaperLib.Analysis.PDE.spatialDiv (fun y ↦ ϱ y • u y) x * ⟪u x, v x⟫_ℝ) +
        convectiveForm d (fun y ↦ ϱ y • u y) u v := by
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ϱ y • u y
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪u y, v y⟫_ℝ
  have hw_per : IsUnitCubePeriodic w := hϱ_per.smul hu_per
  have hq_per : IsUnitCubePeriodic q := isUnitCubePeriodic_iff.mpr fun k x ↦ by
    dsimp only [q]; rw [hu_per.periodic k x, hv_per.periodic k x]
  choose Lw_c hLw_c using fun j : Fin d ↦ lipschitzWith_periodic_mul hϱ
    (lipschitzWith_periodic_coord hu j) hϱ_per (hu_per.comp fun a ↦ a j)
  choose Lq_t hLq_t using fun i : Fin d ↦ lipschitzWith_periodic_mul
    (lipschitzWith_periodic_coord hu i) (lipschitzWith_periodic_coord hv i)
    (hu_per.comp fun a ↦ a i) (hv_per.comp fun a ↦ a i)
  have hLq : LipschitzWith (∑ i : Fin d, Lq_t i) q := LipschitzWith.of_dist_le_mul fun a b ↦ by
    have hqs : ∀ y, q y = ∑ i : Fin d, u y i * v y i := fun y ↦ by
      dsimp only [q]; rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hqs a, hqs b, Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      simpa only [Real.dist_eq] using (hLq_t i).dist_le_mul a b
  have hae_diff : ∀ᵐ x ∂(volume.restrict (openUnitCube d)),
      DifferentiableAt ℝ ϱ x ∧ DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x :=
    ae_restrict_of_ae <| hϱ.ae_differentiableAt.and
      (hu.ae_differentiableAt.and hv.ae_differentiableAt)
  have hpt_div : ∀ᵐ x ∂(volume.restrict (openUnitCube d)),
      ⟪PaperLib.Analysis.PDE.divMatrix (fun y ↦ ϱ y • outerProd (u y) (u y)) x, v x⟫_ℝ =
        PaperLib.Analysis.PDE.spatialDiv w x * q x +
          ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ := by
    filter_upwards [hae_diff] with x ⟨hϱx, hux, _⟩
    rw [inner_directionalConvection_eq_sum_of_diff hux, PiLp.inner_apply]
    dsimp only [q]; rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PaperLib.Analysis.PDE.divMatrix_apply, PaperLib.Analysis.PDE.spatialDiv_apply,
      RCLike.inner_apply, conj_trivial]
    change v x i * ∑ j : Fin d,
          PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ (ϱ y • outerProd (u y) (u y)) i j) x =
        (∑ j : Fin d, PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ w y j) x) * (v x i * u x i) +
          ∑ j : Fin d, w x j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u y i) x * v x i
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwd : DifferentiableAt ℝ (fun y ↦ w y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x (hϱx.smul hux)
    have hud : DifferentiableAt ℝ (fun y ↦ u y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hux
    rw [show (fun y ↦ (ϱ y • outerProd (u y) (u y)) i j) = fun y ↦ w y j * u y i from
          funext fun y ↦ by
            simp only [Matrix.smul_apply, outerProd_apply, smul_eq_mul, w, PiLp.smul_apply]; ring,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul j hwd hud]; ring
  have hpt_grad : ∀ᵐ x ∂(volume.restrict (openUnitCube d)),
      ⟪w x, PaperLib.Analysis.PDE.spatialGrad q x⟫_ℝ =
        ⟪TauCeti.PDE.directionalConvection w u x, v x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection w v x, u x⟫_ℝ := by
    filter_upwards [hae_diff] with x ⟨_, hux, hvx⟩
    rw [PaperLib.Analysis.PDE.spatialGrad_eq_gradient, real_inner_comm, inner_gradient_left,
      (hux.hasFDerivAt.inner ℝ hvx.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply,
      real_inner_comm (u x), add_comm]
  have hint_divq : IntegrableOn (fun x ↦ PaperLib.Analysis.PDE.spatialDiv w x * q x)
      (openUnitCube d) volume := by
    rw [show (fun x ↦ PaperLib.Analysis.PDE.spatialDiv w x * q x) =
      fun x ↦ ∑ j : Fin d, PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ w y j) x * q x from
      funext fun x ↦ by rw [PaperLib.Analysis.PDE.spatialDiv_apply, Finset.sum_mul]]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrableOn_partialDeriv_mul_of_lipschitz_cont (hLw_c j) hLq j
  have hint_conv : ∀ {L₁ L₂ : ℝ≥0} {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      LipschitzWith L₁ a → LipschitzWith L₂ b → IsUnitCubePeriodic b →
      IntegrableOn (fun x ↦ ⟪TauCeti.PDE.directionalConvection w a x, b x⟫_ℝ)
        (openUnitCube d) volume := fun ha hb hb_per ↦ by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      let ⟨_, hLwb⟩ := lipschitzWith_periodic_mul (hLw_c j) (lipschitzWith_periodic_coord hb i)
        (hw_per.comp fun z ↦ z j) (hb_per.comp fun z ↦ z i)
      integrableOn_partialDeriv_mul_of_lipschitz_cont
        (lipschitzWith_periodic_coord ha i) hLwb j).congr ?_
    filter_upwards [ae_restrict_of_ae ha.ae_differentiableAt] with x hax
    rw [inner_directionalConvection_eq_sum_of_diff hax]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [w, PiLp.smul_apply, smul_eq_mul]; ring
  have hibp := integral_spatialDiv_mul_eq_neg_integral_inner_grad
    (lipschitzWith_of_component_lipschitzWith hLw_c) hLq hw_per hq_per
  have h1 := (integral_congr_ae hpt_div).trans (integral_add hint_divq (hint_conv hu hv hv_per))
  have h2 := (integral_congr_ae hpt_grad).trans
    (integral_add (hint_conv hu hv hv_per) (hint_conv hv hu hu_per))
  rw [h2] at hibp; rw [convectiveForm_def, h1]; linarith

/-- **Periodic FE outer-product convective divergence identity**. -/
theorem integral_inner_divMatrix_outer_eq_of_mem_fe
    {T : PeriodicSimplicialTriangulation d} {ℓ r : ℕ} {ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hϱ : ϱ ∈ periodicScalarFESubmodule T ℓ)
    (hu : u ∈ periodicVectorFESubmodule T r) (hv : v ∈ periodicVectorFESubmodule T r) :
    ∫ x in openUnitCube d,
        ⟪PaperLib.Analysis.PDE.divMatrix (fun y ↦ ϱ y • outerProd (u y) (u y)) x, v x⟫_ℝ =
      ((1 / 2 : ℝ) * ∫ x in openUnitCube d,
            PaperLib.Analysis.PDE.spatialDiv (fun y ↦ ϱ y • u y) x * ⟪u x, v x⟫_ℝ) +
        convectiveForm d (fun y ↦ ϱ y • u y) u v :=
  let ⟨_, hLϱ⟩ := lipschitz_of_mem_periodicScalarFESubmodule hϱ
  let ⟨_, hLu⟩ := lipschitz_of_mem_periodicVectorFESubmodule hu
  let ⟨_, hLv⟩ := lipschitz_of_mem_periodicVectorFESubmodule hv
  integral_inner_divMatrix_outer_eq_of_lipschitz hLϱ hLu hLv hϱ.2.1
    (isUnitCubePeriodic_of_mem_periodicVectorFESubmodule hu)
    (isUnitCubePeriodic_of_mem_periodicVectorFESubmodule hv)

end SobolevAndIBP

/-! ### 5. Four-Triangle Periodic Triangulation and Two-Dimensional Tent Witnesses -/

section FourTriangleWitness

/-- Counterclockwise quarter-turn affine map about `(1/2, 1/2)` on `EuclideanSpace ℝ (Fin 2)`. -/
def quarterTurn2D : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![1 - x 1, x 0]
  linear :=
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp; ring

/-- `quarterTurn2D` is a Euclidean isometry. -/
theorem isometry_quarterTurn2D : Isometry quarterTurn2D :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.dist_eq, quarterTurn2D, AffineMap.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs]; congr 1; ring

private def quarterTurn2DInv (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, 1 - x 0]

/-- South triangle $K_S = \mathrm{conv}\{(0, 0), (1, 0), (\tfrac{1}{2}, \tfrac{1}{2})\}$. -/
def fourTriangleS : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, 1 / 2]]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
    intro g hg ⟨i, hi⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hg
    let j1 : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩; let j2 : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
    rw [show (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) = {j1, j2} by decide,
      Finset.sum_pair (by decide : j1 ≠ j2)] at h0 h1
    simp only [j1, j2, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero, mul_one, mul_zero, zero_add] at h0 h1
    fin_cases i
    · exact (hi rfl).elim
    · change g j1 = 0; linarith
    · change g j2 = 0; linarith

/-- East triangle $K_E = \mathrm{conv}\{(1, 0), (1, 1), (\tfrac{1}{2}, \tfrac{1}{2})\}$. -/
def fourTriangleE : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  fourTriangleS.map quarterTurn2D isometry_quarterTurn2D.injective

/-- North triangle $K_N = \mathrm{conv}\{(1, 1), (0, 1), (\tfrac{1}{2}, \tfrac{1}{2})\}$. -/
def fourTriangleN : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  fourTriangleE.map quarterTurn2D isometry_quarterTurn2D.injective

/-- West triangle $K_W = \mathrm{conv}\{(0, 1), (0, 0), (\tfrac{1}{2}, \tfrac{1}{2})\}$. -/
def fourTriangleW : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  fourTriangleN.map quarterTurn2D isometry_quarterTurn2D.injective

private lemma mem_fourTriangleS_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fourTriangleS.closedInterior ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 1 := by
  rw [← fourTriangleS.convexHull_eq_closedInterior]; constructor
  · exact fun hx ↦ (convexHull_min
      (t := {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 + y 1 ≤ 1})
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [fourTriangleS]; norm_num)
      (fun _ ⟨h1a, h1b, h1c⟩ _ ⟨h2a, h2b, h2c⟩ _ _ ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)) hx
  · rintro ⟨h1, h2, h3⟩; rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, ![1 - x 0 - x 1, x 0 - x 1, 2 * x 1],
      fun i _ ↦ by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]; ring, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_three]; ring)]
    ext j; fin_cases j <;> simp [Fin.sum_univ_three, fourTriangleS] <;> ring

private lemma mem_map_quarterTurn2D_iff {n : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) n) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (K.map quarterTurn2D isometry_quarterTurn2D.injective).closedInterior ↔
      quarterTurn2DInv x ∈ K.closedInterior := by
  rw [Affine.Simplex.closedInterior_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨quarterTurn2DInv x, hx, ?_⟩⟩
  · rwa [← hyx, show quarterTurn2DInv (quarterTurn2D y) = y from by
      ext i; fin_cases i <;> simp [quarterTurn2D, quarterTurn2DInv]]
  · ext i; fin_cases i <;> simp [quarterTurn2D, quarterTurn2DInv]

private lemma mem_fourTriangleE_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fourTriangleE.closedInterior ↔ x 0 ≤ 1 ∧ 1 - x 0 ≤ x 1 ∧ x 1 ≤ x 0 := by
  rw [fourTriangleE, mem_map_quarterTurn2D_iff, mem_fourTriangleS_iff]
  simp only [quarterTurn2DInv, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨_, _, _⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma mem_fourTriangleN_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fourTriangleN.closedInterior ↔ x 1 ≤ 1 ∧ 1 - x 1 ≤ x 0 ∧ x 0 ≤ x 1 := by
  rw [fourTriangleN, mem_map_quarterTurn2D_iff, mem_fourTriangleE_iff]
  simp only [quarterTurn2DInv, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨_, _, _⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma mem_fourTriangleW_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fourTriangleW.closedInterior ↔ 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  rw [fourTriangleW, mem_map_quarterTurn2D_iff, mem_fourTriangleN_iff]
  simp only [quarterTurn2DInv, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨_, _, _⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma lt_of_mem_interior_linear_le {s : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (a b c : ℝ) (hx : x ∈ interior s) (hne : a ^ 2 + b ^ 2 ≠ 0)
    (hle : ∀ y ∈ s, a * y 0 + b * y 1 ≤ c) : a * x 0 + b * x 1 < c := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hv_sq : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) fun h ↦ hne (by nlinarith [hv_sq])
  have ht_pos : 0 < r / (2 * ‖v‖) := div_pos hr (by positivity)
  have hy_le := hle (x + (r / (2 * ‖v‖)) • v) <| interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]; field_simp [hv_pos.ne']; linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hy_le
  nlinarith [mul_pos ht_pos (by nlinarith [hv_sq, hv_pos] : 0 < a ^ 2 + b ^ 2)]

/-- Explicit four-triangle periodic simplicial triangulation of $[0, 1]^2$ meeting at
$(\tfrac{1}{2}, \tfrac{1}{2})$. -/
def fourTriangleTriangulation : PeriodicSimplicialTriangulation 2 where
  simplices := ⟨↑[fourTriangleS, fourTriangleE, fourTriangleN, fourTriangleW], by
    have hpt0 {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2}
        (h : K₁.points 0 ≠ K₂.points 0) : K₁ ≠ K₂ := fun h' ↦ h (congrArg (·.points 0) h')
    have hE : fourTriangleE.points 0 = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp [fourTriangleE, fourTriangleS, quarterTurn2D]
    have hN : fourTriangleN.points 0 = WithLp.toLp 2 ![1, 1] := by
      ext i; fin_cases i <;> simp [fourTriangleN, fourTriangleE, fourTriangleS, quarterTurn2D]
    have hW : fourTriangleW.points 0 = WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;>
        simp [fourTriangleW, fourTriangleN, fourTriangleE, fourTriangleS, quarterTurn2D]
    rw [Multiset.coe_nodup, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    · exact ⟨hpt0 (by rw [hE]; simp [fourTriangleS]), hpt0 (by rw [hN]; simp [fourTriangleS]),
        hpt0 (by rw [hW]; simp [fourTriangleS])⟩
    · exact ⟨hpt0 (by rw [hE, hN]; simp), hpt0 (by rw [hE, hW]; simp)⟩
    · exact hpt0 (by rw [hN, hW]; simp)⟩
  nonempty := ⟨fourTriangleS, by simp⟩
  cover := by
    ext x
    simp only [mem_iUnion, Finset.mem_mk, Multiset.mem_coe, List.mem_cons, List.not_mem_nil,
      or_false, exists_prop, or_and_right, exists_or, exists_eq_left, mem_fourTriangleS_iff,
      mem_fourTriangleE_iff, mem_fourTriangleN_iff, mem_fourTriangleW_iff, mem_closedUnitCube_iff,
      Fin.forall_fin_two, mem_Icc]
    refine ⟨?_, fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦ ?_⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rcases le_total (x 1) (x 0) with h01 | h10 <;> rcases le_total (x 0 + x 1) 1 with hs | hs
      · exact Or.inl ⟨h1a, h01, hs⟩
      · exact Or.inr (Or.inl ⟨h0b, by linarith, h01⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h0a, h10, hs⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1b, by linarith, h10⟩))
  disjoint_interior := by
    intro K₁ hK₁ K₂ hK₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
    let quad (b : Bool × Bool) : Prop :=
      (if b.1 then x 1 < x 0 else x 0 < x 1) ∧ (if b.2 then x 0 + x 1 < 1 else 1 < x 0 + x 1)
    have huniq {b₁ b₂ : Bool × Bool} (h₁ : quad b₁) (h₂ : quad b₂) : b₁ = b₂ := by
      rcases b₁ with ⟨_ | _, _ | _⟩ <;> rcases b₂ with ⟨_ | _, _ | _⟩ <;>
        simp only [quad, ↓reduceIte] at h₁ h₂
      all_goals first | rfl | exact (lt_asymm h₁.1 h₂.1).elim | exact (lt_asymm h₁.2 h₂.2).elim
    have hS (hx : x ∈ interior fourTriangleS.closedInterior) : quad (true, true) :=
      ⟨by dsimp [quad]; linarith [lt_of_mem_interior_linear_le (-1) 1 0 hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleS_iff z).mp hz]],
       by dsimp [quad]; linarith [lt_of_mem_interior_linear_le 1 1 1 hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleS_iff z).mp hz]]⟩
    have hE (hx : x ∈ interior fourTriangleE.closedInterior) : quad (true, false) :=
      ⟨by dsimp [quad]; linarith [lt_of_mem_interior_linear_le (-1) 1 0 hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleE_iff z).mp hz]],
       by dsimp [quad]; linarith [lt_of_mem_interior_linear_le (-1) (-1) (-1) hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleE_iff z).mp hz]]⟩
    have hN (hx : x ∈ interior fourTriangleN.closedInterior) : quad (false, false) :=
      ⟨by dsimp [quad]; linarith [lt_of_mem_interior_linear_le 1 (-1) 0 hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleN_iff z).mp hz]],
       by dsimp [quad]; linarith [lt_of_mem_interior_linear_le (-1) (-1) (-1) hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleN_iff z).mp hz]]⟩
    have hW (hx : x ∈ interior fourTriangleW.closedInterior) : quad (false, true) :=
      ⟨by dsimp [quad]; linarith [lt_of_mem_interior_linear_le 1 (-1) 0 hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleW_iff z).mp hz]],
       by dsimp [quad]; linarith [lt_of_mem_interior_linear_le 1 1 1 hx (by norm_num)
            fun z hz ↦ by linarith [(mem_fourTriangleW_iff z).mp hz]]⟩
    simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false]
      at hK₁ hK₂
    have hq {K} (hK : K = fourTriangleS ∨ K = fourTriangleE ∨ K = fourTriangleN ∨ K = fourTriangleW)
        (hx : x ∈ interior K.closedInterior) :
        (K = fourTriangleS ∧ quad (true, true)) ∨ (K = fourTriangleE ∧ quad (true, false)) ∨
        (K = fourTriangleN ∧ quad (false, false)) ∨ (K = fourTriangleW ∧ quad (false, true)) := by
      rcases hK with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨rfl, hS hx⟩, Or.inr (Or.inl ⟨rfl, hE hx⟩),
        Or.inr (Or.inr (Or.inl ⟨rfl, hN hx⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, hW hx⟩))]
    rcases hq hK₁ hx₁ with ⟨e₁, q₁⟩ | ⟨e₁, q₁⟩ | ⟨e₁, q₁⟩ | ⟨e₁, q₁⟩ <;>
      rcases hq hK₂ hx₂ with ⟨e₂, q₂⟩ | ⟨e₂, q₂⟩ | ⟨e₂, q₂⟩ | ⟨e₂, q₂⟩
    all_goals first | exact hne (e₁.trans e₂.symm) | exact absurd (huniq q₁ q₂) (by decide)

private lemma mem_fourTriangleTriangulation_iff {K} : K ∈ fourTriangleTriangulation.simplices ↔
    K = fourTriangleS ∨ K = fourTriangleE ∨ K = fourTriangleN ∨ K = fourTriangleW := by
  simp [fourTriangleTriangulation]

/-- The mesh size of `fourTriangleTriangulation` is exactly `1`. -/
theorem fourTriangleTriangulation_meshSize : fourTriangleTriangulation.meshSize = 1 := by
  have hdiamS : Metric.diam fourTriangleS.closedInterior = 1 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_) ?_
    · rw [mem_fourTriangleS_iff] at hx hy
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      refine Real.sqrt_le_one.mpr ?_
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
        mul_nonneg (by linarith : 0 ≤ x 1 + y 1) (by linarith : 0 ≤ 1 - x 1 - y 1)]
    · have h1 : dist (fourTriangleS.points 0) (fourTriangleS.points 1) = 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [fourTriangleS]
      exact h1 ▸ Metric.dist_le_diam_of_mem fourTriangleS.isCompact_closedInterior.isBounded
        (fourTriangleS.point_mem_closedInterior 0) (fourTriangleS.point_mem_closedInterior 1)
  have hrot (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
      Metric.diam (K.map quarterTurn2D isometry_quarterTurn2D.injective).closedInterior =
        Metric.diam K.closedInterior := by
    rw [Affine.Simplex.closedInterior_map, isometry_quarterTurn2D.diam_image]
  refine le_antisymm (fourTriangleTriangulation.meshSize_le_iff.mpr fun K hK ↦ ?_)
    (hdiamS ▸ fourTriangleTriangulation.diam_le_meshSize
      (mem_fourTriangleTriangulation_iff.mpr (Or.inl rfl)))
  rcases mem_fourTriangleTriangulation_iff.mp hK with rfl | rfl | rfl | rfl <;>
    simp only [fourTriangleE, fourTriangleN, fourTriangleW, hrot, hdiamS, le_refl]

/-- **Periodic face-to-face conformity** of `fourTriangleTriangulation`: opposite boundary edges
of $[0, 1]^2$ are entire 1-faces identifying under translation by `EuclideanSpace.single k 1`. -/
theorem fourTriangleTriangulation_periodic_face_to_face (k : Fin 2) :
    ∃ K₀ ∈ fourTriangleTriangulation.simplices, ∃ K₁ ∈ fourTriangleTriangulation.simplices,
      ∃ (fs₀ fs₁ : Finset (Fin 3)) (h₀ : fs₀.card = 2) (h₁ : fs₁.card = 2),
        (K₀.face h₀).closedInterior = {x ∈ closedUnitCube 2 | x k = 0} ∧
        (K₁.face h₁).closedInterior = {x ∈ closedUnitCube 2 | x k = 1} ∧
        (fun x ↦ x + EuclideanSpace.single k 1) '' (K₀.face h₀).closedInterior =
          (K₁.face h₁).closedInterior := by
  let fs : Finset (Fin 3) := {0, 1}; have hfs : fs.card = 2 := by decide
  have hemb : fs.orderEmbOfFin hfs 0 = 0 ∧ fs.orderEmbOfFin hfs 1 = 1 := by
    have h0 := Finset.orderEmbOfFin_mem fs hfs 0; have h1 := Finset.orderEmbOfFin_mem fs hfs 1
    have hlt := (fs.orderEmbOfFin hfs).strictMono (by decide : (0 : Fin 2) < 1)
    simp only [fs, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all [fs]
  have hmf (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
      (K.map quarterTurn2D isometry_quarterTurn2D.injective).face hfs =
        (K.face hfs).map quarterTurn2D isometry_quarterTurn2D.injective := rfl
  have hfaceS : (fourTriangleS.face hfs).closedInterior = {x ∈ closedUnitCube 2 | x 1 = 0} := by
    rw [← (fourTriangleS.face hfs).convexHull_eq_closedInterior]; ext x; constructor
    · exact fun hx ↦ (convexHull_min (t := {y ∈ closedUnitCube 2 | y 1 = 0})
        (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [Affine.Simplex.face, fourTriangleS, hemb.1,
          hemb.2, Fin.forall_fin_two, mem_closedUnitCube_iff])
        (fun _ ⟨hy₁, h1⟩ _ ⟨hy₂, h2⟩ _ _ ha hb hab ↦
          ⟨convex_closedUnitCube 2 hy₁ hy₂ ha hb hab, by simp [h1, h2]⟩)) hx
    · rintro ⟨hx, hx1⟩; rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, ![1 - x 0, x 0], fun i _ ↦ by
        fin_cases i <;> simp [(mem_closedUnitCube_iff.mp hx 0).1,
          (mem_closedUnitCube_iff.mp hx 0).2], by simp [Fin.sum_univ_two], ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two])]
      ext j; fin_cases j <;>
        simp [Fin.sum_univ_two, Affine.Simplex.face, fourTriangleS, hemb.1, hemb.2, hx1]
  have hrot1 {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2} {c : ℝ}
      (h : (K.face hfs).closedInterior = {x ∈ closedUnitCube 2 | x 1 = c}) :
      ((K.map quarterTurn2D isometry_quarterTurn2D.injective).face hfs).closedInterior =
        {x ∈ closedUnitCube 2 | x 0 = 1 - c} := by
    ext x; rw [hmf, mem_map_quarterTurn2D_iff, h]
    simp only [Set.mem_ofPred_eq, mem_closedUnitCube_iff, Fin.forall_fin_two, mem_Icc,
      quarterTurn2DInv, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨a, _⟩, _⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, a⟩, by linarith⟩,
      fun ⟨⟨_, b⟩, _⟩ ↦ ⟨⟨b, ⟨by linarith, by linarith⟩⟩, by linarith⟩⟩
  have hrot0 {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2} {c : ℝ}
      (h : (K.face hfs).closedInterior = {x ∈ closedUnitCube 2 | x 0 = c}) :
      ((K.map quarterTurn2D isometry_quarterTurn2D.injective).face hfs).closedInterior =
        {x ∈ closedUnitCube 2 | x 1 = c} := by
    ext x; rw [hmf, mem_map_quarterTurn2D_iff, h]
    simp only [Set.mem_ofPred_eq, mem_closedUnitCube_iff, Fin.forall_fin_two, mem_Icc,
      quarterTurn2DInv, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨_, _⟩, hc⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hc⟩,
      fun ⟨⟨_, b⟩, hc⟩ ↦ ⟨⟨b, ⟨by linarith, by linarith⟩⟩, hc⟩⟩
  have hfaceE : (fourTriangleE.face hfs).closedInterior = {x ∈ closedUnitCube 2 | x 0 = 1} := by
    simpa only [fourTriangleE, sub_zero] using hrot1 hfaceS
  have hfaceN : (fourTriangleN.face hfs).closedInterior = {x ∈ closedUnitCube 2 | x 1 = 1} :=
    hrot0 hfaceE
  have hfaceW : (fourTriangleW.face hfs).closedInterior = {x ∈ closedUnitCube 2 | x 0 = 0} := by
    simpa only [fourTriangleW, sub_self] using hrot1 hfaceN
  have hshift (i : Fin 2) :
      (fun x ↦ x + EuclideanSpace.single i 1) '' {x ∈ closedUnitCube 2 | x i = 0} =
        {x ∈ closedUnitCube 2 | x i = 1} := by
    ext x; refine ⟨?_, fun ⟨hx, hxi⟩ ↦ ?_⟩
    · rintro ⟨y, ⟨hy, hyi⟩, rfl⟩
      refine ⟨mem_closedUnitCube_iff.mpr fun j ↦ (eq_or_ne j i).elim
        (fun h ↦ by subst h; simp [EuclideanSpace.single, hyi])
        (fun h ↦ by simp [EuclideanSpace.single, h, mem_closedUnitCube_iff.mp hy j]),
        by simp [EuclideanSpace.single, hyi]⟩
    · refine ⟨x - EuclideanSpace.single i 1, ⟨mem_closedUnitCube_iff.mpr fun j ↦ (eq_or_ne j i).elim
        (fun h ↦ by subst h; simp [EuclideanSpace.single, hxi])
        (fun h ↦ by simp [EuclideanSpace.single, h, mem_closedUnitCube_iff.mp hx j]),
        by simp [EuclideanSpace.single, hxi]⟩, sub_add_cancel _ _⟩
  fin_cases k
  · exact ⟨fourTriangleW, mem_fourTriangleTriangulation_iff.mpr (Or.inr (Or.inr (Or.inr rfl))),
      fourTriangleE, mem_fourTriangleTriangulation_iff.mpr (Or.inr (Or.inl rfl)),
      fs, fs, hfs, hfs, hfaceW, hfaceE, by rw [hfaceW, hfaceE]; exact hshift 0⟩
  · exact ⟨fourTriangleS, mem_fourTriangleTriangulation_iff.mpr (Or.inl rfl),
      fourTriangleN, mem_fourTriangleTriangulation_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
      fs, fs, hfs, hfs, hfaceS, hfaceN, by rw [hfaceS, hfaceN]; exact hshift 1⟩

/-- Periodic 2D piecewise-linear tent $\psi(x_1, x_2) = 2\min(\mathrm{dist}(x_i,\mathbb{Z}))$. -/
def tentWitness2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * min (min (Int.fract (x 0)) (1 - Int.fract (x 0)))
    (min (Int.fract (x 1)) (1 - Int.fract (x 1)))

theorem tentWitness2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    tentWitness2D x = 2 * min (min (Int.fract (x 0)) (1 - Int.fract (x 0)))
      (min (Int.fract (x 1)) (1 - Int.fract (x 1))) := by rfl

private lemma sawtooth_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    min (Int.fract t) (1 - Int.fract t) = min t (1 - t) :=
  (eq_or_lt_of_le ht.2).elim (fun h ↦ by subst h; simp)
    (fun hlt ↦ by rw [Int.fract_eq_self.mpr ⟨ht.1, hlt⟩])

private lemma tentWitness2D_eq_on_triangles :
    Set.EqOn tentWitness2D (fun x ↦ 2 * x 1) fourTriangleS.closedInterior ∧
    Set.EqOn tentWitness2D (fun x ↦ 2 - 2 * x 0) fourTriangleE.closedInterior ∧
    Set.EqOn tentWitness2D (fun x ↦ 2 - 2 * x 1) fourTriangleN.closedInterior ∧
    Set.EqOn tentWitness2D (fun x ↦ 2 * x 0) fourTriangleW.closedInterior :=
  ⟨fun x hx ↦ by
    obtain ⟨h1, h2, _⟩ := (mem_fourTriangleS_iff x).mp hx
    rw [tentWitness2D_def, sawtooth_eq_of_mem_Icc ⟨by linarith, by linarith⟩,
      sawtooth_eq_of_mem_Icc ⟨h1, by linarith⟩,
      min_eq_right ((min_le_left _ _).trans (le_min h2 (by linarith))), min_eq_left (by linarith)],
   fun x hx ↦ by
    obtain ⟨h1, _, _⟩ := (mem_fourTriangleE_iff x).mp hx
    rw [tentWitness2D_def, sawtooth_eq_of_mem_Icc ⟨by linarith, h1⟩,
      sawtooth_eq_of_mem_Icc ⟨by linarith, by linarith⟩,
      min_eq_left ((min_le_right _ _).trans (le_min (by linarith) (by linarith))),
      min_eq_right (by linarith)]; ring,
   fun x hx ↦ by
    obtain ⟨h1, _, _⟩ := (mem_fourTriangleN_iff x).mp hx
    rw [tentWitness2D_def, sawtooth_eq_of_mem_Icc ⟨by linarith, by linarith⟩,
      sawtooth_eq_of_mem_Icc ⟨by linarith, h1⟩,
      min_eq_right ((min_le_right _ _).trans (le_min (by linarith) (by linarith))),
      min_eq_right (by linarith)]; ring,
   fun x hx ↦ by
    obtain ⟨h1, h2, _⟩ := (mem_fourTriangleW_iff x).mp hx
    rw [tentWitness2D_def, sawtooth_eq_of_mem_Icc ⟨h1, by linarith⟩,
      sawtooth_eq_of_mem_Icc ⟨by linarith, by linarith⟩,
      min_eq_left ((min_le_left _ _).trans (le_min h2 (by linarith))), min_eq_left (by linarith)]⟩

private lemma isUnitCubePeriodic_tentWitness2D : IsUnitCubePeriodic tentWitness2D :=
  isUnitCubePeriodic_iff.mpr fun k x ↦ by
    fin_cases k <;> simp [tentWitness2D, EuclideanSpace.single, Int.fract_add_one]

/-- `tentWitness2D` is globally `2`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_tentWitness2D : LipschitzWith 2 tentWitness2D := by
  have hlin (s c : ℝ) (j : Fin 2) (hc : |c| = 2) :
      LipschitzWith 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ s + c * x j) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, show (s + c * x j) - (s + c * y j) = c * (x - y) j by
        rw [PiLp.sub_apply]; ring, abs_mul, hc, NNReal.coe_ofNat, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j) zero_le_two
  obtain ⟨hS, hE, hN, hW⟩ := tentWitness2D_eq_on_triangles
  refine lipschitzWith_of_lipschitzOnWith_closedUnitCube_periodic
    ((convex_closedUnitCube 2).lipschitzOnWith_of_finite_closed_cover
      (fun K : fourTriangleTriangulation.simplices ↦ K.1.closedInterior)
      (fun K ↦ K.1.isClosed_closedInterior)
      (fun _ hx ↦ let ⟨K, hK, hxK⟩ :=
          mem_iUnion₂.mp (fourTriangleTriangulation.closedUnitCube_subset_iUnion_simplices hx)
        mem_iUnion.mpr ⟨⟨K, hK⟩, hxK⟩)
      fun ⟨K, hK⟩ ↦ LipschitzOnWith.mono (t := K.closedInterior) ?_ Set.inter_subset_right)
    isUnitCubePeriodic_tentWitness2D
  rcases mem_fourTriangleTriangulation_iff.mp hK with rfl | rfl | rfl | rfl
  · exact fun _ hx _ hy ↦ by
      rw [hS hx, hS hy]; simpa using (hlin 0 2 1 (by norm_num)).lipschitzOnWith hx hy
  · exact fun _ hx _ hy ↦ by rw [hE hx, hE hy]; simpa [sub_eq_add_neg] using
      (hlin 2 (-2) 0 (by norm_num)).lipschitzOnWith hx hy
  · exact fun _ hx _ hy ↦ by rw [hN hx, hN hy]; simpa [sub_eq_add_neg] using
      (hlin 2 (-2) 1 (by norm_num)).lipschitzOnWith hx hy
  · exact fun _ hx _ hy ↦ by
      rw [hW hx, hW hy]; simpa using (hlin 0 2 0 (by norm_num)).lipschitzOnWith hx hy

/-- `tentWitness2D` evaluates to `0` at the origin `(0, 0)`. -/
theorem tentWitness2D_zero : tentWitness2D 0 = 0 := by simp [tentWitness2D]

/-- `tentWitness2D` evaluates to `1` at the center `(1/2, 1/2)`. -/
theorem tentWitness2D_center : tentWitness2D (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 1 := by
  rw [tentWitness2D_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    sawtooth_eq_of_mem_Icc (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]; norm_num

/-- `2` is the sharp global Lipschitz constant of `tentWitness2D`. -/
theorem lipschitzWith_tentWitness2D_exact {L : ℝ≥0} (hL : LipschitzWith L tentWitness2D) :
    2 ≤ L := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  have hq : tentWitness2D q = 0 := by
    rw [tentWitness2D_def]; simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one,
      sawtooth_eq_of_mem_Icc (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1),
      sawtooth_eq_of_mem_Icc (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]; norm_num
  have h := hL.dist_le_mul p q
  have hdist : dist p q = 1 / 2 := by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [p, q]
  rw [tentWitness2D_center, hq, hdist, Real.dist_eq, sub_zero, abs_one] at h
  exact_mod_cast (by linarith : (2 : ℝ) ≤ L)

private lemma affine_mem_polyFunSubmodule (a b c : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ a + b * x 0 + c * x 1) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) ℓ :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <| by
        have hX (r : ℝ) (i : Fin 2) : (MvPolynomial.C r * MvPolynomial.X i).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X _).le)
        have hC : (MvPolynomial.C a : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_C]; omega
        exact ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le hC (hX b 0))) (hX c 1))).trans hℓ,
      fun _ ↦ by simp⟩

/-- `tentWitness2D` lies in `periodicScalarFESubmodule fourTriangleTriangulation ℓ` (`ℓ ≥ 1`). -/
theorem tentWitness2D_mem_periodicScalarFESubmodule {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    tentWitness2D ∈ periodicScalarFESubmodule fourTriangleTriangulation ℓ := by
  obtain ⟨hS, hE, hN, hW⟩ := tentWitness2D_eq_on_triangles
  refine ⟨lipschitzWith_tentWitness2D.continuous, isUnitCubePeriodic_tentWitness2D, fun K hK ↦ ?_⟩
  rcases mem_fourTriangleTriangulation_iff.mp hK with rfl | rfl | rfl | rfl
  · exact ⟨_, affine_mem_polyFunSubmodule 0 0 2 hℓ, fun _ hx ↦ by rw [hS hx]; ring⟩
  · exact ⟨_, affine_mem_polyFunSubmodule 2 (-2) 0 hℓ, fun _ hx ↦ by rw [hE hx]; ring⟩
  · exact ⟨_, affine_mem_polyFunSubmodule 2 0 (-2) hℓ, fun _ hx ↦ by rw [hN hx]; ring⟩
  · exact ⟨_, affine_mem_polyFunSubmodule 0 2 0 hℓ, fun _ hx ↦ by rw [hW hx]; ring⟩

/-- The unit-cube integral of `tentWitness2D` is exactly `1 / 3`. -/
theorem integral_tentWitness2D : ∫ x in openUnitCube 2, tentWitness2D x = 1 / 3 := by
  let eL := EuclideanSpace.equiv (Fin 2) ℝ; let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  let P : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  let g : ℝ × ℝ → ℝ := fun p ↦ 2 * min (min p.1 (1 - p.1)) (min p.2 (1 - p.2))
  have hpre : (e2 ∘ eL) ⁻¹' P = openUnitCube 2 := by
    ext x; simp [P, e2, eL, mem_openUnitCube_iff, Fin.forall_fin_two]
  have hg_cont : Continuous g := by fun_prop
  have hset : ∫ x in openUnitCube 2, tentWitness2D x = ∫ p in P, g p := by
    rw [← hpre, ← ((volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 2))).setIntegral_preimage_emb
        (e2.measurableEmbedding.comp eL.toHomeomorph.measurableEmbedding)]
    refine setIntegral_congr_fun (hpre ▸ (isOpen_openUnitCube 2).measurableSet) fun x hx ↦ ?_
    rw [hpre, mem_openUnitCube_iff] at hx
    change tentWitness2D x = 2 * min (min (x 0) (1 - x 0)) (min (x 1) (1 - x 1))
    rw [tentWitness2D_def, sawtooth_eq_of_mem_Icc ⟨(hx 0).1.le, (hx 0).2.le⟩,
      sawtooth_eq_of_mem_Icc ⟨(hx 1).1.le, (hx 1).2.le⟩]
  rw [hset, Measure.volume_eq_prod, setIntegral_prod g
    ((hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
  have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y in Set.Ioo (0 : ℝ) 1, g (x, y) = 2 * (x - x ^ 2) := fun x hx ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    let a : ℝ := min x (1 - x); have ha0 : 0 ≤ a := le_min hx.1.le (by linarith [hx.2])
    have ha_half : a ≤ 1 / 2 := (le_total x (1 / 2)).elim
      (fun h ↦ (min_le_left _ _).trans h) (fun h ↦ (min_le_right _ _).trans (by linarith))
    have hint (u v : ℝ) : IntervalIntegrable (fun y ↦ g (x, y)) volume u v :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
    have hI1 : ∫ y in (0 : ℝ)..a, g (x, y) = a ^ 2 := by
      rw [intervalIntegral.integral_congr (g := fun y ↦ 2 * y) fun y hy ↦ by
            rw [Set.uIcc_of_le ha0] at hy; simp only [g]; rw [min_eq_right
              (le_trans (min_le_left _ _) hy.2), min_eq_left (by linarith [hy.2, ha_half])],
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ y ^ 2)
          (f' := fun y : ℝ ↦ 2 * y) (fun y _ ↦ by simpa using hasDerivAt_pow 2 y)
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)]; ring
    have hI2 : ∫ y in a..(1 - a), g (x, y) = (1 - 2 * a) * (2 * a) := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 2 * a) fun y hy ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hy; simp only [g, a]
            rw [min_eq_left (le_min hy.1 (by linarith [hy.2]))],
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have hI3 : ∫ y in (1 - a)..1, g (x, y) = a ^ 2 := by
      have hsub : ∫ y in (0 : ℝ)..a, g (x, 1 - y) = ∫ y in (1 - a)..1, g (x, y) := by
        simpa only [sub_zero] using
          intervalIntegral.integral_comp_sub_left (a := 0) (b := a) (fun y ↦ g (x, y)) 1
      rw [← hsub, ← hI1]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [g, sub_sub_cancel, min_comm]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 - a)) (hint (1 - a) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a (1 - a)), hI1, hI2, hI3]
    rcases le_total x (1 - x) with h | h <;> simp only [a, min_eq_left, min_eq_right, h] <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2 - (2 / 3) * x ^ 3)
      (f' := fun x : ℝ ↦ 2 * (x - x ^ 2)) (fun x _ ↦ by
        convert (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)) using 1; ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * (x - x ^ 2)).intervalIntegrable _ _)]; norm_num

/-- Non-constant zero-mean periodic pressure finite element witness $\tilde{\psi} = \psi - 1/3$. -/
def tentWitnessZeroMean2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := tentWitness2D x - 1 / 3

theorem tentWitnessZeroMean2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    tentWitnessZeroMean2D x = tentWitness2D x - 1 / 3 := by rfl

/-- `tentWitnessZeroMean2D` lies in `periodicZeroMeanFESubmodule fourTriangleTriangulation ℓ`. -/
theorem tentWitnessZeroMean2D_mem_periodicZeroMeanFESubmodule {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    tentWitnessZeroMean2D ∈ periodicZeroMeanFESubmodule fourTriangleTriangulation ℓ := by
  have hm := sub_mean_mem_periodicZeroMeanFESubmodule
    (tentWitness2D_mem_periodicScalarFESubmodule hℓ)
  rwa [integral_tentWitness2D] at hm

/-- `tentWitnessZeroMean2D` is non-constant on `EuclideanSpace ℝ (Fin 2)`. -/
theorem tentWitnessZeroMean2D_nonconst :
    ∃ x y : EuclideanSpace ℝ (Fin 2), tentWitnessZeroMean2D x ≠ tentWitnessZeroMean2D y :=
  ⟨0, WithLp.toLp 2 ![1 / 2, 1 / 2], by
    rw [tentWitnessZeroMean2D_def, tentWitnessZeroMean2D_def, tentWitness2D_zero,
      tentWitness2D_center]; norm_num⟩

/-- Non-constant periodic vector finite element witness $u_h = (\psi, 0)$. -/
def tentVectorWitness2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  tentWitness2D x • EuclideanSpace.single (0 : Fin 2) 1

theorem tentVectorWitness2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    tentVectorWitness2D x = tentWitness2D x • EuclideanSpace.single (0 : Fin 2) 1 := by rfl

/-- `tentVectorWitness2D` lies in `periodicVectorFESubmodule fourTriangleTriangulation r`. -/
theorem tentVectorWitness2D_mem_periodicVectorFESubmodule {r : ℕ} (hr : 1 ≤ r) :
    tentVectorWitness2D ∈ periodicVectorFESubmodule fourTriangleTriangulation r := fun j ↦ by
  fin_cases j
  · simpa [tentVectorWitness2D, EuclideanSpace.single] using
      tentWitness2D_mem_periodicScalarFESubmodule hr
  · simpa [tentVectorWitness2D, EuclideanSpace.single] using
      const_mem_periodicScalarFESubmodule fourTriangleTriangulation r 0

/-- The spatial divergence of `tentVectorWitness2D` has zero integral over `openUnitCube 2`. -/
theorem integral_spatialDiv_tentVectorWitness2D :
    ∫ x in openUnitCube 2, PaperLib.Analysis.PDE.spatialDiv tentVectorWitness2D x = 0 :=
  have hu := tentVectorWitness2D_mem_periodicVectorFESubmodule (r := 1) le_rfl
  let ⟨_, hL⟩ := lipschitz_of_mem_periodicVectorFESubmodule hu
  integral_spatialDiv_unitCube_eq_zero_of_lipschitz hL
    (isUnitCubePeriodic_of_mem_periodicVectorFESubmodule hu)

/-- Essential supremum of `PaperLib.Analysis.PDE.spatialDiv tentVectorWitness2D` on unit cube. -/
theorem eLpNorm_spatialDiv_tentVectorWitness2D :
    eLpNorm (PaperLib.Analysis.PDE.spatialDiv tentVectorWitness2D) ⊤
      (volume.restrict (openUnitCube 2)) = 2 := by
  have hu := tentVectorWitness2D_mem_periodicVectorFESubmodule (r := 1) le_rfl
  refine le_antisymm ?_ ?_
  · have hL : ∀ j : Fin 2, LipschitzWith (![(2 : ℝ≥0), 0] j) (fun x ↦ tentVectorWitness2D x j) := by
      intro j; fin_cases j
      · simpa [tentVectorWitness2D, EuclideanSpace.single] using lipschitzWith_tentWitness2D
      · simp [tentVectorWitness2D, EuclideanSpace.single]
    simpa [Fin.sum_univ_two] using eLpNorm_spatialDiv_le hu hL
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_spatialDiv_of_mem_periodicVectorFESubmodule hu)]
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ openUnitCube 2 | x 0 < x 1 ∧ x 0 + x 1 < 1}
    have hU_open : IsOpen U := (isOpen_openUnitCube 2).inter <|
      (isOpen_lt p0.continuous p1.continuous).inter
        (isOpen_lt (p0.continuous.add p1.continuous) continuous_const)
    have hU_pos : 0 < (volume.restrict (openUnitCube 2)) U := by
      rw [Measure.restrict_apply hU_open.measurableSet,
        (Set.inter_eq_left (s := U) (t := openUnitCube 2)).mpr fun _ hx ↦ hx.1]
      exact hU_open.measure_pos volume ⟨WithLp.toLp 2 ![1 / 4, 1 / 2],
        ⟨mem_openUnitCube_iff.mpr fun j ↦ by fin_cases j <;> (simp; norm_num),
          by simp; norm_num, by simp; norm_num⟩⟩
    have hdiv_U : ∀ x ∈ U, PaperLib.Analysis.PDE.spatialDiv tentVectorWitness2D x = 2 :=
      fun x hx ↦ by
      have hnhds : tentWitness2D =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * p0 y :=
        Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy ↦
          tentWitness2D_eq_on_triangles.2.2.2 <|
            (mem_fourTriangleW_iff y).mpr
              ⟨(mem_openUnitCube_iff.mp hy.1 0).1.le, hy.2.1.le, hy.2.2.le⟩
      rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_two,
        show (fun y ↦ tentVectorWitness2D y 0) = tentWitness2D from
          funext fun y ↦ by simp [tentVectorWitness2D, EuclideanSpace.single],
        show (fun y ↦ tentVectorWitness2D y 1) = 0 from
          funext fun y ↦ by simp [tentVectorWitness2D, EuclideanSpace.single],
        PaperLib.Analysis.PDE.partialDeriv_zero, add_zero,
        PaperLib.Analysis.PDE.partialDeriv_congr_nhds (0 : Fin 2) hnhds,
        PaperLib.Analysis.PDE.partialDeriv_apply,
        (p0.hasFDerivAt.const_mul (2 : ℝ)).fderiv]; simp [p0, EuclideanSpace.single]
    by_contra hlt; push Not at hlt
    refine hU_pos.ne' (measure_mono_null (fun x hx ↦ ?_) (ae_le_eLpNormEssSup
      (f := PaperLib.Analysis.PDE.spatialDiv tentVectorWitness2D)
      (μ := volume.restrict (openUnitCube 2))))
    change ¬ ‖PaperLib.Analysis.PDE.spatialDiv tentVectorWitness2D x‖ₑ ≤ _
    rw [hdiv_U x hx, Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    exact not_le.mpr (by simpa using hlt)

end FourTriangleWitness
end PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin
