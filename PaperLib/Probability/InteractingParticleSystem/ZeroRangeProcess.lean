module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeBox
public import PaperLib.Probability.InteractingParticleSystem.ZeroRangeMeasure
public import PaperLib.Probability.LargeDeviations.HydrodynamicRateFunction

import Mathlib.MeasureTheory.Measure.Sum

/-!
# Zero-Range Process Dynamics, Cylinder Functions, Dirichlet Form, and Empirical Measure

This module develops the canonical interacting-particle-system infrastructure for the symmetric
nearest-neighbor zero-range process on $\mathbb{Z}^d$, under standard Lean axioms:

1. Configuration space $X = (\mathrm{Fin}\, d \to \mathbb{Z}) \to \mathbb{N}$, particle addition
   $\eta + 1_x$, and nearest-neighbor particle jump $\eta + 1_y - 1_x$.
2. Cylinder observables, linear-growth cylinder observables, equilibrium averages
   $\widetilde{\Psi}(\rho) = \mathbb{E}_{\nu_\rho}[\Psi]$, spatial translations $\tau_x \eta$,
   and macroscopic box averages $\bar{\eta}^{N\varepsilon}(x)$.
3. The Markov generator $L F(\eta)$ on cylinder functions (with finite-sum reduction), the
   bond and total Dirichlet forms $\mathfrak{d}_{x,y}(f)$ and $\mathfrak{d}(f)$, the locally
   finite empirical measure $\pi^N = N^{-d} \sum_x \eta(x) \delta_{x/N}$, and the martingale-problem
   characterization of the zero-range process.
-/

open Filter MeasureTheory TopologicalSpace PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory.ZeroRange

public section

/-! ### 1. Configuration Space and Elementary Particle Moves -/

/-- The particle configuration space $X = \mathbb{N}^{\mathbb{Z}^d}$ on the $d$-dimensional integer
lattice. -/
abbrev ZrpConfig (d : ℕ) : Type := (Fin d → ℤ) → ℕ

/-- Add one particle at site `x` to configuration `η` ($\eta + 1_x$). -/
@[expose] def addParticle {d : ℕ} (η : ZrpConfig d) (x : Fin d → ℤ) : ZrpConfig d :=
  Function.update η x (η x + 1)

theorem addParticle_def {d : ℕ} :
    addParticle (d := d) = fun η x ↦ Function.update η x (η x + 1) :=
  rfl

theorem addParticle_apply {d : ℕ} (η : ZrpConfig d) (x z : Fin d → ℤ) :
    addParticle η x z = if z = x then η x + 1 else η z := by
  simp [addParticle, Function.update]

@[simp]
theorem addParticle_apply_self {d : ℕ} (η : ZrpConfig d) (x : Fin d → ℤ) :
    addParticle η x x = η x + 1 := by
  simp [addParticle]

@[simp]
theorem addParticle_apply_ne {d : ℕ} (η : ZrpConfig d) {x z : Fin d → ℤ} (hzx : z ≠ x) :
    addParticle η x z = η z := by
  simp [addParticle, hzx]

/-- Move one particle from site `x` to site `y` ($\eta + 1_y - 1_x$), leaving `η` unchanged when
`η x = 0` or `x = y`. -/
@[expose] def jumpParticle {d : ℕ} (η : ZrpConfig d) (x y : Fin d → ℤ) : ZrpConfig d :=
  if 0 < η x ∧ x ≠ y then
    Function.update (Function.update η x (η x - 1)) y (η y + 1)
  else
    η

theorem jumpParticle_def {d : ℕ} :
    jumpParticle (d := d) = fun η x y ↦
      if 0 < η x ∧ x ≠ y then
        Function.update (Function.update η x (η x - 1)) y (η y + 1)
      else η :=
  rfl

@[simp]
theorem jumpParticle_self {d : ℕ} (η : ZrpConfig d) (x : Fin d → ℤ) :
    jumpParticle η x x = η := by
  simp [jumpParticle]

theorem jumpParticle_of_zero {d : ℕ} {η : ZrpConfig d} {x : Fin d → ℤ} (hx : η x = 0)
    (y : Fin d → ℤ) : jumpParticle η x y = η := by
  simp [jumpParticle, hx]

theorem jumpParticle_apply_ne {d : ℕ} (η : ZrpConfig d) {x y z : Fin d → ℤ}
    (hzx : z ≠ x) (hzy : z ≠ y) : jumpParticle η x y z = η z := by
  rw [jumpParticle_def]
  dsimp only
  split_ifs
  · simp [Function.update, hzx, hzy]
  · rfl

theorem jumpParticle_apply_src {d : ℕ} {η : ZrpConfig d} {x y : Fin d → ℤ}
    (hx : 0 < η x) (hxy : x ≠ y) : jumpParticle η x y x = η x - 1 := by
  simp [jumpParticle, hx, hxy, Function.update]

theorem jumpParticle_apply_dst {d : ℕ} {η : ZrpConfig d} {x y : Fin d → ℤ}
    (hx : 0 < η x) (hxy : x ≠ y) : jumpParticle η x y y = η y + 1 := by
  simp [jumpParticle, hx, hxy, Function.update]

/-! ### 2. Cylinder Functions, Equilibrium Averages, Shifts, and Block Averages -/

/-- A function `Ψ : ZrpConfig d → ℝ` is a cylinder function supported on a finite site set `A` if
it depends only on `(η x)` for `x ∈ A`. -/
@[expose] def IsCylinderFunction {d : ℕ} (A : Finset (Fin d → ℤ))
    (Ψ : ZrpConfig d → ℝ) : Prop :=
  ∀ η₁ η₂ : ZrpConfig d, (∀ x ∈ A, η₁ x = η₂ x) → Ψ η₁ = Ψ η₂

theorem isCylinderFunction_def {d : ℕ} (A : Finset (Fin d → ℤ)) (Ψ : ZrpConfig d → ℝ) :
    IsCylinderFunction A Ψ =
      (∀ η₁ η₂ : ZrpConfig d, (∀ x ∈ A, η₁ x = η₂ x) → Ψ η₁ = Ψ η₂) :=
  rfl

@[simp]
theorem isCylinderFunction_iff {d : ℕ} {A : Finset (Fin d → ℤ)} {Ψ : ZrpConfig d → ℝ} :
    IsCylinderFunction A Ψ ↔
      ∀ η₁ η₂ : ZrpConfig d, (∀ x ∈ A, η₁ x = η₂ x) → Ψ η₁ = Ψ η₂ :=
  Iff.rfl

theorem isCylinderFunction_const {d : ℕ} (A : Finset (Fin d → ℤ)) (c : ℝ) :
    IsCylinderFunction A (fun _ : ZrpConfig d ↦ c) :=
  fun _ _ _ ↦ rfl

theorem isCylinderFunction_eval {d : ℕ} (x : Fin d → ℤ) :
    IsCylinderFunction ({x} : Finset (Fin d → ℤ)) (fun η : ZrpConfig d ↦ (η x : ℝ)) := by
  intro η₁ η₂ h
  simp [h x (Finset.mem_singleton_self x)]

theorem isCylinderFunction_mono {d : ℕ} {A B : Finset (Fin d → ℤ)} (hAB : A ⊆ B)
    {Ψ : ZrpConfig d → ℝ} (hΨ : IsCylinderFunction A Ψ) : IsCylinderFunction B Ψ :=
  fun η₁ η₂ h ↦ hΨ η₁ η₂ fun x hx ↦ h x (hAB hx)

/-- A cylinder function `Ψ` supported on `A` has linear growth if `|Ψ η| ≤ C (1 + ∑ x ∈ A, η x)`
for some `C ≥ 0`. -/
@[expose] def IsLinearGrowthCylinder {d : ℕ} (A : Finset (Fin d → ℤ))
    (Ψ : ZrpConfig d → ℝ) : Prop :=
  IsCylinderFunction A Ψ ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ZrpConfig d, |Ψ η| ≤ C * (1 + ∑ x ∈ A, (η x : ℝ))

theorem isLinearGrowthCylinder_def {d : ℕ} (A : Finset (Fin d → ℤ)) (Ψ : ZrpConfig d → ℝ) :
    IsLinearGrowthCylinder A Ψ =
      (IsCylinderFunction A Ψ ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ZrpConfig d, |Ψ η| ≤ C * (1 + ∑ x ∈ A, (η x : ℝ))) :=
  rfl

@[simp]
theorem isLinearGrowthCylinder_iff {d : ℕ} {A : Finset (Fin d → ℤ)} {Ψ : ZrpConfig d → ℝ} :
    IsLinearGrowthCylinder A Ψ ↔
      IsCylinderFunction A Ψ ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ZrpConfig d, |Ψ η| ≤ C * (1 + ∑ x ∈ A, (η x : ℝ)) :=
  Iff.rfl

theorem isLinearGrowthCylinder_const {d : ℕ} (A : Finset (Fin d → ℤ)) (c : ℝ) :
    IsLinearGrowthCylinder A (fun _ : ZrpConfig d ↦ c) := by
  refine ⟨isCylinderFunction_const A c, |c|, abs_nonneg c, fun η ↦ ?_⟩
  have hsum : 0 ≤ ∑ x ∈ A, (η x : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  nlinarith [abs_nonneg c]

theorem isLinearGrowthCylinder_eval {d : ℕ} (x : Fin d → ℤ) :
    IsLinearGrowthCylinder ({x} : Finset (Fin d → ℤ)) (fun η : ZrpConfig d ↦ (η x : ℝ)) := by
  refine ⟨isCylinderFunction_eval x, 1, zero_le_one, fun η ↦ ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (η x)), Finset.sum_singleton, one_mul]
  linarith

/-- Equilibrium expectation $\widetilde{\Psi}(\rho) = \mathbb{E}_{\nu_\rho}[\Psi(\eta)]$ of an
observable $\Psi$ under the product invariant measure $\nu_\rho$. -/
@[expose] noncomputable def cylinderEquilibriumAvg (d : ℕ) (lam : ℕ → ℝ)
    (Ψ : ZrpConfig d → ℝ) (ρ : ℝ) : ℝ :=
  ∫ η, Ψ η ∂(productEquilibrium d lam ρ)

theorem cylinderEquilibriumAvg_def (d : ℕ) (lam : ℕ → ℝ) (Ψ : ZrpConfig d → ℝ) :
    cylinderEquilibriumAvg d lam Ψ = fun ρ ↦ ∫ η, Ψ η ∂(productEquilibrium d lam ρ) :=
  rfl

theorem cylinderEquilibriumAvg_apply (d : ℕ) (lam : ℕ → ℝ) (Ψ : ZrpConfig d → ℝ) (ρ : ℝ) :
    cylinderEquilibriumAvg d lam Ψ ρ = ∫ η, Ψ η ∂(productEquilibrium d lam ρ) :=
  rfl

theorem cylinderEquilibriumAvg_const (d : ℕ) {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (c ρ : ℝ) :
    cylinderEquilibriumAvg d lam (fun _ ↦ c) ρ = c := by
  have inst : IsProbabilityMeasure (productEquilibrium d lam ρ) :=
    isProbabilityMeasure_productEquilibrium d hpos hinf ρ
  rw [cylinderEquilibriumAvg_apply, integral_const]
  simp [measureReal_def, @measure_univ _ _ (productEquilibrium d lam ρ) inst]

/-- Spatial translation $\tau_x \eta(y) := \eta(y - x)$ on configurations. -/
@[expose] def shiftConfig {d : ℕ} (x : Fin d → ℤ) (η : ZrpConfig d) : ZrpConfig d :=
  fun y ↦ η (y - x)

theorem shiftConfig_def {d : ℕ} (x : Fin d → ℤ) (η : ZrpConfig d) :
    shiftConfig x η = fun y ↦ η (y - x) :=
  rfl

@[simp]
theorem shiftConfig_apply {d : ℕ} (x : Fin d → ℤ) (η : ZrpConfig d) (y : Fin d → ℤ) :
    shiftConfig x η y = η (y - x) :=
  rfl

@[simp]
theorem shiftConfig_zero {d : ℕ} (η : ZrpConfig d) : shiftConfig 0 η = η := by
  ext y; simp

/-- Translated observable $\tau_x \Psi(\eta) := \Psi(\tau_x \eta)$. -/
@[expose] def shiftObservable {d : ℕ} (x : Fin d → ℤ) (Ψ : ZrpConfig d → ℝ) : ZrpConfig d → ℝ :=
  fun η ↦ Ψ (shiftConfig x η)

theorem shiftObservable_def {d : ℕ} (x : Fin d → ℤ) (Ψ : ZrpConfig d → ℝ) :
    shiftObservable x Ψ = fun η ↦ Ψ (shiftConfig x η) :=
  rfl

@[simp]
theorem shiftObservable_apply {d : ℕ} (x : Fin d → ℤ) (Ψ : ZrpConfig d → ℝ) (η : ZrpConfig d) :
    shiftObservable x Ψ η = Ψ (shiftConfig x η) :=
  rfl

/-- Macroscopic box average $\bar{\eta}^{N\varepsilon}(x) = (2\lfloor N\varepsilon\rfloor + 1)^{-d}
\sum_{|y - x|_\infty \le \lfloor N\varepsilon\rfloor} \eta(y)$. -/
@[expose] noncomputable def blockAverage {d : ℕ} (N : ℕ) (ε : ℝ) (η : ZrpConfig d)
    (x : Fin d → ℤ) : ℝ :=
  let l := ⌊(N : ℝ) * ε⌋₊
  ((2 * (l : ℝ) + 1) ^ d)⁻¹ * ∑ y ∈ latticeBox d l, (η (x + y) : ℝ)

theorem blockAverage_def {d : ℕ} (N : ℕ) (ε : ℝ) (η : ZrpConfig d) (x : Fin d → ℤ) :
    blockAverage N ε η x =
      let l := ⌊(N : ℝ) * ε⌋₊
      ((2 * (l : ℝ) + 1) ^ d)⁻¹ * ∑ y ∈ latticeBox d l, (η (x + y) : ℝ) :=
  rfl

theorem blockAverage_nonneg {d : ℕ} (N : ℕ) (ε : ℝ) (η : ZrpConfig d) (x : Fin d → ℤ) :
    0 ≤ blockAverage N ε η x := by
  rw [blockAverage_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) d))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-! ### 3. Zero-Range Generator and Dirichlet Form -/

/-- The Markov generator
$LF(\eta) = \sum_{x \sim y} \lambda(\eta(x)) (F(\eta + 1_y - 1_x) - F(\eta))$
of the symmetric nearest-neighbor zero-range process on $\mathbb{Z}^d$. -/
@[expose] noncomputable def zrpGenerator {d : ℕ} (lam : ℕ → ℝ) (F : ZrpConfig d → ℝ)
    (η : ZrpConfig d) : ℝ :=
  ∑' x : Fin d → ℤ, ∑ y ∈ latticeNeighbors d x, lam (η x) * (F (jumpParticle η x y) - F η)

theorem zrpGenerator_def {d : ℕ} (lam : ℕ → ℝ) (F : ZrpConfig d → ℝ) :
    zrpGenerator (d := d) lam F = fun η ↦
      ∑' x : Fin d → ℤ, ∑ y ∈ latticeNeighbors d x,
        lam (η x) * (F (jumpParticle η x y) - F η) :=
  rfl

theorem zrpGenerator_apply {d : ℕ} (lam : ℕ → ℝ) (F : ZrpConfig d → ℝ) (η : ZrpConfig d) :
    zrpGenerator lam F η =
      ∑' x : Fin d → ℤ, ∑ y ∈ latticeNeighbors d x, lam (η x) * (F (jumpParticle η x y) - F η) :=
  rfl

@[simp]
theorem zrpGenerator_const {d : ℕ} (lam : ℕ → ℝ) (c : ℝ) :
    zrpGenerator (d := d) lam (fun _ ↦ c) = 0 := by
  ext η
  simp [zrpGenerator_apply]

/-- For any cylinder function `F` supported on a finite set `A`, `zrpGenerator lam F η` reduces
to a finite sum over `A` and its nearest-neighbor boundary. -/
theorem zrpGenerator_eq_sum_of_isCylinderFunction {d : ℕ} (lam : ℕ → ℝ)
    {A : Finset (Fin d → ℤ)} {F : ZrpConfig d → ℝ} (hF : IsCylinderFunction A F)
    (η : ZrpConfig d) :
    zrpGenerator lam F η =
      ∑ x ∈ A ∪ A.biUnion (latticeNeighbors d),
        ∑ y ∈ latticeNeighbors d x, lam (η x) * (F (jumpParticle η x y) - F η) := by
  rw [zrpGenerator_apply]
  refine tsum_eq_sum fun x hx ↦ ?_
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hxA : x ∉ A := fun h ↦ hx (Finset.mem_union_left _ h)
  have hyA : y ∉ A := by
    intro h
    apply hx
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, h, ?_⟩)
    exact latticeNeighbors_symm.mp hy
  have heq : F (jumpParticle η x y) = F η := by
    refine hF (jumpParticle η x y) η fun z hz ↦ ?_
    exact jumpParticle_apply_ne η (fun h ↦ hxA (h ▸ hz)) (fun h ↦ hyA (h ▸ hz))
  simp [heq]

/-- Nearest-neighbor bond contribution
$\mathfrak{d}_{x,y}(f) = \int \mathrm{ofReal}(\lambda(\eta(x))
(\sqrt{f(\eta + 1_y - 1_x)} - \sqrt{f(\eta)})^2)\,d\nu_\rho \in [0, \infty]$ to the Dirichlet
form. -/
@[expose] noncomputable def bondDirichletForm (d : ℕ) (lam : ℕ → ℝ) (ρ : ℝ)
    (x y : Fin d → ℤ) (f : ZrpConfig d → ℝ) : ℝ≥0∞ :=
  ∫⁻ η, ENNReal.ofReal
    (lam (η x) * (Real.sqrt (f (jumpParticle η x y)) - Real.sqrt (f η)) ^ 2)
    ∂(productEquilibrium d lam ρ)

theorem bondDirichletForm_def (d : ℕ) (lam : ℕ → ℝ) (ρ : ℝ) (x y : Fin d → ℤ)
    (f : ZrpConfig d → ℝ) :
    bondDirichletForm d lam ρ x y f =
      ∫⁻ η, ENNReal.ofReal
        (lam (η x) * (Real.sqrt (f (jumpParticle η x y)) - Real.sqrt (f η)) ^ 2)
        ∂(productEquilibrium d lam ρ) :=
  rfl

@[simp]
theorem bondDirichletForm_const (d : ℕ) (lam : ℕ → ℝ) (ρ : ℝ) (x y : Fin d → ℤ) (c : ℝ) :
    bondDirichletForm d lam ρ x y (fun _ ↦ c) = 0 := by
  simp [bondDirichletForm]

/-- Total Dirichlet form $\mathfrak{d}(f) = \sum_{x \sim y} \mathfrak{d}_{x,y}(f)$ of a density
$f$ with respect to the equilibrium measure $\nu_\rho$. -/
@[expose] noncomputable def zrpDirichletForm (d : ℕ) (lam : ℕ → ℝ) (ρ : ℝ)
    (f : ZrpConfig d → ℝ) : ℝ≥0∞ :=
  ∑' x : Fin d → ℤ, ∑ y ∈ latticeNeighbors d x, bondDirichletForm d lam ρ x y f

theorem zrpDirichletForm_def (d : ℕ) (lam : ℕ → ℝ) (ρ : ℝ) (f : ZrpConfig d → ℝ) :
    zrpDirichletForm d lam ρ f =
      ∑' x : Fin d → ℤ, ∑ y ∈ latticeNeighbors d x, bondDirichletForm d lam ρ x y f :=
  rfl

@[simp]
theorem zrpDirichletForm_const (d : ℕ) (lam : ℕ → ℝ) (ρ c : ℝ) :
    zrpDirichletForm d lam ρ (fun _ ↦ c) = 0 := by
  simp [zrpDirichletForm]

/-! ### 4. Hydrodynamic Empirical Measure and Zero-Range Process Specification -/

/-- Macroscopic embedding $x \mapsto x / N \in \mathbb{R}^d$ of a lattice site $x \in \mathbb{Z}^d$.
-/
@[expose] noncomputable def latticePointScaled (d N : ℕ) (x : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i : ℝ))

theorem latticePointScaled_def (d N : ℕ) (x : Fin d → ℤ) :
    latticePointScaled d N x =
      ((N : ℝ)⁻¹) • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i : ℝ)) :=
  rfl

@[simp]
theorem latticePointScaled_zero (d N : ℕ) :
    latticePointScaled d N 0 = 0 := by
  ext i
  simp [latticePointScaled_def]

/-- Underlying Borel measure $N^{-d} \sum_{x \in \mathbb{Z}^d} \eta(x) \delta_{x/N}$ of the
hydrodynamic empirical particle density. -/
@[expose] noncomputable def zrpEmpiricalMeasureRaw (d N : ℕ) (η : ZrpConfig d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum (fun x : Fin d → ℤ ↦
    ((η x : ℝ≥0∞) / ((N : ℝ≥0∞) ^ d)) • Measure.dirac (latticePointScaled d N x))

theorem zrpEmpiricalMeasureRaw_def (d N : ℕ) (η : ZrpConfig d) :
    zrpEmpiricalMeasureRaw d N η =
      Measure.sum (fun x : Fin d → ℤ ↦
        ((η x : ℝ≥0∞) / ((N : ℝ≥0∞) ^ d)) • Measure.dirac (latticePointScaled d N x)) :=
  rfl

private lemma latticePointScaled_mem_ball_imp_mem_latticeBox {d N : ℕ} (hN : 0 < N)
    (y : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℤ)
    (hx : latticePointScaled d N x ∈ Metric.ball y 1) :
    x ∈ latticeBox d ⌊(N : ℝ) * (‖y‖ + 1)⌋₊ := by
  rw [mem_latticeBox_iff_forall_abs]
  intro i
  have hnorm_lt : ‖latticePointScaled d N x‖ < ‖y‖ + 1 := by
    have hdist : dist (latticePointScaled d N x) y < 1 := Metric.mem_ball.mp hx
    calc
      ‖latticePointScaled d N x‖ = ‖(latticePointScaled d N x - y) + y‖ := by abel_nf
      _ ≤ ‖latticePointScaled d N x - y‖ + ‖y‖ := norm_add_le _ _
      _ = dist (latticePointScaled d N x) y + ‖y‖ := by rw [dist_eq_norm]
      _ < 1 + ‖y‖ := by linarith
      _ = ‖y‖ + 1 := add_comm _ _
  have hcoord : |(x i : ℝ)| ≤ (N : ℝ) * ‖latticePointScaled d N x‖ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpi : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ (x j : ℝ))‖ =
        (N : ℝ) * ‖latticePointScaled d N x‖ := by
      rw [latticePointScaled_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
        ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    have hle : |(x i : ℝ)| ≤
        ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ (x j : ℝ))‖ := by
      simpa using PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ (x j : ℝ))) i
    linarith
  have hlt : |(x i : ℝ)| < (N : ℝ) * (‖y‖ + 1) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact lt_of_le_of_lt hcoord (mul_lt_mul_of_pos_left hnorm_lt hN_pos)
  have hlt_floor : ((|x i| : ℤ) : ℝ) < (⌊(N : ℝ) * (‖y‖ + 1)⌋₊ : ℝ) + 1 := by
    rw [Int.cast_abs]
    exact hlt.trans (Nat.lt_floor_add_one _)
  have hlt_int : |x i| < (⌊(N : ℝ) * (‖y‖ + 1)⌋₊ : ℤ) + 1 := by
    exact_mod_cast hlt_floor
  omega

/-- For `N > 0`, the hydrodynamic empirical measure `zrpEmpiricalMeasureRaw d N η` is locally
finite on $\mathbb{R}^d$. -/
theorem isLocallyFiniteMeasure_zrpEmpiricalMeasureRaw (d N : ℕ) (hN : 0 < N) (η : ZrpConfig d) :
    IsLocallyFiniteMeasure (zrpEmpiricalMeasureRaw d N η) := by
  refine ⟨fun y ↦ ⟨Metric.ball y 1, Metric.ball_mem_nhds y zero_lt_one, ?_⟩⟩
  rw [zrpEmpiricalMeasureRaw_def, Measure.sum_apply _ measurableSet_ball]
  let B : Finset (Fin d → ℤ) := latticeBox d ⌊(N : ℝ) * (‖y‖ + 1)⌋₊
  have htsum_eq :
      (∑' x : Fin d → ℤ,
        (((η x : ℝ≥0∞) / ((N : ℝ≥0∞) ^ d)) • Measure.dirac (latticePointScaled d N x))
          (Metric.ball y 1)) =
      ∑ x ∈ B,
        (((η x : ℝ≥0∞) / ((N : ℝ≥0∞) ^ d)) • Measure.dirac (latticePointScaled d N x))
          (Metric.ball y 1) := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have hnot : latticePointScaled d N x ∉ Metric.ball y 1 :=
      fun hm ↦ hx (latticePointScaled_mem_ball_imp_mem_latticeBox hN y x hm)
    simp [Measure.dirac_apply' _ measurableSet_ball, hnot]
  rw [htsum_eq]
  refine ENNReal.sum_lt_top.mpr fun x _ ↦ ?_
  have hpow_ne : ((N : ℝ≥0∞) ^ d) ≠ 0 := by
    exact pow_ne_zero d (Nat.cast_ne_zero.mpr hN.ne')
  have hterm_lt : (η x : ℝ≥0∞) / ((N : ℝ≥0∞) ^ d) < ⊤ :=
    ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hpow_ne
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_ball]
  calc
    (η x : ℝ≥0∞) / (N : ℝ≥0∞) ^ d * (Metric.ball y 1).indicator 1 (latticePointScaled d N x)
        ≤ (η x : ℝ≥0∞) / (N : ℝ≥0∞) ^ d * 1 := by
          gcongr
          exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
    _ < ⊤ := by simpa using hterm_lt

/-- The hydrodynamic empirical measure $N^{-d} \sum_{x \in \mathbb{Z}^d} \eta(x) \delta_{x/N}$
as an element of `VagueMeasureSpace d`. -/
@[expose] noncomputable def zrpEmpiricalMeasure (d N : ℕ) (hN : 0 < N) (η : ZrpConfig d) :
    VagueMeasureSpace d :=
  ⟨zrpEmpiricalMeasureRaw d N η, isLocallyFiniteMeasure_zrpEmpiricalMeasureRaw d N hN η⟩

theorem zrpEmpiricalMeasure_def (d N : ℕ) (hN : 0 < N) (η : ZrpConfig d) :
    (zrpEmpiricalMeasure d N hN η : Measure (EuclideanSpace ℝ (Fin d))) =
      zrpEmpiricalMeasureRaw d N η :=
  rfl

@[simp]
theorem zrpEmpiricalMeasure_zero (d N : ℕ) (hN : 0 < N) :
    zrpEmpiricalMeasure d N hN (0 : ZrpConfig d) = 0 := by
  ext s _
  simp [zrpEmpiricalMeasure_def, zrpEmpiricalMeasureRaw_def]

/-- A càdlàg measure-valued process `πN : Ω → MeasureSkorokhodSpace d T` is the hydrodynamic
rescaling of a zero-range configuration process `η : ℝ≥0 → Ω → ZrpConfig d` if
$\pi^N_t(\omega) = N^{-d} \sum_{x \in \mathbb{Z}^d} \eta_{N^2 t}(x)(\omega)\,\delta_{x/N}$
for every $\omega \in \Omega$ and $t \in [0, T]$. -/
@[expose] def HasHydrodynamicRescaling {d : ℕ} {Ω : Type*} (N : ℕ) (hN : 0 < N) (T : ℝ≥0)
    (η : ℝ≥0 → Ω → ZrpConfig d) (πN : Ω → MeasureSkorokhodSpace d T) : Prop :=
  ∀ (ω : Ω) (t : Set.Icc (0 : ℝ) (T : ℝ)),
    πN ω t = zrpEmpiricalMeasure d N hN (η ⟨(N : ℝ) ^ 2 * (t : ℝ), by
      exact mul_nonneg (sq_nonneg _) t.2.1⟩ ω)

theorem hasHydrodynamicRescaling_def {d : ℕ} {Ω : Type*} (N : ℕ) (hN : 0 < N) (T : ℝ≥0)
    (η : ℝ≥0 → Ω → ZrpConfig d) (πN : Ω → MeasureSkorokhodSpace d T) :
    HasHydrodynamicRescaling N hN T η πN =
      (∀ (ω : Ω) (t : Set.Icc (0 : ℝ) (T : ℝ)),
        πN ω t = zrpEmpiricalMeasure d N hN (η ⟨(N : ℝ) ^ 2 * (t : ℝ), by
          exact mul_nonneg (sq_nonneg _) t.2.1⟩ ω)) :=
  rfl

@[simp]
theorem hasHydrodynamicRescaling_iff {d : ℕ} {Ω : Type*} {N : ℕ} {hN : 0 < N} {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ZrpConfig d} {πN : Ω → MeasureSkorokhodSpace d T} :
    HasHydrodynamicRescaling N hN T η πN ↔
      ∀ (ω : Ω) (t : Set.Icc (0 : ℝ) (T : ℝ)),
        πN ω t = zrpEmpiricalMeasure d N hN (η ⟨(N : ℝ) ^ 2 * (t : ℝ), by
          exact mul_nonneg (sq_nonneg _) t.2.1⟩ ω) :=
  Iff.rfl

/-- Stationary Markov martingale-problem characterization of a zero-range process
$(\eta_t)_{t \ge 0}$ with jump rate `lam` and invariant product measure
`productEquilibrium d lam γ`: `P` is a probability measure, `η` is `ℱ`-adapted with
coordinatewise right-continuous trajectories `t ↦ (η t ω x : ℝ)`, stationary with marginal law
`productEquilibrium d lam γ` at all times `t`, satisfies the Markov property with respect to `ℱ`,
and solves the martingale problem for `zrpGenerator lam` on bounded cylinder functions. -/
@[expose] def IsZeroRangeProcess {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (lam : ℕ → ℝ) (γ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (η : ℝ≥0 → Ω → ZrpConfig d) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ t : ℝ≥0, Measurable[ℱ t] (η t)) ∧
  (∀ (ω : Ω) (x : Fin d → ℤ), IsRightContinuous (fun t : ℝ≥0 ↦ (η t ω x : ℝ))) ∧
  (∀ t : ℝ≥0, Measure.map (η t) P = productEquilibrium d lam γ) ∧
  (∀ (s t : ℝ≥0) {F : ZrpConfig d → ℝ}, Measurable F → (∃ M : ℝ, ∀ ζ, |F ζ| ≤ M) →
    P[fun ω ↦ F (η (s + t) ω) | ℱ s] =ᵐ[P]
      P[fun ω ↦ F (η (s + t) ω) | MeasurableSpace.comap (η s) inferInstance]) ∧
  IsMartingaleProblemSolution (zrpGenerator (d := d) lam)
    {F : ZrpConfig d → ℝ | ∃ A, IsCylinderFunction A F ∧ ∃ M : ℝ, ∀ ζ, |F ζ| ≤ M} ℱ η P

theorem isZeroRangeProcess_def {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (lam : ℕ → ℝ) (γ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (η : ℝ≥0 → Ω → ZrpConfig d) (P : Measure Ω) :
    IsZeroRangeProcess lam γ ℱ η P =
      (IsProbabilityMeasure P ∧
      (∀ t : ℝ≥0, Measurable[ℱ t] (η t)) ∧
      (∀ (ω : Ω) (x : Fin d → ℤ), IsRightContinuous (fun t : ℝ≥0 ↦ (η t ω x : ℝ))) ∧
      (∀ t : ℝ≥0, Measure.map (η t) P = productEquilibrium d lam γ) ∧
      (∀ (s t : ℝ≥0) {F : ZrpConfig d → ℝ}, Measurable F → (∃ M : ℝ, ∀ ζ, |F ζ| ≤ M) →
        P[fun ω ↦ F (η (s + t) ω) | ℱ s] =ᵐ[P]
          P[fun ω ↦ F (η (s + t) ω) | MeasurableSpace.comap (η s) inferInstance]) ∧
      IsMartingaleProblemSolution (zrpGenerator (d := d) lam)
        {F : ZrpConfig d → ℝ | ∃ A, IsCylinderFunction A F ∧ ∃ M : ℝ, ∀ ζ, |F ζ| ≤ M} ℱ η P) :=
  rfl

@[simp]
theorem isZeroRangeProcess_iff {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {lam : ℕ → ℝ} {γ : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {η : ℝ≥0 → Ω → ZrpConfig d} {P : Measure Ω} :
    IsZeroRangeProcess lam γ ℱ η P ↔
      IsProbabilityMeasure P ∧
      (∀ t : ℝ≥0, Measurable[ℱ t] (η t)) ∧
      (∀ (ω : Ω) (x : Fin d → ℤ), IsRightContinuous (fun t : ℝ≥0 ↦ (η t ω x : ℝ))) ∧
      (∀ t : ℝ≥0, Measure.map (η t) P = productEquilibrium d lam γ) ∧
      (∀ (s t : ℝ≥0) {F : ZrpConfig d → ℝ}, Measurable F → (∃ M : ℝ, ∀ ζ, |F ζ| ≤ M) →
        P[fun ω ↦ F (η (s + t) ω) | ℱ s] =ᵐ[P]
          P[fun ω ↦ F (η (s + t) ω) | MeasurableSpace.comap (η s) inferInstance]) ∧
      IsMartingaleProblemSolution (zrpGenerator (d := d) lam)
        {F : ZrpConfig d → ℝ | ∃ A, IsCylinderFunction A F ∧ ∃ M : ℝ, ∀ ζ, |F ζ| ≤ M} ℱ η P :=
  Iff.rfl

/-! ### 5. Positive and Negative Witnesses -/

/-- Negative witness: the evaluation observable `η ↦ η 0` in dimension `1` is not a cylinder
function on the empty site set. -/
theorem not_isCylinderFunction_empty_eval :
    ¬ IsCylinderFunction (∅ : Finset (Fin 1 → ℤ))
      (fun η : ZrpConfig 1 ↦ (η 0 : ℝ)) := by
  intro h
  have heq := h 0 (fun _ ↦ 1) (by simp)
  simp at heq

/-- Positive witness: `zrpDirichletForm` vanishes on the constant density `1`. -/
theorem zrpDirichletForm_const_one (d : ℕ) (lam : ℕ → ℝ) (ρ : ℝ) :
    zrpDirichletForm d lam ρ (fun _ ↦ 1) = 0 :=
  zrpDirichletForm_const d lam ρ 1

private lemma zrpGenerator_dim_zero (lam : ℕ → ℝ) (F : ZrpConfig 0 → ℝ) (ζ : ZrpConfig 0) :
    zrpGenerator (d := 0) lam F ζ = 0 := by
  rw [zrpGenerator_apply]
  have hcard : ∀ x : Fin 0 → ℤ, (latticeNeighbors 0 x).card = 0 := fun x ↦ by
    simp [card_latticeNeighbors]
  simp only [Finset.card_eq_zero] at hcard
  simp [hcard]

private lemma productEquilibrium_zero_eq_dirac {d : ℕ} {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    productEquilibrium d lam 0 = Measure.dirac (0 : ZrpConfig d) := by
  have inst_s : IsProbabilityMeasure (singleSiteEquilibrium lam 0) :=
    isProbabilityMeasure_singleSiteEquilibrium hpos hinf 0
  have hsingle : singleSiteEquilibrium lam 0 = Measure.dirac (0 : ℕ) := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [singleSiteEquilibrium_singleton, singleSiteMass_apply, fugacity_zero hpos hinf,
      partitionFunction_zero, div_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp [partitionTerm_zero_of_pos lam hk, hk.ne']
  rw [productEquilibrium_def]
  dsimp only
  rw [hsingle]
  symm
  refine @Measure.eq_infinitePi _ _ _ (fun _ : Fin d → ℤ ↦ Measure.dirac (0 : ℕ))
    (fun _ ↦ inferInstance) _ fun s t _ ↦ ?_
  by_cases h0 : ∀ x ∈ s, (0 : ℕ) ∈ t x
  · have hmem : (0 : ZrpConfig d) ∈ Set.pi (↑s) t := fun x hx ↦ h0 x hx
    rw [Measure.dirac_apply_of_mem hmem]
    exact (Finset.prod_eq_one fun x hx ↦ Measure.dirac_apply_of_mem (h0 x hx)).symm
  · push Not at h0
    obtain ⟨x, hx, hxt⟩ := h0
    have hnot : (0 : ZrpConfig d) ∉ Set.pi (↑s) t := fun hm ↦ hxt (hm x hx)
    have hms : MeasurableSet (Set.pi (↑s) t) :=
      MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete
    have hx0 : (Measure.dirac (0 : ℕ)) (t x) = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hxt]
    rw [Measure.dirac_apply' _ hms, Set.indicator_of_notMem hnot,
      (Finset.prod_eq_zero (f := fun y ↦ (Measure.dirac (0 : ℕ)) (t y)) hx hx0).symm]

private lemma isZeroRangeProcess_const_zero_aux {d : ℕ} {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (h0 : lam 0 = 0)
    (T : ℝ≥0) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ZrpConfig d)))
      (η : ℝ≥0 → ZrpConfig d → ZrpConfig d)
      (P : Measure (ZrpConfig d)),
      IsZeroRangeProcess lam 0 ℱ η P ∧
      ∀ N (hN : 0 < N),
        HasHydrodynamicRescaling N hN T η
          (fun _ ↦ SkorokhodIcc.const (T := T) 0) := by
  let mΩ : MeasurableSpace (ZrpConfig d) := inferInstance
  let ℱ : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let η : ℝ≥0 → ZrpConfig d → ZrpConfig d := fun _ _ ↦ 0
  let P : Measure (ZrpConfig d) := productEquilibrium d lam 0
  have instP : IsProbabilityMeasure P := isProbabilityMeasure_productEquilibrium d hpos hinf 0
  have hP_dirac : P = Measure.dirac (0 : ZrpConfig d) := productEquilibrium_zero_eq_dirac hpos hinf
  refine ⟨ℱ, η, P, ⟨instP, fun _ ↦ measurable_const, fun _ _ ↦ ?_,
    fun _ ↦ ?_, fun s t F hF hb ↦ ?_, fun F hF ↦ ?_⟩, fun N hN _ _ ↦ ?_⟩
  · simp only [η, Pi.zero_apply, Nat.cast_zero]
    exact (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (0 : ℝ))).isRightContinuous
  · rw [Measure.map_const, measure_univ, one_smul]
    exact hP_dirac.symm
  · have hmeas_comap : StronglyMeasurable[MeasurableSpace.comap (η s) inferInstance]
        (fun ω ↦ F (η (s + t) ω)) := by
      have hconst : (fun ω ↦ F (η (s + t) ω)) = fun _ ↦ F 0 := rfl
      rw [hconst]
      exact stronglyMeasurable_const
    have hmeas_Fs : StronglyMeasurable[ℱ s] (fun ω ↦ F (η (s + t) ω)) := by
      have hconst : (fun ω ↦ F (η (s + t) ω)) = fun _ ↦ F 0 := rfl
      rw [hconst]
      exact stronglyMeasurable_const
    have hint : Integrable (fun ω ↦ F (η (s + t) ω)) P :=
      integrable_const (F 0)
    have hle : MeasurableSpace.comap (η s) inferInstance ≤ ℱ s :=
      (measurable_const : Measurable (η s)).comap_le.trans (ℱ.le s)
    have hcomap : P[fun ω ↦ F (η (s + t) ω) | MeasurableSpace.comap (η s) inferInstance] =
        fun ω ↦ F (η (s + t) ω) :=
      condExp_of_stronglyMeasurable hle hmeas_comap hint
    have hFs : P[fun ω ↦ F (η (s + t) ω) | ℱ s] = fun ω ↦ F (η (s + t) ω) :=
      condExp_of_stronglyMeasurable (ℱ.le s) hmeas_Fs hint
    exact EventuallyEq.of_eq (hFs.trans hcomap.symm)
  · have hL0 : zrpGenerator (d := d) lam F 0 = 0 := by
      rw [zrpGenerator_apply]
      simp [h0]
    refine ⟨fun _ ↦ Eventually.of_forall fun _ ↦ ?_, ?_⟩
    · simp only [η, hL0]
      exact intervalIntegrable_const
    · have hdyn : dynkinProcess (zrpGenerator (d := d) lam) η F = 0 := by
        ext t ω
        simp [dynkinProcess_apply, η, hL0]
      rw [hdyn]
      exact martingale_zero ℝ ℱ P
  · simp [η, SkorokhodIcc.const_apply, zrpEmpiricalMeasure_zero]

/-- Non-vacuity witness (general dimension `d : ℕ`, equilibrium density `γ = 0`): for every jump
rate satisfying `JumpRateSublinear` and `JumpRateSpectralGap`, the identically zero configuration
process jointly inhabits `IsZeroRangeProcess` and `HasHydrodynamicRescaling`. -/
theorem exists_isZeroRangeProcess_hasHydrodynamicRescaling_zero (d : ℕ) (T : ℝ≥0)
    {lam : ℕ → ℝ} (h1 : JumpRateSublinear lam) (h2 : JumpRateSpectralGap lam) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ZrpConfig d)))
      (η : ℝ≥0 → ZrpConfig d → ZrpConfig d)
      (P : Measure (ZrpConfig d)),
      IsZeroRangeProcess lam 0 ℱ η P ∧
      ∀ N (hN : 0 < N),
        HasHydrodynamicRescaling N hN T η
          (fun _ ↦ SkorokhodIcc.const (T := T) 0) :=
  isZeroRangeProcess_const_zero_aux (fun _ hk ↦ h1.pos hk) h2.tendsto_atTop h1.zero T

/-- Non-degenerate non-vacuity witness (`γ = 1 > 0`, `λ(k) = k`, `d = 0`): on the probability
space `(ZrpConfig 0, productEquilibrium 0 (Nat.cast) 1)` (whose single-site distribution is a
non-trivial `Poisson(1)` law), the stationary process `η t ω = ω` jointly inhabits
`IsZeroRangeProcess` and `HasHydrodynamicRescaling` with `γ = 1 > 0` under standard Lean axioms. -/
theorem exists_isZeroRangeProcess_hasHydrodynamicRescaling_pos (T : ℝ≥0) :
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ)
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ZrpConfig 0)))
      (η : ℝ≥0 → ZrpConfig 0 → ZrpConfig 0)
      (P : Measure (ZrpConfig 0)),
      JumpRateSublinear lam ∧ JumpRateSpectralGap lam ∧
      IsZeroRangeProcess lam 1 ℱ η P ∧
      ∀ N (hN : 0 < N),
        HasHydrodynamicRescaling N hN T η
          (fun ω ↦ SkorokhodIcc.const (T := T) (zrpEmpiricalMeasure 0 N hN ω)) := by
  intro lam
  let mΩ : MeasurableSpace (ZrpConfig 0) := inferInstance
  let ℱ : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let η : ℝ≥0 → ZrpConfig 0 → ZrpConfig 0 := fun _ ω ↦ ω
  let P : Measure (ZrpConfig 0) := productEquilibrium 0 lam 1
  have hpos : ∀ k : ℕ, 0 < k → 0 < lam k := fun _ hk ↦ Nat.cast_pos.mpr hk
  have hinf : Tendsto lam atTop atTop := tendsto_natCast_atTop_atTop
  have instP : IsProbabilityMeasure P := isProbabilityMeasure_productEquilibrium 0 hpos hinf 1
  refine ⟨ℱ, η, P, jumpRateSublinear_natCast, jumpRateSpectralGap_natCast,
    ⟨instP, fun _ ↦ measurable_id, fun ω x ↦ ?_,
      fun _ ↦ Measure.map_id, fun s t F hF hb ↦ ?_, fun F hF ↦ ?_⟩,
    fun N hN ω _ ↦ rfl⟩
  · change IsRightContinuous (fun _ : ℝ≥0 ↦ (ω x : ℝ))
    exact continuous_const.isRightContinuous
  · obtain ⟨M, hM⟩ := hb
    have hst_eq : (fun ω ↦ F (η (s + t) ω)) = fun ω ↦ F (η s ω) := rfl
    have hmeas_comap : StronglyMeasurable[MeasurableSpace.comap (η s) inferInstance]
        (fun ω ↦ F (η s ω)) :=
      (hF.comp (comap_measurable (η s))).stronglyMeasurable
    have hmeas_Fs : StronglyMeasurable[ℱ s] (fun ω ↦ F (η s ω)) :=
      hmeas_comap.mono (measurable_id : Measurable (η s)).comap_le
    have hint : Integrable (fun ω ↦ F (η s ω)) P :=
      Integrable.of_bound (hmeas_Fs.mono (ℱ.le s)).aestronglyMeasurable M
        (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hM (η s ω))
    have hle : MeasurableSpace.comap (η s) inferInstance ≤ ℱ s :=
      (measurable_id : Measurable (η s)).comap_le.trans (ℱ.le s)
    have hcomap : P[fun ω ↦ F (η s ω) | MeasurableSpace.comap (η s) inferInstance] =
        fun ω ↦ F (η s ω) :=
      condExp_of_stronglyMeasurable hle hmeas_comap hint
    have hFs : P[fun ω ↦ F (η s ω) | ℱ s] = fun ω ↦ F (η s ω) :=
      condExp_of_stronglyMeasurable (ℱ.le s) hmeas_Fs hint
    rw [hst_eq]
    exact EventuallyEq.of_eq (hFs.trans hcomap.symm)
  · refine ⟨fun _ ↦ Eventually.of_forall fun ω ↦ ?_, ?_⟩
    · simp only [η, zrpGenerator_dim_zero]
      exact intervalIntegrable_const
    · have hdyn : dynkinProcess (zrpGenerator (d := 0) lam) η F = 0 := by
        ext t ω
        simp [dynkinProcess_apply, η, zrpGenerator_dim_zero]
      rw [hdyn]
      exact martingale_zero ℝ ℱ P

end

end ProbabilityTheory.ZeroRange
