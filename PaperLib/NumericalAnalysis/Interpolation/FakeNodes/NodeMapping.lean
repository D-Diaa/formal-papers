module

public import PaperLib.NumericalAnalysis.Interpolation.FakeNodes.SeparableBasis

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Node-Mapped (Fake Nodes) Interpolation and Gibbs Elimination

Pointwise interpolation relations on subsets, node-mapped (Fake Nodes) pullback operators
$(\mathcal{R}^S P)(x) = P(S(x))$, fiber-constancy characterization of mapped interpolation
existence, superset determinant unisolvency and cardinal nodal reproduction, global modulus and
Lipschitz Gibbs-elimination error bounds via smooth mapped extensions, and concrete piecewise-shift
Gibbs-elimination and fiber-collision witnesses.

## Main declarations

- **Pointwise interpolation & node-mapped operator**:
  `PaperLib.NumericalAnalysis.IsInterpolantOn`,
  `PaperLib.NumericalAnalysis.IsInterpolantOn.refl`,
  `PaperLib.NumericalAnalysis.IsInterpolantOn.symm`,
  `PaperLib.NumericalAnalysis.IsInterpolantOn.trans`,
  `PaperLib.NumericalAnalysis.IsInterpolantOn.mono`,
  `PaperLib.NumericalAnalysis.isInterpolantOn_range_iff`,
  `PaperLib.NumericalAnalysis.mappedInterpolant`,
  `PaperLib.NumericalAnalysis.isInterpolantOn_mappedInterpolant_iff`,
  `PaperLib.NumericalAnalysis.isInterpolantOn_mappedInterpolant_of_eq`.
- **Superset Fake Nodes unisolvency & fiber compatibility**:
  `PaperLib.NumericalAnalysis.det_transpose_evalMatrix`,
  `PaperLib.NumericalAnalysis.exists_mappedInterpolant_iff_fiber_const`,
  `PaperLib.NumericalAnalysis.exists_mappedInterpolant_of_injOn`,
  `PaperLib.NumericalAnalysis.existsUnique_linearInterpolant_values_of_det_ne_zero`,
  `PaperLib.NumericalAnalysis.existsUnique_superset_mappedInterpolant_of_det_ne_zero`,
  `PaperLib.NumericalAnalysis.isInterpolantOn_mappedInterpolant_gridInterpolant`.
- **Gibbs elimination by smooth mapped extensions**:
  `PaperLib.NumericalAnalysis.mappedInterpolant_error_globalModulus_inf`,
  `PaperLib.NumericalAnalysis.mappedInterpolant_error_globalModulus_nonneg_inf`,
  `PaperLib.NumericalAnalysis.mappedInterpolant_error_lipschitz_nonneg_inf`,
  `PaperLib.NumericalAnalysis.mappedInterpolant_tensorCubeHatBasis_error_lipschitz`,
  `PaperLib.NumericalAnalysis.mappedInterpolant_eq_of_zero_lipschitz`.
- **Piecewise-shift Gibbs elimination & collision witnesses**:
  `PaperLib.NumericalAnalysis.stepShift1D`, `PaperLib.NumericalAnalysis.stepRamp1D`,
  `PaperLib.NumericalAnalysis.stepShift1D_mem_boxDomain`,
  `PaperLib.NumericalAnalysis.stepRamp1D_stepShift1D`,
  `PaperLib.NumericalAnalysis.isInterpolantOn_mappedInterpolant_stepRamp1D`,
  `PaperLib.NumericalAnalysis.abs_stepRamp1D_sub_le`,
  `PaperLib.NumericalAnalysis.stepRamp1D_lipschitz_on_boxDomain`,
  `PaperLib.NumericalAnalysis.mappedInterpolant_stepRamp1D_error_le`,
  `PaperLib.NumericalAnalysis.mappedInterpolant_stepRamp1D_eq_unitStepHalf`,
  `PaperLib.NumericalAnalysis.collidingShift1D`,
  `PaperLib.NumericalAnalysis.not_exists_mappedInterpolant_collidingShift1D`.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### Section 1: Pointwise Interpolation Relation and Node-Mapped Operator -/

section NodeMappingDefs

/-- Pointwise interpolation relation: `g` interpolates `f` on `X ⊆ E` if `g x = f x` for every
`x ∈ X`. -/
def IsInterpolantOn {E : Type*} (g f : E → ℝ) (X : Set E) : Prop :=
  ∀ x ∈ X, g x = f x

lemma isInterpolantOn_def {E : Type*} (g f : E → ℝ) (X : Set E) :
    IsInterpolantOn g f X = (∀ x ∈ X, g x = f x) := by rfl

@[grind =]
lemma isInterpolantOn_iff {E : Type*} {g f : E → ℝ} {X : Set E} :
    IsInterpolantOn g f X ↔ ∀ x ∈ X, g x = f x := Iff.rfl

/-- Reflexivity of pointwise interpolation on `X`. -/
theorem IsInterpolantOn.refl {E : Type*} (f : E → ℝ) (X : Set E) :
    IsInterpolantOn f f X :=
  fun _ _ ↦ rfl

/-- Symmetry of pointwise interpolation on `X`. -/
theorem IsInterpolantOn.symm {E : Type*} {g f : E → ℝ} {X : Set E}
    (h : IsInterpolantOn g f X) :
    IsInterpolantOn f g X :=
  fun x hx ↦ (h x hx).symm

/-- Transitivity of pointwise interpolation on `X`. -/
theorem IsInterpolantOn.trans {E : Type*} {h g f : E → ℝ} {X : Set E}
    (h₁ : IsInterpolantOn h g X) (h₂ : IsInterpolantOn g f X) :
    IsInterpolantOn h f X :=
  fun x hx ↦ (h₁ x hx).trans (h₂ x hx)

/-- Monotonicity of pointwise interpolation under subset inclusion `X₁ ⊆ X₂`. -/
theorem IsInterpolantOn.mono {E : Type*} {g f : E → ℝ} {X₁ X₂ : Set E}
    (h : IsInterpolantOn g f X₂) (hX : X₁ ⊆ X₂) :
    IsInterpolantOn g f X₁ :=
  fun x hx ↦ h x (hX hx)

/-- `g` interpolates `f` on the range of an indexed node family `nodes : ι → E` if and only if
`g (nodes i) = f (nodes i)` for every index `i : ι`. -/
theorem isInterpolantOn_range_iff {ι E : Type*} {g f : E → ℝ} {nodes : ι → E} :
    IsInterpolantOn g f (Set.range nodes) ↔ ∀ i, g (nodes i) = f (nodes i) := by
  rw [isInterpolantOn_def]
  exact Set.forall_mem_range

/-- Node-mapped (Fake Nodes) pullback operator $(\mathcal{R}^S P)(x) = P(S(x))$ along a spatial
node-mapping function `S : E → E'`. -/
def mappedInterpolant {E E' : Type*} (P : E' → ℝ) (S : E → E') : E → ℝ :=
  P ∘ S

lemma mappedInterpolant_def {E E' : Type*} (P : E' → ℝ) (S : E → E') :
    mappedInterpolant P S = P ∘ S := by rfl

@[simp, grind =]
lemma mappedInterpolant_apply {E E' : Type*} (P : E' → ℝ) (S : E → E') (x : E) :
    mappedInterpolant P S x = P (S x) := by rfl

/-- `mappedInterpolant P S` interpolates `f` on `X` if and only if `P (S x) = f x` for every
`x ∈ X`. -/
theorem isInterpolantOn_mappedInterpolant_iff {E E' : Type*} {P : E' → ℝ} {S : E → E'}
    {f : E → ℝ} {X : Set E} :
    IsInterpolantOn (mappedInterpolant P S) f X ↔ ∀ x ∈ X, P (S x) = f x :=
  Iff.rfl

/-- If `P` interpolates an auxiliary function `g` on `Y ⊆ E'`, `S` maps `X` into `Y`, and
`g (S x) = f x` for every `x ∈ X`, then `mappedInterpolant P S` interpolates `f` on `X`. -/
theorem isInterpolantOn_mappedInterpolant_of_eq {E E' : Type*} {P g : E' → ℝ} {S : E → E'}
    {f : E → ℝ} {X : Set E} {Y : Set E'} (hP : IsInterpolantOn P g Y)
    (hS : ∀ x ∈ X, S x ∈ Y) (hg : ∀ x ∈ X, g (S x) = f x) :
    IsInterpolantOn (mappedInterpolant P S) f X :=
  fun x hx ↦ (hP (S x) (hS x hx)).trans (hg x hx)

end NodeMappingDefs

/-! ### Section 2: Superset Fake Nodes Unisolvency, Nodal Reproduction, and Fiber Compatibility -/

section MappedUnisolvency

/-- The determinant of the basis-by-node collocation matrix $[b_i(\mathrm{nodes}_j)]_{i, j}$ equals
the determinant of `evalMatrix b nodes` ($[b_j(\mathrm{nodes}_i)]_{i, j}$). -/
theorem det_transpose_evalMatrix {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → E → ℝ) (nodes : ι → E) :
    (Matrix.of fun i j ↦ b i (nodes j)).det = (evalMatrix b nodes).det := by
  have htr : (Matrix.of fun i j ↦ b i (nodes j)) = (evalMatrix b nodes).transpose := by
    ext i j
    simp [evalMatrix_apply]
  rw [htr, Matrix.det_transpose]

/-- Fiber-compatibility characterization: there exists an auxiliary function `P : E' → ℝ` whose
pullback `mappedInterpolant P S` interpolates `f` on `X` if and only if `f` is constant along every
`S`-fiber within `X`. -/
theorem exists_mappedInterpolant_iff_fiber_const {E E' : Type*} (f : E → ℝ) (S : E → E')
    (X : Set E) :
    (∃ P : E' → ℝ, IsInterpolantOn (mappedInterpolant P S) f X) ↔
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, S x₁ = S x₂ → f x₁ = f x₂ := by
  constructor
  · rintro ⟨P, hP⟩ x₁ hx₁ x₂ hx₂ hS
    calc
      f x₁ = P (S x₁) := (hP x₁ hx₁).symm
      _ = P (S x₂) := congrArg P hS
      _ = f x₂ := hP x₂ hx₂
  · intro hfiber
    classical
    refine ⟨fun u ↦ if h : ∃ x ∈ X, S x = u then f h.choose else 0, fun x hx ↦ ?_⟩
    rw [mappedInterpolant_apply]
    have hex : ∃ z ∈ X, S z = S x := ⟨x, hx, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hfiber hex.choose hex.choose_spec.1 x hx hex.choose_spec.2

/-- Whenever `S` is injective on `X`, every target function `f : E → ℝ` admits a mapped
interpolant `mappedInterpolant P S` on `X`. -/
theorem exists_mappedInterpolant_of_injOn {E E' : Type*} (f : E → ℝ) {S : E → E'} {X : Set E}
    (hinj : Set.InjOn S X) :
    ∃ P : E' → ℝ, IsInterpolantOn (mappedInterpolant P S) f X :=
  (exists_mappedInterpolant_iff_fiber_const f S X).mpr fun _ hx₁ _ hx₂ hS ↦
    congrArg f (hinj hx₁ hx₂ hS)

/-- Value-prescribed determinant unisolvency: if `(evalMatrix b xS).det ≠ 0`, then for every
target value vector `y : κ → ℝ` there exists a unique coefficient vector `c : κ → ℝ` such that
`linearInterpolant c b` takes value `y l` at `xS l` for every `l : κ`. -/
theorem existsUnique_linearInterpolant_values_of_det_ne_zero {κ E' : Type*} [Fintype κ]
    [DecidableEq κ] {b : κ → E' → ℝ} {xS : κ → E'} (hdet : (evalMatrix b xS).det ≠ 0)
    (y : κ → ℝ) :
    ∃! c : κ → ℝ, ∀ l, linearInterpolant c b (xS l) = y l := by
  let A : Matrix κ κ ℝ := evalMatrix b xS
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨Matrix.mulVec A⁻¹ y, ?_, ?_⟩
  · intro l
    rw [← evalMatrix_mulVec]
    have hmul : Matrix.mulVec A (Matrix.mulVec A⁻¹ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    exact congr_fun hmul l
  · intro c hc
    have hAc : Matrix.mulVec A c = y := by
      ext l
      rw [evalMatrix_mulVec]
      exact hc l
    calc
      c = Matrix.mulVec (1 : Matrix κ κ ℝ) c := (Matrix.one_mulVec c).symm
      _ = Matrix.mulVec (A⁻¹ * A) c := by rw [Matrix.nonsing_inv_mul A hunit]
      _ = Matrix.mulVec A⁻¹ (Matrix.mulVec A c) := (Matrix.mulVec_mulVec c A⁻¹ A).symm
      _ = Matrix.mulVec A⁻¹ y := by rw [hAc]

/-- Superset Fake Nodes unisolvency and nodal reproduction: when an extended node family
`xS : κ → E'` embeds the mapped sample nodes `S (x i)` via `xS (emb i) = S (x i)`, the extended
sample vector `y : κ → ℝ` satisfies `y (emb i) = f (x i)`, and `(evalMatrix b xS).det ≠ 0`, there
exists a unique coefficient vector `c : κ → ℝ` matching `y` at all extended nodes `xS` whose
pullback `mappedInterpolant (linearInterpolant c b) S` interpolates `f` on `Set.range x`. -/
theorem existsUnique_superset_mappedInterpolant_of_det_ne_zero {ι κ E E' : Type*} [Fintype κ]
    [DecidableEq κ] (f : E → ℝ) (x : ι → E) (S : E → E') {b : κ → E' → ℝ} {xS : κ → E'}
    (hdet : (evalMatrix b xS).det ≠ 0) (emb : ι → κ) (hxS : ∀ i, xS (emb i) = S (x i))
    (y : κ → ℝ) (hy : ∀ i, y (emb i) = f (x i)) :
    ∃! c : κ → ℝ, (∀ l, linearInterpolant c b (xS l) = y l) ∧
      IsInterpolantOn (mappedInterpolant (linearInterpolant c b) S) f (Set.range x) := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_linearInterpolant_values_of_det_ne_zero hdet y
  refine ⟨c, ⟨hc, isInterpolantOn_range_iff.mpr fun i ↦ ?_⟩, fun c' hc' ↦ huniq c' hc'.1⟩
  rw [mappedInterpolant_apply, ← hxS i, hc (emb i), hy i]

/-- Cardinal superset Fake Nodes nodal reproduction: if `B : κ → E' → ℝ` is cardinal on extended
nodes `xS : κ → E'`, `xS (emb i) = S (x i)`, and an extended signal `g : E' → ℝ` agrees with `f`
at the mapped nodes via `g (xS (emb i)) = f (x i)`, then
`mappedInterpolant (gridInterpolant g xS B) S` interpolates `f` on `Set.range x`. -/
theorem isInterpolantOn_mappedInterpolant_gridInterpolant {ι κ E E' : Type*} [Fintype κ]
    [DecidableEq κ] {B : κ → E' → ℝ} {xS : κ → E'} (hcard : IsCardinalGridBasis B xS)
    (f : E → ℝ) (g : E' → ℝ) (x : ι → E) (S : E → E') (emb : ι → κ)
    (hxS : ∀ i, xS (emb i) = S (x i)) (hg : ∀ i, g (xS (emb i)) = f (x i)) :
    IsInterpolantOn (mappedInterpolant (gridInterpolant g xS B) S) f (Set.range x) := by
  refine isInterpolantOn_range_iff.mpr fun i ↦ ?_
  rw [mappedInterpolant_apply, ← hxS i, gridInterpolant_node_of_cardinal hcard g (emb i), hg i]

end MappedUnisolvency

/-! ### Section 3: Gibbs Elimination by Smooth Mapped Extensions -/

section GibbsElimination

/-- Lebesgue-weighted global modulus error bound for mapped grid interpolation: if `S` maps `Ω`
into `ΩS ⊆ ℝ^d` and `f` factors on `Ω` through `g : ℝ^d → ℝ` admitting a global $\ell^\infty$
modulus `ωg` on `ΩS`, then for any normalized, $\ell^\infty$-compactly supported basis `B` of
radius `α > 0` around nodes `xS` in `ΩS`,
`|mappedInterpolant (gridInterpolant g xS B) S x - f x| ≤ lebesgueSumAt B (S x) * ωg α` on `Ω`. -/
theorem mappedInterpolant_error_globalModulus_inf {ι E : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {xS : ι → Fin d → ℝ} {Ω : Set E} {ΩS : Set (Fin d → ℝ)}
    {α : ℝ} {f : E → ℝ} {g : (Fin d → ℝ) → ℝ} {S : E → Fin d → ℝ} {ωg : ℝ → ℝ}
    (hS : ∀ x ∈ Ω, S x ∈ ΩS) (hg : ∀ x ∈ Ω, g (S x) = f x)
    (hnorm : IsNormalizedBasisOn B ΩS) (hsupp : HasCompactSupportInfOn B xS α)
    (hxS : ∀ i, xS i ∈ ΩS) (hmod : HasGlobalModulusOn g ΩS ωg) :
    ∀ x ∈ Ω,
      |mappedInterpolant (gridInterpolant g xS B) S x - f x| ≤ lebesgueSumAt B (S x) * ωg α := by
  intro x hx
  rw [mappedInterpolant_apply, ← hg x hx]
  exact gridInterpolant_error_globalModulus_inf hnorm hsupp hxS (hS x hx) hmod

/-- Nonnegative-basis global modulus Gibbs-elimination bound: if `S` maps `Ω` into `ΩS ⊆ ℝ^d`,
`g (S x) = f x` on `Ω`, `B` is normalized, nonnegative on `ΩS`, and compactly supported of
$\ell^\infty$-radius `α > 0` around nodes `xS` in `ΩS`, and `g` admits global modulus `ωg` on `ΩS`,
then `|mappedInterpolant (gridInterpolant g xS B) S x - f x| ≤ ωg α` for all `x ∈ Ω`. -/
theorem mappedInterpolant_error_globalModulus_nonneg_inf {ι E : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {xS : ι → Fin d → ℝ} {Ω : Set E} {ΩS : Set (Fin d → ℝ)}
    {α : ℝ} {f : E → ℝ} {g : (Fin d → ℝ) → ℝ} {S : E → Fin d → ℝ} {ωg : ℝ → ℝ}
    (hS : ∀ x ∈ Ω, S x ∈ ΩS) (hg : ∀ x ∈ Ω, g (S x) = f x)
    (hnorm : IsNormalizedBasisOn B ΩS) (hsupp : HasCompactSupportInfOn B xS α)
    (hxS : ∀ i, xS i ∈ ΩS) (hnonneg : ∀ u ∈ ΩS, ∀ i, 0 ≤ B i u)
    (hmod : HasGlobalModulusOn g ΩS ωg) :
    ∀ x ∈ Ω, |mappedInterpolant (gridInterpolant g xS B) S x - f x| ≤ ωg α := by
  intro x hx
  rw [mappedInterpolant_apply, ← hg x hx]
  exact gridInterpolant_error_globalModulus_nonneg_inf hnorm hsupp hxS (hS x hx)
    (hnonneg (S x) (hS x hx)) hmod

/-- Lipschitz Gibbs-elimination bound: when a potentially discontinuous function `f` on `Ω` factors
as `f x = g (S x)` through a `K`-Lipschitz extension `g` on `ΩS ⊆ ℝ^d` (`0 ≤ K`), the mapped grid
interpolation error on `Ω` is uniformly bounded by `K * α`, completely eliminating jump plateaus. -/
theorem mappedInterpolant_error_lipschitz_nonneg_inf {ι E : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {xS : ι → Fin d → ℝ} {Ω : Set E} {ΩS : Set (Fin d → ℝ)}
    {α K : ℝ} {f : E → ℝ} {g : (Fin d → ℝ) → ℝ} {S : E → Fin d → ℝ}
    (hS : ∀ x ∈ Ω, S x ∈ ΩS) (hg : ∀ x ∈ Ω, g (S x) = f x)
    (hnorm : IsNormalizedBasisOn B ΩS) (hsupp : HasCompactSupportInfOn B xS α)
    (hxS : ∀ i, xS i ∈ ΩS) (hnonneg : ∀ u ∈ ΩS, ∀ i, 0 ≤ B i u)
    (hK : 0 ≤ K) (hlip : ∀ u ∈ ΩS, ∀ v ∈ ΩS, |g u - g v| ≤ K * ‖u - v‖) :
    ∀ x ∈ Ω, |mappedInterpolant (gridInterpolant g xS B) S x - f x| ≤ K * α :=
  mappedInterpolant_error_globalModulus_nonneg_inf hS hg hnorm hsupp hxS hnonneg
    (hasGlobalModulusOn_of_lipschitz hK hlip)

/-- Specialization of `mappedInterpolant_error_lipschitz_nonneg_inf` to the multilinear
`tensorCubeHatBasis` on an extended hypercube `[a, b]^d` (`a < b`, `2 ≤ n`), yielding uniform
$O(1/(n - 1))$ convergence `≤ K * ((b - a) / (n - 1))` across discontinuities of `f`. -/
theorem mappedInterpolant_tensorCubeHatBasis_error_lipschitz {E : Type*} {d : ℕ} {a b : ℝ}
    {n : ℕ} {K : ℝ} {Ω : Set E} {f : E → ℝ} {g : (Fin d → ℝ) → ℝ} {S : E → Fin d → ℝ}
    (hab : a < b) (hn : 2 ≤ n) (hK : 0 ≤ K)
    (hS : ∀ x ∈ Ω, S x ∈ boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b))
    (hg : ∀ x ∈ Ω, g (S x) = f x)
    (hlip : ∀ u ∈ boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b),
      ∀ v ∈ boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b), |g u - g v| ≤ K * ‖u - v‖) :
    ∀ x ∈ Ω,
      |mappedInterpolant
          (gridInterpolant g (boxGridPoint (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n))
            (tensorCubeHatBasis a b n))
          S x - f x| ≤
        K * ((b - a) / ((n - 1 : ℕ) : ℝ)) :=
  mappedInterpolant_error_lipschitz_nonneg_inf hS hg
    (isNormalizedBasisOn_tensorCubeHatBasis hab hn)
    (hasCompactSupportInfOn_tensorCubeHatBasis hab hn)
    (fun idx ↦ boxGridPoint_mem_boxDomain (fun _ ↦ hab.le) (fun _ ↦ hn) idx)
    (fun u _ idx ↦ tensorCubeHatBasis_nonneg a b n idx u) hK hlip

/-- Exact reproduction on `Ω` when `f` factors through a `0`-Lipschitz (constant on `ΩS`) mapped
extension `g`. -/
theorem mappedInterpolant_eq_of_zero_lipschitz {ι E : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {xS : ι → Fin d → ℝ} {Ω : Set E} {ΩS : Set (Fin d → ℝ)}
    {α : ℝ} {f : E → ℝ} {g : (Fin d → ℝ) → ℝ} {S : E → Fin d → ℝ}
    (hS : ∀ x ∈ Ω, S x ∈ ΩS) (hg : ∀ x ∈ Ω, g (S x) = f x)
    (hnorm : IsNormalizedBasisOn B ΩS) (hsupp : HasCompactSupportInfOn B xS α)
    (hxS : ∀ i, xS i ∈ ΩS) (hnonneg : ∀ u ∈ ΩS, ∀ i, 0 ≤ B i u)
    (hlip : ∀ u ∈ ΩS, ∀ v ∈ ΩS, |g u - g v| ≤ 0 * ‖u - v‖) :
    ∀ x ∈ Ω, mappedInterpolant (gridInterpolant g xS B) S x = f x := by
  intro x hx
  have herr := mappedInterpolant_error_lipschitz_nonneg_inf hS hg hnorm hsupp hxS hnonneg
    le_rfl hlip x hx
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at herr
  exact herr

end GibbsElimination

/-! ### Section 4: Piecewise-Shift Gibbs Elimination and Collision Witnesses -/

section MappingWitnesses

/-- Piecewise spatial shift on `ℝ¹` separating `(-∞, 1/2]` and `(1/2, ∞)` by a gap of width `2`,
mapping `[0, 1]^1` into `[0, 1/2] ∪ (5/2, 3] ⊆ [0, 3]^1`. -/
noncomputable def stepShift1D (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if x 0 ≤ 1 / 2 then x 0 else x 0 + 2

lemma stepShift1D_def (x : Fin 1 → ℝ) :
    stepShift1D x = fun _ ↦ if x 0 ≤ 1 / 2 then x 0 else x 0 + 2 := by rfl

@[simp, grind =]
lemma stepShift1D_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    stepShift1D x i = if x 0 ≤ 1 / 2 then x 0 else x 0 + 2 := by rfl

lemma stepShift1D_of_le {x : Fin 1 → ℝ} (hx : x 0 ≤ 1 / 2) (i : Fin 1) :
    stepShift1D x i = x 0 := by
  simp only [stepShift1D_apply, hx, ↓reduceIte]

lemma stepShift1D_of_gt {x : Fin 1 → ℝ} (hx : 1 / 2 < x 0) (i : Fin 1) :
    stepShift1D x i = x 0 + 2 := by
  simp only [stepShift1D_apply, not_le_of_gt hx, ↓reduceIte]

/-- Continuous `1`-Lipschitz ramp on `ℝ¹` transitioning linearly from `0` on `(-∞, 3/2]` to `1`
on `[5/2, ∞)`. -/
noncomputable def stepRamp1D (u : Fin 1 → ℝ) : ℝ :=
  min (max (u 0 - 3 / 2) 0) 1

lemma stepRamp1D_def (u : Fin 1 → ℝ) :
    stepRamp1D u = min (max (u 0 - 3 / 2) 0) 1 := by rfl

@[simp, grind =]
lemma stepRamp1D_apply (u : Fin 1 → ℝ) :
    stepRamp1D u = min (max (u 0 - 3 / 2) 0) 1 := by rfl

private lemma stepRamp1D_eq_zero_of_le {u : Fin 1 → ℝ} (hu : u 0 ≤ 3 / 2) :
    stepRamp1D u = 0 := by
  rw [stepRamp1D_def, max_eq_right (by linarith), min_eq_left zero_le_one]

private lemma stepRamp1D_eq_one_of_ge {u : Fin 1 → ℝ} (hu : 5 / 2 ≤ u 0) :
    stepRamp1D u = 1 := by
  rw [stepRamp1D_def, min_eq_right ((by linarith : 1 ≤ u 0 - 3 / 2).trans (le_max_left _ _))]

/-- `stepShift1D` maps the unit interval box `[0, 1]^1` into the extended box `[0, 3]^1`. -/
theorem stepShift1D_mem_boxDomain {x : Fin 1 → ℝ}
    (hx : x ∈ boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) :
    stepShift1D x ∈ boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 3) := by
  rw [mem_boxDomain_iff] at hx ⊢
  intro i
  have hx0 := hx 0
  rw [stepShift1D_apply]
  split_ifs with hle
  · exact ⟨hx0.1, hle.trans (by norm_num)⟩
  · exact ⟨by linarith, by linarith [hx0.2]⟩

/-- Pulling back the continuous ramp `stepRamp1D` along `stepShift1D` reproduces the discontinuous
step function `unitStepHalf` everywhere on `ℝ¹`. -/
@[grind =]
theorem stepRamp1D_stepShift1D (x : Fin 1 → ℝ) :
    stepRamp1D (stepShift1D x) = unitStepHalf (x 0) := by
  rcases le_or_gt (x 0) (1 / 2) with hle | hgt
  · rw [unitStepHalf_of_le hle]
    exact stepRamp1D_eq_zero_of_le (by rw [stepShift1D_of_le hle]; linarith)
  · rw [unitStepHalf_of_gt hgt]
    exact stepRamp1D_eq_one_of_ge (by rw [stepShift1D_of_gt hgt]; linarith)

/-- `mappedInterpolant stepRamp1D stepShift1D` interpolates `x ↦ unitStepHalf (x 0)` on
`[0, 1]^1`. -/
theorem isInterpolantOn_mappedInterpolant_stepRamp1D :
    IsInterpolantOn (mappedInterpolant stepRamp1D stepShift1D) (fun x ↦ unitStepHalf (x 0))
      (boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) :=
  fun x _ ↦ stepRamp1D_stepShift1D x

private lemma abs_min_one_sub_le (s t : ℝ) : |min s 1 - min t 1| ≤ |s - t| := by
  have h1 : s - t ≤ |s - t| := le_abs_self (s - t)
  have h2 : t - s ≤ |s - t| := by rw [abs_sub_comm]; exact le_abs_self (t - s)
  have _h3 : 0 ≤ |s - t| := abs_nonneg (s - t)
  rcases le_total s 1 with hs | hs <;> rcases le_total t 1 with ht | ht <;>
    simp only [min_eq_left, min_eq_right, hs, ht] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_max_zero_sub_le (s t : ℝ) : |max s 0 - max t 0| ≤ |s - t| := by
  have h1 : s - t ≤ |s - t| := le_abs_self (s - t)
  have h2 : t - s ≤ |s - t| := by rw [abs_sub_comm]; exact le_abs_self (t - s)
  have _h3 : 0 ≤ |s - t| := abs_nonneg (s - t)
  rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht <;>
    simp only [max_eq_left, max_eq_right, hs, ht] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `stepRamp1D` is globally `1`-Lipschitz on `ℝ¹` with respect to the $\ell^\infty$ norm. -/
theorem abs_stepRamp1D_sub_le (u v : Fin 1 → ℝ) :
    |stepRamp1D u - stepRamp1D v| ≤ 1 * ‖u - v‖ := by
  rw [stepRamp1D_def, stepRamp1D_def]
  calc
    |min (max (u 0 - 3 / 2) 0) 1 - min (max (v 0 - 3 / 2) 0) 1|
        ≤ |max (u 0 - 3 / 2) 0 - max (v 0 - 3 / 2) 0| := abs_min_one_sub_le _ _
    _ ≤ |(u 0 - 3 / 2) - (v 0 - 3 / 2)| := abs_max_zero_sub_le _ _
    _ = |u 0 - v 0| := by ring_nf
    _ ≤ 1 * ‖u - v‖ := by
        simpa [one_mul, Real.norm_eq_abs] using norm_le_pi_norm (u - v) 0

/-- `stepRamp1D` is `1`-Lipschitz on the extended box `[0, 3]^1`. -/
theorem stepRamp1D_lipschitz_on_boxDomain :
    ∀ u ∈ boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 3),
      ∀ v ∈ boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 3),
        |stepRamp1D u - stepRamp1D v| ≤ 1 * ‖u - v‖ :=
  fun u _ v _ ↦ abs_stepRamp1D_sub_le u v

/-- Uniform $O(1/(n - 1))$ Gibbs-elimination bound for `unitStepHalf` on `[0, 1]^1`: for every
`n ≥ 2`, the Fake Nodes hat interpolant of `stepRamp1D` on `[0, 3]^1` pulled back along
`stepShift1D` approximates `unitStepHalf (x 0)` within `3 / (n - 1)` everywhere on `[0, 1]^1`. -/
theorem mappedInterpolant_stepRamp1D_error_le {n : ℕ} (hn : 2 ≤ n) {x : Fin 1 → ℝ}
    (hx : x ∈ boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) :
    |mappedInterpolant
        (gridInterpolant stepRamp1D
          (boxGridPoint (fun _ ↦ 0) (fun _ ↦ 3) (fun _ ↦ n))
          (tensorCubeHatBasis 0 3 n))
        stepShift1D x - unitStepHalf (x 0)| ≤
      3 / ((n - 1 : ℕ) : ℝ) := by
  have h := mappedInterpolant_tensorCubeHatBasis_error_lipschitz
    (by norm_num : (0 : ℝ) < 3) hn zero_le_one (f := fun z : Fin 1 → ℝ ↦ unitStepHalf (z 0))
    (fun _ hz ↦ stepShift1D_mem_boxDomain hz) (fun z _ ↦ stepRamp1D_stepShift1D z)
    stepRamp1D_lipschitz_on_boxDomain x hx
  simpa using h

/-- Exact Gibbs elimination on commensurate grids: whenever `n = 6 * k + 1` with `1 ≤ k` (so the
mesh step `h = 1 / (2 * k) ≤ 1 / 2` places grid nodes at both `1 / 2` and `5 / 2`), the Fake Nodes
hat interpolant reproduces `unitStepHalf (x 0)` with identically zero error on `[0, 1]^1`. -/
theorem mappedInterpolant_stepRamp1D_eq_unitStepHalf {k : ℕ} (hk : 1 ≤ k) {x : Fin 1 → ℝ}
    (hx : x ∈ boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) :
    mappedInterpolant
      (gridInterpolant stepRamp1D
        (boxGridPoint (fun _ ↦ 0) (fun _ ↦ 3) (fun _ ↦ 6 * k + 1))
        (tensorCubeHatBasis 0 3 (6 * k + 1)))
      stepShift1D x = unitStepHalf (x 0) := by
  let n : ℕ := 6 * k + 1
  have hn : 2 ≤ n := by omega
  have hhab : (0 : ℝ) < 3 := by norm_num
  let nodes := boxGridPoint (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 3) (fun _ ↦ n)
  let B := tensorCubeHatBasis (d := 1) 0 3 n
  have hsupp := hasCompactSupportInfOn_tensorCubeHatBasis (d := 1) hhab hn
  have hnorm := isNormalizedBasisOn_tensorCubeHatBasis (d := 1) hhab hn
  let h : ℝ := (3 - 0) / ((n - 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_sub : ((n - 1 : ℕ) : ℝ) = 6 * (k : ℝ) := by
    have hsub : n - 1 = 6 * k := by omega
    rw [hsub]
    push_cast
    ring
  have hh_eq : h = 1 / (2 * (k : ℝ)) := by
    dsimp [h]
    rw [hn_sub]
    field_simp [hk_pos.ne']
    ring
  have hh_le_half : h ≤ 1 / 2 := by
    rw [hh_eq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [mappedInterpolant_apply, gridInterpolant_def]
  change ∑ idx : ∀ _ : Fin 1, Fin n, stepRamp1D (nodes idx) * B idx (stepShift1D x) =
    unitStepHalf (x 0)
  rcases le_or_gt (x 0) (1 / 2) with hle | hgt
  · rw [unitStepHalf_of_le hle]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rcases le_or_gt (nodes idx 0) (3 / 2) with hnode | hnode
    · rw [stepRamp1D_eq_zero_of_le hnode, zero_mul]
    · have hdist : h ≤ ‖stepShift1D x - nodes idx‖ := by
        have hcoord : h ≤ |stepShift1D x 0 - nodes idx 0| := by
          rw [stepShift1D_of_le hle, abs_sub_comm]
          exact (by linarith : h ≤ nodes idx 0 - x 0).trans (le_abs_self _)
        exact hcoord.trans (by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (stepShift1D x - nodes idx) 0)
      have hB0 : B idx (stepShift1D x) = 0 :=
        (hasCompactSupportInfOn_iff.mp hsupp).2 idx (stepShift1D x) hdist
      rw [hB0, mul_zero]
  · rw [unitStepHalf_of_gt hgt]
    have hu_mem : stepShift1D x ∈ boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 3) :=
      stepShift1D_mem_boxDomain hx
    have hterm : ∀ idx : ∀ _ : Fin 1, Fin n,
        stepRamp1D (nodes idx) * B idx (stepShift1D x) = B idx (stepShift1D x) := by
      intro idx
      have hnode_val : nodes idx 0 = h * ((idx 0).1 : ℝ) := by
        simp [nodes, h]
      by_cases hm : 5 * k ≤ (idx 0).1
      · have hm_real : 5 * (k : ℝ) ≤ ((idx 0).1 : ℝ) := by exact_mod_cast hm
        have hge : 5 / 2 ≤ nodes idx 0 := by
          rw [hnode_val, hh_eq]
          have hmul := mul_le_mul_of_nonneg_left hm_real
            (by positivity : 0 ≤ 1 / (2 * (k : ℝ)))
          have hlhs : 1 / (2 * (k : ℝ)) * (5 * (k : ℝ)) = 5 / 2 := by
            field_simp [hk_pos.ne']
          linarith
        rw [stepRamp1D_eq_one_of_ge hge, one_mul]
      · have hm_le : (idx 0).1 + 1 ≤ 5 * k := by omega
        have hm_real : ((idx 0).1 : ℝ) + 1 ≤ 5 * (k : ℝ) := by exact_mod_cast hm_le
        have hnode_add : nodes idx 0 + h ≤ 5 / 2 := by
          rw [hnode_val, hh_eq]
          have hmul := mul_le_mul_of_nonneg_left hm_real
            (by positivity : 0 ≤ 1 / (2 * (k : ℝ)))
          have hrhs : 1 / (2 * (k : ℝ)) * (5 * (k : ℝ)) = 5 / 2 := by
            field_simp [hk_pos.ne']
          linarith
        have hdist : h ≤ ‖stepShift1D x - nodes idx‖ := by
          have hcoord : h ≤ |stepShift1D x 0 - nodes idx 0| := by
            rw [stepShift1D_of_gt hgt]
            exact (by linarith : h ≤ x 0 + 2 - nodes idx 0).trans (le_abs_self _)
          exact hcoord.trans (by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (stepShift1D x - nodes idx) 0)
        have hB0 : B idx (stepShift1D x) = 0 :=
          (hasCompactSupportInfOn_iff.mp hsupp).2 idx (stepShift1D x) hdist
        rw [hB0, mul_zero]
    rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx]
    exact isNormalizedBasisOn_iff.mp hnorm (stepShift1D x) hu_mem

/-- Colliding spatial shift on `ℝ` mapping `(-∞, 0]` via `t ↦ t + 1` and `(0, ∞)` via `t ↦ t`, so
both `0` and `1` map to `1`. -/
noncomputable def collidingShift1D (t : ℝ) : ℝ :=
  if t ≤ 0 then t + 1 else t

lemma collidingShift1D_def (t : ℝ) :
    collidingShift1D t = if t ≤ 0 then t + 1 else t := by rfl

@[simp, grind =]
lemma collidingShift1D_zero : collidingShift1D 0 = 1 := by
  simp [collidingShift1D_def]

@[simp, grind =]
lemma collidingShift1D_one : collidingShift1D 1 = 1 := by
  norm_num [collidingShift1D_def]

/-- Fiber-collision refutation witness: `collidingShift1D` maps both `0` and `1` to `1` while
`unitStepHalf 0 = 0 ≠ 1 = unitStepHalf 1`, so no auxiliary function `P : ℝ → ℝ` can satisfy
`IsInterpolantOn (mappedInterpolant P collidingShift1D) unitStepHalf {0, 1}`. -/
theorem not_exists_mappedInterpolant_collidingShift1D :
    ¬ ∃ P : ℝ → ℝ,
      IsInterpolantOn (mappedInterpolant P collidingShift1D) unitStepHalf ({0, 1} : Set ℝ) := by
  rw [exists_mappedInterpolant_iff_fiber_const]
  intro hfiber
  have h01 := hfiber 0 (by simp) 1 (by simp) (by simp)
  rw [unitStepHalf_of_le (by norm_num), unitStepHalf_of_gt (by norm_num)] at h01
  norm_num at h01

end MappingWitnesses

end PaperLib.NumericalAnalysis
