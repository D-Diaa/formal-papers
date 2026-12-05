module

public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import PaperLib.Geometry.MinimalSurface.PolarCover

/-!
# Multi-Valued Minimal Graphs and the Standard Helicoid

Polar coordinate differential calculus, the polar minimal surface PDE operator
`polarMinimalGraphOp`, the exact polar-to-Cartesian PDE bridge with `minimalGraphOp`, sheet
separation, embedded `N`-valued minimal graphs over planar annuli `A(r₁, r₂)`, and positive,
negative, and sharpness witnesses (the standard helicoid, zero-pitch flat sheets, the radial
paraboloid, and origin degeneracy of the polar inverse-radius weights).

## Main declarations

- `polarRho`, `polarTheta`, `polarRhoRho`, `polarRhoTheta`, `polarThetaTheta`, `polarGradSq`:
  polar partials and intrinsic squared gradient norm `u_ρ² + ρ⁻² u_θ²` with `_def`, germ
  congruence, constant, negation, translation, linearity, product, slice, and Schwarz symmetry APIs.
- `polarMinimalGraphOp`, `IsPolarMinimalGraphOn`: polar minimal surface PDE operator and `C²`
  solution predicate on open `S ⊆ polarCover`, with `isPolarMinimalGraphOn_iff`, `.mono`, `.neg`,
  `.add_const`, and `.congr`.
- Polar-to-Cartesian bridge: `fderiv_polarMap_apply_{fst,snd}`, `polar*_comp_polarMap`,
  `polarGradSq_comp_polarMap`, `polarMinimalGraphOp_comp_polarMap`,
  `isPolarMinimalGraphOn_comp_polarMap`.
- `sheetSeparation`, `HasDisjointSheetsOn`, `polarNValuedDomain`, `MultiValuedMinimalGraph`,
  `EmbeddedMultiValuedMinimalGraph`: sheet separation `u (ρ, θ + 2π) - u (ρ, θ)`, analytic
  disjoint sheets, `(r₁, r₂) × (-π N, π N)`, and 3D injectivity equivalence
  `injOn_polarGraphPoint_iff`.
- `helicoidPolar`: standard helicoid `u_c(ρ, θ) = c θ` giving embedded `N`-valued minimal graphs
  (`c ≠ 0`), separating zero-pitch flat sheets (`c = 0`, `2 ≤ N`), the radial paraboloid
  `p ↦ p.1 ^ 2`, and origin-degeneracy sharpness witnesses for `p.1 ≠ 0`.
-/

public section

open scoped ContDiff Topology

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Polar partial derivatives and intrinsic gradient -/

section PolarPartialDefs
variable (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)

/-- Radial partial derivative `u_ρ(ρ, θ) = Du(ρ, θ)(1, 0)` on `ℝ × ℝ`. -/
noncomputable def polarRho : ℝ := fderiv ℝ u p (1, 0)

/-- Angular partial derivative `u_θ(ρ, θ) = Du(ρ, θ)(0, 1)` on `ℝ × ℝ`. -/
noncomputable def polarTheta : ℝ := fderiv ℝ u p (0, 1)

/-- Second radial partial derivative `u_{ρρ}(ρ, θ) = ∂_ρ(u_ρ)(ρ, θ)` on `ℝ × ℝ`. -/
noncomputable def polarRhoRho : ℝ := polarRho (polarRho u) p

/-- Mixed polar partial derivative `u_{ρθ}(ρ, θ) = ∂_θ(u_ρ)(ρ, θ)` on `ℝ × ℝ`. -/
noncomputable def polarRhoTheta : ℝ := polarTheta (polarRho u) p

/-- Second angular partial derivative `u_{θθ}(ρ, θ) = ∂_θ(u_θ)(ρ, θ)` on `ℝ × ℝ`. -/
noncomputable def polarThetaTheta : ℝ := polarTheta (polarTheta u) p

/-- Squared intrinsic polar gradient norm `u_ρ² + ρ⁻² u_θ²` for `dρ² + ρ² dθ²` on `polarCover`.
At `ρ = 0`, Mathlib's totalized `0⁻¹ = 0` drops the angular term; guard geometric identities
with `p.1 ≠ 0` or `p ∈ polarCover`. -/
noncomputable def polarGradSq : ℝ := polarRho u p ^ 2 + p.1⁻¹ ^ 2 * polarTheta u p ^ 2

/-- Unfolding identity for `polarRho`. -/
theorem polarRho_def : polarRho u p = fderiv ℝ u p (1, 0) := by rfl

/-- Unfolding identity for `polarTheta`. -/
theorem polarTheta_def : polarTheta u p = fderiv ℝ u p (0, 1) := by rfl

/-- Unfolding identity for `polarRhoRho`. -/
theorem polarRhoRho_def : polarRhoRho u p = polarRho (polarRho u) p := by rfl

/-- Unfolding identity for `polarRhoTheta`. -/
theorem polarRhoTheta_def : polarRhoTheta u p = polarTheta (polarRho u) p := by rfl

/-- Unfolding identity for `polarThetaTheta`. -/
theorem polarThetaTheta_def : polarThetaTheta u p = polarTheta (polarTheta u) p := by rfl

/-- Unfolding identity for `polarGradSq`. -/
theorem polarGradSq_def :
    polarGradSq u p = polarRho u p ^ 2 + p.1⁻¹ ^ 2 * polarTheta u p ^ 2 := by rfl

/-- Coordinate expansion of the Fréchet derivative `Du(p)(v) = v.1 * u_ρ(p) + v.2 * u_θ(p)`. -/
theorem fderiv_polar_apply (v : ℝ × ℝ) :
    fderiv ℝ u p v = v.1 * polarRho u p + v.2 * polarTheta u p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, polarRho_def, polarTheta_def]

/-- `polarGradSq u p` is always nonnegative. -/
theorem polarGradSq_nonneg : 0 ≤ polarGradSq u p := by rw [polarGradSq_def]; positivity
end PolarPartialDefs

/-- Evaluate `polarRho u p` directly from an explicit `HasFDerivAt` witness. -/
theorem polarRho_of_hasFDerivAt {u : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (h : HasFDerivAt u L p) : polarRho u p = L (1, 0) := by rw [polarRho_def, h.fderiv]

/-- Evaluate `polarTheta u p` directly from an explicit `HasFDerivAt` witness. -/
theorem polarTheta_of_hasFDerivAt {u : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (h : HasFDerivAt u L p) : polarTheta u p = L (0, 1) := by rw [polarTheta_def, h.fderiv]

/-! ### Germ congruence, algebraic laws, radial/angular slices, and Schwarz symmetry -/

section PolarCalculus
variable {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- `polarRho` depends only on the germ of `u` near `p`. -/
theorem polarRho_congr_nhds (h : u =ᶠ[𝓝 p] v) : polarRho u p = polarRho v p := by
  rw [polarRho_def, polarRho_def, h.fderiv_eq]

/-- `polarTheta` depends only on the germ of `u` near `p`. -/
theorem polarTheta_congr_nhds (h : u =ᶠ[𝓝 p] v) : polarTheta u p = polarTheta v p := by
  rw [polarTheta_def, polarTheta_def, h.fderiv_eq]

/-- `polarRhoRho` depends only on the germ of `u` near `p`. -/
theorem polarRhoRho_congr_nhds (h : u =ᶠ[𝓝 p] v) : polarRhoRho u p = polarRhoRho v p :=
  polarRho_congr_nhds <| (h.fderiv (𝕜 := ℝ)).mono fun _ hq ↦ by
    rw [polarRho_def, polarRho_def, hq]

/-- `polarRhoTheta` depends only on the germ of `u` near `p`. -/
theorem polarRhoTheta_congr_nhds (h : u =ᶠ[𝓝 p] v) : polarRhoTheta u p = polarRhoTheta v p :=
  polarTheta_congr_nhds <| (h.fderiv (𝕜 := ℝ)).mono fun _ hq ↦ by
    rw [polarRho_def, polarRho_def, hq]

/-- `polarThetaTheta` depends only on the germ of `u` near `p`. -/
theorem polarThetaTheta_congr_nhds (h : u =ᶠ[𝓝 p] v) : polarThetaTheta u p = polarThetaTheta v p :=
  polarTheta_congr_nhds <| (h.fderiv (𝕜 := ℝ)).mono fun _ hq ↦ by
    rw [polarTheta_def, polarTheta_def, hq]

/-- `polarGradSq` depends only on the germ of `u` near `p`. -/
theorem polarGradSq_congr_nhds (h : u =ᶠ[𝓝 p] v) : polarGradSq u p = polarGradSq v p := by
  rw [polarGradSq_def, polarGradSq_def, polarRho_congr_nhds h, polarTheta_congr_nhds h]

private theorem polar_fderiv_apply_eq (hu : ContDiffAt ℝ 2 u p) (w z : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ u q z) p w = fderiv ℝ (fderiv ℝ u) p w z := by
  rw [(hu.hasFDerivAt_fderiv_apply le_rfl z).fderiv]; rfl

/-- **Schwarz symmetry of mixed polar partials**: `∂_ρ(∂_θ u)(p) = ∂_θ(∂_ρ u)(p)` at `C²` `p`. -/
theorem polarRho_polarTheta_eq_polarRhoTheta (hu : ContDiffAt ℝ 2 u p) :
    polarRho (polarTheta u) p = polarRhoTheta u p := by
  rw [polarRho_def, polarRhoTheta_def, polarTheta_def,
    show polarTheta u = fun q ↦ fderiv ℝ u q (0, 1) from funext (polarTheta_def u),
    show polarRho u = fun q ↦ fderiv ℝ u q (1, 0) from funext (polarRho_def u),
    polar_fderiv_apply_eq hu (1, 0) (0, 1), polar_fderiv_apply_eq hu (0, 1) (1, 0)]
  exact (hu.isSymmSndFDerivAt (by simp)).eq _ _

/-- Additivity of `polarRho` for differentiable functions. -/
theorem polarRho_add (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    polarRho (fun q ↦ u q + v q) p = polarRho u p + polarRho v p := by
  rw [polarRho_def, polarRho_def, polarRho_def, fderiv_fun_add hu hv]; rfl

/-- Additivity of `polarTheta` for differentiable functions. -/
theorem polarTheta_add (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    polarTheta (fun q ↦ u q + v q) p = polarTheta u p + polarTheta v p := by
  rw [polarTheta_def, polarTheta_def, polarTheta_def, fderiv_fun_add hu hv]; rfl

/-- Subtractivity of `polarRho` for differentiable functions. -/
theorem polarRho_sub (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    polarRho (fun q ↦ u q - v q) p = polarRho u p - polarRho v p := by
  rw [polarRho_def, polarRho_def, polarRho_def, fderiv_fun_sub hu hv]; rfl

/-- Subtractivity of `polarTheta` for differentiable functions. -/
theorem polarTheta_sub (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    polarTheta (fun q ↦ u q - v q) p = polarTheta u p - polarTheta v p := by
  rw [polarTheta_def, polarTheta_def, polarTheta_def, fderiv_fun_sub hu hv]; rfl

/-- Product rule for `polarRho` on differentiable functions. -/
theorem polarRho_mul (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    polarRho (fun q ↦ u q * v q) p = u p * polarRho v p + v p * polarRho u p := by
  rw [polarRho_def, polarRho_def, polarRho_def, fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Product rule for `polarTheta` on differentiable functions. -/
theorem polarTheta_mul (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    polarTheta (fun q ↦ u q * v q) p = u p * polarTheta v p + v p * polarTheta u p := by
  rw [polarTheta_def, polarTheta_def, polarTheta_def, fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
end PolarCalculus

section PolarConst
variable (c : ℝ) (p : ℝ × ℝ)
/-- The radial partial derivative of a constant function vanishes. -/
@[simp] theorem polarRho_const : polarRho (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [polarRho_def, fderiv_const_apply]; rfl

/-- The angular partial derivative of a constant function vanishes. -/
@[simp] theorem polarTheta_const : polarTheta (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [polarTheta_def, fderiv_const_apply]; rfl

/-- The second radial partial derivative of a constant function vanishes. -/
@[simp] theorem polarRhoRho_const : polarRhoRho (fun _ : ℝ × ℝ ↦ c) p = 0 :=
  (congrArg (polarRho · p) (funext (polarRho_const c))).trans (polarRho_const 0 p)

/-- The mixed polar partial derivative of a constant function vanishes. -/
@[simp] theorem polarRhoTheta_const : polarRhoTheta (fun _ : ℝ × ℝ ↦ c) p = 0 :=
  (congrArg (polarTheta · p) (funext (polarRho_const c))).trans (polarTheta_const 0 p)

/-- The second angular partial derivative of a constant function vanishes. -/
@[simp] theorem polarThetaTheta_const : polarThetaTheta (fun _ : ℝ × ℝ ↦ c) p = 0 :=
  (congrArg (polarTheta · p) (funext (polarTheta_const c))).trans (polarTheta_const 0 p)

/-- The intrinsic squared polar gradient norm of a constant function vanishes. -/
@[simp] theorem polarGradSq_const : polarGradSq (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  simp only [polarGradSq_def, polarRho_const, polarTheta_const]; ring
end PolarConst

section PolarNeg
variable (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
/-- Negation negates the radial partial derivative `polarRho`. -/
@[simp, grind =] theorem polarRho_neg : polarRho (-u) p = -polarRho u p := by
  rw [polarRho_def, polarRho_def, fderiv_neg]; rfl

/-- Negation negates the angular partial derivative `polarTheta`. -/
@[simp, grind =] theorem polarTheta_neg : polarTheta (-u) p = -polarTheta u p := by
  rw [polarTheta_def, polarTheta_def, fderiv_neg]; rfl

/-- Negation negates the second radial partial derivative `polarRhoRho`. -/
@[simp, grind =] theorem polarRhoRho_neg : polarRhoRho (-u) p = -polarRhoRho u p :=
  (congrArg (polarRho · p) (funext (polarRho_neg u))).trans (polarRho_neg (polarRho u) p)

/-- Negation negates the mixed polar partial derivative `polarRhoTheta`. -/
@[simp, grind =] theorem polarRhoTheta_neg : polarRhoTheta (-u) p = -polarRhoTheta u p :=
  (congrArg (polarTheta · p) (funext (polarRho_neg u))).trans (polarTheta_neg (polarRho u) p)

/-- Negation negates the second angular partial derivative `polarThetaTheta`. -/
@[simp, grind =] theorem polarThetaTheta_neg : polarThetaTheta (-u) p = -polarThetaTheta u p :=
  (congrArg (polarTheta · p) (funext (polarTheta_neg u))).trans (polarTheta_neg (polarTheta u) p)

/-- Negation leaves `polarGradSq` invariant. -/
@[simp, grind =] theorem polarGradSq_neg : polarGradSq (-u) p = polarGradSq u p := by
  simp only [polarGradSq_def, polarRho_neg, polarTheta_neg, neg_sq]
end PolarNeg

section PolarAddConst
variable (u : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ)
/-- Adding a constant leaves `polarRho` invariant. -/
@[simp] theorem polarRho_add_const : polarRho (fun q ↦ u q + c) p = polarRho u p := by
  rw [polarRho_def, polarRho_def, fderiv_add_const]

/-- Adding a constant leaves `polarTheta` invariant. -/
@[simp] theorem polarTheta_add_const : polarTheta (fun q ↦ u q + c) p = polarTheta u p := by
  rw [polarTheta_def, polarTheta_def, fderiv_add_const]

/-- Adding a constant leaves `polarRhoRho` invariant. -/
@[simp] theorem polarRhoRho_add_const : polarRhoRho (fun q ↦ u q + c) p = polarRhoRho u p :=
  congrArg (polarRho · p) (funext (polarRho_add_const u c))

/-- Adding a constant leaves `polarRhoTheta` invariant. -/
@[simp] theorem polarRhoTheta_add_const : polarRhoTheta (fun q ↦ u q + c) p = polarRhoTheta u p :=
  congrArg (polarTheta · p) (funext (polarRho_add_const u c))

/-- Adding a constant leaves `polarThetaTheta` invariant. -/
@[simp] theorem polarThetaTheta_add_const :
    polarThetaTheta (fun q ↦ u q + c) p = polarThetaTheta u p :=
  congrArg (polarTheta · p) (funext (polarTheta_add_const u c))

/-- Adding a constant leaves `polarGradSq` invariant. -/
@[simp] theorem polarGradSq_add_const : polarGradSq (fun q ↦ u q + c) p = polarGradSq u p := by
  simp only [polarGradSq_def, polarRho_add_const, polarTheta_add_const]
end PolarAddConst

/-- Scalar homogeneity of `polarRho` holds unconditionally for all `c : ℝ`. -/
@[simp] theorem polarRho_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    polarRho (fun q ↦ c * u q) p = c * polarRho u p := by
  rw [polarRho_def, polarRho_def, show (fun q ↦ c * u q) = c • u from rfl,
    fderiv_const_smul_field]; rfl

/-- Scalar homogeneity of `polarTheta` holds unconditionally for all `c : ℝ`. -/
@[simp] theorem polarTheta_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    polarTheta (fun q ↦ c * u q) p = c * polarTheta u p := by
  rw [polarTheta_def, polarTheta_def, show (fun q ↦ c * u q) = c • u from rfl,
    fderiv_const_smul_field]; rfl

/-- Radial partial derivative of a purely radial function `q ↦ f q.1`. -/
theorem polarRho_radial {f : ℝ → ℝ} {f' : ℝ} {p : ℝ × ℝ} (hf : HasDerivAt f f' p.1) :
    polarRho (fun q : ℝ × ℝ ↦ f q.1) p = f' :=
  (polarRho_of_hasFDerivAt (hf.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ)))).trans (by simp)

/-- Angular partial derivative of a purely radial function `q ↦ f q.1` vanishes. -/
theorem polarTheta_radial {f : ℝ → ℝ} {f' : ℝ} {p : ℝ × ℝ} (hf : HasDerivAt f f' p.1) :
    polarTheta (fun q : ℝ × ℝ ↦ f q.1) p = 0 :=
  (polarTheta_of_hasFDerivAt (hf.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ)))).trans (by simp)

/-- Radial partial derivative of a purely angular function `q ↦ g q.2` vanishes. -/
theorem polarRho_angular {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (hg : HasDerivAt g g' p.2) :
    polarRho (fun q : ℝ × ℝ ↦ g q.2) p = 0 :=
  (polarRho_of_hasFDerivAt (hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ)))).trans (by simp)

/-- Angular partial derivative of a purely angular function `q ↦ g q.2`. -/
theorem polarTheta_angular {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (hg : HasDerivAt g g' p.2) :
    polarTheta (fun q : ℝ × ℝ ↦ g q.2) p = g' :=
  (polarTheta_of_hasFDerivAt (hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ)))).trans (by simp)

/-! ### Polar minimal surface PDE operator and predicate -/

/-- Quasilinear minimal surface graph PDE operator in polar coordinates `(ρ, θ)`:
`(1 + ρ⁻² u_θ²) u_{ρρ} - 2 ρ⁻² u_ρ u_θ (u_{ρθ} - ρ⁻¹ u_θ) + ρ⁻² (1 + u_ρ²) (u_{θθ} + ρ u_ρ)`.
At `ρ = 0`, totalized `0⁻¹ = 0` drops the `ρ⁻¹`-weighted terms; geometric equivalence with
`minimalGraphOp` requires `p.1 ≠ 0`. -/
noncomputable def polarMinimalGraphOp (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + p.1⁻¹ ^ 2 * polarTheta u p ^ 2) * polarRhoRho u p -
    2 * p.1⁻¹ ^ 2 * polarRho u p * polarTheta u p *
      (polarRhoTheta u p - p.1⁻¹ * polarTheta u p) +
    p.1⁻¹ ^ 2 * (1 + polarRho u p ^ 2) * (polarThetaTheta u p + p.1 * polarRho u p)

/-- Unfolding identity for `polarMinimalGraphOp`. -/
theorem polarMinimalGraphOp_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    polarMinimalGraphOp u p =
      (1 + p.1⁻¹ ^ 2 * polarTheta u p ^ 2) * polarRhoRho u p -
        2 * p.1⁻¹ ^ 2 * polarRho u p * polarTheta u p *
          (polarRhoTheta u p - p.1⁻¹ * polarTheta u p) +
        p.1⁻¹ ^ 2 * (1 + polarRho u p ^ 2) * (polarThetaTheta u p + p.1 * polarRho u p) := by rfl

/-- Vertical reflection `u ↦ -u` negates `polarMinimalGraphOp`. -/
@[simp, grind =] theorem polarMinimalGraphOp_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    polarMinimalGraphOp (-u) p = -polarMinimalGraphOp u p := by
  simp only [polarMinimalGraphOp_def, polarRho_neg, polarTheta_neg, polarRhoRho_neg,
    polarRhoTheta_neg, polarThetaTheta_neg]; ring

/-- Vertical translation `u ↦ u + c` leaves `polarMinimalGraphOp` invariant. -/
@[simp] theorem polarMinimalGraphOp_add_const (u : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    polarMinimalGraphOp (fun q ↦ u q + c) p = polarMinimalGraphOp u p := by
  simp only [polarMinimalGraphOp_def, polarRho_add_const, polarTheta_add_const,
    polarRhoRho_add_const, polarRhoTheta_add_const, polarThetaTheta_add_const]

/-- `polarMinimalGraphOp` vanishes on constant functions. -/
@[simp] theorem polarMinimalGraphOp_const (c : ℝ) (p : ℝ × ℝ) :
    polarMinimalGraphOp (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  simp only [polarMinimalGraphOp_def, polarRho_const, polarTheta_const, polarRhoRho_const,
    polarRhoTheta_const, polarThetaTheta_const]; ring

/-- `polarMinimalGraphOp` depends only on the germ of `u` near `p`. -/
theorem polarMinimalGraphOp_congr_nhds {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : u =ᶠ[𝓝 p] v) :
    polarMinimalGraphOp u p = polarMinimalGraphOp v p := by
  simp only [polarMinimalGraphOp_def, polarRho_congr_nhds h, polarTheta_congr_nhds h,
    polarRhoRho_congr_nhds h, polarRhoTheta_congr_nhds h, polarThetaTheta_congr_nhds h]

/-- Predicate asserting that `u : ℝ × ℝ → ℝ` is a `C²` solution of the polar minimal surface
equation on an open subset `S ⊆ polarCover`. -/
structure IsPolarMinimalGraphOn (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop where
  /-- The polar domain `S` is open in `ℝ × ℝ`. -/
  isOpen_domain : IsOpen S
  /-- Every point `(ρ, θ) ∈ S` lies in `polarCover` (`0 < ρ`). -/
  subset_polarCover : S ⊆ polarCover
  /-- The height function `u` is twice continuously differentiable on `S`. -/
  contDiffOn : ContDiffOn ℝ 2 u S
  /-- The polar minimal surface PDE `polarMinimalGraphOp u p = 0` holds pointwise on `S`. -/
  minimal_pde : ∀ p ∈ S, polarMinimalGraphOp u p = 0

/-- Fieldwise characterization of `IsPolarMinimalGraphOn u S`. -/
@[simp, grind =] theorem isPolarMinimalGraphOn_iff (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsPolarMinimalGraphOn u S ↔
      IsOpen S ∧ S ⊆ polarCover ∧ ContDiffOn ℝ 2 u S ∧ ∀ p ∈ S, polarMinimalGraphOp u p = 0 :=
  ⟨fun h ↦ ⟨h.isOpen_domain, h.subset_polarCover, h.contDiffOn, h.minimal_pde⟩,
    fun ⟨ho, hsub, hc, hp⟩ ↦ ⟨ho, hsub, hc, hp⟩⟩

section IsPolarMinimalGraphAPI
variable {u v : ℝ × ℝ → ℝ} {S S' : Set (ℝ × ℝ)}
/-- Restriction of a polar minimal graph to an open subdomain. -/
theorem IsPolarMinimalGraphOn.mono (hu : IsPolarMinimalGraphOn u S) (hsub : S' ⊆ S)
    (hS' : IsOpen S') : IsPolarMinimalGraphOn u S' :=
  ⟨hS', hsub.trans hu.subset_polarCover, hu.contDiffOn.mono hsub,
    fun p hp ↦ hu.minimal_pde p (hsub hp)⟩

/-- Vertical reflection `u ↦ -u` preserves `IsPolarMinimalGraphOn`. -/
theorem IsPolarMinimalGraphOn.neg (hu : IsPolarMinimalGraphOn u S) :
    IsPolarMinimalGraphOn (-u) S :=
  ⟨hu.isOpen_domain, hu.subset_polarCover, hu.contDiffOn.neg, fun p hp ↦ by
    rw [polarMinimalGraphOp_neg, hu.minimal_pde p hp, neg_zero]⟩

/-- Vertical translation `u ↦ u + c` preserves `IsPolarMinimalGraphOn`. -/
theorem IsPolarMinimalGraphOn.add_const (hu : IsPolarMinimalGraphOn u S) (c : ℝ) :
    IsPolarMinimalGraphOn (fun p ↦ u p + c) S :=
  ⟨hu.isOpen_domain, hu.subset_polarCover, hu.contDiffOn.add contDiffOn_const, fun p hp ↦ by
    rw [polarMinimalGraphOp_add_const, hu.minimal_pde p hp]⟩

/-- `IsPolarMinimalGraphOn` is preserved under pointwise agreement on `S`. -/
theorem IsPolarMinimalGraphOn.congr (hu : IsPolarMinimalGraphOn u S) (heq : Set.EqOn u v S) :
    IsPolarMinimalGraphOn v S :=
  ⟨hu.isOpen_domain, hu.subset_polarCover, hu.contDiffOn.congr fun p hp ↦ (heq hp).symm,
    fun p hp ↦ by
      rw [← polarMinimalGraphOp_congr_nhds
        (Filter.eventuallyEq_of_mem (hu.isOpen_domain.mem_nhds hp) heq), hu.minimal_pde p hp]⟩
end IsPolarMinimalGraphAPI

/-! ### Exact polar-to-Cartesian PDE bridge -/

private theorem hasFDerivAt_polarMap (p : ℝ × ℝ) :
    HasFDerivAt polarMap
      ((p.1 • ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (p.1 • (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) p := by
  rw [show polarMap = fun q : ℝ × ℝ ↦
      (q.1 * Real.cos q.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (q.1 * Real.sin q.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from
    funext fun q ↦ by ext i; fin_cases i <;> simp]
  have hcos := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hsin := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul hcos).smul_const _).add
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul hsin).smul_const _)

private theorem diff_polarMap (p : ℝ × ℝ) : DifferentiableAt ℝ polarMap p :=
  (hasFDerivAt_polarMap p).differentiableAt

/-- Radial directional derivative `D(polarMap)(ρ, θ)(1, 0) = (cos θ, sin θ)`. -/
theorem fderiv_polarMap_apply_fst (p : ℝ × ℝ) :
    fderiv ℝ polarMap p (1, 0) = WithLp.toLp 2 ![Real.cos p.2, Real.sin p.2] := by
  rw [(hasFDerivAt_polarMap p).fderiv]; ext i; fin_cases i <;> simp

/-- Angular directional derivative `D(polarMap)(ρ, θ)(0, 1) = (-ρ sin θ, ρ cos θ)`. -/
theorem fderiv_polarMap_apply_snd (p : ℝ × ℝ) :
    fderiv ℝ polarMap p (0, 1) = WithLp.toLp 2 ![-p.1 * Real.sin p.2, p.1 * Real.cos p.2] := by
  rw [(hasFDerivAt_polarMap p).fderiv]; ext i; fin_cases i <;> simp

section PolarCartesianBridge
variable {v : ℝ² → ℝ} {p : ℝ × ℝ}

/-- First radial partial derivative of a pullback `v ∘ polarMap`:
`∂_ρ(v ∘ polarMap)(ρ, θ) = v_x(polarMap p) cos θ + v_y(polarMap p) sin θ`. -/
theorem polarRho_comp_polarMap (hv : DifferentiableAt ℝ v (polarMap p)) :
    polarRho (v ∘ polarMap) p =
      partialX v (polarMap p) * Real.cos p.2 + partialY v (polarMap p) * Real.sin p.2 := by
  rw [polarRho_def, fderiv_comp p hv (diff_polarMap p), ContinuousLinearMap.comp_apply,
    fderiv_polarMap_apply_fst, fderiv_apply_eq_partials]
  change Real.cos p.2 * _ + Real.sin p.2 * _ = _; ring

/-- First angular partial derivative of a pullback `v ∘ polarMap`:
`∂_θ(v ∘ polarMap)(ρ, θ) = ρ (-v_x(polarMap p) sin θ + v_y(polarMap p) cos θ)`. -/
theorem polarTheta_comp_polarMap (hv : DifferentiableAt ℝ v (polarMap p)) :
    polarTheta (v ∘ polarMap) p =
      p.1 * (-partialX v (polarMap p) * Real.sin p.2 + partialY v (polarMap p) * Real.cos p.2) := by
  rw [polarTheta_def, fderiv_comp p hv (diff_polarMap p), ContinuousLinearMap.comp_apply,
    fderiv_polarMap_apply_snd, fderiv_apply_eq_partials]
  change (-p.1 * Real.sin p.2) * partialX v (polarMap p) +
    (p.1 * Real.cos p.2) * partialY v (polarMap p) = _; ring

/-- **Intrinsic polar-Cartesian gradient norm bridge**: for `v` differentiable at `polarMap p`
with `p.1 ≠ 0`, `polarGradSq (v ∘ polarMap) p = graphGradSq v (polarMap p)`. -/
theorem polarGradSq_comp_polarMap (hv : DifferentiableAt ℝ v (polarMap p)) (hp : p.1 ≠ 0) :
    polarGradSq (v ∘ polarMap) p = graphGradSq v (polarMap p) := by
  rw [polarGradSq_def, graphGradSq_def, polarRho_comp_polarMap hv, polarTheta_comp_polarMap hv]
  set vx := partialX v (polarMap p); set vy := partialY v (polarMap p)
  set c := Real.cos p.2; set s := Real.sin p.2
  calc (vx * c + vy * s) ^ 2 + p.1⁻¹ ^ 2 * (p.1 * (-vx * s + vy * c)) ^ 2
      = (vx ^ 2 + vy ^ 2) * (c ^ 2 + s ^ 2) := by field_simp [hp]; ring
    _ = vx ^ 2 + vy ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem diff_comp_polarMap_eventually (hv : ContDiffAt ℝ 2 v (polarMap p)) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ v (polarMap q) :=
  (continuous_polarMap.continuousAt.eventually (hv.eventually (by decide))).mono fun _ hq ↦
    hq.differentiableAt (by norm_num)

private theorem polarRho_comp_eventually (hv : ContDiffAt ℝ 2 v (polarMap p)) :
    polarRho (v ∘ polarMap) =ᶠ[𝓝 p] fun q ↦
      partialX v (polarMap q) * Real.cos q.2 + partialY v (polarMap q) * Real.sin q.2 :=
  (diff_comp_polarMap_eventually hv).mono fun _ hq ↦ polarRho_comp_polarMap hq

private theorem diff_polarMap_comp {f : ℝ² → ℝ} (hf : DifferentiableAt ℝ f (polarMap p)) :
    DifferentiableAt ℝ (fun q ↦ f (polarMap q)) p := hf.comp p (diff_polarMap p)

private theorem diff_snd_comp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' p.2) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ g q.2) p :=
  (hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).differentiableAt

private theorem diff_mul_angular {f : ℝ² → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hf : DifferentiableAt ℝ f (polarMap p)) (hg : HasDerivAt g g' p.2) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f (polarMap q) * g q.2) p :=
  (diff_polarMap_comp hf).fun_mul (diff_snd_comp hg)

private theorem polarRho_mul_angular {f : ℝ² → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hf : DifferentiableAt ℝ f (polarMap p)) (hg : HasDerivAt g g' p.2) :
    polarRho (fun q ↦ f (polarMap q) * g q.2) p =
      g p.2 * (partialX f (polarMap p) * Real.cos p.2 +
        partialY f (polarMap p) * Real.sin p.2) := by
  rw [polarRho_mul (diff_polarMap_comp hf) (diff_snd_comp hg), polarRho_angular hg]
  change _ * 0 + g p.2 * polarRho (f ∘ polarMap) p = _; rw [polarRho_comp_polarMap hf]; ring

private theorem polarTheta_mul_angular {f : ℝ² → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hf : DifferentiableAt ℝ f (polarMap p)) (hg : HasDerivAt g g' p.2) :
    polarTheta (fun q ↦ f (polarMap q) * g q.2) p =
      f (polarMap p) * g' + g p.2 * (p.1 * (-partialX f (polarMap p) * Real.sin p.2 +
        partialY f (polarMap p) * Real.cos p.2)) := by
  rw [polarTheta_mul (diff_polarMap_comp hf) (diff_snd_comp hg), polarTheta_angular hg]
  change f (polarMap p) * g' + g p.2 * polarTheta (f ∘ polarMap) p = _
  rw [polarTheta_comp_polarMap hf]

/-- Second radial partial derivative of a `C²` pullback `v ∘ polarMap`. -/
theorem polarRhoRho_comp_polarMap (hv : ContDiffAt ℝ 2 v (polarMap p)) :
    polarRhoRho (v ∘ polarMap) p =
      Real.cos p.2 ^ 2 * partialXX v (polarMap p) +
        2 * Real.cos p.2 * Real.sin p.2 * partialXY v (polarMap p) +
        Real.sin p.2 ^ 2 * partialYY v (polarMap p) := by
  obtain ⟨hdx, hdy⟩ := differentiableAt_partials_of_contDiffAt hv
  rw [polarRhoRho_def, polarRho_congr_nhds (polarRho_comp_eventually hv),
    polarRho_add (diff_mul_angular hdx (Real.hasDerivAt_cos p.2))
      (diff_mul_angular hdy (Real.hasDerivAt_sin p.2)),
    polarRho_mul_angular hdx (Real.hasDerivAt_cos p.2),
    polarRho_mul_angular hdy (Real.hasDerivAt_sin p.2),
    ← partialXX_def, ← partialXY_def, ← partialYY_def, partialX_partialY_eq_partialXY hv]; ring

/-- Mixed second partial derivative `∂_θ ∂_ρ` of a `C²` pullback `v ∘ polarMap`. -/
theorem polarRhoTheta_comp_polarMap (hv : ContDiffAt ℝ 2 v (polarMap p)) :
    polarRhoTheta (v ∘ polarMap) p =
      p.1 * (-Real.cos p.2 * Real.sin p.2 * partialXX v (polarMap p) +
          (Real.cos p.2 ^ 2 - Real.sin p.2 ^ 2) * partialXY v (polarMap p) +
          Real.cos p.2 * Real.sin p.2 * partialYY v (polarMap p)) +
        (-partialX v (polarMap p) * Real.sin p.2 + partialY v (polarMap p) * Real.cos p.2) := by
  obtain ⟨hdx, hdy⟩ := differentiableAt_partials_of_contDiffAt hv
  rw [polarRhoTheta_def, polarTheta_congr_nhds (polarRho_comp_eventually hv),
    polarTheta_add (diff_mul_angular hdx (Real.hasDerivAt_cos p.2))
      (diff_mul_angular hdy (Real.hasDerivAt_sin p.2)),
    polarTheta_mul_angular hdx (Real.hasDerivAt_cos p.2),
    polarTheta_mul_angular hdy (Real.hasDerivAt_sin p.2),
    ← partialXX_def, ← partialXY_def, ← partialYY_def, partialX_partialY_eq_partialXY hv]; ring

/-- Second angular partial derivative `∂_{θθ}` of a `C²` pullback `v ∘ polarMap`. -/
theorem polarThetaTheta_comp_polarMap (hv : ContDiffAt ℝ 2 v (polarMap p)) :
    polarThetaTheta (v ∘ polarMap) p =
      p.1 ^ 2 * (Real.sin p.2 ^ 2 * partialXX v (polarMap p) -
          2 * Real.cos p.2 * Real.sin p.2 * partialXY v (polarMap p) +
          Real.cos p.2 ^ 2 * partialYY v (polarMap p)) -
        p.1 * (partialX v (polarMap p) * Real.cos p.2 +
          partialY v (polarMap p) * Real.sin p.2) := by
  obtain ⟨hdx, hdy⟩ := differentiableAt_partials_of_contDiffAt hv
  have h1 := diff_mul_angular hdy (Real.hasDerivAt_cos p.2)
  have h2 := diff_mul_angular hdx (Real.hasDerivAt_sin p.2)
  have hev : polarTheta (v ∘ polarMap) =ᶠ[𝓝 p] fun q ↦
      q.1 * (partialY v (polarMap q) * Real.cos q.2 - partialX v (polarMap q) * Real.sin q.2) :=
    (diff_comp_polarMap_eventually hv).mono fun q hq ↦ by rw [polarTheta_comp_polarMap hq]; ring
  rw [polarThetaTheta_def, polarTheta_congr_nhds hev,
    polarTheta_mul (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).differentiableAt (h1.fun_sub h2),
    polarTheta_radial (hasDerivAt_id' p.1), polarTheta_sub h1 h2,
    polarTheta_mul_angular hdy (Real.hasDerivAt_cos p.2),
    polarTheta_mul_angular hdx (Real.hasDerivAt_sin p.2),
    ← partialXX_def, ← partialXY_def, ← partialYY_def, partialX_partialY_eq_partialXY hv]; ring

/-- **Exact polar-to-Cartesian minimal surface PDE bridge**: at any `C²` point `polarMap p` with
`p.1 ≠ 0`, `polarMinimalGraphOp (v ∘ polarMap) p = minimalGraphOp v (polarMap p)`. -/
theorem polarMinimalGraphOp_comp_polarMap (hv : ContDiffAt ℝ 2 v (polarMap p)) (hp : p.1 ≠ 0) :
    polarMinimalGraphOp (v ∘ polarMap) p = minimalGraphOp v (polarMap p) := by
  have hv1 := hv.differentiableAt (by norm_num)
  set c := Real.cos p.2; set s := Real.sin p.2
  set vx := partialX v (polarMap p); set vy := partialY v (polarMap p)
  set vxx := partialXX v (polarMap p); set vxy := partialXY v (polarMap p)
  set vyy := partialYY v (polarMap p); set a := vx * c + vy * s; set b := -vx * s + vy * c
  set Hrr := c ^ 2 * vxx + 2 * c * s * vxy + s ^ 2 * vyy
  set Hrθ := -c * s * vxx + (c ^ 2 - s ^ 2) * vxy + c * s * vyy
  set Hθθ := s ^ 2 * vxx - 2 * c * s * vxy + c ^ 2 * vyy
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
  have hbc : b * c + a * s = vy := by dsimp only [a, b]; linear_combination vy * hcs
  have hbs : b * s - a * c = -vx := by dsimp only [a, b]; linear_combination -vx * hcs
  rw [polarMinimalGraphOp_def, minimalGraphOp_def, polarRho_comp_polarMap hv1,
    polarTheta_comp_polarMap hv1, polarRhoRho_comp_polarMap hv, polarRhoTheta_comp_polarMap hv,
    polarThetaTheta_comp_polarMap hv]
  calc (1 + p.1⁻¹ ^ 2 * (p.1 * b) ^ 2) * Hrr -
          2 * p.1⁻¹ ^ 2 * a * (p.1 * b) * (p.1 * Hrθ + b - p.1⁻¹ * (p.1 * b)) +
          p.1⁻¹ ^ 2 * (1 + a ^ 2) * (p.1 ^ 2 * Hθθ - p.1 * a + p.1 * a)
      = (1 + b ^ 2) * Hrr - 2 * a * b * Hrθ + (1 + a ^ 2) * Hθθ := by field_simp [hp]; ring
    _ = (c ^ 2 + s ^ 2) * (vxx + vyy) + (b * c + a * s) ^ 2 * vxx +
          2 * (b * c + a * s) * (b * s - a * c) * vxy + (b * s - a * c) ^ 2 * vyy := by
        dsimp only [Hrr, Hrθ, Hθθ]; ring
    _ = (1 + vy ^ 2) * vxx - 2 * vx * vy * vxy + (1 + vx ^ 2) * vyy := by
        rw [hcs, hbc, hbs]; ring
end PolarCartesianBridge

/-- Pullback of a Cartesian minimal graph `IsMinimalGraphOn v Ω` along `polarMap` is a polar
minimal graph `IsPolarMinimalGraphOn (v ∘ polarMap) S` on any open `S ⊆ polarCover` mapping
into `Ω`. -/
theorem isPolarMinimalGraphOn_comp_polarMap {v : ℝ² → ℝ} {Ω : Set ℝ²} {S : Set (ℝ × ℝ)}
    (hv : IsMinimalGraphOn v Ω) (hS : IsOpen S) (hP : S ⊆ polarCover)
    (hmap : Set.MapsTo polarMap S Ω) : IsPolarMinimalGraphOn (v ∘ polarMap) S where
  isOpen_domain := hS
  subset_polarCover := hP
  contDiffOn := hv.contDiffOn.comp contDiff_polarMap.contDiffOn hmap
  minimal_pde p hp := by
    rw [polarMinimalGraphOp_comp_polarMap
      (hv.contDiffOn.contDiffAt (hv.isOpen_domain.mem_nhds (hmap hp)))
      (mem_polarCover_iff.mp (hP hp)).ne', hv.minimal_pde (polarMap p) (hmap hp)]

/-! ### Sheet separation, disjoint sheets, and `N`-valued minimal graphs -/

/-- Vertical sheet separation `w(u)(ρ, θ) = u (ρ, θ + 2π) - u (ρ, θ)` between consecutive sheets. -/
noncomputable def sheetSeparation (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  u (ρ, θ + 2 * Real.pi) - u (ρ, θ)

/-- Unfolding identity for `sheetSeparation`. -/
theorem sheetSeparation_def (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    sheetSeparation u ρ θ = u (ρ, θ + 2 * Real.pi) - u (ρ, θ) := by rfl

/-- Negation `u ↦ -u` negates `sheetSeparation`. -/
@[simp, grind =] theorem sheetSeparation_neg (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    sheetSeparation (-u) ρ θ = -sheetSeparation u ρ θ := by
  simp only [sheetSeparation_def, Pi.neg_apply]; ring

/-- Adding a constant `u ↦ u + c` leaves `sheetSeparation` invariant. -/
@[simp] theorem sheetSeparation_add_const (u : ℝ × ℝ → ℝ) (c ρ θ : ℝ) :
    sheetSeparation (fun p ↦ u p + c) ρ θ = sheetSeparation u ρ θ := by
  simp only [sheetSeparation_def]; ring

/-- Sheet separation vanishes for constant functions. -/
@[simp] theorem sheetSeparation_const (c ρ θ : ℝ) :
    sheetSeparation (fun _ : ℝ × ℝ ↦ c) ρ θ = 0 := by simp only [sheetSeparation_def, sub_self]

/-- Sheet separation vanishes for purely radial functions `p ↦ f p.1`. -/
@[simp] theorem sheetSeparation_radial (f : ℝ → ℝ) (ρ θ : ℝ) :
    sheetSeparation (fun p : ℝ × ℝ ↦ f p.1) ρ θ = 0 := by simp only [sheetSeparation_def, sub_self]

/-- Analytic embeddedness condition on a polar domain `S`: distinct sheets above the same base
point (angles differing by a nonzero integer multiple of `2π`) never share the same height. -/
def HasDisjointSheetsOn (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃ρ θ₁ θ₂ : ℝ⦄, (ρ, θ₁) ∈ S → (ρ, θ₂) ∈ S →
    (∃ k : ℤ, k ≠ 0 ∧ θ₂ = θ₁ + k * (2 * Real.pi)) → u (ρ, θ₁) ≠ u (ρ, θ₂)

/-- Unfolding equivalence for `HasDisjointSheetsOn u S`. -/
theorem hasDisjointSheetsOn_iff (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    HasDisjointSheetsOn u S ↔
      ∀ ⦃ρ θ₁ θ₂ : ℝ⦄, (ρ, θ₁) ∈ S → (ρ, θ₂) ∈ S →
        (∃ k : ℤ, k ≠ 0 ∧ θ₂ = θ₁ + k * (2 * Real.pi)) → u (ρ, θ₁) ≠ u (ρ, θ₂) := Iff.rfl

/-- Shift-form characterization of `MinimalSurface.HasDisjointSheetsOn`. -/
theorem hasDisjointSheetsOn_iff_shift (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    HasDisjointSheetsOn u S ↔
      ∀ ⦃ρ θ : ℝ⦄ ⦃k : ℤ⦄, k ≠ 0 → (ρ, θ) ∈ S → (ρ, θ + k * (2 * Real.pi)) ∈ S →
        u (ρ, θ) ≠ u (ρ, θ + k * (2 * Real.pi)) :=
  ⟨fun h _ _ k hk h1 h2 ↦ h h1 h2 ⟨k, hk, rfl⟩,
    fun h _ _ _ h1 h2 ⟨_, hk, hθ⟩ ↦ hθ ▸ h hk h1 (hθ ▸ h2)⟩

section DisjointSheetsAPI
variable {u v : ℝ × ℝ → ℝ} {S S' : Set (ℝ × ℝ)}
/-- Monotonicity of `HasDisjointSheetsOn` under restriction to a subdomain. -/
theorem HasDisjointSheetsOn.mono (hu : HasDisjointSheetsOn u S) (hsub : S' ⊆ S) :
    HasDisjointSheetsOn u S' := fun _ _ _ h1 h2 hk ↦ hu (hsub h1) (hsub h2) hk

/-- Vertical reflection `u ↦ -u` preserves `HasDisjointSheetsOn`. -/
theorem HasDisjointSheetsOn.neg (hu : HasDisjointSheetsOn u S) : HasDisjointSheetsOn (-u) S :=
  fun _ _ _ h1 h2 hk heq ↦ hu h1 h2 hk (neg_injective heq)

/-- Vertical translation `u ↦ u + c` preserves `HasDisjointSheetsOn`. -/
theorem HasDisjointSheetsOn.add_const (hu : HasDisjointSheetsOn u S) (c : ℝ) :
    HasDisjointSheetsOn (fun p ↦ u p + c) S :=
  fun _ _ _ h1 h2 hk heq ↦ hu h1 h2 hk (add_right_cancel heq)

/-- `HasDisjointSheetsOn` is preserved under pointwise agreement on `S`. -/
theorem HasDisjointSheetsOn.congr (hu : HasDisjointSheetsOn u S) (heq : Set.EqOn u v S) :
    HasDisjointSheetsOn v S :=
  fun _ _ _ h1 h2 hk hv ↦ hu h1 h2 hk ((heq h1).trans (hv.trans (heq h2).symm))
end DisjointSheetsAPI

/-- On any open polar sector of angular width `θ₂ - θ₁ ≤ 2π`, distinct sheets cannot both lie in
the sector, so `HasDisjointSheetsOn u (polarDomain r₁ r₂ θ₁ θ₂)` holds for every function `u`. -/
theorem hasDisjointSheetsOn_polarDomain_of_width_le (u : ℝ × ℝ → ℝ) {r₁ r₂ θ₁ θ₂ : ℝ}
    (hwidth : θ₂ - θ₁ ≤ 2 * Real.pi) : HasDisjointSheetsOn u (polarDomain r₁ r₂ θ₁ θ₂) := by
  intro ρ φ₁ φ₂ h1 h2 ⟨k, hk0, hφ⟩ _
  rw [mem_polarDomain_iff] at h1 h2
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast (by nlinarith : (k : ℝ) < 1),
    by exact_mod_cast (by nlinarith : (-1 : ℝ) < (k : ℝ))⟩
  omega

/-- Open `N`-valued polar domain `(r₁, r₂) × (-π N, π N) ⊂ ℝ × ℝ`. -/
noncomputable def polarNValuedDomain (r₁ r₂ : ℝ) (N : ℕ) : Set (ℝ × ℝ) :=
  polarDomain r₁ r₂ (-(Real.pi * N)) (Real.pi * N)

/-- Unfolding identity for `polarNValuedDomain`. -/
theorem polarNValuedDomain_def (r₁ r₂ : ℝ) (N : ℕ) :
    polarNValuedDomain r₁ r₂ N = polarDomain r₁ r₂ (-(Real.pi * N)) (Real.pi * N) := by rfl

/-- Membership characterization for `polarNValuedDomain r₁ r₂ N`. -/
@[simp, grind =] theorem mem_polarNValuedDomain_iff {r₁ r₂ : ℝ} {N : ℕ} {p : ℝ × ℝ} :
    p ∈ polarNValuedDomain r₁ r₂ N ↔
      r₁ < p.1 ∧ p.1 < r₂ ∧ -(Real.pi * N) < p.2 ∧ p.2 < Real.pi * N := by
  rw [polarNValuedDomain_def, mem_polarDomain_iff]

/-- Every `N`-valued polar domain `polarNValuedDomain r₁ r₂ N` is open in `ℝ × ℝ`. -/
theorem isOpen_polarNValuedDomain (r₁ r₂ : ℝ) (N : ℕ) : IsOpen (polarNValuedDomain r₁ r₂ N) :=
  isOpen_polarDomain _ _ _ _

/-- When `0 ≤ r₁`, `polarNValuedDomain r₁ r₂ N` is contained in `polarCover`. -/
theorem polarNValuedDomain_subset_polarCover {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) (N : ℕ) :
    polarNValuedDomain r₁ r₂ N ⊆ polarCover := polarDomain_subset_polarCover hr₁ _ _ _

/-- Monotonicity of `polarNValuedDomain` in radial endpoints and sheet count `N`. -/
theorem polarNValuedDomain_mono {r₁ r₂ s₁ s₂ : ℝ} {M N : ℕ} (hr₁ : s₁ ≤ r₁) (hr₂ : r₂ ≤ s₂)
    (hMN : M ≤ N) : polarNValuedDomain r₁ r₂ M ⊆ polarNValuedDomain s₁ s₂ N := by
  have hpiN : Real.pi * M ≤ Real.pi * N :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMN) Real.pi_pos.le
  exact polarDomain_mono hr₁ hr₂ (neg_le_neg hpiN) hpiN

/-- Exact nonemptiness criterion for `polarNValuedDomain r₁ r₂ N`: `r₁ < r₂` and `0 < N`. -/
theorem polarNValuedDomain_nonempty_iff {r₁ r₂ : ℝ} {N : ℕ} :
    (polarNValuedDomain r₁ r₂ N).Nonempty ↔ r₁ < r₂ ∧ 0 < N := by
  rw [polarNValuedDomain_def, polarDomain_nonempty_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun hN ↦ ?_⟩
  · exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < N)
  · have : (0 : ℝ) < N := by exact_mod_cast hN
    nlinarith [Real.pi_pos]

/-- An `N`-valued minimal graph over the planar annulus `A(r₁, r₂)` (`0 < r₁ < r₂`). -/
structure MultiValuedMinimalGraph (u : ℝ × ℝ → ℝ) (r₁ r₂ : ℝ) (N : ℕ) : Prop where
  /-- Inner radius is strictly positive. -/
  r₁_pos : 0 < r₁
  /-- Inner radius is strictly less than outer radius. -/
  r₁_lt_r₂ : r₁ < r₂
  /-- `u` solves the polar minimal surface PDE on `(r₁, r₂) × (-π N, π N)`. -/
  isPolarMinimalGraph : IsPolarMinimalGraphOn u (polarNValuedDomain r₁ r₂ N)

/-- Fieldwise characterization of `MultiValuedMinimalGraph u r₁ r₂ N`. -/
@[simp, grind =] theorem multiValuedMinimalGraph_iff (u : ℝ × ℝ → ℝ) (r₁ r₂ : ℝ) (N : ℕ) :
    MultiValuedMinimalGraph u r₁ r₂ N ↔
      0 < r₁ ∧ r₁ < r₂ ∧ IsPolarMinimalGraphOn u (polarNValuedDomain r₁ r₂ N) :=
  ⟨fun h ↦ ⟨h.r₁_pos, h.r₁_lt_r₂, h.isPolarMinimalGraph⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- An **embedded** `N`-valued minimal graph over `A(r₁, r₂)` (`0 < r₁ < r₂`): a
`MultiValuedMinimalGraph` whose sheets are pairwise disjoint on `polarNValuedDomain r₁ r₂ N`. -/
structure EmbeddedMultiValuedMinimalGraph (u : ℝ × ℝ → ℝ) (r₁ r₂ : ℝ) (N : ℕ) : Prop
    extends MultiValuedMinimalGraph u r₁ r₂ N where
  /-- Distinct sheets over the same planar point have distinct heights. -/
  disjoint_sheets : HasDisjointSheetsOn u (polarNValuedDomain r₁ r₂ N)

/-- Fieldwise characterization of `EmbeddedMultiValuedMinimalGraph u r₁ r₂ N`. -/
@[simp, grind =] theorem embeddedMultiValuedMinimalGraph_iff (u : ℝ × ℝ → ℝ) (r₁ r₂ : ℝ) (N : ℕ) :
    EmbeddedMultiValuedMinimalGraph u r₁ r₂ N ↔
      MultiValuedMinimalGraph u r₁ r₂ N ∧ HasDisjointSheetsOn u (polarNValuedDomain r₁ r₂ N) :=
  ⟨fun h ↦ ⟨h.toMultiValuedMinimalGraph, h.disjoint_sheets⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

section MultiValuedAPI
variable {u : ℝ × ℝ → ℝ} {r₁ r₂ s₁ s₂ : ℝ} {M N : ℕ}
/-- Restricting a multi-valued minimal graph to a smaller concentric sub-annulus. -/
theorem MultiValuedMinimalGraph.mono_radii (hu : MultiValuedMinimalGraph u r₁ r₂ N)
    (hs₁ : r₁ ≤ s₁) (hs₂ : s₂ ≤ r₂) (hs : s₁ < s₂) : MultiValuedMinimalGraph u s₁ s₂ N :=
  ⟨hu.r₁_pos.trans_le hs₁, hs, hu.isPolarMinimalGraph.mono
    (polarNValuedDomain_mono hs₁ hs₂ le_rfl) (isOpen_polarNValuedDomain s₁ s₂ N)⟩

/-- Restricting a multi-valued minimal graph to fewer sheets `M ≤ N`. -/
theorem MultiValuedMinimalGraph.mono_N (hu : MultiValuedMinimalGraph u r₁ r₂ N) (hMN : M ≤ N) :
    MultiValuedMinimalGraph u r₁ r₂ M :=
  ⟨hu.r₁_pos, hu.r₁_lt_r₂, hu.isPolarMinimalGraph.mono
    (polarNValuedDomain_mono le_rfl le_rfl hMN) (isOpen_polarNValuedDomain r₁ r₂ M)⟩

/-- Vertical reflection `u ↦ -u` preserves `MultiValuedMinimalGraph`. -/
theorem MultiValuedMinimalGraph.neg (hu : MultiValuedMinimalGraph u r₁ r₂ N) :
    MultiValuedMinimalGraph (-u) r₁ r₂ N := ⟨hu.r₁_pos, hu.r₁_lt_r₂, hu.isPolarMinimalGraph.neg⟩

/-- Vertical translation `u ↦ u + c` preserves `MultiValuedMinimalGraph`. -/
theorem MultiValuedMinimalGraph.add_const (hu : MultiValuedMinimalGraph u r₁ r₂ N) (c : ℝ) :
    MultiValuedMinimalGraph (fun p ↦ u p + c) r₁ r₂ N :=
  ⟨hu.r₁_pos, hu.r₁_lt_r₂, hu.isPolarMinimalGraph.add_const c⟩

/-- Restricting an embedded multi-valued minimal graph to a smaller concentric sub-annulus. -/
theorem EmbeddedMultiValuedMinimalGraph.mono_radii (hu : EmbeddedMultiValuedMinimalGraph u r₁ r₂ N)
    (hs₁ : r₁ ≤ s₁) (hs₂ : s₂ ≤ r₂) (hs : s₁ < s₂) : EmbeddedMultiValuedMinimalGraph u s₁ s₂ N :=
  ⟨hu.toMultiValuedMinimalGraph.mono_radii hs₁ hs₂ hs,
    hu.disjoint_sheets.mono (polarNValuedDomain_mono hs₁ hs₂ le_rfl)⟩

/-- Restricting an embedded multi-valued minimal graph to fewer sheets `M ≤ N`. -/
theorem EmbeddedMultiValuedMinimalGraph.mono_N (hu : EmbeddedMultiValuedMinimalGraph u r₁ r₂ N)
    (hMN : M ≤ N) : EmbeddedMultiValuedMinimalGraph u r₁ r₂ M :=
  ⟨hu.toMultiValuedMinimalGraph.mono_N hMN,
    hu.disjoint_sheets.mono (polarNValuedDomain_mono le_rfl le_rfl hMN)⟩

/-- Vertical reflection `u ↦ -u` preserves `EmbeddedMultiValuedMinimalGraph`. -/
theorem EmbeddedMultiValuedMinimalGraph.neg (hu : EmbeddedMultiValuedMinimalGraph u r₁ r₂ N) :
    EmbeddedMultiValuedMinimalGraph (-u) r₁ r₂ N :=
  ⟨hu.toMultiValuedMinimalGraph.neg, hu.disjoint_sheets.neg⟩

/-- Vertical translation `u ↦ u + c` preserves `EmbeddedMultiValuedMinimalGraph`. -/
theorem EmbeddedMultiValuedMinimalGraph.add_const (hu : EmbeddedMultiValuedMinimalGraph u r₁ r₂ N)
    (c : ℝ) : EmbeddedMultiValuedMinimalGraph (fun p ↦ u p + c) r₁ r₂ N :=
  ⟨hu.toMultiValuedMinimalGraph.add_const c, hu.disjoint_sheets.add_const c⟩
end MultiValuedAPI

/-! ### Equivalence of analytic sheet disjointness and 3D geometric injectivity -/

/-- For a function `u` with disjoint sheets on `S ⊆ polarCover`, two lifted 3D points over
`(ρ₁, θ₁), (ρ₂, θ₂) ∈ S` coincide in `ℝ³` iff `ρ₁ = ρ₂` and `θ₁ = θ₂`. -/
theorem polarGraphPoint_eq_iff_of_disjointSheets {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : S ⊆ polarCover) (hdisj : HasDisjointSheetsOn u S)
    {ρ₁ θ₁ ρ₂ θ₂ : ℝ} (hp₁ : (ρ₁, θ₁) ∈ S) (hp₂ : (ρ₂, θ₂) ∈ S) :
    polarGraphPoint u ρ₁ θ₁ = polarGraphPoint u ρ₂ θ₂ ↔ ρ₁ = ρ₂ ∧ θ₁ = θ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  rw [polarGraphPoint_eq_iff, polarCoords_eq_iff (mem_polarCover_iff.mp (hS hp₁))
    (mem_polarCover_iff.mp (hS hp₂))] at h
  rcases h with ⟨⟨rfl, k, hk⟩, hu⟩
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact ⟨rfl, hk.symm⟩
  · exact False.elim (hdisj hp₁ hp₂ ⟨k, hk0, hk⟩ hu)

/-- Exact equivalence between geometric injectivity (`Set.InjOn`) of the 3D polar lift on
`S ⊆ polarCover` and the analytic disjoint-sheets condition `HasDisjointSheetsOn u S`. -/
theorem injOn_polarGraphPoint_iff {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : S ⊆ polarCover) :
    Set.InjOn (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) S ↔ HasDisjointSheetsOn u S := by
  constructor
  · intro hinj ρ θ₁ θ₂ hp₁ hp₂ ⟨k, hk0, hθ⟩ hu
    subst hθ
    have hpt := polarGraphPoint_eq_iff.mpr ⟨(polarCoords_add_int_mul_two_pi ρ θ₁ k).symm, hu⟩
    have hθeq : θ₁ = θ₁ + k * (2 * Real.pi) := congrArg Prod.snd (hinj hp₁ hp₂ hpt)
    rcases mul_eq_zero.mp (show (k : ℝ) * (2 * Real.pi) = 0 by linarith) with hk | h2pi
    · exact hk0 (Int.cast_eq_zero.mp hk)
    · linarith [Real.pi_pos]
  · intro hdisj p₁ hp₁ p₂ hp₂ hpt
    obtain ⟨hρ, hθ⟩ := (polarGraphPoint_eq_iff_of_disjointSheets hS hdisj hp₁ hp₂).mp hpt
    exact Prod.ext hρ hθ

/-- If `HasDisjointSheetsOn u S` and `(ρ, θ), (ρ, θ + 2π) ∈ S`, then `sheetSeparation u ρ θ ≠ 0`. -/
theorem sheetSeparation_ne_zero_of_disjointSheets {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hdisj : HasDisjointSheetsOn u S) {ρ θ : ℝ}
    (hp₁ : (ρ, θ) ∈ S) (hp₂ : (ρ, θ + 2 * Real.pi) ∈ S) : sheetSeparation u ρ θ ≠ 0 := by
  rw [sheetSeparation_def]
  exact fun hsub ↦ hdisj hp₁ hp₂ ⟨1, one_ne_zero, by simp⟩ (by linarith)

/-- If `2 ≤ N` and `sheetSeparation u ρ (-π) = 0` for `ρ ∈ (r₁, r₂)`, then `u` fails
`HasDisjointSheetsOn` on `polarNValuedDomain r₁ r₂ N`. -/
theorem not_hasDisjointSheetsOn_of_sheetSeparation_eq_zero {u : ℝ × ℝ → ℝ} {r₁ r₂ ρ : ℝ}
    {N : ℕ} (hN : 2 ≤ N) (hρ₁ : r₁ < ρ) (hρ₂ : ρ < r₂)
    (hsep : sheetSeparation u ρ (-Real.pi) = 0) :
    ¬ HasDisjointSheetsOn u (polarNValuedDomain r₁ r₂ N) := by
  intro hdisj
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine sheetSeparation_ne_zero_of_disjointSheets hdisj ?_ ?_ hsep
  · rw [mem_polarNValuedDomain_iff]; refine ⟨hρ₁, hρ₂, by nlinarith, by nlinarith⟩
  · rw [mem_polarNValuedDomain_iff]; refine ⟨hρ₁, hρ₂, by nlinarith, by nlinarith⟩

/-! ### The standard helicoid and positive/negative/sharpness witnesses -/

/-- The standard helicoid of pitch `c : ℝ` in polar coordinates: `u_c(ρ, θ) = c * θ`. -/
def helicoidPolar (c : ℝ) (p : ℝ × ℝ) : ℝ := c * p.2

/-- Unfolding identity for `helicoidPolar`. -/
theorem helicoidPolar_def (c : ℝ) : helicoidPolar c = fun p : ℝ × ℝ ↦ c * p.2 := by rfl

/-- Pointwise evaluation formula `helicoidPolar c p = c * p.2`. -/
@[simp, grind =] theorem helicoidPolar_apply (c : ℝ) (p : ℝ × ℝ) :
    helicoidPolar c p = c * p.2 := by rfl

section HelicoidCalc
variable (c : ℝ) (p : ℝ × ℝ)
/-- The radial partial derivative of `helicoidPolar c` vanishes identically. -/
@[simp] theorem polarRho_helicoidPolar : polarRho (helicoidPolar c) p = 0 := by
  rw [helicoidPolar_def]; exact polarRho_angular ((hasDerivAt_id' p.2).const_mul c)

/-- The angular partial derivative of `helicoidPolar c` equals the pitch `c`. -/
@[simp] theorem polarTheta_helicoidPolar : polarTheta (helicoidPolar c) p = c := by
  rw [helicoidPolar_def]
  exact (polarTheta_angular ((hasDerivAt_id' p.2).const_mul c)).trans (mul_one c)

/-- The second radial partial derivative of `helicoidPolar c` vanishes identically. -/
@[simp] theorem polarRhoRho_helicoidPolar : polarRhoRho (helicoidPolar c) p = 0 :=
  (congrArg (polarRho · p) (funext (polarRho_helicoidPolar c))).trans (polarRho_const 0 p)

/-- The mixed polar partial derivative of `helicoidPolar c` vanishes identically. -/
@[simp] theorem polarRhoTheta_helicoidPolar : polarRhoTheta (helicoidPolar c) p = 0 :=
  (congrArg (polarTheta · p) (funext (polarRho_helicoidPolar c))).trans (polarTheta_const 0 p)

/-- The second angular partial derivative of `helicoidPolar c` vanishes identically. -/
@[simp] theorem polarThetaTheta_helicoidPolar : polarThetaTheta (helicoidPolar c) p = 0 :=
  (congrArg (polarTheta · p) (funext (polarTheta_helicoidPolar c))).trans (polarTheta_const c p)

/-- Intrinsic polar gradient norm squared of `helicoidPolar c`: `p.1⁻¹ ^ 2 * c ^ 2`. -/
@[simp] theorem polarGradSq_helicoidPolar :
    polarGradSq (helicoidPolar c) p = p.1⁻¹ ^ 2 * c ^ 2 := by
  simp only [polarGradSq_def, polarRho_helicoidPolar, polarTheta_helicoidPolar]; ring

/-- `polarMinimalGraphOp` vanishes identically on `helicoidPolar c`. -/
@[simp] theorem polarMinimalGraphOp_helicoidPolar :
    polarMinimalGraphOp (helicoidPolar c) p = 0 := by
  simp only [polarMinimalGraphOp_def, polarRho_helicoidPolar, polarTheta_helicoidPolar,
    polarRhoRho_helicoidPolar, polarRhoTheta_helicoidPolar, polarThetaTheta_helicoidPolar]; ring
end HelicoidCalc

/-- For `c ≠ 0` and `p ∈ polarCover`, `polarGradSq (helicoidPolar c) p` is strictly positive. -/
theorem polarGradSq_helicoidPolar_pos {c : ℝ} (hc : c ≠ 0) {p : ℝ × ℝ} (hp : p ∈ polarCover) :
    0 < polarGradSq (helicoidPolar c) p := by
  rw [polarGradSq_helicoidPolar]
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr (mem_polarCover_iff.mp hp))) (sq_pos_of_ne_zero hc)

/-- Constant sheet separation of `helicoidPolar c`: `w(u_c)(ρ, θ) = 2 * π * c`. -/
@[simp] theorem sheetSeparation_helicoidPolar (c ρ θ : ℝ) :
    sheetSeparation (helicoidPolar c) ρ θ = 2 * Real.pi * c := by
  rw [sheetSeparation_def, helicoidPolar_apply, helicoidPolar_apply]; ring

/-- For nonzero pitch `c ≠ 0`, the sheet separation of `helicoidPolar c` is nonzero. -/
theorem sheetSeparation_helicoidPolar_ne_zero {c : ℝ} (hc : c ≠ 0) (ρ θ : ℝ) :
    sheetSeparation (helicoidPolar c) ρ θ ≠ 0 := by
  rw [sheetSeparation_helicoidPolar]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hc

/-- For nonzero pitch `c ≠ 0`, `helicoidPolar c` has disjoint sheets on every subset `S`. -/
theorem hasDisjointSheetsOn_helicoidPolar {c : ℝ} (hc : c ≠ 0) (S : Set (ℝ × ℝ)) :
    HasDisjointSheetsOn (helicoidPolar c) S := by
  intro ρ θ₁ θ₂ _ _ ⟨k, hk0, hθ⟩ heq
  rw [helicoidPolar_apply, helicoidPolar_apply, hθ] at heq
  exact mul_ne_zero (mul_ne_zero hc (Int.cast_ne_zero.mpr hk0))
    (mul_ne_zero two_ne_zero Real.pi_pos.ne') (by linarith)

/-- `helicoidPolar c` solves the polar minimal surface PDE on every open `S ⊆ polarCover`. -/
theorem isPolarMinimalGraphOn_helicoidPolar (c : ℝ) {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hP : S ⊆ polarCover) : IsPolarMinimalGraphOn (helicoidPolar c) S where
  isOpen_domain := hS
  subset_polarCover := hP
  contDiffOn := by rw [helicoidPolar_def]; exact (contDiff_const.mul contDiff_snd).contDiffOn
  minimal_pde p _ := polarMinimalGraphOp_helicoidPolar c p

/-- For every pitch `c : ℝ`, `0 < r₁ < r₂`, and `N : ℕ`, `helicoidPolar c` is a
`MultiValuedMinimalGraph` over `A(r₁, r₂)`. -/
theorem multiValuedMinimalGraph_helicoid (c : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (N : ℕ) : MultiValuedMinimalGraph (helicoidPolar c) r₁ r₂ N :=
  ⟨hr₁, hr, isPolarMinimalGraphOn_helicoidPolar c (isOpen_polarNValuedDomain r₁ r₂ N)
    (polarNValuedDomain_subset_polarCover hr₁.le r₂ N)⟩

/-- **Positive witness (The Standard Helicoid)**: for every `c ≠ 0`, `0 < r₁ < r₂`, and `N : ℕ`,
`helicoidPolar c` is an embedded `N`-valued minimal graph over `A(r₁, r₂)`. -/
theorem embeddedMultiValuedMinimalGraph_helicoid {c r₁ r₂ : ℝ} (hc : c ≠ 0)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (N : ℕ) :
    EmbeddedMultiValuedMinimalGraph (helicoidPolar c) r₁ r₂ N :=
  ⟨multiValuedMinimalGraph_helicoid c hr₁ hr N,
    hasDisjointSheetsOn_helicoidPolar hc (polarNValuedDomain r₁ r₂ N)⟩

/-- Global 3D injectivity of the helicoid `helicoidPolar c` (`c ≠ 0`) over `polarCover`. -/
theorem injOn_polarGraphPoint_helicoid {c : ℝ} (hc : c ≠ 0) :
    Set.InjOn (fun p : ℝ × ℝ ↦ polarGraphPoint (helicoidPolar c) p.1 p.2) polarCover :=
  (injOn_polarGraphPoint_iff Set.Subset.rfl).mpr (hasDisjointSheetsOn_helicoidPolar hc polarCover)

/-! ### Negative and sharpness witnesses -/

/-- Sharpness of `2 ≤ N`: on `N = 1`, even `helicoidPolar 0` satisfies `HasDisjointSheetsOn`. -/
theorem hasDisjointSheetsOn_helicoidPolar_zero_one (r₁ r₂ : ℝ) :
    HasDisjointSheetsOn (helicoidPolar 0) (polarNValuedDomain r₁ r₂ 1) := by
  rw [polarNValuedDomain_def]
  exact hasDisjointSheetsOn_polarDomain_of_width_le _ (by simp; linarith)

/-- **Negative witness (zero-pitch helicoid)**: for `r₁ < r₂` and `2 ≤ N`, `helicoidPolar 0`
fails `HasDisjointSheetsOn` on `polarNValuedDomain r₁ r₂ N`. -/
theorem not_hasDisjointSheetsOn_helicoidPolar_zero {r₁ r₂ : ℝ} (hr : r₁ < r₂) {N : ℕ}
    (hN : 2 ≤ N) : ¬ HasDisjointSheetsOn (helicoidPolar 0) (polarNValuedDomain r₁ r₂ N) :=
  not_hasDisjointSheetsOn_of_sheetSeparation_eq_zero (ρ := (r₁ + r₂) / 2) hN
    (by linarith) (by linarith) (by rw [sheetSeparation_helicoidPolar, mul_zero])

/-- **Negative witness separating embedded from non-embedded multi-valued graphs**:
for `r₁ < r₂` and `2 ≤ N`, `helicoidPolar 0` is not an embedded `N`-valued minimal graph. -/
theorem not_embeddedMultiValuedMinimalGraph_helicoidPolar_zero {r₁ r₂ : ℝ} (hr : r₁ < r₂) {N : ℕ}
    (hN : 2 ≤ N) : ¬ EmbeddedMultiValuedMinimalGraph (helicoidPolar 0) r₁ r₂ N :=
  fun h ↦ not_hasDisjointSheetsOn_helicoidPolar_zero hr hN h.disjoint_sheets

/-- Concrete separating witness on `A(1, 2)` with `N = 2`: `helicoidPolar 0` satisfies
`MultiValuedMinimalGraph` yet fails `EmbeddedMultiValuedMinimalGraph`. -/
theorem witness_helicoidPolar_zero_not_embedded :
    MultiValuedMinimalGraph (helicoidPolar 0) 1 2 2 ∧
      ¬ EmbeddedMultiValuedMinimalGraph (helicoidPolar 0) 1 2 2 :=
  ⟨multiValuedMinimalGraph_helicoid 0 zero_lt_one (by norm_num) 2,
    not_embeddedMultiValuedMinimalGraph_helicoidPolar_zero (by norm_num) le_rfl⟩

private theorem hasDerivAt_sq (ρ : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ρ) ρ := by
  simpa using hasDerivAt_pow 2 ρ

private theorem polarRho_radial_sq (p : ℝ × ℝ) :
    polarRho (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 2 * p.1 := polarRho_radial (hasDerivAt_sq p.1)

private theorem polarTheta_radial_sq (p : ℝ × ℝ) :
    polarTheta (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 0 := polarTheta_radial (hasDerivAt_sq p.1)

private theorem polarRhoRho_radial_sq (p : ℝ × ℝ) :
    polarRhoRho (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 2 :=
  (congrArg (polarRho · p) (funext polarRho_radial_sq)).trans <|
    (polarRho_radial ((hasDerivAt_id' p.1).const_mul 2)).trans (mul_one 2)

/-- Exact polar minimal graph operator on the radial paraboloid `p ↦ p.1 ^ 2` away from `ρ = 0`:
`polarMinimalGraphOp (fun q ↦ q.1 ^ 2) p = 4 + 8 * p.1 ^ 2`. -/
theorem polarMinimalGraphOp_radial_sq {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    polarMinimalGraphOp (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 4 + 8 * p.1 ^ 2 := by
  have hrt : polarRhoTheta (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 0 :=
    (congrArg (polarTheta · p) (funext polarRho_radial_sq)).trans
      (polarTheta_radial ((hasDerivAt_id' p.1).const_mul 2))
  have htt : polarThetaTheta (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 0 :=
    (congrArg (polarTheta · p) (funext polarTheta_radial_sq)).trans (polarTheta_const 0 p)
  rw [polarMinimalGraphOp_def, polarRho_radial_sq, polarTheta_radial_sq, polarRhoRho_radial_sq,
    hrt, htt]
  field_simp [hp]; ring

/-- **Negative witness (radial paraboloid on any nonempty domain)**: `p ↦ p.1 ^ 2` is not a polar
minimal graph on any nonempty set `S ⊆ ℝ × ℝ`. -/
theorem not_isPolarMinimalGraphOn_radial_sq_of_nonempty {S : Set (ℝ × ℝ)} (hS : S.Nonempty) :
    ¬ IsPolarMinimalGraphOn (fun p : ℝ × ℝ ↦ p.1 ^ 2) S := by
  intro h; obtain ⟨p, hp⟩ := hS
  have hpde := h.minimal_pde p hp
  rw [polarMinimalGraphOp_radial_sq (mem_polarCover_iff.mp (h.subset_polarCover hp)).ne'] at hpde
  nlinarith [sq_nonneg p.1]

/-- **Negative witness for `IsPolarMinimalGraphOn`**: `p ↦ p.1 ^ 2` fails `IsPolarMinimalGraphOn`
on `polarDomain 1 2 (-1) 1`. -/
theorem not_isPolarMinimalGraphOn_radial_sq :
    ¬ IsPolarMinimalGraphOn (fun p : ℝ × ℝ ↦ p.1 ^ 2) (polarDomain 1 2 (-1) 1) :=
  not_isPolarMinimalGraphOn_radial_sq_of_nonempty
    (polarDomain_nonempty_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- For all `r₁, r₂ : ℝ` and `N : ℕ` with `1 ≤ N`, `q(ρ, θ) = ρ²` fails to be an `N`-valued
minimal graph over `A(r₁, r₂)` (note `0 < r₁ < r₂` is bundled in `MultiValuedMinimalGraph`). -/
theorem not_multiValuedMinimalGraph_radial_sq_of_pos {r₁ r₂ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    ¬ MultiValuedMinimalGraph (fun p : ℝ × ℝ ↦ p.1 ^ 2) r₁ r₂ N := fun h ↦
  not_isPolarMinimalGraphOn_radial_sq_of_nonempty
    (polarNValuedDomain_nonempty_iff.mpr ⟨h.r₁_lt_r₂, hN⟩) h.isPolarMinimalGraph

/-- **Negative witness for `MultiValuedMinimalGraph`**: `p ↦ p.1 ^ 2` is not a 1-valued minimal
graph over `A(1, 2)`. -/
theorem not_multiValuedMinimalGraph_radial_sq :
    ¬ MultiValuedMinimalGraph (fun p : ℝ × ℝ ↦ p.1 ^ 2) 1 2 1 :=
  not_multiValuedMinimalGraph_radial_sq_of_pos (le_refl 1)

/-- **Sharpness witness for `p.1 ≠ 0` in `polarGradSq_comp_polarMap`**: at `(0, 0)`, Mathlib's
totalized `0⁻¹ = 0` drops the angular term, so for `v(x) = x 1` we get
`polarGradSq (v ∘ polarMap) (0, 0) = 0 ≠ 1 = graphGradSq v (polarMap (0, 0))`. -/
theorem witness_polarGradSq_origin_degenerate :
    let v : ℝ² → ℝ := fun x ↦ x 1
    polarGradSq (v ∘ polarMap) (0, 0) = 0 ∧ graphGradSq v (polarMap (0, 0)) = 1 ∧
      polarGradSq (v ∘ polarMap) (0, 0) ≠ graphGradSq v (polarMap (0, 0)) := by
  intro v
  have hv : v = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := rfl
  have hpx : partialX v (polarMap (0, 0)) = 0 := by
    rw [partialX_def, hv, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv]; simp
  have hpy : partialY v (polarMap (0, 0)) = 1 := by
    rw [partialY_def, hv, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv]; simp
  have hρ : polarRho (v ∘ polarMap) (0, 0) = 0 := by
    rw [polarRho_comp_polarMap (hv ▸ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt),
      hpx, hpy]; simp
  have hp : polarGradSq (v ∘ polarMap) (0, 0) = 0 := by rw [polarGradSq_def, hρ]; simp
  have hg : graphGradSq v (polarMap (0, 0)) = 1 := by rw [graphGradSq_def, hpx, hpy]; norm_num
  exact ⟨hp, hg, by rw [hp, hg]; norm_num⟩

/-- **Sharpness witness for `p.1 ≠ 0` in `polarMinimalGraphOp_comp_polarMap`**: at `(0, 0)`,
totalized `0⁻¹ = 0` drops the `ρ⁻¹`-weighted terms, so for `v(x) = x 0 ^ 2 + x 1 ^ 2` we get
`polarMinimalGraphOp (v ∘ polarMap) (0, 0) = 2 ≠ 4 = minimalGraphOp v (polarMap (0, 0))`. -/
theorem witness_polarMinimalGraphOp_origin_degenerate :
    let v : ℝ² → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    polarMinimalGraphOp (v ∘ polarMap) (0, 0) = 2 ∧ minimalGraphOp v (polarMap (0, 0)) = 4 ∧
      polarMinimalGraphOp (v ∘ polarMap) (0, 0) ≠ minimalGraphOp v (polarMap (0, 0)) := by
  intro v
  have hcomp : v ∘ polarMap = fun q : ℝ × ℝ ↦ q.1 ^ 2 := by
    funext q; simp only [v, Function.comp_apply, polarMap_apply, polarCoords_apply_zero,
      polarCoords_apply_one]
    calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
        = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hp : polarMinimalGraphOp (v ∘ polarMap) (0, 0) = 2 := by
    rw [hcomp, polarMinimalGraphOp_def, polarRhoRho_radial_sq]; simp
  have hm : minimalGraphOp v (polarMap (0, 0)) = 4 := by
    rw [polarMap_apply, polarCoords_zero_left]; exact minimalGraphOp_paraboloid_zero
  exact ⟨hp, hm, by rw [hp, hm]; norm_num⟩

end MinimalSurface
