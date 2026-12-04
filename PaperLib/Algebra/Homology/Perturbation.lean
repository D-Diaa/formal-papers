module

public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import TauCeti.Algebra.Homology.SquareZero

/-!
# Homological Perturbation Calculus, Iterated Composition, and Homology Invariance

Given a special contraction $c = (i, p, h)$ of $(M, d_M)$ onto $(N, d_N)$ over a semiring $R$ and
an $R$-linear perturbation $\delta \in \mathrm{End}_R(M)$, `TauCeti` defines the perturbation
operator $X(\delta) = (1 + \delta h)^{-1} \delta$ (`perturbationSeries`), the perturbed retract
differential $d_N'(\delta) = d_N + p \circ X(\delta) \circ i$ (`perturbedDifferential`), and—when
$(d_M + \delta)^2 = d_M^2$ and $1 + \delta h$ is a unit—the perturbed special contraction
$c_\delta$ (`perturb`).

This module develops the full algebraic calculus of homological perturbation theory on top of
`TauCeti.Algebra.Homology.Contraction.Perturbation` and `TauCeti.Algebra.Homology.SquareZero`:

1. **Trivial perturbation and resolvent symmetries**: behavior at $\delta = 0$, transport
   (`copy`) along equalities of differentials, two-sided inverse formulas $1 - X(\delta) h$ for
   $1 + \delta h$ and $1 - h X(\delta)$ for $1 + h \delta$, left resolvent equations
   $(1 + h \delta) \circ i'(\delta) = i$ and $(1 + h \delta) \circ h'(\delta) = h$, symmetric
   factorizations of $h'(\delta)$, and mixed annihilation identities $p \circ i'(\delta) = 1$,
   $h'(\delta) \circ i = 0$, $h'(\delta) \circ h = 0$, and $h \circ h'(\delta) = 0$.
2. **Iterated perturbation composition law**: for sequential perturbations $\delta_1, \delta_2$,
   the multiplicative factorization
   $1 + (\delta_1 + \delta_2) h = (1 + \delta_2 h_1)(1 + \delta_1 h)$
   and unit equivalence, the resolvent addition law
   $X_c(\delta_1 + \delta_2) = X_1 + (1 - X_1 h) X_2 (1 - h X_1)$, and exact equality between the
   two-step perturbation $(c_{\delta_1})_{\delta_2}$ and the single-step perturbation
   $c_{\delta_1 + \delta_2}$ on differentials and all contraction maps (`perturbIterated`).
3. **Homological invariance and nilpotent specializations**: over any ring $R$, when
   $d_M \circ d_M = 0$ and $(d_M + \delta) \circ (d_M + \delta) = 0$ with $1 + \delta h$
   invertible, $p'(\delta)$ and $i'(\delta)$ induce mutually inverse $R$-linear homology
   isomorphisms $H(M, d_M + \delta) \simeq_R H(N, d_N'(\delta))$ (`perturbHomologyEquiv`), with
   unconditional specializations to pointwise locally nilpotent and nilpotent $\delta h$, plus
   explicit `[Nontrivial]` positive and negative witnesses over $\mathbb{Z}$.

## Main declarations

- `TauCeti.LinearSpecialContraction.copy`: transport a `LinearSpecialContraction` along equalities
  of ambient and retract differentials without changing the underlying linear maps.
- `TauCeti.LinearSpecialContraction.perturbationSeries_zero`,
  `TauCeti.LinearSpecialContraction.perturbedDifferential_zero`,
  `TauCeti.LinearSpecialContraction.perturb_zero_copy`: trivial perturbation identities at
  $\delta = 0$.
- `TauCeti.LinearSpecialContraction.isUnit_one_add_homotopy_mul`,
  `TauCeti.LinearSpecialContraction.one_add_mul_homotopy_mul_one_sub`,
  `TauCeti.LinearSpecialContraction.one_sub_mul_one_add_mul_homotopy`,
  `TauCeti.LinearSpecialContraction.ringInverse_one_add_mul_homotopy`,
  `TauCeti.LinearSpecialContraction.one_add_homotopy_mul_mul_one_sub`,
  `TauCeti.LinearSpecialContraction.one_sub_mul_one_add_homotopy_mul`,
  `TauCeti.LinearSpecialContraction.ringInverse_one_add_homotopy_mul`: two-sided inverse and
  `Ring.inverse` formulas for $1 + \delta h$ and $1 + h \delta$.
- `TauCeti.LinearSpecialContraction.one_add_homotopy_mul_comp_perturb_incl`,
  `TauCeti.LinearSpecialContraction.one_add_homotopy_mul_comp_perturb_homotopy`,
  `TauCeti.LinearSpecialContraction.proj_comp_perturb_incl`,
  `TauCeti.LinearSpecialContraction.perturb_homotopy_comp_incl`,
  `TauCeti.LinearSpecialContraction.perturb_homotopy_comp_homotopy`,
  `TauCeti.LinearSpecialContraction.homotopy_comp_perturb_homotopy`: resolvent and mixed
  annihilation symmetries of `c.perturb`.
- `TauCeti.LinearSpecialContraction.one_add_add_mul_homotopy_eq`,
  `TauCeti.LinearSpecialContraction.isUnit_one_add_add_mul_homotopy_iff`,
  `TauCeti.LinearSpecialContraction.perturbationSeries_add`,
  `TauCeti.LinearSpecialContraction.perturbedDifferential_perturb`,
  `TauCeti.LinearSpecialContraction.perturb_perturb_incl`,
  `TauCeti.LinearSpecialContraction.perturb_perturb_proj`,
  `TauCeti.LinearSpecialContraction.perturb_perturb_homotopy`,
  `TauCeti.LinearSpecialContraction.perturbIterated_eq_perturb_add`: iterated perturbation
  composition law.
- `TauCeti.LinearSpecialContraction.perturbHomologyEquiv`,
  `TauCeti.LinearSpecialContraction.perturbHomologyEquivOfSqEq`,
  `TauCeti.LinearSpecialContraction.perturbOfLocallyNilpotent`,
  `TauCeti.LinearSpecialContraction.perturbHomologyEquivOfLocallyNilpotent`,
  `TauCeti.LinearSpecialContraction.perturbOfIsNilpotent`,
  `TauCeti.LinearSpecialContraction.perturbHomologyEquivOfIsNilpotent`: homology isomorphism under
  perturbation and locally nilpotent / nilpotent specializations.
- `TauCeti.LinearSpecialContraction.intQuadContraction`,
  `TauCeti.LinearSpecialContraction.intQuadPerturb`,
  `TauCeti.LinearSpecialContraction.intQuadNonUnitPerturb`: explicit `[Nontrivial]` positive and
  negative perturbation witnesses on $(\mathbb{Z} \times \mathbb{Z}) \times (\mathbb{Z} \times
  \mathbb{Z})$.
-/

public section

universe uR uM uN

namespace TauCeti

namespace LinearSpecialContraction

/-! ### 1. Transport, trivial perturbation, and resolvent symmetries -/

section Semiring

variable {R : Type uR} {M : Type uM} {N : Type uN} [Semiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)

/-- Transport a `LinearSpecialContraction` along propositional equalities of the ambient and
retract differentials, keeping `incl`, `proj`, and `homotopy` definitionally unchanged. -/
def copy {dM' : Module.End R M} {dN' : Module.End R N}
    (hdM : dM = dM') (hdN : dN = dN') : LinearSpecialContraction dM' dN' where
  incl := c.incl
  proj := c.proj
  homotopy := c.homotopy
  dM_comp_incl := hdM ▸ hdN ▸ c.dM_comp_incl
  proj_comp_dM := hdM ▸ hdN ▸ c.proj_comp_dM
  proj_comp_incl := c.proj_comp_incl
  dM_comp_homotopy_add_homotopy_comp_dM := hdM ▸ c.dM_comp_homotopy_add_homotopy_comp_dM
  homotopy_comp_incl := c.homotopy_comp_incl
  proj_comp_homotopy := c.proj_comp_homotopy
  homotopy_comp_homotopy := c.homotopy_comp_homotopy

/-- The inclusion of `c.copy hdM hdN` is definitionally `c.incl`. -/
@[simp, grind =]
theorem copy_incl {dM' : Module.End R M} {dN' : Module.End R N}
    (hdM : dM = dM') (hdN : dN = dN') :
    (c.copy hdM hdN).incl = c.incl := (rfl)

/-- The projection of `c.copy hdM hdN` is definitionally `c.proj`. -/
@[simp, grind =]
theorem copy_proj {dM' : Module.End R M} {dN' : Module.End R N}
    (hdM : dM = dM') (hdN : dN = dN') :
    (c.copy hdM hdN).proj = c.proj := (rfl)

/-- The homotopy of `c.copy hdM hdN` is definitionally `c.homotopy`. -/
@[simp, grind =]
theorem copy_homotopy {dM' : Module.End R M} {dN' : Module.End R N}
    (hdM : dM = dM') (hdN : dN = dN') :
    (c.copy hdM hdN).homotopy = c.homotopy := (rfl)

/-- Transporting `c` along reflexivity equalities returns `c`. -/
@[simp, grind =]
theorem copy_rfl : c.copy rfl rfl = c := (rfl)

/-- For zero perturbation `δ = 0`, the operator `1 + 0 * c.homotopy = 1` is a unit in
`Module.End R M`. -/
theorem isUnit_one_add_zero_mul_homotopy :
    IsUnit (1 + (0 : Module.End R M) * c.homotopy) := by
  simp

/-- The perturbation operator of the zero perturbation vanishes: `X(0) = 0`. -/
@[simp, grind =]
theorem perturbationSeries_zero : c.perturbationSeries 0 = 0 := by
  rw [perturbationSeries_def, mul_zero]

/-- Perturbing by `0` leaves the retract differential unchanged: `dN'(0) = dN`. -/
@[simp, grind =]
theorem perturbedDifferential_zero : c.perturbedDifferential 0 = dN := by
  rw [perturbedDifferential_def, c.perturbationSeries_zero, LinearMap.zero_comp,
    LinearMap.comp_zero, add_zero]

/-- Perturbing by `0` leaves the inclusion map unchanged. -/
@[grind =]
theorem perturb_zero_incl
    (hδ : (dM + (0 : Module.End R M)) ∘ₗ (dM + 0) = dM ∘ₗ dM := by simp)
    (hU : IsUnit (1 + (0 : Module.End R M) * c.homotopy) := c.isUnit_one_add_zero_mul_homotopy) :
    (c.perturb 0 hδ hU).incl = c.incl := by
  simp

/-- Perturbing by `0` leaves the projection map unchanged. -/
@[grind =]
theorem perturb_zero_proj
    (hδ : (dM + (0 : Module.End R M)) ∘ₗ (dM + 0) = dM ∘ₗ dM := by simp)
    (hU : IsUnit (1 + (0 : Module.End R M) * c.homotopy) := c.isUnit_one_add_zero_mul_homotopy) :
    (c.perturb 0 hδ hU).proj = c.proj := by
  simp

/-- Perturbing by `0` leaves the contracting homotopy unchanged. -/
@[grind =]
theorem perturb_zero_homotopy
    (hδ : (dM + (0 : Module.End R M)) ∘ₗ (dM + 0) = dM ∘ₗ dM := by simp)
    (hU : IsUnit (1 + (0 : Module.End R M) * c.homotopy) := c.isUnit_one_add_zero_mul_homotopy) :
    (c.perturb 0 hδ hU).homotopy = c.homotopy := by
  simp

/-- Transporting `c.perturb 0` along `dM + 0 = dM` and `c.perturbedDifferential 0 = dN` recovers
`c` identically as a `LinearSpecialContraction`. -/
@[simp, grind =]
theorem perturb_zero_copy
    (hδ : (dM + (0 : Module.End R M)) ∘ₗ (dM + 0) = dM ∘ₗ dM := by simp)
    (hU : IsUnit (1 + (0 : Module.End R M) * c.homotopy) := c.isUnit_one_add_zero_mul_homotopy) :
    (c.perturb 0 hδ hU).copy (add_zero dM) c.perturbedDifferential_zero = c := by
  apply LinearSpecialContraction.ext
  · simp
  · simp
  · simp

section ResolventSymmetries

variable {δ : Module.End R M} (hU : IsUnit (1 + δ * c.homotopy))

include hU in
/-- If `1 + δ * c.homotopy` is a unit in `Module.End R M`, then `1 + c.homotopy * δ` is also a
unit in `Module.End R M`. -/
theorem isUnit_one_add_homotopy_mul : IsUnit (1 + c.homotopy * δ) :=
  isUnit_one_add_mul_comm.mp hU

include hU in
/-- Right-inverse identity `(1 + δ h)(1 - X(δ) h) = 1` in `Module.End R M`. -/
theorem one_add_mul_homotopy_mul_one_sub :
    (1 + δ * c.homotopy) * (1 - c.perturbationSeries δ * c.homotopy) = 1 := by
  calc (1 + δ * c.homotopy) * (1 - c.perturbationSeries δ * c.homotopy)
      = 1 + δ * c.homotopy -
          ((1 + δ * c.homotopy) * c.perturbationSeries δ) * c.homotopy := by noncomm_ring
    _ = 1 + δ * c.homotopy - δ * c.homotopy := by rw [c.one_add_mul_perturbationSeries δ hU]
    _ = 1 := add_sub_cancel_right _ _

include hU in
/-- Left-inverse identity `(1 - X(δ) h)(1 + δ h) = 1` in `Module.End R M`. -/
theorem one_sub_mul_one_add_mul_homotopy :
    (1 - c.perturbationSeries δ * c.homotopy) * (1 + δ * c.homotopy) = 1 := by
  calc (1 - c.perturbationSeries δ * c.homotopy) * (1 + δ * c.homotopy)
      = 1 + δ * c.homotopy -
          (c.perturbationSeries δ * (1 + c.homotopy * δ)) * c.homotopy := by noncomm_ring
    _ = 1 + δ * c.homotopy - δ * c.homotopy := by rw [c.perturbationSeries_mul_one_add δ hU]
    _ = 1 := add_sub_cancel_right _ _

include hU in
/-- Explicit formula `Ring.inverse (1 + δ h) = 1 - X(δ) h` when `1 + δ h` is a unit. -/
theorem ringInverse_one_add_mul_homotopy :
    Ring.inverse (1 + δ * c.homotopy) = 1 - c.perturbationSeries δ * c.homotopy := by
  calc Ring.inverse (1 + δ * c.homotopy)
      = Ring.inverse (1 + δ * c.homotopy) *
          ((1 + δ * c.homotopy) * (1 - c.perturbationSeries δ * c.homotopy)) := by
        rw [c.one_add_mul_homotopy_mul_one_sub hU, mul_one]
    _ = (Ring.inverse (1 + δ * c.homotopy) * (1 + δ * c.homotopy)) *
          (1 - c.perturbationSeries δ * c.homotopy) := by rw [← mul_assoc]
    _ = 1 - c.perturbationSeries δ * c.homotopy := by
        rw [Ring.inverse_mul_cancel _ hU, one_mul]

include hU in
/-- Right-inverse identity `(1 + h δ)(1 - h X(δ)) = 1` in `Module.End R M`. -/
theorem one_add_homotopy_mul_mul_one_sub :
    (1 + c.homotopy * δ) * (1 - c.homotopy * c.perturbationSeries δ) = 1 := by
  calc (1 + c.homotopy * δ) * (1 - c.homotopy * c.perturbationSeries δ)
      = 1 + c.homotopy * δ -
          c.homotopy * ((1 + δ * c.homotopy) * c.perturbationSeries δ) := by noncomm_ring
    _ = 1 + c.homotopy * δ - c.homotopy * δ := by rw [c.one_add_mul_perturbationSeries δ hU]
    _ = 1 := add_sub_cancel_right _ _

include hU in
/-- Left-inverse identity `(1 - h X(δ))(1 + h δ) = 1` in `Module.End R M`. -/
theorem one_sub_mul_one_add_homotopy_mul :
    (1 - c.homotopy * c.perturbationSeries δ) * (1 + c.homotopy * δ) = 1 := by
  calc (1 - c.homotopy * c.perturbationSeries δ) * (1 + c.homotopy * δ)
      = 1 + c.homotopy * δ -
          c.homotopy * (c.perturbationSeries δ * (1 + c.homotopy * δ)) := by noncomm_ring
    _ = 1 + c.homotopy * δ - c.homotopy * δ := by rw [c.perturbationSeries_mul_one_add δ hU]
    _ = 1 := add_sub_cancel_right _ _

include hU in
/-- Explicit formula `Ring.inverse (1 + h δ) = 1 - h X(δ)` when `1 + δ h` is a unit. -/
theorem ringInverse_one_add_homotopy_mul :
    Ring.inverse (1 + c.homotopy * δ) = 1 - c.homotopy * c.perturbationSeries δ := by
  have hU' := c.isUnit_one_add_homotopy_mul hU
  calc Ring.inverse (1 + c.homotopy * δ)
      = Ring.inverse (1 + c.homotopy * δ) *
          ((1 + c.homotopy * δ) * (1 - c.homotopy * c.perturbationSeries δ)) := by
        rw [c.one_add_homotopy_mul_mul_one_sub hU, mul_one]
    _ = (Ring.inverse (1 + c.homotopy * δ) * (1 + c.homotopy * δ)) *
          (1 - c.homotopy * c.perturbationSeries δ) := by rw [← mul_assoc]
    _ = 1 - c.homotopy * c.perturbationSeries δ := by
        rw [Ring.inverse_mul_cancel _ hU', one_mul]

section PerturbIdentities

variable (hδ : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM)

/-- Left resolvent factorization `(1 - h X(δ)) ∘ i = i'(δ)` of the perturbed inclusion. -/
theorem one_sub_homotopy_mul_comp_incl :
    (1 - c.homotopy * c.perturbationSeries δ) ∘ₗ c.incl = (c.perturb δ hδ hU).incl := by
  rw [perturb_incl, LinearMap.sub_comp, Module.End.one_eq_id, LinearMap.id_comp,
    Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Right resolvent factorization `p ∘ (1 - X(δ) h) = p'(δ)` of the perturbed projection. -/
theorem proj_comp_one_sub_mul_homotopy :
    c.proj ∘ₗ (1 - c.perturbationSeries δ * c.homotopy) = (c.perturb δ hδ hU).proj := by
  rw [perturb_proj, LinearMap.comp_sub, Module.End.one_eq_id, LinearMap.comp_id,
    Module.End.mul_eq_comp]

/-- Left resolvent factorization `(1 - h X(δ)) ∘ h = h'(δ)` of the perturbed homotopy. -/
theorem one_sub_homotopy_mul_comp_homotopy :
    (1 - c.homotopy * c.perturbationSeries δ) ∘ₗ c.homotopy = (c.perturb δ hδ hU).homotopy := by
  rw [perturb_homotopy, LinearMap.sub_comp, Module.End.one_eq_id, LinearMap.id_comp,
    Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Right resolvent factorization `h ∘ (1 - X(δ) h) = h'(δ)` of the perturbed homotopy. -/
theorem homotopy_comp_one_sub_mul_homotopy :
    c.homotopy ∘ₗ (1 - c.perturbationSeries δ * c.homotopy) = (c.perturb δ hδ hU).homotopy := by
  rw [perturb_homotopy, LinearMap.comp_sub, Module.End.one_eq_id, LinearMap.comp_id,
    Module.End.mul_eq_comp]

/-- The perturbed inclusion solves the left fixed-point equation `(1 + h δ) ∘ i'(δ) = i`. -/
theorem one_add_homotopy_mul_comp_perturb_incl :
    (1 + c.homotopy * δ) ∘ₗ (c.perturb δ hδ hU).incl = c.incl := by
  rw [← c.one_sub_homotopy_mul_comp_incl hU hδ, ← LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp (1 + c.homotopy * δ) (1 - c.homotopy * c.perturbationSeries δ),
    c.one_add_homotopy_mul_mul_one_sub hU, Module.End.one_eq_id, LinearMap.id_comp]

/-- The perturbed homotopy solves the left fixed-point equation `(1 + h δ) ∘ h'(δ) = h`. -/
theorem one_add_homotopy_mul_comp_perturb_homotopy :
    (1 + c.homotopy * δ) ∘ₗ (c.perturb δ hδ hU).homotopy = c.homotopy := by
  rw [← c.one_sub_homotopy_mul_comp_homotopy hU hδ, ← LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp (1 + c.homotopy * δ) (1 - c.homotopy * c.perturbationSeries δ),
    c.one_add_homotopy_mul_mul_one_sub hU, Module.End.one_eq_id, LinearMap.id_comp]

/-- The unperturbed projection is a left inverse of the perturbed inclusion: `p ∘ i'(δ) = 1`. -/
@[grind =]
theorem proj_comp_perturb_incl :
    c.proj ∘ₗ (c.perturb δ hδ hU).incl = LinearMap.id := by
  simp [LinearMap.comp_sub, ← LinearMap.comp_assoc]

/-- The perturbed homotopy annihilates the unperturbed inclusion: `h'(δ) ∘ i = 0`. -/
@[grind =]
theorem perturb_homotopy_comp_incl :
    (c.perturb δ hδ hU).homotopy ∘ₗ c.incl = 0 := by
  simp [LinearMap.sub_comp, LinearMap.comp_assoc]

/-- The perturbed homotopy annihilates the unperturbed homotopy on the right: `h'(δ) ∘ h = 0`. -/
@[grind =]
theorem perturb_homotopy_comp_homotopy :
    (c.perturb δ hδ hU).homotopy ∘ₗ c.homotopy = 0 := by
  simp [LinearMap.sub_comp, LinearMap.comp_assoc]

/-- The unperturbed homotopy annihilates the perturbed homotopy on the right: `h ∘ h'(δ) = 0`. -/
@[grind =]
theorem homotopy_comp_perturb_homotopy :
    c.homotopy ∘ₗ (c.perturb δ hδ hU).homotopy = 0 := by
  simp [LinearMap.comp_sub, ← LinearMap.comp_assoc]

end PerturbIdentities

end ResolventSymmetries

/-! ### 2. Iterated perturbation composition law -/

section IteratedPerturbation

variable {δ₁ δ₂ : Module.End R M}
  (hδ₁ : (dM + δ₁) ∘ₗ (dM + δ₁) = dM ∘ₗ dM)
  (hU₁ : IsUnit (1 + δ₁ * c.homotopy))

/-- Multiplicative resolvent factorization
`1 + (δ₁ + δ₂) * h = (1 + δ₂ * h'(δ₁)) * (1 + δ₁ * h)` in `Module.End R M`. -/
theorem one_add_add_mul_homotopy_eq (δ₂ : Module.End R M) :
    1 + (δ₁ + δ₂) * c.homotopy =
      (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy) * (1 + δ₁ * c.homotopy) := by
  have hh₁ : (c.perturb δ₁ hδ₁ hU₁).homotopy * (1 + δ₁ * c.homotopy) = c.homotopy :=
    c.perturb_homotopy_comp_one_add_mul δ₁ hδ₁ hU₁
  calc 1 + (δ₁ + δ₂) * c.homotopy
      = 1 + δ₁ * c.homotopy + δ₂ * c.homotopy := by noncomm_ring
    _ = 1 + δ₁ * c.homotopy +
          δ₂ * ((c.perturb δ₁ hδ₁ hU₁).homotopy * (1 + δ₁ * c.homotopy)) := by rw [hh₁]
    _ = (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy) * (1 + δ₁ * c.homotopy) := by noncomm_ring

/-- Given `IsUnit (1 + δ₁ * h)`, the combined operator `1 + (δ₁ + δ₂) * h` is a unit if and only
if the second-step operator `1 + δ₂ * h'(δ₁)` is a unit. -/
theorem isUnit_one_add_add_mul_homotopy_iff (δ₂ : Module.End R M) :
    IsUnit (1 + (δ₁ + δ₂) * c.homotopy) ↔
      IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy) := by
  rw [c.one_add_add_mul_homotopy_eq hδ₁ hU₁ δ₂, hU₁.mul_right_iff]

/-- **Resolvent addition law** under combined invertibility
`hU₁₂ : IsUnit (1 + (δ₁ + δ₂) * h)`:
`X_c(δ₁ + δ₂) = X_c(δ₁) + (1 - X_c(δ₁) h) * X_{c_{δ₁}}(δ₂) * (1 - h X_c(δ₁))`. -/
theorem perturbationSeries_add (hU₁₂ : IsUnit (1 + (δ₁ + δ₂) * c.homotopy)) :
    c.perturbationSeries (δ₁ + δ₂) =
      c.perturbationSeries δ₁ +
        (1 - c.perturbationSeries δ₁ * c.homotopy) *
          (c.perturb δ₁ hδ₁ hU₁).perturbationSeries δ₂ *
          (1 - c.homotopy * c.perturbationSeries δ₁) := by
  have hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy) :=
    (c.isUnit_one_add_add_mul_homotopy_iff hδ₁ hU₁ δ₂).mp hU₁₂
  set X₁ := c.perturbationSeries δ₁
  set X₂ := (c.perturb δ₁ hδ₁ hU₁).perturbationSeries δ₂
  set Y := X₁ + (1 - X₁ * c.homotopy) * X₂ * (1 - c.homotopy * X₁)
  have hfirst : (1 + (δ₁ + δ₂) * c.homotopy) * X₁ = δ₁ + δ₂ * c.homotopy * X₁ := by
    calc (1 + (δ₁ + δ₂) * c.homotopy) * X₁
        = (1 + δ₁ * c.homotopy) * X₁ + δ₂ * c.homotopy * X₁ := by noncomm_ring
      _ = δ₁ + δ₂ * c.homotopy * X₁ := by rw [c.one_add_mul_perturbationSeries δ₁ hU₁]
  have hsecond :
      (1 + (δ₁ + δ₂) * c.homotopy) *
          ((1 - X₁ * c.homotopy) * X₂ * (1 - c.homotopy * X₁)) =
        δ₂ - δ₂ * c.homotopy * X₁ := by
    calc (1 + (δ₁ + δ₂) * c.homotopy) *
            ((1 - X₁ * c.homotopy) * X₂ * (1 - c.homotopy * X₁))
        = (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy) *
            ((1 + δ₁ * c.homotopy) * (1 - X₁ * c.homotopy)) *
            X₂ * (1 - c.homotopy * X₁) := by
          rw [c.one_add_add_mul_homotopy_eq hδ₁ hU₁ δ₂]
          noncomm_ring
      _ = ((1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy) * X₂) *
            (1 - c.homotopy * X₁) := by
          rw [c.one_add_mul_homotopy_mul_one_sub hU₁]
          noncomm_ring
      _ = δ₂ * (1 - c.homotopy * X₁) := by
          rw [(c.perturb δ₁ hδ₁ hU₁).one_add_mul_perturbationSeries δ₂ hU₂]
      _ = δ₂ - δ₂ * c.homotopy * X₁ := by noncomm_ring
  have hmul : (1 + (δ₁ + δ₂) * c.homotopy) * Y = δ₁ + δ₂ := by
    calc (1 + (δ₁ + δ₂) * c.homotopy) * Y
        = (1 + (δ₁ + δ₂) * c.homotopy) * X₁ +
            (1 + (δ₁ + δ₂) * c.homotopy) *
              ((1 - X₁ * c.homotopy) * X₂ * (1 - c.homotopy * X₁)) := mul_add _ _ _
      _ = (δ₁ + δ₂ * c.homotopy * X₁) + (δ₂ - δ₂ * c.homotopy * X₁) := by rw [hfirst, hsecond]
      _ = δ₁ + δ₂ := by abel
  have hdiff : (1 + (δ₁ + δ₂) * c.homotopy) * (c.perturbationSeries (δ₁ + δ₂) - Y) = 0 := by
    rw [mul_sub, c.one_add_mul_perturbationSeries (δ₁ + δ₂) hU₁₂, hmul, sub_self]
  exact sub_eq_zero.mp (hU₁₂.mul_right_eq_zero.mp hdiff)

/-- Resolvent addition law stated directly in terms of second-step invertibility
`hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)`. -/
theorem perturbationSeries_add_of_isUnit_perturb
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    c.perturbationSeries (δ₁ + δ₂) =
      c.perturbationSeries δ₁ +
        (1 - c.perturbationSeries δ₁ * c.homotopy) *
          (c.perturb δ₁ hδ₁ hU₁).perturbationSeries δ₂ *
          (1 - c.homotopy * c.perturbationSeries δ₁) :=
  c.perturbationSeries_add hδ₁ hU₁
    ((c.isUnit_one_add_add_mul_homotopy_iff hδ₁ hU₁ δ₂).mpr hU₂)

/-- **Iterated perturbed differential**: perturbing `c.perturb δ₁ hδ₁ hU₁` by `δ₂` produces the
exact same retract differential as perturbing `c` once by `δ₁ + δ₂`. -/
theorem perturbedDifferential_perturb
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    (c.perturb δ₁ hδ₁ hU₁).perturbedDifferential δ₂ =
      c.perturbedDifferential (δ₁ + δ₂) := by
  let X₂ := (c.perturb δ₁ hδ₁ hU₁).perturbationSeries δ₂
  have hp : (c.perturb δ₁ hδ₁ hU₁).proj =
      c.proj ∘ₗ (1 - c.perturbationSeries δ₁ * c.homotopy) :=
    (c.proj_comp_one_sub_mul_homotopy hU₁ hδ₁).symm
  have hi : (c.perturb δ₁ hδ₁ hU₁).incl =
      (1 - c.homotopy * c.perturbationSeries δ₁) ∘ₗ c.incl :=
    (c.one_sub_homotopy_mul_comp_incl hU₁ hδ₁).symm
  have hX₁₂ : c.perturbationSeries (δ₁ + δ₂) =
      c.perturbationSeries δ₁ +
        (1 - c.perturbationSeries δ₁ * c.homotopy) * X₂ *
          (1 - c.homotopy * c.perturbationSeries δ₁) :=
    c.perturbationSeries_add_of_isUnit_perturb hδ₁ hU₁ hU₂
  rw [(c.perturb δ₁ hδ₁ hU₁).perturbedDifferential_def δ₂]
  change c.perturbedDifferential δ₁ +
      (c.perturb δ₁ hδ₁ hU₁).proj ∘ₗ X₂ ∘ₗ (c.perturb δ₁ hδ₁ hU₁).incl =
    c.perturbedDifferential (δ₁ + δ₂)
  rw [hp, hi, c.perturbedDifferential_def δ₁, c.perturbedDifferential_def (δ₁ + δ₂), hX₁₂]
  simp only [Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.comp_assoc, add_assoc]

/-- The inclusion of the two-step perturbation `(c.perturb δ₁).perturb δ₂` equals the inclusion of
the single-step perturbation `c.perturb (δ₁ + δ₂)`. -/
theorem perturb_perturb_incl
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).incl =
      (c.perturb (δ₁ + δ₂) (by rw [← add_assoc]; exact hδ₂.trans hδ₁)
        ((c.isUnit_one_add_add_mul_homotopy_iff hδ₁ hU₁ δ₂).mpr hU₂)).incl := by
  rw [(c.perturb δ₁ hδ₁ hU₁).perturb_incl δ₂ hδ₂ hU₂,
    c.perturb_incl (δ₁ + δ₂),
    c.perturbationSeries_add_of_isUnit_perturb hδ₁ hU₁ hU₂,
    ← c.homotopy_comp_one_sub_mul_homotopy hU₁ hδ₁,
    ← c.one_sub_homotopy_mul_comp_incl hU₁ hδ₁]
  simp only [Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.sub_comp,
    LinearMap.comp_sub, LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
    LinearMap.comp_id, LinearMap.comp_assoc]
  abel

/-- The projection of the two-step perturbation `(c.perturb δ₁).perturb δ₂` equals the projection
of the single-step perturbation `c.perturb (δ₁ + δ₂)`. -/
theorem perturb_perturb_proj
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).proj =
      (c.perturb (δ₁ + δ₂) (by rw [← add_assoc]; exact hδ₂.trans hδ₁)
        ((c.isUnit_one_add_add_mul_homotopy_iff hδ₁ hU₁ δ₂).mpr hU₂)).proj := by
  rw [(c.perturb δ₁ hδ₁ hU₁).perturb_proj δ₂ hδ₂ hU₂,
    c.perturb_proj (δ₁ + δ₂),
    c.perturbationSeries_add_of_isUnit_perturb hδ₁ hU₁ hU₂,
    ← c.proj_comp_one_sub_mul_homotopy hU₁ hδ₁,
    ← c.one_sub_homotopy_mul_comp_homotopy hU₁ hδ₁]
  simp only [Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.sub_comp,
    LinearMap.comp_sub, LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
    LinearMap.comp_id, LinearMap.comp_assoc]
  abel

/-- The homotopy of the two-step perturbation `(c.perturb δ₁).perturb δ₂` equals the homotopy of
the single-step perturbation `c.perturb (δ₁ + δ₂)`. -/
theorem perturb_perturb_homotopy
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).homotopy =
      (c.perturb (δ₁ + δ₂) (by rw [← add_assoc]; exact hδ₂.trans hδ₁)
        ((c.isUnit_one_add_add_mul_homotopy_iff hδ₁ hU₁ δ₂).mpr hU₂)).homotopy := by
  rw [(c.perturb δ₁ hδ₁ hU₁).perturb_homotopy δ₂ hδ₂ hU₂,
    c.perturb_homotopy (δ₁ + δ₂),
    c.perturbationSeries_add_of_isUnit_perturb hδ₁ hU₁ hU₂]
  nth_rw 2 [← c.homotopy_comp_one_sub_mul_homotopy hU₁ hδ₁]
  rw [← c.one_sub_homotopy_mul_comp_homotopy hU₁ hδ₁]
  simp only [Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.sub_comp,
    LinearMap.comp_sub, LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
    LinearMap.comp_id, LinearMap.comp_assoc]
  abel

/-- Two-step perturbation `(c.perturb δ₁).perturb δ₂` transported along `add_assoc` and
`perturbedDifferential_perturb` to share the exact differential indices of
`c.perturb (δ₁ + δ₂)`. -/
noncomputable def perturbIterated
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    LinearSpecialContraction (dM + (δ₁ + δ₂)) (c.perturbedDifferential (δ₁ + δ₂)) :=
  ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).copy
    (add_assoc dM δ₁ δ₂) (c.perturbedDifferential_perturb hδ₁ hU₁ hU₂)

/-- Definitional expansion of `perturbIterated` via `copy`. -/
theorem perturbIterated_def
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    c.perturbIterated hδ₁ hU₁ hδ₂ hU₂ =
      ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).copy
        (add_assoc dM δ₁ δ₂) (c.perturbedDifferential_perturb hδ₁ hU₁ hU₂) := (rfl)

/-- The inclusion of `perturbIterated` agrees definitionally with that of the nested
perturbation. -/
@[simp, grind =]
theorem perturbIterated_incl
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    (c.perturbIterated hδ₁ hU₁ hδ₂ hU₂).incl =
      ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).incl := (rfl)

/-- The projection of `perturbIterated` agrees definitionally with that of the nested
perturbation. -/
@[simp, grind =]
theorem perturbIterated_proj
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    (c.perturbIterated hδ₁ hU₁ hδ₂ hU₂).proj =
      ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).proj := (rfl)

/-- The homotopy of `perturbIterated` agrees definitionally with that of the nested
perturbation. -/
@[simp, grind =]
theorem perturbIterated_homotopy
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    (c.perturbIterated hδ₁ hU₁ hδ₂ hU₂).homotopy =
      ((c.perturb δ₁ hδ₁ hU₁).perturb δ₂ hδ₂ hU₂).homotopy := (rfl)

/-- **Bundled iterated perturbation equality**: the sequentially perturbed special contraction
coincides as a `LinearSpecialContraction` with the single-step perturbation by `δ₁ + δ₂`. -/
theorem perturbIterated_eq_perturb_add
    (hδ₂ : (dM + δ₁ + δ₂) ∘ₗ (dM + δ₁ + δ₂) = (dM + δ₁) ∘ₗ (dM + δ₁))
    (hU₂ : IsUnit (1 + δ₂ * (c.perturb δ₁ hδ₁ hU₁).homotopy)) :
    c.perturbIterated hδ₁ hU₁ hδ₂ hU₂ =
      c.perturb (δ₁ + δ₂) (by rw [← add_assoc]; exact hδ₂.trans hδ₁)
        ((c.isUnit_one_add_add_mul_homotopy_iff hδ₁ hU₁ δ₂).mpr hU₂) := by
  apply LinearSpecialContraction.ext
  · exact c.perturb_perturb_incl hδ₁ hU₁ hδ₂ hU₂
  · exact c.perturb_perturb_proj hδ₁ hU₁ hδ₂ hU₂
  · exact c.perturb_perturb_homotopy hδ₁ hU₁ hδ₂ hU₂

end IteratedPerturbation

/-! ### 3. Locally nilpotent and nilpotent specializations over a semiring -/

section NilpotentPerturb

variable {δ : Module.End R M} (hδ : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM)

/-- Special contraction obtained by perturbing `c` along `δ` when `δ * c.homotopy` is pointwise
locally nilpotent. -/
noncomputable def perturbOfLocallyNilpotent
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0) :
    LinearSpecialContraction (dM + δ) (c.perturbedDifferential δ) :=
  c.perturb δ hδ (Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hnil)

/-- Definitional expansion of `perturbOfLocallyNilpotent`. -/
theorem perturbOfLocallyNilpotent_def
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0) :
    c.perturbOfLocallyNilpotent hδ hnil =
      c.perturb δ hδ
        (Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hnil) := (rfl)

/-- Perturbed inclusion formula for `perturbOfLocallyNilpotent`. -/
@[simp, grind =]
theorem perturbOfLocallyNilpotent_incl
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0) :
    (c.perturbOfLocallyNilpotent hδ hnil).incl =
      c.incl - c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.incl := by
  simp [perturbOfLocallyNilpotent]

/-- Perturbed projection formula for `perturbOfLocallyNilpotent`. -/
@[simp, grind =]
theorem perturbOfLocallyNilpotent_proj
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0) :
    (c.perturbOfLocallyNilpotent hδ hnil).proj =
      c.proj - c.proj ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy := by
  simp [perturbOfLocallyNilpotent]

/-- Perturbed homotopy formula for `perturbOfLocallyNilpotent`. -/
@[simp, grind =]
theorem perturbOfLocallyNilpotent_homotopy
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0) :
    (c.perturbOfLocallyNilpotent hδ hnil).homotopy =
      c.homotopy - c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy := by
  simp [perturbOfLocallyNilpotent]

/-- Special contraction obtained by perturbing `c` along `δ` when `δ * c.homotopy` is nilpotent. -/
noncomputable def perturbOfIsNilpotent
    (hnil : IsNilpotent (δ * c.homotopy)) :
    LinearSpecialContraction (dM + δ) (c.perturbedDifferential δ) :=
  c.perturbOfLocallyNilpotent hδ hnil.exists_pow_apply_eq_zero

/-- Definitional expansion of `perturbOfIsNilpotent`. -/
theorem perturbOfIsNilpotent_def
    (hnil : IsNilpotent (δ * c.homotopy)) :
    c.perturbOfIsNilpotent hδ hnil =
      c.perturbOfLocallyNilpotent hδ hnil.exists_pow_apply_eq_zero := (rfl)

/-- Perturbed inclusion formula for `perturbOfIsNilpotent`. -/
@[simp, grind =]
theorem perturbOfIsNilpotent_incl
    (hnil : IsNilpotent (δ * c.homotopy)) :
    (c.perturbOfIsNilpotent hδ hnil).incl =
      c.incl - c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.incl := by
  simp [perturbOfIsNilpotent]

/-- Perturbed projection formula for `perturbOfIsNilpotent`. -/
@[simp, grind =]
theorem perturbOfIsNilpotent_proj
    (hnil : IsNilpotent (δ * c.homotopy)) :
    (c.perturbOfIsNilpotent hδ hnil).proj =
      c.proj - c.proj ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy := by
  simp [perturbOfIsNilpotent]

/-- Perturbed homotopy formula for `perturbOfIsNilpotent`. -/
@[simp, grind =]
theorem perturbOfIsNilpotent_homotopy
    (hnil : IsNilpotent (δ * c.homotopy)) :
    (c.perturbOfIsNilpotent hδ hnil).homotopy =
      c.homotopy - c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy := by
  simp [perturbOfIsNilpotent]

end NilpotentPerturb

end Semiring

/-! ### 4. Homological invariance under perturbation -/

section Homology

variable {R : Type uR} {M : Type uM} {N : Type uN} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)

/-- When `dM ∘ₗ dM = 0` and `(dM + δ) ∘ₗ (dM + δ) = 0`, the perturbed retract differential
`c.perturbedDifferential δ` also squares to zero. -/
theorem perturbedDifferential_sq_eq_zero {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0) :
    c.perturbedDifferential δ ∘ₗ c.perturbedDifferential δ = 0 :=
  c.perturbedDifferential_comp_perturbedDifferential_eq_zero δ (hδ_sq.trans hdM.symm) hdM

/-- **Homological invariance under perturbation**: over a ring `R`, if `dM ∘ₗ dM = 0`,
`(dM + δ) ∘ₗ (dM + δ) = 0`, and `1 + δ * c.homotopy` is a unit, then `p'(δ)` and `i'(δ)` induce
mutually inverse `R`-linear isomorphisms between `H(M, dM + δ)` and
`H(N, c.perturbedDifferential δ)`. -/
noncomputable def perturbHomologyEquiv {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hU : IsUnit (1 + δ * c.homotopy)) :
    (dM + δ).homology hδ_sq ≃ₗ[R]
      (c.perturbedDifferential δ).homology (c.perturbedDifferential_sq_eq_zero hdM hδ_sq) :=
  let c' := c.perturb δ (hδ_sq.trans hdM.symm) hU
  let hdN' := c.perturbedDifferential_sq_eq_zero hdM hδ_sq
  LinearEquiv.ofLinearMap
    (LinearMap.homologyMap c'.proj hδ_sq hdN' c'.proj_comp_dM)
    (LinearMap.homologyMap c'.incl hdN' hδ_sq c'.dM_comp_incl.symm)
    (by
      rw [LinearMap.homologyMap_comp_homologyMap]
      convert LinearMap.homologyMap_id (c.perturbedDifferential δ) hdN'
      exact c'.proj_comp_incl)
    (by
      rw [LinearMap.homologyMap_comp_homologyMap]
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.id_apply, LinearMap.homologyMap_mk, Submodule.Quotient.eq]
      rw [LinearMap.mem_boundariesInKer]
      refine ⟨-c'.homotopy z.1, ?_⟩
      have hz := LinearMap.mem_ker.mp z.2
      have hhom := c'.incl_proj_apply z.1
      simp only [Submodule.coe_sub, LinearMap.comp_apply, map_neg]
      rw [hhom, hz, map_zero, sub_zero]
      abel)

/-- Forward linear map of `c.perturbHomologyEquiv hdM hδ_sq hU` is `homologyMap` of the perturbed
projection. -/
@[simp, grind =]
theorem perturbHomologyEquiv_toLinearMap {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hU : IsUnit (1 + δ * c.homotopy)) :
    (c.perturbHomologyEquiv hdM hδ_sq hU).toLinearMap =
      LinearMap.homologyMap (c.perturb δ (hδ_sq.trans hdM.symm) hU).proj hδ_sq
        (c.perturbedDifferential_sq_eq_zero hdM hδ_sq)
        (c.perturb δ (hδ_sq.trans hdM.symm) hU).proj_comp_dM := by
  simp [perturbHomologyEquiv]

/-- Inverse linear map of `c.perturbHomologyEquiv hdM hδ_sq hU` is `homologyMap` of the perturbed
inclusion. -/
@[simp, grind =]
theorem perturbHomologyEquiv_symm_toLinearMap {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hU : IsUnit (1 + δ * c.homotopy)) :
    (c.perturbHomologyEquiv hdM hδ_sq hU).symm.toLinearMap =
      LinearMap.homologyMap (c.perturb δ (hδ_sq.trans hdM.symm) hU).incl
        (c.perturbedDifferential_sq_eq_zero hdM hδ_sq) hδ_sq
        (c.perturb δ (hδ_sq.trans hdM.symm) hU).dM_comp_incl.symm := by
  simp [perturbHomologyEquiv]

/-- Action of `c.perturbHomologyEquiv hdM hδ_sq hU` on a cycle class `Submodule.Quotient.mk z`. -/
@[simp, grind =]
theorem perturbHomologyEquiv_apply_mk {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hU : IsUnit (1 + δ * c.homotopy)) (z : LinearMap.ker (dM + δ)) :
    c.perturbHomologyEquiv hdM hδ_sq hU (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(c.perturb δ (hδ_sq.trans hdM.symm) hU).proj z.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturb δ (hδ_sq.trans hdM.symm) hU).proj_comp_dM z.2⟩ := by
  simp [perturbHomologyEquiv]

/-- Action of `(c.perturbHomologyEquiv hdM hδ_sq hU).symm` on a cycle class
`Submodule.Quotient.mk w`. -/
@[simp, grind =]
theorem perturbHomologyEquiv_symm_apply_mk {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hU : IsUnit (1 + δ * c.homotopy))
    (w : LinearMap.ker (c.perturbedDifferential δ)) :
    (c.perturbHomologyEquiv hdM hδ_sq hU).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨(c.perturb δ (hδ_sq.trans hdM.symm) hU).incl w.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturb δ (hδ_sq.trans hdM.symm) hU).dM_comp_incl.symm w.2⟩ := by
  simp [perturbHomologyEquiv]

/-- Evaluation of `perturbHomologyEquiv` on a cycle class `(dM + δ).homologyπ hδ_sq z`. -/
theorem perturbHomologyEquiv_apply_homologyπ {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hU : IsUnit (1 + δ * c.homotopy)) (z : LinearMap.ker (dM + δ)) :
    c.perturbHomologyEquiv hdM hδ_sq hU ((dM + δ).homologyπ hδ_sq z) =
      (c.perturbedDifferential δ).homologyπ (c.perturbedDifferential_sq_eq_zero hdM hδ_sq)
        ⟨(c.perturb δ (hδ_sq.trans hdM.symm) hU).proj z.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturb δ (hδ_sq.trans hdM.symm) hU).proj_comp_dM z.2⟩ := by
  simp

/-- Evaluation of `(perturbHomologyEquiv ...).symm` on a cycle class in
`(c.perturbedDifferential δ).homology`. -/
theorem perturbHomologyEquiv_symm_apply_homologyπ {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hU : IsUnit (1 + δ * c.homotopy))
    (w : LinearMap.ker (c.perturbedDifferential δ)) :
    (c.perturbHomologyEquiv hdM hδ_sq hU).symm
        ((c.perturbedDifferential δ).homologyπ
          (c.perturbedDifferential_sq_eq_zero hdM hδ_sq) w) =
      (dM + δ).homologyπ hδ_sq
        ⟨(c.perturb δ (hδ_sq.trans hdM.symm) hU).incl w.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturb δ (hδ_sq.trans hdM.symm) hU).dM_comp_incl.symm w.2⟩ := by
  simp

/-- Variant of `perturbHomologyEquiv` phrased directly in terms of `hdM : dM ∘ₗ dM = 0` and the
perturbation square condition `hδ : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM`. -/
noncomputable def perturbHomologyEquivOfSqEq {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM)
    (hU : IsUnit (1 + δ * c.homotopy)) :
    (dM + δ).homology (hδ.trans hdM) ≃ₗ[R]
      (c.perturbedDifferential δ).homology
        (c.perturbedDifferential_comp_perturbedDifferential_eq_zero δ hδ hdM) :=
  c.perturbHomologyEquiv hdM (hδ.trans hdM) hU

/-- Definitional expansion of `perturbHomologyEquivOfSqEq`. -/
theorem perturbHomologyEquivOfSqEq_def {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM)
    (hU : IsUnit (1 + δ * c.homotopy)) :
    c.perturbHomologyEquivOfSqEq hdM hδ hU =
      c.perturbHomologyEquiv hdM (hδ.trans hdM) hU := (rfl)

/-- Homology isomorphism induced by a perturbation `δ` whose composite `δ * c.homotopy` is
pointwise locally nilpotent. -/
noncomputable def perturbHomologyEquivOfLocallyNilpotent {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0) :
    (dM + δ).homology hδ_sq ≃ₗ[R]
      (c.perturbedDifferential δ).homology (c.perturbedDifferential_sq_eq_zero hdM hδ_sq) :=
  c.perturbHomologyEquiv hdM hδ_sq
    (Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hnil)

/-- Definitional expansion of `perturbHomologyEquivOfLocallyNilpotent`. -/
theorem perturbHomologyEquivOfLocallyNilpotent_def {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0) :
    c.perturbHomologyEquivOfLocallyNilpotent hdM hδ_sq hnil =
      c.perturbHomologyEquiv hdM hδ_sq
        (Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hnil) := (rfl)

/-- Action of `perturbHomologyEquivOfLocallyNilpotent` on a cycle class
`Submodule.Quotient.mk z`. -/
@[simp, grind =]
theorem perturbHomologyEquivOfLocallyNilpotent_apply_mk {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0)
    (z : LinearMap.ker (dM + δ)) :
    c.perturbHomologyEquivOfLocallyNilpotent hdM hδ_sq hnil (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(c.perturbOfLocallyNilpotent (hδ_sq.trans hdM.symm) hnil).proj z.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturbOfLocallyNilpotent (hδ_sq.trans hdM.symm) hnil).proj_comp_dM z.2⟩ := by
  simp [perturbHomologyEquivOfLocallyNilpotent]

/-- Action of `(perturbHomologyEquivOfLocallyNilpotent ...).symm` on a cycle class
`Submodule.Quotient.mk w`. -/
@[simp, grind =]
theorem perturbHomologyEquivOfLocallyNilpotent_symm_apply_mk {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, ((δ * c.homotopy) ^ n) x = 0)
    (w : LinearMap.ker (c.perturbedDifferential δ)) :
    (c.perturbHomologyEquivOfLocallyNilpotent hdM hδ_sq hnil).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨(c.perturbOfLocallyNilpotent (hδ_sq.trans hdM.symm) hnil).incl w.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturbOfLocallyNilpotent (hδ_sq.trans hdM.symm) hnil).dM_comp_incl.symm
              w.2⟩ := by
  simp [perturbHomologyEquivOfLocallyNilpotent]

/-- Homology isomorphism induced by a perturbation `δ` whose composite `δ * c.homotopy` is
nilpotent. -/
noncomputable def perturbHomologyEquivOfIsNilpotent {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : IsNilpotent (δ * c.homotopy)) :
    (dM + δ).homology hδ_sq ≃ₗ[R]
      (c.perturbedDifferential δ).homology (c.perturbedDifferential_sq_eq_zero hdM hδ_sq) :=
  c.perturbHomologyEquivOfLocallyNilpotent hdM hδ_sq hnil.exists_pow_apply_eq_zero

/-- Definitional expansion of `perturbHomologyEquivOfIsNilpotent`. -/
theorem perturbHomologyEquivOfIsNilpotent_def {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : IsNilpotent (δ * c.homotopy)) :
    c.perturbHomologyEquivOfIsNilpotent hdM hδ_sq hnil =
      c.perturbHomologyEquivOfLocallyNilpotent hdM hδ_sq
        hnil.exists_pow_apply_eq_zero := (rfl)

/-- Action of `perturbHomologyEquivOfIsNilpotent` on a cycle class `Submodule.Quotient.mk z`. -/
@[simp, grind =]
theorem perturbHomologyEquivOfIsNilpotent_apply_mk {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : IsNilpotent (δ * c.homotopy))
    (z : LinearMap.ker (dM + δ)) :
    c.perturbHomologyEquivOfIsNilpotent hdM hδ_sq hnil (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(c.perturbOfIsNilpotent (hδ_sq.trans hdM.symm) hnil).proj z.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturbOfIsNilpotent (hδ_sq.trans hdM.symm) hnil).proj_comp_dM z.2⟩ := by
  simp [perturbHomologyEquivOfIsNilpotent]

/-- Action of `(perturbHomologyEquivOfIsNilpotent ...).symm` on a cycle class
`Submodule.Quotient.mk w`. -/
@[simp, grind =]
theorem perturbHomologyEquivOfIsNilpotent_symm_apply_mk {δ : Module.End R M}
    (hdM : dM ∘ₗ dM = 0) (hδ_sq : (dM + δ) ∘ₗ (dM + δ) = 0)
    (hnil : IsNilpotent (δ * c.homotopy))
    (w : LinearMap.ker (c.perturbedDifferential δ)) :
    (c.perturbHomologyEquivOfIsNilpotent hdM hδ_sq hnil).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨(c.perturbOfIsNilpotent (hδ_sq.trans hdM.symm) hnil).incl w.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturbOfIsNilpotent (hδ_sq.trans hdM.symm) hnil).dM_comp_incl.symm w.2⟩ := by
  simp [perturbHomologyEquivOfIsNilpotent]

end Homology

/-! ### 5. Active `[Nontrivial]` positive and negative witnesses on `(ℤ × ℤ) × (ℤ × ℤ)` -/

section Witnesses

/-- Unperturbed square-zero differential `((a, b), (u, v)) ↦ ((0, 0), (0, u))` on
`(ℤ × ℤ) × (ℤ × ℤ)`, contracting `(ℤ × ℤ) × (ℤ × ℤ)` onto `(ℤ × ℤ, 0)`. -/
def intQuadDiff : Module.End ℤ ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (0 : ((ℤ × ℤ) × (ℤ × ℤ)) →ₗ[ℤ] (ℤ × ℤ)).prod
    ((0 : ((ℤ × ℤ) × (ℤ × ℤ)) →ₗ[ℤ] ℤ).prod
      (LinearMap.fst ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ (ℤ × ℤ) (ℤ × ℤ)))

/-- Pointwise evaluation formula `intQuadDiff ((a, b), (u, v)) = ((0, 0), (0, u))`. -/
@[simp, grind =]
theorem intQuadDiff_apply (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    intQuadDiff x = ((0, 0), (0, x.2.1)) := (rfl)

/-- `intQuadDiff` squares to zero. -/
theorem intQuadDiff_comp_self : intQuadDiff ∘ₗ intQuadDiff = 0 :=
  LinearMap.ext fun x ↦
    Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))

/-- Contracting homotopy `((a, b), (u, v)) ↦ ((0, 0), (v, 0))` for `intQuadDiff`. -/
def intQuadHomotopy : Module.End ℤ ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (0 : ((ℤ × ℤ) × (ℤ × ℤ)) →ₗ[ℤ] (ℤ × ℤ)).prod
    ((LinearMap.snd ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ (ℤ × ℤ) (ℤ × ℤ)).prod 0)

/-- Pointwise evaluation formula `intQuadHomotopy ((a, b), (u, v)) = ((0, 0), (v, 0))`. -/
@[simp, grind =]
theorem intQuadHomotopy_apply (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    intQuadHomotopy x = ((0, 0), (x.2.2, 0)) := (rfl)

/-- Explicit special contraction of `((ℤ × ℤ) × (ℤ × ℤ), intQuadDiff)` onto `(ℤ × ℤ, 0)` with
`incl p = (p, (0, 0))`, `proj (p, q) = p`, and `homotopy ((a, b), (u, v)) = ((0, 0), (v, 0))`. -/
def intQuadContraction :
    LinearSpecialContraction intQuadDiff (0 : Module.End ℤ (ℤ × ℤ)) where
  incl := LinearMap.inl ℤ (ℤ × ℤ) (ℤ × ℤ)
  proj := LinearMap.fst ℤ (ℤ × ℤ) (ℤ × ℤ)
  homotopy := intQuadHomotopy
  dM_comp_incl := LinearMap.ext fun p ↦
    Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
  proj_comp_dM := LinearMap.ext fun x ↦ Prod.ext (by simp) (by simp)
  proj_comp_incl := LinearMap.ext fun p ↦ Prod.ext (by simp) (by simp)
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun x ↦
    Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
  homotopy_comp_incl := LinearMap.ext fun p ↦
    Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
  proj_comp_homotopy := LinearMap.ext fun x ↦ Prod.ext (by simp) (by simp)
  homotopy_comp_homotopy := LinearMap.ext fun x ↦
    Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))

/-- The inclusion of `intQuadContraction` is the left injection `LinearMap.inl`. -/
@[simp, grind =]
theorem intQuadContraction_incl :
    intQuadContraction.incl = LinearMap.inl ℤ (ℤ × ℤ) (ℤ × ℤ) := (rfl)

/-- The projection of `intQuadContraction` is the first projection `LinearMap.fst`. -/
@[simp, grind =]
theorem intQuadContraction_proj :
    intQuadContraction.proj = LinearMap.fst ℤ (ℤ × ℤ) (ℤ × ℤ) := (rfl)

/-- The homotopy of `intQuadContraction` is `intQuadHomotopy`. -/
@[simp, grind =]
theorem intQuadContraction_homotopy :
    intQuadContraction.homotopy = intQuadHomotopy := (rfl)

/-- Nonzero nilpotent perturbation `δ((a, b), (u, v)) = ((0, u), (0, 2 * a))` on
`(ℤ × ℤ) × (ℤ × ℤ)` satisfying `(intQuadDiff + δ)² = 0`, `δ * h ≠ 0`, `(δ * h)² = 0`,
`dN'(δ)(a, b) = (0, -2 * a) ≠ 0`, `i'(δ) ≠ i`, and `[Nontrivial]` torsion homology `ℤ ⧸ 2ℤ`. -/
def intQuadPerturb : Module.End ℤ ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((0 : ((ℤ × ℤ) × (ℤ × ℤ)) →ₗ[ℤ] ℤ).prod
    (LinearMap.fst ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ (ℤ × ℤ) (ℤ × ℤ))).prod
    ((0 : ((ℤ × ℤ) × (ℤ × ℤ)) →ₗ[ℤ] ℤ).prod
      ((2 : ℤ) • (LinearMap.fst ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ (ℤ × ℤ) (ℤ × ℤ))))

/-- Pointwise evaluation formula `intQuadPerturb ((a, b), (u, v)) = ((0, u), (0, 2 * a))`. -/
@[simp, grind =]
theorem intQuadPerturb_apply (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    intQuadPerturb x = ((0, x.2.1), (0, 2 * x.1.1)) := (rfl)

/-- `(intQuadDiff + intQuadPerturb)((a, b), (u, v)) = ((0, u), (0, u + 2 * a))`, whose first and
third coordinates vanish, so `(intQuadDiff + intQuadPerturb)² = 0`. -/
theorem intQuadDiff_add_perturb_comp_self :
    (intQuadDiff + intQuadPerturb) ∘ₗ (intQuadDiff + intQuadPerturb) = 0 :=
  LinearMap.ext fun x ↦
    Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))

/-- `intQuadPerturb * intQuadContraction.homotopy` sends `((a, b), (u, v))` to `((0, v), (0, 0))`,
so it is nonzero yet squares to zero (`IsNilpotent` of index `2`). -/
theorem isNilpotent_intQuadPerturb_mul_homotopy :
    IsNilpotent (intQuadPerturb * intQuadContraction.homotopy) := by
  refine ⟨2, LinearMap.ext fun x ↦ ?_⟩
  exact Prod.ext (Prod.ext (by simp [sq, mul_apply_eq_comp]) (by simp [sq, mul_apply_eq_comp]))
    (Prod.ext (by simp [sq, mul_apply_eq_comp]) (by simp [sq, mul_apply_eq_comp]))

private theorem perturbationSeries_intQuadPerturb_inl (p : ℤ × ℤ) :
    intQuadContraction.perturbationSeries intQuadPerturb (p, (0 : ℤ × ℤ)) =
      ((0, -(2 * p.1)), (0, 2 * p.1)) := by
  have hU : IsUnit (1 + intQuadPerturb * intQuadContraction.homotopy) :=
    Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _
      isNilpotent_intQuadPerturb_mul_homotopy.exists_pow_apply_eq_zero
  have hk : ((intQuadPerturb * intQuadContraction.homotopy) ^ 2)
      (intQuadPerturb (p, (0 : ℤ × ℤ))) = 0 :=
    Prod.ext (Prod.ext (by simp [sq, mul_apply_eq_comp]) (by simp [sq, mul_apply_eq_comp]))
      (Prod.ext (by simp [sq, mul_apply_eq_comp]) (by simp [sq, mul_apply_eq_comp]))
  rw [intQuadContraction.perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero
    intQuadPerturb hU hk, Finset.sum_range_succ, Finset.sum_range_one]
  exact Prod.ext (Prod.ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp]))
    (Prod.ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp]))

/-- Positive `[Nontrivial]` witness: the perturbation series `X(intQuadPerturb)`, the induced
retract differential `dN'(intQuadPerturb)` (`(a, b) ↦ (0, -2 * a)`), and the shift `i'(δ) - i`
are all nonzero. -/
theorem perturbedDifferential_intQuadPerturb_ne_zero :
    intQuadContraction.perturbationSeries intQuadPerturb ≠ 0 ∧
      intQuadContraction.perturbedDifferential intQuadPerturb ≠ 0 ∧
      (intQuadContraction.perturbOfIsNilpotent
        (intQuadDiff_add_perturb_comp_self.trans intQuadDiff_comp_self.symm)
        isNilpotent_intQuadPerturb_mul_homotopy).incl ≠ intQuadContraction.incl := by
  have hX := perturbationSeries_intQuadPerturb_inl (1, 0)
  refine ⟨fun h0 ↦ ?_, fun hd ↦ ?_, fun hi ↦ ?_⟩
  · rw [h0, LinearMap.zero_apply] at hX
    have hX' := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ q.1.2) hX
    norm_num at hX'
  · have h1 : intQuadContraction.perturbedDifferential intQuadPerturb (1, 0) = (0, -2) := by
      rw [intQuadContraction.perturbedDifferential_def intQuadPerturb]
      simp only [zero_add, LinearMap.comp_apply, intQuadContraction_incl,
        intQuadContraction_proj, LinearMap.coe_inl, LinearMap.fst_apply, hX]
      norm_num
    rw [hd, LinearMap.zero_apply] at h1
    have h1' := congrArg Prod.snd h1
    norm_num at h1'
  · have h2 := DFunLike.congr_fun hi (1, 0)
    rw [perturbOfIsNilpotent_incl] at h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, intQuadContraction_incl,
      intQuadContraction_homotopy, LinearMap.coe_inl, hX, intQuadHomotopy_apply] at h2
    have h2' := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ q.2.1) h2
    norm_num at h2'

/-- Active `[Nontrivial]` witness for `perturbHomologyEquivOfIsNilpotent`: under the nonzero
nilpotent perturbation `intQuadPerturb`, the deformed differential module
`((ℤ × ℤ) × (ℤ × ℤ), intQuadDiff + intQuadPerturb)` has `[Nontrivial]` homology (with nontrivial
`2`-torsion class represented by `(0, 1)` on the retract). -/
theorem nontrivial_homology_intQuadPerturb :
    Nontrivial ((intQuadDiff + intQuadPerturb).homology intQuadDiff_add_perturb_comp_self) := by
  let e := intQuadContraction.perturbHomologyEquivOfIsNilpotent
    intQuadDiff_comp_self intQuadDiff_add_perturb_comp_self
    isNilpotent_intQuadPerturb_mul_homotopy
  have hdN : ∀ p : ℤ × ℤ,
      intQuadContraction.perturbedDifferential intQuadPerturb p = (0, -(2 * p.1)) := by
    intro p
    rw [intQuadContraction.perturbedDifferential_def intQuadPerturb]
    simp only [zero_add, LinearMap.comp_apply, intQuadContraction_incl,
      intQuadContraction_proj, LinearMap.coe_inl, LinearMap.fst_apply,
      perturbationSeries_intQuadPerturb_inl p]
  let z0 : LinearMap.ker (intQuadContraction.perturbedDifferential intQuadPerturb) :=
    ⟨(0, 0), by rw [LinearMap.mem_ker, hdN]; simp⟩
  let z1 : LinearMap.ker (intQuadContraction.perturbedDifferential intQuadPerturb) :=
    ⟨(0, 1), by rw [LinearMap.mem_ker, hdN]; simp⟩
  refine ⟨⟨e.symm (Submodule.Quotient.mk z0), e.symm (Submodule.Quotient.mk z1), fun h ↦ ?_⟩⟩
  have hq := e.symm.injective h
  rw [Submodule.Quotient.eq, LinearMap.mem_boundariesInKer] at hq
  obtain ⟨y, hy⟩ := hq
  have hyval : intQuadContraction.perturbedDifferential intQuadPerturb y =
      ((0 : ℤ), 0) - (0, 1) := hy
  rw [hdN y] at hyval
  have hodd : -(2 * y.1) = -1 := congrArg Prod.snd hyval
  omega

/-- Negative `[Nontrivial]` witness: for `δ_bad ((a, b), (u, v)) = ((0, 0), (0, -u))` on
`(ℤ × ℤ) × (ℤ × ℤ)`, `(intQuadDiff + δ_bad)² = 0` holds, yet `1 + δ_bad * h` annihilates
`((0, 0), (0, 1))` and is therefore **not** a unit in `Module.End ℤ ((ℤ × ℤ) × (ℤ × ℤ))`. -/
def intQuadNonUnitPerturb : Module.End ℤ ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (0 : ((ℤ × ℤ) × (ℤ × ℤ)) →ₗ[ℤ] (ℤ × ℤ)).prod
    ((0 : ((ℤ × ℤ) × (ℤ × ℤ)) →ₗ[ℤ] ℤ).prod
      (-(LinearMap.fst ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ (ℤ × ℤ) (ℤ × ℤ))))

/-- Pointwise evaluation formula `intQuadNonUnitPerturb ((a, b), (u, v)) = ((0, 0), (0, -u))`. -/
@[simp, grind =]
theorem intQuadNonUnitPerturb_apply (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    intQuadNonUnitPerturb x = ((0, 0), (0, -x.2.1)) := (rfl)

/-- `(intQuadDiff + intQuadNonUnitPerturb)² = 0` holds, yet `1 + δ * h` fails to be a unit. -/
theorem not_isUnit_one_add_intQuadNonUnitPerturb_mul_homotopy :
    (intQuadDiff + intQuadNonUnitPerturb) ∘ₗ (intQuadDiff + intQuadNonUnitPerturb) = 0 ∧
      ¬ IsUnit (1 + intQuadNonUnitPerturb * intQuadContraction.homotopy) := by
  refine ⟨LinearMap.ext fun x ↦
    Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp)), fun hU ↦ ?_⟩
  rw [Module.End.isUnit_iff] at hU
  have happ : (1 + intQuadNonUnitPerturb * intQuadContraction.homotopy) ((0, 0), (0, 1)) =
      (1 + intQuadNonUnitPerturb * intQuadContraction.homotopy) 0 :=
    Prod.ext (Prod.ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp]))
      (Prod.ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp]))
  have heq := hU.1 happ
  have hcoord := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ q.2.2) heq
  exact one_ne_zero hcoord

end Witnesses

end LinearSpecialContraction

end TauCeti
