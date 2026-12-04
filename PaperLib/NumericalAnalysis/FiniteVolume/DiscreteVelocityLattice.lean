module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Velocity Lattices and BGK Quadrature

Defines finite isotropic discrete velocity quadrature lattices `DiscreteVelocityLattice d ι` in
`EuclideanSpace ℝ (Fin d)` satisfying zeroth- through third-order Gauss–Hermite moment
conditions, together with linear advection-diffusion and quadratic Navier–Stokes BGK equilibrium
distributions, Bhatnagar–Gross–Krook (BGK) collision-streaming steps, and the standard textbook
`D1Q3`, `D2Q9`, and `D3Q15` lattices.

## Main declarations

- `NumericalAnalysis.FiniteVolume.DiscreteVelocityLattice`: discrete velocity set with rest index,
  velocities, weights, positive sound speed, and isotropy moment identities up to third order.
- `NumericalAnalysis.FiniteVolume.linearEquilibrium`: linear BGK equilibrium distribution
  $\omega_i (\varphi + \mathbf{c}_i \cdot \mathbf{u} / c_s^2)$ and its zeroth, first, and
  second velocity moments.
- `NumericalAnalysis.FiniteVolume.quadVelocityWeight`: quadratic Navier–Stokes velocity weight
  $s_i(\mathbf{u})$ and its zeroth and first moments.
- `NumericalAnalysis.FiniteVolume.bgkCollisionStep`: single-relaxation-time BGK collision-streaming
  update with primary and auxiliary source terms.
- `NumericalAnalysis.FiniteVolume.bgkDiffusivity`: transport diffusivity
  $\delta t (\tau - 1/2) c_s^2$.
- `NumericalAnalysis.FiniteVolume.d1q3`, `d2q9`, `d3q15`: standard one-, two-, and
  three-dimensional discrete velocity lattices.

## References

- Standard discrete velocity lattice quadrature theory (Qian, d'Humières, and Lallemand,
  *Europhys. Lett.* 17, 1992; Krüger et al., *The Lattice Boltzmann Method*, Springer, 2017,
  Ch. 3–4).
-/

public section

namespace NumericalAnalysis.FiniteVolume

open scoped BigOperators

/-- A finite discrete velocity quadrature lattice in `d` spatial dimensions indexed by `ι`,
with distinguished rest index `rest`, discrete velocities `vel`, quadrature weights `weight`,
and positive lattice sound speed `soundSpeed`, satisfying discrete Gauss–Hermite isotropy
identities through third order. -/
structure DiscreteVelocityLattice (d : ℕ) (ι : Type*) [Fintype ι] where
  /-- Index of the zero (rest) discrete velocity. -/
  rest : ι
  /-- Discrete velocity vectors $\mathbf{c}_i \in \mathbb{R}^d$. -/
  vel : ι → EuclideanSpace ℝ (Fin d)
  /-- Lattice quadrature weights $\omega_i$. -/
  weight : ι → ℝ
  /-- Lattice sound speed $c_s > 0$. -/
  soundSpeed : ℝ
  /-- Positivity of the lattice sound speed. -/
  soundSpeed_pos : 0 < soundSpeed
  /-- The rest velocity is zero. -/
  vel_rest : vel rest = 0
  /-- Normalization of quadrature weights: $\sum_i \omega_i = 1$. -/
  sum_weight : ∑ i, weight i = 1
  /-- Vanishing first velocity moment: $\sum_i \omega_i \mathbf{c}_i = 0$. -/
  first_moment : ∑ i, weight i • vel i = 0
  /-- Isotropic second velocity moment:
  $\sum_i \omega_i c_{i\alpha} c_{i\beta} = c_s^2 \delta_{\alpha\beta}$. -/
  second_moment : ∀ α β : Fin d,
    ∑ i, weight i * vel i α * vel i β = if α = β then soundSpeed ^ 2 else 0
  /-- Vanishing third velocity moment:
  $\sum_i \omega_i c_{i\alpha} c_{i\beta} c_{i\gamma} = 0$. -/
  third_moment : ∀ α β γ : Fin d,
    ∑ i, weight i * vel i α * vel i β * vel i γ = 0

namespace DiscreteVelocityLattice

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- The lattice sound speed squared is strictly positive. -/
lemma soundSpeed_sq_pos : 0 < L.soundSpeed ^ 2 :=
  sq_pos_of_pos L.soundSpeed_pos

/-- The lattice sound speed squared is nonzero. -/
lemma soundSpeed_sq_ne_zero : L.soundSpeed ^ 2 ≠ 0 :=
  L.soundSpeed_sq_pos.ne'

/-- Componentwise vanishing of the first velocity moment:
$\sum_i \omega_i c_{i\alpha} = 0$. -/
@[simp]
lemma sum_weight_mul_vel_coord (α : Fin d) :
    ∑ i, L.weight i * L.vel i α = 0 := by
  have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) L.first_moment
  simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul] using h

/-- Orthogonality of linear velocity projections against weights:
$\sum_i \omega_i (\mathbf{c}_i \cdot \mathbf{v}) = 0$. -/
@[simp]
lemma sum_weight_mul_inner (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, L.weight i * inner ℝ (L.vel i) v = 0 := by
  have h : ∑ i, L.weight i * inner ℝ (L.vel i) v =
      inner ℝ (∑ i, L.weight i • L.vel i) v := by
    simp [sum_inner, inner_smul_left]
  rw [h, L.first_moment, inner_zero_left]

/-- Second-order isotropic contraction with a vector:
$\sum_i \omega_i (\mathbf{c}_i \cdot \mathbf{v}) \mathbf{c}_i = c_s^2 \mathbf{v}$. -/
@[simp]
lemma sum_weight_mul_inner_smul (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, (L.weight i * inner ℝ (L.vel i) v) • L.vel i = L.soundSpeed ^ 2 • v := by
  ext α
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc
    ∑ i, L.weight i * (∑ β, v β * L.vel i β) * L.vel i α
      = ∑ i, ∑ β, v β * (L.weight i * L.vel i α * L.vel i β) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
    _ = ∑ β, v β * (∑ i, L.weight i * L.vel i α * L.vel i β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ by rw [Finset.mul_sum]
    _ = ∑ β, v β * (if α = β then L.soundSpeed ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun β _ ↦ by rw [L.second_moment]
    _ = L.soundSpeed ^ 2 * v α := by
          simp [mul_comm]

/-- Scalar quadratic velocity moment:
$\sum_i \omega_i (\mathbf{c}_i \cdot \mathbf{v})^2 = c_s^2 \|\mathbf{v}\|^2$. -/
@[simp]
lemma sum_weight_mul_inner_sq (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, L.weight i * (inner ℝ (L.vel i) v) ^ 2 = L.soundSpeed ^ 2 * ‖v‖ ^ 2 := by
  have h1 : ∑ i, L.weight i * (inner ℝ (L.vel i) v) ^ 2 =
      inner ℝ (∑ i, (L.weight i * inner ℝ (L.vel i) v) • L.vel i) v := by
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, L.sum_weight_mul_inner_smul, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]

/-- Vanishing of the contracted third-order tensor moment:
$\sum_i \omega_i (\mathbf{c}_i \cdot \mathbf{v}) c_{i\alpha} c_{i\beta} = 0$. -/
@[simp]
lemma sum_weight_mul_inner_vel_mul_vel (v : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    ∑ i, L.weight i * inner ℝ (L.vel i) v * L.vel i α * L.vel i β = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc
    ∑ i, L.weight i * (∑ γ, v γ * L.vel i γ) * L.vel i α * L.vel i β
      = ∑ i, ∑ γ, v γ * (L.weight i * L.vel i α * L.vel i β * L.vel i γ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ by ring
    _ = ∑ γ, v γ * (∑ i, L.weight i * L.vel i α * L.vel i β * L.vel i γ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ by rw [Finset.mul_sum]
    _ = 0 := by simp [L.third_moment]

/-- Sum of weights over all non-rest velocities equals $1 - \omega_{\mathrm{rest}}$. -/
lemma sum_weight_erase_rest [DecidableEq ι] :
    ∑ i ∈ Finset.univ.erase L.rest, L.weight i = 1 - L.weight L.rest := by
  have h := Finset.add_sum_erase Finset.univ L.weight (Finset.mem_univ L.rest)
  linarith [L.sum_weight]

/-- Sum of `weight i • vel i` over non-rest velocities vanishes because `vel rest = 0`. -/
lemma sum_weight_smul_vel_erase_rest [DecidableEq ι] :
    ∑ i ∈ Finset.univ.erase L.rest, L.weight i • L.vel i = 0 := by
  have h := Finset.add_sum_erase Finset.univ (fun i ↦ L.weight i • L.vel i)
    (Finset.mem_univ L.rest)
  rw [L.vel_rest, smul_zero, zero_add] at h
  rw [h, L.first_moment]

end DiscreteVelocityLattice

/-- Linear advection-diffusion BGK equilibrium distribution
$f_i^{\mathrm{eq}}(\varphi, \mathbf{m}) =
\omega_i (\varphi + \mathbf{c}_i \cdot \mathbf{m} / c_s^2)$
with scalar density $\varphi$ and momentum flux $\mathbf{m}$. -/
@[expose]
noncomputable def linearEquilibrium {d : ℕ} {ι : Type*} [Fintype ι]
    (L : DiscreteVelocityLattice d ι) (φ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  L.weight i * (φ + inner ℝ (L.vel i) m / L.soundSpeed ^ 2)

/-- Unfolding lemma for `linearEquilibrium`. -/
theorem linearEquilibrium_def {d : ℕ} {ι : Type*} [Fintype ι]
    (L : DiscreteVelocityLattice d ι) (φ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (i : ι) :
    linearEquilibrium L φ m i = L.weight i * (φ + inner ℝ (L.vel i) m / L.soundSpeed ^ 2) :=
  rfl

section LinearEquilibrium

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- Zeroth velocity moment of `linearEquilibrium`: $\sum_i f_i^{\mathrm{eq}} = \varphi$. -/
@[simp]
theorem sum_linearEquilibrium (φ : ℝ) (m : EuclideanSpace ℝ (Fin d)) :
    ∑ i, linearEquilibrium L φ m i = φ := by
  simp only [linearEquilibrium_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    L.sum_weight, one_mul, ← mul_div_assoc, ← Finset.sum_div, L.sum_weight_mul_inner,
    zero_div, add_zero]

/-- First velocity moment of `linearEquilibrium`:
$\sum_i f_i^{\mathrm{eq}} \mathbf{c}_i = \mathbf{m}$. -/
@[simp]
theorem sum_linearEquilibrium_smul_vel (φ : ℝ) (m : EuclideanSpace ℝ (Fin d)) :
    ∑ i, linearEquilibrium L φ m i • L.vel i = m := by
  have h1 : ∀ i, linearEquilibrium L φ m i • L.vel i =
      φ • (L.weight i • L.vel i) +
        (1 / L.soundSpeed ^ 2) • ((L.weight i * inner ℝ (L.vel i) m) • L.vel i) := by
    intro i
    rw [linearEquilibrium_def, mul_add, add_smul, mul_smul, smul_comm φ,
      ← mul_div_assoc, div_eq_inv_mul, mul_smul, smul_comm (L.weight i), one_div]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, L.first_moment,
    L.sum_weight_mul_inner_smul, smul_zero, zero_add, smul_smul,
    one_div_mul_cancel L.soundSpeed_sq_ne_zero, one_smul]

/-- Second velocity tensor moment of `linearEquilibrium`:
$\sum_i f_i^{\mathrm{eq}} c_{i\alpha} c_{i\beta} = \delta_{\alpha\beta} c_s^2 \varphi$. -/
@[simp]
theorem sum_linearEquilibrium_mul_vel_coord (φ : ℝ) (m : EuclideanSpace ℝ (Fin d))
    (α β : Fin d) :
    ∑ i, linearEquilibrium L φ m i * L.vel i α * L.vel i β =
      if α = β then L.soundSpeed ^ 2 * φ else 0 := by
  have h1 : ∀ i, linearEquilibrium L φ m i * L.vel i α * L.vel i β =
      φ * (L.weight i * L.vel i α * L.vel i β) +
        (L.weight i * inner ℝ (L.vel i) m * L.vel i α * L.vel i β) / L.soundSpeed ^ 2 := by
    intro i
    rw [linearEquilibrium_def]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    L.second_moment, L.sum_weight_mul_inner_vel_mul_vel, zero_div, add_zero]
  split_ifs <;> ring

end LinearEquilibrium

/-- Quadratic Navier–Stokes equilibrium velocity weight
$s_i(\mathbf{u}) = \omega_i \left[\frac{\mathbf{c}_i \cdot \mathbf{u}}{c_s^2}
+ \frac{(\mathbf{c}_i \cdot \mathbf{u})^2}{2 c_s^4}
- \frac{\|\mathbf{u}\|^2}{2 c_s^2}\right]$. -/
@[expose]
noncomputable def quadVelocityWeight {d : ℕ} {ι : Type*} [Fintype ι]
    (L : DiscreteVelocityLattice d ι) (u : EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  L.weight i * (inner ℝ (L.vel i) u / L.soundSpeed ^ 2 +
    (inner ℝ (L.vel i) u) ^ 2 / (2 * L.soundSpeed ^ 4) -
    ‖u‖ ^ 2 / (2 * L.soundSpeed ^ 2))

/-- Unfolding lemma for `quadVelocityWeight`. -/
theorem quadVelocityWeight_def {d : ℕ} {ι : Type*} [Fintype ι]
    (L : DiscreteVelocityLattice d ι) (u : EuclideanSpace ℝ (Fin d)) (i : ι) :
    quadVelocityWeight L u i = L.weight i * (inner ℝ (L.vel i) u / L.soundSpeed ^ 2 +
      (inner ℝ (L.vel i) u) ^ 2 / (2 * L.soundSpeed ^ 4) -
      ‖u‖ ^ 2 / (2 * L.soundSpeed ^ 2)) :=
  rfl

section QuadVelocityWeight

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- Zeroth moment of `quadVelocityWeight` vanishes: $\sum_i s_i(\mathbf{u}) = 0$. -/
@[simp]
theorem sum_quadVelocityWeight (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, quadVelocityWeight L u i = 0 := by
  have h1 : ∀ i, quadVelocityWeight L u i =
      (L.weight i * inner ℝ (L.vel i) u) / L.soundSpeed ^ 2 +
      (L.weight i * (inner ℝ (L.vel i) u) ^ 2) / (2 * L.soundSpeed ^ 4) -
      L.weight i * (‖u‖ ^ 2 / (2 * L.soundSpeed ^ 2)) := by
    intro i
    rw [quadVelocityWeight_def]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, L.sum_weight_mul_inner, L.sum_weight_mul_inner_sq, L.sum_weight]
  have hcs : L.soundSpeed ≠ 0 := L.soundSpeed_pos.ne'
  field_simp
  ring

/-- First velocity moment of `quadVelocityWeight` equals $\mathbf{u}$:
$\sum_i s_i(\mathbf{u}) \mathbf{c}_i = \mathbf{u}$. -/
@[simp]
theorem sum_quadVelocityWeight_smul_vel (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, quadVelocityWeight L u i • L.vel i = u := by
  ext α
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    quadVelocityWeight_def]
  have h1 : ∀ i, L.weight i * (inner ℝ (L.vel i) u / L.soundSpeed ^ 2 +
      (inner ℝ (L.vel i) u) ^ 2 / (2 * L.soundSpeed ^ 4) -
      ‖u‖ ^ 2 / (2 * L.soundSpeed ^ 2)) * L.vel i α =
      (L.weight i * inner ℝ (L.vel i) u * L.vel i α) / L.soundSpeed ^ 2 +
      (L.weight i * inner ℝ (L.vel i) u * inner ℝ (L.vel i) u * L.vel i α) /
        (2 * L.soundSpeed ^ 4) -
      (L.weight i * L.vel i α) * (‖u‖ ^ 2 / (2 * L.soundSpeed ^ 2)) := by
    intro i
    ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, L.sum_weight_mul_vel_coord]
  have h2 : ∑ i, L.weight i * inner ℝ (L.vel i) u * L.vel i α = L.soundSpeed ^ 2 * u α := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (L.sum_weight_mul_inner_smul u)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have h3 : ∑ i, L.weight i * inner ℝ (L.vel i) u * inner ℝ (L.vel i) u * L.vel i α = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc
      ∑ i, L.weight i * (∑ β, u β * L.vel i β) * (∑ γ, u γ * L.vel i γ) * L.vel i α
        = ∑ i, ∑ γ, (L.weight i * ∑ β, u β * L.vel i β) *
            (u γ * L.vel i γ) * L.vel i α := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i, ∑ γ, ∑ β, u β * u γ *
            (L.weight i * L.vel i α * L.vel i β * L.vel i γ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = ∑ β, ∑ γ, u β * u γ *
            (∑ i, L.weight i * L.vel i α * L.vel i β * L.vel i γ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by simp [L.third_moment]
  rw [h2, h3]
  have hcs : L.soundSpeed ≠ 0 := L.soundSpeed_pos.ne'
  field_simp
  ring

end QuadVelocityWeight

/-- Single-relaxation-time Bhatnagar–Gross–Krook (BGK) collision-streaming update
$f - \frac{1}{\tau}(f - f^{\mathrm{eq}}) + \delta t (1 - \frac{1}{2\tau}) S
+ \delta t \widetilde{S}$
with relaxation time $\tau$, time step $\delta t$, equilibrium $f^{\mathrm{eq}}$,
trapezoidal-corrected source $S$, and first-order auxiliary source $\widetilde{S}$. -/
@[expose]
noncomputable def bgkCollisionStep (τ δt f fEq S SExtra : ℝ) : ℝ :=
  f - (1 / τ) * (f - fEq) + δt * (1 - 1 / (2 * τ)) * S + δt * SExtra

/-- Unfolding lemma for `bgkCollisionStep`. -/
theorem bgkCollisionStep_def (τ δt f fEq S SExtra : ℝ) :
    bgkCollisionStep τ δt f fEq S SExtra =
      f - (1 / τ) * (f - fEq) + δt * (1 - 1 / (2 * τ)) * S + δt * SExtra :=
  rfl

/-- Transport diffusivity (or kinematic viscosity) determined by the BGK relaxation time $\tau$,
time step $\delta t$, and lattice sound speed $c_s$:
$D = \delta t (\tau - \frac{1}{2}) c_s^2$. -/
@[expose]
noncomputable def bgkDiffusivity (τ δt cₛ : ℝ) : ℝ :=
  δt * (τ - 1 / 2) * cₛ ^ 2

/-- Unfolding lemma for `bgkDiffusivity`. -/
theorem bgkDiffusivity_def (τ δt cₛ : ℝ) :
    bgkDiffusivity τ δt cₛ = δt * (τ - 1 / 2) * cₛ ^ 2 :=
  rfl

/-- Positivity of `bgkDiffusivity` when $\delta t > 0$, $\tau > 1/2$, and $c_s \neq 0$. -/
theorem bgkDiffusivity_pos {τ δt cₛ : ℝ} (hδt : 0 < δt) (hτ : 1 / 2 < τ) (hc : cₛ ≠ 0) :
    0 < bgkDiffusivity τ δt cₛ := by
  rw [bgkDiffusivity_def]
  exact mul_pos (mul_pos hδt (sub_pos.mpr hτ)) (sq_pos_of_ne_zero hc)

/-- Algebraic rewrite of the post-collision BGK residual when $\tau \neq 0$ and $\delta t \neq 0$:
$(f^{\mathrm{next}} - f) / \delta t = -\frac{1}{\tau \delta t}(f - f^{\mathrm{eq}})
+ (1 - \frac{1}{2\tau}) S + \widetilde{S}$ when
$f^{\mathrm{next}} = \mathrm{bgkCollisionStep}\;\tau\;\delta t\;f\;f^{\mathrm{eq}}\;
S\;\widetilde{S}$. -/
theorem bgkCollisionStep_eq_residual {τ δt f fEq S SExtra fNext : ℝ}
    (hτ : τ ≠ 0) (hδt : δt ≠ 0)
    (hstep : fNext = bgkCollisionStep τ δt f fEq S SExtra) :
    (fNext - f) / δt =
      -(1 / (τ * δt)) * (f - fEq) + (1 - 1 / (2 * τ)) * S + SExtra := by
  rw [hstep, bgkCollisionStep_def]
  field_simp
  ring

section StandardLattices

private def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x)

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then x else y)

private def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then x else if i = 1 then y else z)

private def d1q3Vel : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | 0 => vec1 0
  | 1 => vec1 1
  | 2 => vec1 (-1)

private noncomputable def d1q3Weight : Fin 3 → ℝ
  | 0 => 2 / 3
  | 1 => 1 / 6
  | 2 => 1 / 6

/-- The standard one-dimensional three-velocity `D1Q3` lattice with velocities $\{0, 1, -1\}$,
weights $\{2/3, 1/6, 1/6\}$, and sound speed $c_s = 1/\sqrt{3}$. -/
noncomputable def d1q3 : DiscreteVelocityLattice 1 (Fin 3) where
  rest := 0
  vel := d1q3Vel
  weight := d1q3Weight
  soundSpeed := Real.sqrt (1 / 3)
  soundSpeed_pos := Real.sqrt_pos.mpr (by norm_num)
  vel_rest := by
    ext α
    fin_cases α
    rfl
  sum_weight := by
    simp only [Fin.sum_univ_three, d1q3Weight]
    norm_num
  first_moment := by
    ext α
    fin_cases α
    simp [Fin.sum_univ_three, d1q3Vel, d1q3Weight, vec1]
  second_moment α β := by
    fin_cases α
    fin_cases β
    simp only [Fin.sum_univ_three, d1q3Vel, d1q3Weight, vec1, ↓reduceIte]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  third_moment α β γ := by
    fin_cases α
    fin_cases β
    fin_cases γ
    simp [Fin.sum_univ_three, d1q3Vel, d1q3Weight, vec1]

@[simp]
theorem d1q3_rest : d1q3.rest = 0 := by rfl

@[simp]
theorem d1q3_soundSpeed : d1q3.soundSpeed = Real.sqrt (1 / 3) := by rfl

theorem d1q3_weight_zero : d1q3.weight 0 = 2 / 3 := by rfl

theorem d1q3_weight_rest_ne_one : d1q3.weight d1q3.rest ≠ 1 := by
  simp only [d1q3_rest, d1q3_weight_zero]
  norm_num

@[simp]
theorem d1q3_vel (i : Fin 3) (α : Fin 1) :
    d1q3.vel i α = match i with | 0 => 0 | 1 => 1 | 2 => -1 := by
  fin_cases i <;> fin_cases α <;> rfl

@[simp]
theorem d1q3_weight (i : Fin 3) :
    d1q3.weight i = match i with | 0 => 2 / 3 | 1 => 1 / 6 | 2 => 1 / 6 := by
  fin_cases i <;> rfl

private def d2q9Vel : Fin 9 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 0 0
  | 1 => vec2 1 0
  | 2 => vec2 0 1
  | 3 => vec2 (-1) 0
  | 4 => vec2 0 (-1)
  | 5 => vec2 1 1
  | 6 => vec2 (-1) 1
  | 7 => vec2 (-1) (-1)
  | 8 => vec2 1 (-1)

private noncomputable def d2q9Weight : Fin 9 → ℝ
  | 0 => 4 / 9
  | 1 => 1 / 9
  | 2 => 1 / 9
  | 3 => 1 / 9
  | 4 => 1 / 9
  | 5 => 1 / 36
  | 6 => 1 / 36
  | 7 => 1 / 36
  | 8 => 1 / 36

/-- The standard two-dimensional nine-velocity `D2Q9` lattice with weights
$4/9$ (rest), $1/9$ (cardinal), $1/36$ (diagonal), and sound speed $c_s = 1/\sqrt{3}$. -/
noncomputable def d2q9 : DiscreteVelocityLattice 2 (Fin 9) where
  rest := 0
  vel := d2q9Vel
  weight := d2q9Weight
  soundSpeed := Real.sqrt (1 / 3)
  soundSpeed_pos := Real.sqrt_pos.mpr (by norm_num)
  vel_rest := by
    ext α
    fin_cases α <;> rfl
  sum_weight := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d2q9Weight]
    norm_num
  first_moment := by
    ext α
    fin_cases α <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d2q9Vel, d2q9Weight, vec2,
          WithLp.ofLp_zero]
        norm_num
  second_moment α β := by
    have hsq : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    fin_cases α <;> fin_cases β <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d2q9Vel, d2q9Weight, vec2, hsq]
        norm_num
  third_moment α β γ := by
    fin_cases α <;> fin_cases β <;> fin_cases γ <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d2q9Vel, d2q9Weight, vec2]
        norm_num

@[simp]
theorem d2q9_rest : d2q9.rest = 0 := by rfl

@[simp]
theorem d2q9_soundSpeed : d2q9.soundSpeed = Real.sqrt (1 / 3) := by rfl

theorem d2q9_weight_zero : d2q9.weight 0 = 4 / 9 := by rfl

theorem d2q9_weight_rest_ne_one : d2q9.weight d2q9.rest ≠ 1 := by
  simp only [d2q9_rest, d2q9_weight_zero]
  norm_num

theorem d2q9_vel_one_ne_zero : d2q9.vel 1 ≠ 0 := by
  intro h
  have h0 : d2q9.vel 1 0 = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  change (1 : ℝ) = 0 at h0
  norm_num at h0

/-- Componentwise discrete velocities of the `D2Q9` lattice. -/
@[simp]
theorem d2q9_vel (i : Fin 9) (α : Fin 2) :
    d2q9.vel i α =
      match i with
      | 0 => 0
      | 1 => if α = 0 then 1 else 0
      | 2 => if α = 0 then 0 else 1
      | 3 => if α = 0 then -1 else 0
      | 4 => if α = 0 then 0 else -1
      | 5 => 1
      | 6 => if α = 0 then -1 else 1
      | 7 => -1
      | 8 => if α = 0 then 1 else -1 := by
  fin_cases i <;> fin_cases α <;> rfl

@[simp]
theorem d2q9_weight (i : Fin 9) :
    d2q9.weight i = if i = 0 then 4 / 9 else if i.val ≤ 4 then 1 / 9 else 1 / 36 := by
  fin_cases i <;> rfl

private def d3q15Vel : Fin 15 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 0 0 0
  | 1 => vec3 1 0 0
  | 2 => vec3 (-1) 0 0
  | 3 => vec3 0 1 0
  | 4 => vec3 0 (-1) 0
  | 5 => vec3 0 0 1
  | 6 => vec3 0 0 (-1)
  | 7 => vec3 1 1 1
  | 8 => vec3 (-1) 1 1
  | 9 => vec3 1 (-1) 1
  | 10 => vec3 (-1) (-1) 1
  | 11 => vec3 1 1 (-1)
  | 12 => vec3 (-1) 1 (-1)
  | 13 => vec3 1 (-1) (-1)
  | 14 => vec3 (-1) (-1) (-1)

private noncomputable def d3q15Weight : Fin 15 → ℝ
  | 0 => 2 / 9
  | 1 => 1 / 9
  | 2 => 1 / 9
  | 3 => 1 / 9
  | 4 => 1 / 9
  | 5 => 1 / 9
  | 6 => 1 / 9
  | 7 => 1 / 72
  | 8 => 1 / 72
  | 9 => 1 / 72
  | 10 => 1 / 72
  | 11 => 1 / 72
  | 12 => 1 / 72
  | 13 => 1 / 72
  | 14 => 1 / 72

/-- The standard three-dimensional fifteen-velocity `D3Q15` lattice with weights
$2/9$ (rest), $1/9$ (6 axial), $1/72$ (8 body-diagonal), and sound speed $c_s = 1/\sqrt{3}$. -/
noncomputable def d3q15 : DiscreteVelocityLattice 3 (Fin 15) where
  rest := 0
  vel := d3q15Vel
  weight := d3q15Weight
  soundSpeed := Real.sqrt (1 / 3)
  soundSpeed_pos := Real.sqrt_pos.mpr (by norm_num)
  vel_rest := by
    ext α
    fin_cases α <;> rfl
  sum_weight := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d3q15Weight]
    norm_num
  first_moment := by
    ext α
    fin_cases α <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d3q15Vel, d3q15Weight, vec3,
          WithLp.ofLp_zero]
        norm_num
  second_moment α β := by
    have hsq : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    fin_cases α <;> fin_cases β <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d3q15Vel, d3q15Weight, vec3, hsq]
        norm_num
  third_moment α β γ := by
    have huniv : (Finset.univ : Finset (Fin 15)) =
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
    have h0 : ∀ μ : Fin 3, vec3 0 0 0 μ = 0 := by intro μ; fin_cases μ <;> simp [vec3]
    have h1 : ∀ μ : Fin 3, vec3 (-1) 0 0 μ = -vec3 1 0 0 μ := by
      intro μ; fin_cases μ <;> simp [vec3]
    have h2 : ∀ μ : Fin 3, vec3 0 (-1) 0 μ = -vec3 0 1 0 μ := by
      intro μ; fin_cases μ <;> simp [vec3]
    have h3 : ∀ μ : Fin 3, vec3 0 0 (-1) μ = -vec3 0 0 1 μ := by
      intro μ; fin_cases μ <;> simp [vec3]
    have h4 : ∀ μ : Fin 3, vec3 (-1) (-1) 1 μ = -vec3 1 1 (-1) μ := by
      intro μ; fin_cases μ <;> simp [vec3]
    have h5 : ∀ μ : Fin 3, vec3 (-1) 1 (-1) μ = -vec3 1 (-1) 1 μ := by
      intro μ; fin_cases μ <;> simp [vec3]
    have h6 : ∀ μ : Fin 3, vec3 1 (-1) (-1) μ = -vec3 (-1) 1 1 μ := by
      intro μ; fin_cases μ <;> simp [vec3]
    have h7 : ∀ μ : Fin 3, vec3 (-1) (-1) (-1) μ = -vec3 1 1 1 μ := by
      intro μ; fin_cases μ <;> simp [vec3]
    rw [huniv]
    simp [Finset.sum_insert, d3q15Vel, d3q15Weight, h0, h1, h2, h3, h4, h5, h6, h7]

@[simp]
theorem d3q15_rest : d3q15.rest = 0 := by rfl

@[simp]
theorem d3q15_soundSpeed : d3q15.soundSpeed = Real.sqrt (1 / 3) := by rfl

theorem d3q15_weight_zero : d3q15.weight 0 = 2 / 9 := by rfl

theorem d3q15_weight_rest_ne_one : d3q15.weight d3q15.rest ≠ 1 := by
  simp only [d3q15_rest, d3q15_weight_zero]
  norm_num

/-- Componentwise discrete velocities of the `D3Q15` lattice. -/
@[simp]
theorem d3q15_vel (i : Fin 15) (α : Fin 3) :
    d3q15.vel i α =
      match i with
      | 0 => 0
      | 1 => if α = 0 then 1 else 0
      | 2 => if α = 0 then -1 else 0
      | 3 => if α = 1 then 1 else 0
      | 4 => if α = 1 then -1 else 0
      | 5 => if α = 2 then 1 else 0
      | 6 => if α = 2 then -1 else 0
      | 7 => 1
      | 8 => if α = 0 then -1 else 1
      | 9 => if α = 1 then -1 else 1
      | 10 => if α = 2 then 1 else -1
      | 11 => if α = 2 then -1 else 1
      | 12 => if α = 1 then 1 else -1
      | 13 => if α = 0 then 1 else -1
      | 14 => -1 := by
  fin_cases i <;> fin_cases α <;> rfl

@[simp]
theorem d3q15_weight (i : Fin 15) :
    d3q15.weight i = if i = 0 then 2 / 9 else if i.val ≤ 6 then 1 / 9 else 1 / 72 := by
  fin_cases i <;> rfl

end StandardLattices

end NumericalAnalysis.FiniteVolume
