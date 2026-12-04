module

public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Abstract Hilbert-Space Backward Uniqueness on Fractional Scales

This module establishes the Lions–Malgrange / Temam abstract backward uniqueness theorem for
linear and semilinear dissipative evolution inequalities on the canonical fractional Hilbert scale
`HilbertBasis.HilbertScale` (see R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and
Physics*, 2nd ed., 1997, Chapter III, Section 6, Theorem 6.1).

Given a Hilbert basis `b : HilbertBasis ι ℝ H` of a real inner product space `H` and strictly
positive spectral weights `eigval : ι → ℝ` uniformly bounded below by `c > 0`, the unbounded
self-adjoint operator $\mathbf{A}$ with eigenvalues $(\lambda_i)_{i \in \iota}$ acts as a
bounded linear operator `HilbertBasis.scaleOp : ℍ^1 →L[ℝ] H` from the operator domain
$V^2 = \mathbb{H}^1$ into $H$, satisfying $\langle \mathbf{A} u, v \rangle_H =
\langle u, v \rangle_{\mathbb{H}^{1/2}}$ for $u \in \mathbb{H}^1$ and $v \in \mathbb{H}^{1/2}$.

Along any strong trajectory $u \in C([0, T]; H) \cap C^1((0, T); \mathbb{H}^1)$ satisfying the
differential inequality
$$\|u'(t) + \mathbf{A} u(t)\|_H \le k(t)\,\|u(t)\|_{\mathbb{H}^{1/2}}$$
for a nonnegative continuous coefficient $k \in C([0, T]; \mathbb{R}_{\ge 0})$, vanishing at the
terminal time $u(T) = 0$ forces $u(t) = 0$ for all $t \in [0, T]$. The proof differentiates the
Dirichlet Rayleigh quotient $\Lambda(t) = \|u(t)\|_{\mathbb{H}^{1/2}}^2 / \|u(t)\|_H^2$ on any
nonvanishing interval $[t_0, t_1)$ preceding the first zero $t_1 \le T$, obtains the differential
inequality $\Lambda'(t) \le \frac{1}{2} k(t)^2 \Lambda(t)$ via orthogonality of
$\mathbf{A} u - \Lambda(t) u$ to $u$, bounds $\Lambda(t) \le M$ by Gronwall's inequality, and
deduces a lower bound on $\frac{\mathrm{d}}{\mathrm{d}t} \log \|u(t)\|_H^2$ incompatible with
$\|u(t)\|_H \to 0$ as $t \to t_1^-$.

## Main declarations

* `HilbertBasis.scaleOp`: the positive self-adjoint operator $\mathbf{A} : \mathbb{H}^1 \to H$
  multiplying the $i$-th Hilbert basis coordinate by `eigval i`, with coordinate, norm, basis,
  symmetry, and form-domain identities `HilbertBasis.repr_scaleOp_apply`,
  `HilbertBasis.norm_scaleOp`, `HilbertBasis.scaleOp_basis`,
  `HilbertBasis.inner_scaleOp_eq_inner_half`,
  `HilbertBasis.inner_scaleOp_self_eq_hilbertScaleNorm_sq`,
  `HilbertBasis.inner_scaleOp_symm`, and `HilbertBasis.hilbertScaleNorm_half_le_norm_scaleOp`.
* `HilbertBasis.hasDerivAt_val_of_hasDerivAt_hilbertScale`,
  `HilbertBasis.hasDerivAt_inner_scaleOp_self`,
  `HilbertBasis.hasDerivAt_rayleighQuotient`, and `HilbertBasis.rayleighQuotient_deriv_le`:
  differentiation of the Dirichlet energy $\langle \mathbf{A} u(t), u(t) \rangle_H$ and Rayleigh
  quotient $\Lambda(t)$ along $\mathbb{H}^1$-differentiable curves.
* `HilbertBasis.eq_zero_of_hasDerivAt_add_hilbertScale_eq_zero`: Temam's abstract Hilbert-space
  backward uniqueness theorem on fractional Hilbert scales.
* `HilbertBasis.eq_of_hasDerivAt_add_hilbertScale_sub_le_of_terminal_eq`: backward uniqueness for
  two trajectories whose difference satisfies a linear $\mathbb{H}^{1/2}$-dominated residual
  bound.
* `HilbertBasis.expDecayMode`, `HilbertBasis.expDecayMode_evolution_eq_zero`,
  `HilbertBasis.expDecayMode_ne_zero`, `HilbertBasis.linearVanishingMode`,
  `HilbertBasis.linearVanishingMode_terminal_eq_zero`,
  `HilbertBasis.linearVanishingMode_zero_ne_zero`, and
  `HilbertBasis.not_forall_linearVanishingMode_residual_le`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace HilbertBasis

/-! ### 1. The Self-Adjoint Spectral Operator on the Operator Domain -/

section ScaleOperator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weighted coordinates `i ↦ eigval i * b.repr u.val i` of an element `u ∈ ℍ^1` belong to
`ℓ²(ι, ℝ)`. -/
theorem memℓp_mul_eigval_of_mem_one {b : HilbertBasis ι ℝ H} {eigval : ι → ℝ}
    {heig : ∀ i, 0 < eigval i} (u : HilbertScale b eigval heig 1) :
    Memℓp (fun i ↦ eigval i * b.repr u.val i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hu : Summable fun i ↦ (eigval i) ^ (2 * (1 : ℝ)) * (b.repr u.val i) ^ 2 := u.mem
  refine hu.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, mul_one]

private theorem norm_repr_symm_mul_eigval (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (u : HilbertScale b eigval heig 1) :
    ‖b.repr.symm ⟨fun i ↦ eigval i * b.repr u.val i, memℓp_mul_eigval_of_mem_one u⟩‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [b.repr.symm.norm_map, HilbertScale.norm_eq_hilbertScaleNorm,
    b.hilbertScaleNorm_sq (fun i ↦ (heig i).le) 1 u.val]
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (⟨fun i ↦ eigval i * b.repr u.val i, memℓp_mul_eigval_of_mem_one u⟩ :
      lp (fun _ : ι ↦ ℝ) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
    mul_one] at hlp ⊢
  exact hlp

/-- The positive self-adjoint operator $\mathbf{A} : \mathbb{H}^1 \to H$ associated to a Hilbert
basis `b` and strictly positive spectral weights `eigval`, acting on basis coordinates by
`b.repr (b.scaleOp eigval heig u) i = eigval i * b.repr u.val i`. -/
noncomputable def scaleOp (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) :
    HilbertScale b eigval heig 1 →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        b.repr.symm ⟨fun i ↦ eigval i * b.repr u.val i, memℓp_mul_eigval_of_mem_one u⟩
      map_add' := fun u v ↦ by
        apply b.repr.injective; ext i
        simp only [LinearIsometryEquiv.apply_symm_apply, HilbertScale.val_add, map_add,
          lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun r u ↦ by
        apply b.repr.injective; ext i
        simp only [LinearIsometryEquiv.apply_symm_apply, HilbertScale.val_smul, map_smul,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    1
    fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_repr_symm_mul_eigval b eigval heig u).le

/-- Definitional formula for `HilbertBasis.scaleOp`. -/
theorem scaleOp_def (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (u : HilbertScale b eigval heig 1) :
    b.scaleOp eigval heig u =
      b.repr.symm ⟨fun i ↦ eigval i * b.repr u.val i, memℓp_mul_eigval_of_mem_one u⟩ :=
  rfl

/-- Applying `b.repr` to `b.scaleOp eigval heig u` multiplies the `i`-th coordinate by
`eigval i`. -/
@[simp, grind =]
theorem repr_scaleOp_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (u : HilbertScale b eigval heig 1) (i : ι) :
    b.repr (b.scaleOp eigval heig u) i = eigval i * b.repr u.val i := by
  rw [scaleOp_def, LinearIsometryEquiv.apply_symm_apply]

/-- `b.scaleOp eigval heig` is an isometry from `HilbertScale b eigval heig 1` into `H`. -/
@[simp]
theorem norm_scaleOp (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (u : HilbertScale b eigval heig 1) :
    ‖b.scaleOp eigval heig u‖ = ‖u‖ :=
  norm_repr_symm_mul_eigval b eigval heig u

/-- Action of `b.scaleOp eigval heig` on the `i`-th Hilbert basis vector:
`b.scaleOp eigval heig ⟨b i, _⟩ = eigval i • b i`. -/
@[simp]
theorem scaleOp_basis (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (i : ι) :
    b.scaleOp eigval heig ⟨b i, b.memHilbertScale_basis eigval 1 i⟩ = eigval i • b i := by
  classical
  apply b.repr.injective; ext j
  simp only [repr_scaleOp_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

/-- Form-domain identity: for `u ∈ ℍ^1` and `v ∈ ℍ^(1/2)` with uniformly lower-bounded positive
spectral weights `c ≤ eigval i`, `⟪b.scaleOp eigval heig u, v.val⟫` equals the `ℍ^(1/2)` inner
product of `u` and `v`. -/
theorem inner_scaleOp_eq_inner_half (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (u : HilbertScale b eigval heig 1) (v : HilbertScale b eigval heig (1 / 2)) :
    ⟪b.scaleOp eigval heig u, v.val⟫ =
      ⟪(⟨u.val, u.mem.mono hc hlow (by norm_num)⟩ : HilbertScale b eigval heig (1 / 2)), v⟫ := by
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum, HilbertScale.inner_def]
  congr 1; ext i
  simp only [repr_scaleOp_apply, RCLike.inner_apply, conj_trivial]
  norm_num [Real.rpow_one]; ring

/-- Quadratic form identity on the operator domain: for `u ∈ ℍ^1` with uniformly lower-bounded
positive spectral weights `c ≤ eigval i`,
`⟪b.scaleOp eigval heig u, u.val⟫ = (b.hilbertScaleNorm eigval (1 / 2) u.val) ^ 2`. -/
theorem inner_scaleOp_self_eq_hilbertScaleNorm_sq (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (u : HilbertScale b eigval heig 1) :
    ⟪b.scaleOp eigval heig u, u.val⟫ = (b.hilbertScaleNorm eigval (1 / 2) u.val) ^ 2 := by
  let uHalf : HilbertScale b eigval heig (1 / 2) := ⟨u.val, u.mem.mono hc hlow (by norm_num)⟩
  rw [b.inner_scaleOp_eq_inner_half eigval heig hc hlow u uHalf, real_inner_self_eq_norm_sq,
    HilbertScale.norm_eq_hilbertScaleNorm]

/-- Symmetry of `b.scaleOp eigval heig` on the operator domain `ℍ^1`:
`⟪b.scaleOp eigval heig u, v.val⟫ = ⟪b.scaleOp eigval heig v, u.val⟫`. -/
theorem inner_scaleOp_symm (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (u v : HilbertScale b eigval heig 1) :
    ⟪b.scaleOp eigval heig u, v.val⟫ = ⟪b.scaleOp eigval heig v, u.val⟫ := by
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext i
  simp only [repr_scaleOp_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Coercive interpolation bound between the form norm `‖u‖_{ℍ^(1/2)}` and operator norm
`‖b.scaleOp eigval heig u‖ = ‖u‖_{ℍ^1}` when `0 < c ≤ eigval i`. -/
theorem hilbertScaleNorm_half_le_norm_scaleOp (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (u : HilbertScale b eigval heig 1) :
    b.hilbertScaleNorm eigval (1 / 2) u.val ≤
      c ^ (-(1 / 2 : ℝ)) * ‖b.scaleOp eigval heig u‖ := by
  rw [norm_scaleOp, HilbertScale.norm_eq_hilbertScaleNorm]
  simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using
    b.hilbertScaleNorm_le_mul_of_le hc hlow (by norm_num : (1 / 2 : ℝ) ≤ 1) u.mem

end ScaleOperator

/-! ### 2. Differentiation of Dirichlet Energy and Rayleigh Quotient -/

section RayleighCalculus

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def scaleOneValCLM (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) :
    HilbertScale b eigval heig 1 →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := HilbertScale.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (c ^ (-(1 : ℝ)))
    fun u ↦ by
      rw [HilbertScale.norm_eq_hilbertScaleNorm]
      exact b.norm_le_mul_hilbertScaleNorm hc hlow zero_le_one u.mem

/-- Differentiability of a curve `u₂ : ℝ → HilbertScale b eigval heig 1` implies
differentiability of its underlying curve `t ↦ (u₂ t).val` in `H` with derivative
`(u₂' t).val`. -/
theorem hasDerivAt_val_of_hasDerivAt_hilbertScale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    {u₂ u₂' : ℝ → HilbertScale b eigval heig 1} {t : ℝ}
    (hu₂ : HasDerivAt u₂ (u₂' t) t) :
    HasDerivAt (fun s ↦ (u₂ s).val) (u₂' t).val t :=
  (scaleOneValCLM b eigval heig hc hlow).hasFDerivAt.comp_hasDerivAt t hu₂

/-- Derivative of the Dirichlet quadratic form `s ↦ ⟪b.scaleOp eigval heig (u₂ s), (u₂ s).val⟫`
along a curve `u₂ : ℝ → HilbertScale b eigval heig 1` differentiable at `t`. -/
theorem hasDerivAt_inner_scaleOp_self (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    {u₂ u₂' : ℝ → HilbertScale b eigval heig 1} {t : ℝ}
    (hu₂ : HasDerivAt u₂ (u₂' t) t) :
    HasDerivAt (fun s ↦ ⟪b.scaleOp eigval heig (u₂ s), (u₂ s).val⟫)
      (2 * ⟪b.scaleOp eigval heig (u₂ t), (u₂' t).val⟫) t := by
  have hOp : HasDerivAt (fun s ↦ b.scaleOp eigval heig (u₂ s))
      (b.scaleOp eigval heig (u₂' t)) t :=
    (b.scaleOp eigval heig).hasFDerivAt.comp_hasDerivAt t hu₂
  have hVal : HasDerivAt (fun s ↦ (u₂ s).val) (u₂' t).val t :=
    b.hasDerivAt_val_of_hasDerivAt_hilbertScale eigval heig hc hlow hu₂
  refine (hOp.inner ℝ hVal).congr_deriv ?_
  rw [b.inner_scaleOp_symm eigval heig (u₂' t) (u₂ t), two_mul]

/-- **Rayleigh quotient derivative identity.** At any point `t` where `u t ≠ 0`, `u` has
derivative `u' t` in `H`, and `u₂ : ℝ → HilbertScale b eigval heig 1` has derivative `u₂' t`
with `(u₂' t).val = u' t`, the Rayleigh quotient
`Λ(s) = ⟪b.scaleOp eigval heig (u₂ s), (u₂ s).val⟫ / ‖u s‖ ^ 2` has derivative at `t` equal to
`(2 * ⟪b.scaleOp eigval heig (u₂ t) - Λ(t) • u t, u' t⟫) / ‖u t‖ ^ 2`. -/
theorem hasDerivAt_rayleighQuotient (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    {u u' : ℝ → H} {u₂ u₂' : ℝ → HilbertScale b eigval heig 1} {t : ℝ}
    (hu_ne : u t ≠ 0) (hu : HasDerivAt u (u' t) t) (hu₂ : HasDerivAt u₂ (u₂' t) t)
    (hu₂'_val : (u₂' t).val = u' t) :
    let Λ : ℝ → ℝ := fun s ↦ ⟪b.scaleOp eigval heig (u₂ s), (u₂ s).val⟫ / ‖u s‖ ^ 2
    HasDerivAt Λ
      ((2 * ⟪b.scaleOp eigval heig (u₂ t) - Λ t • u t, u' t⟫) / ‖u t‖ ^ 2) t := by
  intro Λ
  have hE : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * ⟪u' t, u t⟫) t := by
    have h1 : HasDerivAt (fun s ↦ ⟪u s, u s⟫) (⟪u t, u' t⟫ + ⟪u' t, u t⟫) t :=
      hu.inner ℝ hu
    have hfun : (fun s ↦ ⟪u s, u s⟫) = fun s ↦ ‖u s‖ ^ 2 := by
      ext s
      exact real_inner_self_eq_norm_sq (u s)
    rw [hfun, real_inner_comm (u' t) (u t), ← two_mul] at h1
    exact h1
  have hD : HasDerivAt (fun s ↦ ⟪b.scaleOp eigval heig (u₂ s), (u₂ s).val⟫)
      (2 * ⟪b.scaleOp eigval heig (u₂ t), u' t⟫) t := by
    simpa only [hu₂'_val] using b.hasDerivAt_inner_scaleOp_self eigval heig hc hlow hu₂
  have hE_pos : 0 < ‖u t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hquot := hD.div hE hE_pos.ne'
  refine hquot.congr_deriv ?_
  set E := ‖u t‖ ^ 2
  set D := ⟪b.scaleOp eigval heig (u₂ t), (u₂ t).val⟫
  have hΛE : Λ t * E = D := div_mul_cancel₀ D hE_pos.ne'
  have hnum : (2 * ⟪b.scaleOp eigval heig (u₂ t), u' t⟫) * E - D * (2 * ⟪u' t, u t⟫) =
      (2 * ⟪b.scaleOp eigval heig (u₂ t) - Λ t • u t, u' t⟫) * E := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (u' t) (u t)]
    calc
      (2 * ⟪b.scaleOp eigval heig (u₂ t), u' t⟫) * E - D * (2 * ⟪u' t, u t⟫)
          = 2 * ⟪b.scaleOp eigval heig (u₂ t), u' t⟫ * E -
              2 * (Λ t * E) * ⟪u' t, u t⟫ := by rw [hΛE]; ring
      _ = (2 * (⟪b.scaleOp eigval heig (u₂ t), u' t⟫ - Λ t * ⟪u' t, u t⟫)) * E := by ring
  rw [hnum, sq, mul_div_mul_right _ _ hE_pos.ne']

/-- **Rayleigh quotient differential inequality.** Under the assumptions of
`hasDerivAt_rayleighQuotient`, if
`‖u' t + b.scaleOp eigval heig (u₂ t)‖ ≤ kt * b.hilbertScaleNorm eigval (1 / 2) (u t)`, then the
Rayleigh quotient derivative satisfies
`(2 * ⟪b.scaleOp eigval heig (u₂ t) - Λ(t) • u t, u' t⟫) / ‖u t‖ ^ 2 ≤ (1 / 2) * kt ^ 2 * Λ(t)`. -/
theorem rayleighQuotient_deriv_le (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    {u u' : ℝ → H} {u₂ : ℝ → HilbertScale b eigval heig 1} {t kt : ℝ}
    (hu_ne : u t ≠ 0) (hu₂_val : (u₂ t).val = u t)
    (hineq : ‖u' t + b.scaleOp eigval heig (u₂ t)‖ ≤
      kt * b.hilbertScaleNorm eigval (1 / 2) (u t)) :
    let Λ : ℝ := ⟪b.scaleOp eigval heig (u₂ t), (u₂ t).val⟫ / ‖u t‖ ^ 2
    (2 * ⟪b.scaleOp eigval heig (u₂ t) - Λ • u t, u' t⟫) / ‖u t‖ ^ 2 ≤
      (1 / 2) * kt ^ 2 * Λ := by
  intro Λ
  set E := ‖u t‖ ^ 2
  set D := ⟪b.scaleOp eigval heig (u₂ t), (u₂ t).val⟫
  set Au := b.scaleOp eigval heig (u₂ t)
  set f := u' t + Au
  set w := Au - Λ • u t
  have hE_pos : 0 < E := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hΛE : Λ * E = D := div_mul_cancel₀ D hE_pos.ne'
  have hw_orth : ⟪w, u t⟫ = 0 := by
    rw [show w = Au - Λ • u t from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show ‖u t‖ ^ 2 = E from rfl,
      show Au = b.scaleOp eigval heig (u₂ t) from rfl, ← hu₂_val,
      show ⟪b.scaleOp eigval heig (u₂ t), (u₂ t).val⟫ = D from rfl, hΛE, sub_self]
  have hu'_decomp : u' t = f - w - Λ • u t := by dsimp only [f, w]; abel
  have hinner_wu' : ⟪w, u' t⟫ = ⟪w, f⟫ - ‖w‖ ^ 2 := by
    rw [hu'_decomp, inner_sub_right, inner_sub_right, inner_smul_right,
      hw_orth, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
  have hamgm : 2 * ⟪w, f⟫ - 2 * ‖w‖ ^ 2 ≤ (1 / 2) * ‖f‖ ^ 2 := by
    have hsq : ‖(2 : ℝ) • w - f‖ ^ 2 = 4 * ‖w‖ ^ 2 - 4 * ⟪w, f⟫ + ‖f‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      ring
    linarith [sq_nonneg ‖(2 : ℝ) • w - f‖, hsq]
  have hD_eq : D = (b.hilbertScaleNorm eigval (1 / 2) (u t)) ^ 2 := by
    rw [← hu₂_val]
    exact b.inner_scaleOp_self_eq_hilbertScaleNorm_sq eigval heig hc hlow (u₂ t)
  have hf_sq : ‖f‖ ^ 2 ≤ kt ^ 2 * D := by
    calc
      ‖f‖ ^ 2 ≤ (kt * b.hilbertScaleNorm eigval (1 / 2) (u t)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg f) hineq 2
      _ = kt ^ 2 * (b.hilbertScaleNorm eigval (1 / 2) (u t)) ^ 2 := mul_pow _ _ 2
      _ = kt ^ 2 * D := by rw [hD_eq]
  have hnum_le : 2 * ⟪w, u' t⟫ ≤ (1 / 2) * kt ^ 2 * D := by linarith [hinner_wu', hamgm, hf_sq]
  calc
    (2 * ⟪w, u' t⟫) / E ≤ ((1 / 2) * kt ^ 2 * D) / E :=
      div_le_div_of_nonneg_right hnum_le hE_pos.le
    _ = (1 / 2) * kt ^ 2 * Λ := by dsimp only [Λ]; ring

end RayleighCalculus

/-! ### 3. Temam's Abstract Hilbert-Space Backward Uniqueness Theorem -/

section BackwardUniqueness

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem exists_first_zero_in_Icc {E : ℝ → ℝ} {t₀ T : ℝ}
    (ht0 : t₀ < T) (hcont : ContinuousOn E (Icc t₀ T))
    (hnonneg : ∀ t ∈ Icc t₀ T, 0 ≤ E t) (h0 : 0 < E t₀) (hT : E T = 0) :
    ∃ t₁ ∈ Icc t₀ T, t₀ < t₁ ∧ E t₁ = 0 ∧ ∀ t ∈ Ico t₀ t₁, 0 < E t := by
  let Z := Icc t₀ T ∩ E ⁻¹' {0}
  have hZ_bdd : BddBelow Z := bddBelow_Icc.mono inter_subset_left
  obtain ⟨ht1_mem, ht1_zero⟩ := (hcont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨T, right_mem_Icc.mpr ht0.le, hT⟩ hZ_bdd
  refine ⟨sInf Z, ht1_mem, lt_of_le_of_ne ht1_mem.1 (fun heq ↦ h0.ne' (heq ▸ ht1_zero)),
    ht1_zero, fun t ht ↦ lt_of_le_of_ne (hnonneg t ⟨ht.1, ht.2.le.trans ht1_mem.2⟩)
      (Ne.symm fun hEt ↦ ht.2.not_ge (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans ht1_mem.2⟩, hEt⟩))⟩

private theorem le_exp_mul_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b γ : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Icc a b, f' t ≤ γ * f t) :
    f b ≤ Real.exp (γ * (b - a)) * f a := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * f t
  have hψ_deriv : ∀ t ∈ Icc a b, HasDerivAt ψ
      ((-γ * Real.exp (-γ * t)) * f t + Real.exp (-γ * t) * f' t) t := fun t ht ↦
    ((Real.hasDerivAt_exp (-γ * t)).comp t ((hasDerivAt_id' t).const_mul (-γ))).mul (hf t ht)
      |>.congr_deriv (by simp [mul_comm])
  have hmv := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hψ_deriv t ht').deriv, show (-γ * Real.exp (-γ * t)) * f t +
        Real.exp (-γ * t) * f' t = Real.exp (-γ * t) * (f' t - γ * f t) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hbound t ht')))
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  simp only [zero_mul, sub_nonpos, ψ] at hmv
  have hmul := mul_le_mul_of_nonneg_left hmv (Real.exp_pos (γ * b)).le
  rw [← mul_assoc, ← Real.exp_add, show γ * b + -γ * b = 0 by ring, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add, show γ * b + -γ * a = γ * (b - a) by ring] at hmul
  exact hmul

private theorem exp_sub_le_of_neg_log_deriv_le {E E' : ℝ → ℝ} {r t C : ℝ}
    (hrt : r ≤ t) (hpos : ∀ s ∈ Icc r t, 0 < E s)
    (hderiv : ∀ s ∈ Icc r t, HasDerivAt E (E' s) s)
    (hbound : ∀ s ∈ Icc r t, -(E' s / E s) ≤ C) :
    Real.exp (Real.log (E r) - C * (t - r)) ≤ E t := by
  have hlog : ∀ s ∈ Icc r t, HasDerivAt (fun x ↦ -Real.log (E x)) (-(E' s / E s)) s :=
    fun s hs ↦ ((hderiv s hs).log (hpos s hs).ne').neg
  have hmv := (convex_Icc r t).image_sub_le_mul_sub_of_deriv_le
    (fun s hs ↦ (hlog s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hlog s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hlog s (interior_subset hs)).deriv]; exact hbound s (interior_subset hs))
    r (left_mem_Icc.mpr hrt) t (right_mem_Icc.mpr hrt) hrt
  have hexp := Real.exp_monotone (by linarith [hmv] : Real.log (E r) - C * (t - r) ≤ Real.log (E t))
  rwa [Real.exp_log (hpos t (right_mem_Icc.mpr hrt))] at hexp

/-- **Temam's Abstract Hilbert-Space Backward Uniqueness Theorem.** Let `b : HilbertBasis ι ℝ H`
be a Hilbert basis of a real inner product space `H` with positive spectral weights `eigval : ι → ℝ`
uniformly bounded below by `c > 0`. Suppose `T > 0`, `u : ℝ → H` is continuous on `[0, T]`,
`u₂ : ℝ → HilbertScale b eigval heig 1` satisfies `(u₂ t).val = u t` on `(0, T)`, `u` and `u₂`
are differentiable on `(0, T)` with derivatives `u' t` and `u₂' t`, and
`‖u' t + b.scaleOp eigval heig (u₂ t)‖ ≤ k t * b.hilbertScaleNorm eigval (1 / 2) (u t)`
on `(0, T)` for a nonnegative continuous function `k` on `[0, T]`. If `u T = 0`, then `u t = 0`
for all `t ∈ [0, T]`. -/
theorem eq_zero_of_hasDerivAt_add_hilbertScale_eq_zero (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c T : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hT : 0 < T)
    {u u' : ℝ → H} {u₂ u₂' : ℝ → HilbertScale b eigval heig 1} {k : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu₂_val : ∀ t ∈ Ioo 0 T, (u₂ t).val = u t)
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hu₂_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u₂ (u₂' t) t)
    (hk_cont : ContinuousOn k (Icc 0 T))
    (hk_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (hineq : ∀ t ∈ Ioo 0 T,
      ‖u' t + b.scaleOp eigval heig (u₂ t)‖ ≤
        k t * b.hilbertScaleNorm eigval (1 / 2) (u t))
    (huT : u T = 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  intro t₀ ht₀
  by_contra hu_t0_ne
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have ht0_lt_T : t₀ < T := lt_of_le_of_ne ht₀.2 (fun h ↦ hu_t0_ne (h ▸ huT))
  let E : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := (continuous_norm.comp_continuousOn hu_cont).pow 2
  obtain ⟨t₁, ht1_mem, ht0_lt_t1, hEt1, hE_pos⟩ := exists_first_zero_in_Icc ht0_lt_T
    (hE_cont.mono (Icc_subset_Icc ht₀.1 hT_mem.2)) (fun _ _ ↦ sq_nonneg _)
    (sq_pos_of_pos (norm_pos_iff.mpr hu_t0_ne)) (by simp [E, huT])
  have hu₂'_val : ∀ t ∈ Ioo 0 T, (u₂' t).val = u' t := fun t ht ↦ by
    have h1 := b.hasDerivAt_val_of_hasDerivAt_hilbertScale eigval heig hc hlow (hu₂_deriv t ht)
    have h2 : HasDerivAt u (u₂' t).val t := h1.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ (hu₂_val s hs).symm)
    exact h2.unique (hu_deriv t ht)
  let r : ℝ := (t₀ + t₁) / 2
  have ht0_lt_r : t₀ < r := by dsimp only [r]; linarith
  have hr_lt_t1 : r < t₁ := by dsimp only [r]; linarith
  have hIco_sub : Ico r t₁ ⊆ Ioo 0 T := fun t ht ↦
    ⟨lt_of_le_of_lt ht₀.1 (lt_of_lt_of_le ht0_lt_r ht.1), lt_of_lt_of_le ht.2 ht1_mem.2⟩
  have hIoo_sub : Ioo t₀ t₁ ⊆ Ioo 0 T := fun t ht ↦
    ⟨lt_of_le_of_lt ht₀.1 ht.1, lt_of_lt_of_le ht.2 ht1_mem.2⟩
  let D : ℝ → ℝ := fun t ↦ ⟪b.scaleOp eigval heig (u₂ t), (u₂ t).val⟫
  let Λ : ℝ → ℝ := fun t ↦ D t / E t
  let Λ' : ℝ → ℝ := fun t ↦ (2 * ⟪b.scaleOp eigval heig (u₂ t) - Λ t • u t, u' t⟫) / E t
  have hΛ_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt Λ (Λ' t) t := fun t ht ↦ by
    have ht0T := hIoo_sub ht
    have hu_ne : u t ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp (hE_pos t ⟨ht.1.le, ht.2⟩))
    exact b.hasDerivAt_rayleighQuotient eigval heig hc hlow hu_ne
      (hu_deriv t ht0T) (hu₂_deriv t ht0T) (hu₂'_val t ht0T)
  have hΛ_nonneg : ∀ t ∈ Ioo t₀ t₁, 0 ≤ Λ t := fun t ht ↦ by
    have hD_nonneg : 0 ≤ D t := by
      dsimp only [D]
      rw [b.inner_scaleOp_self_eq_hilbertScaleNorm_sq eigval heig hc hlow]
      exact sq_nonneg _
    exact div_nonneg hD_nonneg (hE_pos t ⟨ht.1.le, ht.2⟩).le
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hk_cont).bddAbove
  let K₀ : ℝ := max K 0
  let γ : ℝ := (1 / 2) * K₀ ^ 2
  have hΛ_ineq : ∀ t ∈ Ioo t₀ t₁, Λ' t ≤ γ * Λ t := fun t ht ↦ by
    have ht0T := hIoo_sub ht
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht0T
    have hu_ne : u t ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp (hE_pos t ⟨ht.1.le, ht.2⟩))
    have hstep := b.rayleighQuotient_deriv_le eigval heig hc hlow hu_ne (hu₂_val t ht0T)
      (hineq t ht0T)
    have hkt_sq : (k t) ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ (hk_nonneg t ht_Icc)
      (le_trans (hK ⟨t, ht_Icc, rfl⟩) (le_max_left K 0)) 2
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkt_sq (by norm_num)) (hΛ_nonneg t ht))
  let M : ℝ := Real.exp (γ * (t₁ - r)) * Λ r
  have hr_Ioo : r ∈ Ioo t₀ t₁ := ⟨ht0_lt_r, hr_lt_t1⟩
  have hM_nonneg : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (hΛ_nonneg r hr_Ioo)
  have hΛ_bound : ∀ t ∈ Ico r t₁, Λ t ≤ M := fun t ht ↦ by
    have hsub : Icc r t ⊆ Ioo t₀ t₁ := fun s hs ↦
      ⟨lt_of_lt_of_le ht0_lt_r hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hgron := le_exp_mul_of_hasDerivAt_le ht.1
      (fun s hs ↦ hΛ_deriv s (hsub hs)) (fun s hs ↦ hΛ_ineq s (hsub hs))
    have hexp_le : Real.exp (γ * (t - r)) ≤ Real.exp (γ * (t₁ - r)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))
    exact hgron.trans (mul_le_mul_of_nonneg_right hexp_le (hΛ_nonneg r hr_Ioo))
  let C : ℝ := 2 * (K₀ * Real.sqrt M + M)
  have hC_nonneg : 0 ≤ C := by positivity
  have hEd : ∀ t ∈ Ico r t₁, HasDerivAt E (2 * ⟪u' t, u t⟫) t := fun t ht ↦ by
    have h1 := (hu_deriv t (hIco_sub ht)).inner ℝ (hu_deriv t (hIco_sub ht))
    have hfun : (fun s ↦ ⟪u s, u s⟫) = E := by ext s; exact real_inner_self_eq_norm_sq (u s)
    rw [hfun, real_inner_comm (u' t) (u t), ← two_mul] at h1
    exact h1
  have hlog_bound : ∀ t ∈ Ico r t₁, -((2 * ⟪u' t, u t⟫) / E t) ≤ C := fun t ht ↦ by
    have ht0T := hIco_sub ht
    have hEt_pos : 0 < E t := hE_pos t ⟨ht0_lt_r.le.trans ht.1, ht.2⟩
    set Au := b.scaleOp eigval heig (u₂ t)
    set f := u' t + Au
    have hD_eq : D t = (b.hilbertScaleNorm eigval (1 / 2) (u t)) ^ 2 := by
      dsimp only [D]; rw [← hu₂_val t ht0T]
      exact b.inner_scaleOp_self_eq_hilbertScaleNorm_sq eigval heig hc hlow (u₂ t)
    have hD_le : D t ≤ M * E t := by
      have h1 := mul_le_mul_of_nonneg_right (hΛ_bound t ht) hEt_pos.le
      rwa [div_mul_cancel₀ _ hEt_pos.ne'] at h1
    have hnorm_half_le : b.hilbertScaleNorm eigval (1 / 2) (u t) ≤ Real.sqrt M * ‖u t‖ := by
      have hsqrt : Real.sqrt (D t) ≤ Real.sqrt (M * E t) := Real.sqrt_le_sqrt hD_le
      rwa [hD_eq, Real.sqrt_sq (b.hilbertScaleNorm_nonneg eigval (1 / 2) (u t)),
        Real.sqrt_mul hM_nonneg, show E t = ‖u t‖ ^ 2 from rfl,
        Real.sqrt_sq (norm_nonneg (u t))] at hsqrt
    have hf_le : ‖f‖ ≤ K₀ * Real.sqrt M * ‖u t‖ := by
      calc
        ‖f‖ ≤ k t * b.hilbertScaleNorm eigval (1 / 2) (u t) := hineq t ht0T
        _ ≤ K₀ * (Real.sqrt M * ‖u t‖) := mul_le_mul
          (le_trans (hK ⟨t, Ioo_subset_Icc_self ht0T, rfl⟩) (le_max_left K 0))
          hnorm_half_le (b.hilbertScaleNorm_nonneg eigval (1 / 2) (u t)) (le_max_right K 0)
        _ = K₀ * Real.sqrt M * ‖u t‖ := by ring
    have hinner_fu : -⟪f, u t⟫ ≤ K₀ * Real.sqrt M * E t := by
      calc
        -⟪f, u t⟫ ≤ |⟪f, u t⟫| := neg_le_abs _
        _ ≤ ‖f‖ * ‖u t‖ := abs_real_inner_le_norm f (u t)
        _ ≤ (K₀ * Real.sqrt M * ‖u t‖) * ‖u t‖ :=
          mul_le_mul_of_nonneg_right hf_le (norm_nonneg (u t))
        _ = K₀ * Real.sqrt M * E t := by dsimp only [E]; ring
    have hu'_eq : u' t = f - Au := by dsimp only [f]; abel
    have hinner_u'u : -⟪u' t, u t⟫ ≤ (K₀ * Real.sqrt M + M) * E t := by
      rw [hu'_eq, inner_sub_left, neg_sub]
      have hAu_u : ⟪Au, u t⟫ = D t := by dsimp only [Au, D]; rw [hu₂_val t ht0T]
      linarith [hinner_fu, hAu_u, hD_le]
    have hdiv : -((2 * ⟪u' t, u t⟫) / E t) = (2 * (-⟪u' t, u t⟫)) / E t := by ring
    rw [hdiv]
    calc
      (2 * (-⟪u' t, u t⟫)) / E t ≤ (2 * ((K₀ * Real.sqrt M + M) * E t)) / E t :=
        div_le_div_of_nonneg_right (by linarith) hEt_pos.le
      _ = C := by dsimp only [C]; field_simp [hEt_pos.ne']
  have hE_lower : ∀ t ∈ Ico r t₁, Real.exp (Real.log (E r) - C * (t₁ - r)) ≤ E t := fun t ht ↦ by
    have hsub : Icc r t ⊆ Ico r t₁ := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hmv := exp_sub_le_of_neg_log_deriv_le ht.1
      (fun s hs ↦ hE_pos s ⟨ht0_lt_r.le.trans (hsub hs).1, (hsub hs).2⟩)
      (fun s hs ↦ hEd s (hsub hs)) (fun s hs ↦ hlog_bound s (hsub hs))
    have hexp := Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left (show t - r ≤ t₁ - r by linarith [ht.2]) hC_nonneg] :
      Real.log (E r) - C * (t₁ - r) ≤ Real.log (E r) - C * (t - r))
    exact hexp.trans hmv
  let seq : ℕ → ℝ := fun n ↦ t₁ - (t₁ - r) / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ico r t₁ := fun n ↦ by
    have hgap : 0 < t₁ - r := sub_pos.mpr hr_lt_t1
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · dsimp only [seq]; linarith [div_lt_self hgap hden]
    · dsimp only [seq]; linarith [show 0 < (t₁ - r) / ((n : ℝ) + 2) by positivity]
  have hseq_lim : Tendsto seq atTop (𝓝 t₁) := by
    simpa only [seq, sub_zero] using (tendsto_const_nhds (x := t₁)).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hseq_nhds : Tendsto seq atTop (𝓝[Icc t₀ T] t₁) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
      (Eventually.of_forall fun n ↦
        ⟨ht0_lt_r.le.trans (hseq_mem n).1, (hseq_mem n).2.le.trans ht1_mem.2⟩)
  have hE_lim := (hE_cont.mono (Icc_subset_Icc ht₀.1 hT_mem.2) t₁ ht1_mem).tendsto.comp hseq_nhds
  rw [hEt1] at hE_lim
  exact (Real.exp_pos _).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds hE_lim
      (Eventually.of_forall fun n ↦ hE_lower _ (hseq_mem n)))

/-- **Two-solution backward uniqueness corollary.** If two trajectories `u₁, u₂ : ℝ → H`
(with `ℍ^1`-lifts `v₁, v₂`) satisfy
`‖(u₁' t - u₂' t) + b.scaleOp eigval heig (v₁ t - v₂ t)‖ ≤`
`k t * b.hilbertScaleNorm eigval (1 / 2) (u₁ t - u₂ t)` on `(0, T)` and agree at the terminal
time `u₁ T = u₂ T`, then `u₁ t = u₂ t` for all `t ∈ [0, T]`. -/
theorem eq_of_hasDerivAt_add_hilbertScale_sub_le_of_terminal_eq (b : HilbertBasis ι ℝ H)
    (eigval : ι → ℝ) (heig : ∀ i, 0 < eigval i) {c T : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ eigval i) (hT : 0 < T)
    {u₁ u₂ u₁' u₂' : ℝ → H} {v₁ v₂ v₁' v₂' : ℝ → HilbertScale b eigval heig 1} {k : ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T)) (hu₂_cont : ContinuousOn u₂ (Icc 0 T))
    (hv₁_val : ∀ t ∈ Ioo 0 T, (v₁ t).val = u₁ t) (hv₂_val : ∀ t ∈ Ioo 0 T, (v₂ t).val = u₂ t)
    (hu₁_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u₁ (u₁' t) t)
    (hu₂_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u₂ (u₂' t) t)
    (hv₁_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v₁ (v₁' t) t)
    (hv₂_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v₂ (v₂' t) t)
    (hk_cont : ContinuousOn k (Icc 0 T))
    (hk_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (hineq : ∀ t ∈ Ioo 0 T,
      ‖(u₁' t - u₂' t) + b.scaleOp eigval heig (v₁ t - v₂ t)‖ ≤
        k t * b.hilbertScaleNorm eigval (1 / 2) (u₁ t - u₂ t))
    (huT : u₁ T = u₂ T) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t := by
  have hzero := b.eq_zero_of_hasDerivAt_add_hilbertScale_eq_zero eigval heig hc hlow hT
    (u := fun t ↦ u₁ t - u₂ t) (u' := fun t ↦ u₁' t - u₂' t)
    (u₂ := fun t ↦ v₁ t - v₂ t) (u₂' := fun t ↦ v₁' t - v₂' t) (hu₁_cont.sub hu₂_cont)
    (fun t ht ↦ by simp [hv₁_val t ht, hv₂_val t ht])
    (fun t ht ↦ (hu₁_deriv t ht).sub (hu₂_deriv t ht))
    (fun t ht ↦ (hv₁_deriv t ht).sub (hv₂_deriv t ht))
    hk_cont hk_nonneg hineq (sub_eq_zero.mpr huT)
  exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)

end BackwardUniqueness

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exponentially decaying eigenmode `t ↦ Real.exp (-eigval i₀ * t) • b i₀` in `H`, solving the
homogeneous abstract parabolic equation `u'(t) + A u(t) = 0`. -/
noncomputable def expDecayMode (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (i₀ : ι) (t : ℝ) : H :=
  Real.exp (-eigval i₀ * t) • b i₀

/-- Lift of `expDecayMode` to the operator domain `HilbertScale b eigval heig 1`. -/
noncomputable def expDecayModeScale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (i₀ : ι) (t : ℝ) : HilbertScale b eigval heig 1 :=
  ⟨expDecayMode b eigval i₀ t,
    b.memHilbertScale_smul eigval 1 _ (b.memHilbertScale_basis eigval 1 i₀)⟩

/-- Derivative of `expDecayMode` in `H`. -/
theorem hasDerivAt_expDecayMode (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (i₀ : ι) (t : ℝ) :
    HasDerivAt (expDecayMode b eigval i₀)
      ((-eigval i₀ * Real.exp (-eigval i₀ * t)) • b i₀) t :=
  ((HasDerivAt.scomp t (Real.hasDerivAt_exp (-eigval i₀ * t))
    ((hasDerivAt_id' t).const_mul (-eigval i₀))).congr_deriv (by simp [mul_comm])).smul_const _

/-- Derivative of `expDecayModeScale` in `HilbertScale b eigval heig 1`. -/
theorem hasDerivAt_expDecayModeScale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (i₀ : ι) (t : ℝ) :
    HasDerivAt (expDecayModeScale b eigval heig i₀)
      ((-eigval i₀ * Real.exp (-eigval i₀ * t)) •
        (⟨b i₀, b.memHilbertScale_basis eigval 1 i₀⟩ : HilbertScale b eigval heig 1)) t :=
  ((HasDerivAt.scomp t (Real.hasDerivAt_exp (-eigval i₀ * t))
    ((hasDerivAt_id' t).const_mul (-eigval i₀))).congr_deriv (by simp [mul_comm])).smul_const
    (⟨b i₀, b.memHilbertScale_basis eigval 1 i₀⟩ : HilbertScale b eigval heig 1)

/-- Non-vacuity witness: `expDecayMode` satisfies `u'(t) + b.scaleOp eigval heig (u₂ t) = 0`
identically for all `t : ℝ`. -/
theorem expDecayMode_evolution_eq_zero (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (i₀ : ι) (t : ℝ) :
    (-eigval i₀ * Real.exp (-eigval i₀ * t)) • b i₀ +
      b.scaleOp eigval heig (expDecayModeScale b eigval heig i₀ t) = 0 := by
  have hscale : expDecayModeScale b eigval heig i₀ t = Real.exp (-eigval i₀ * t) •
      (⟨b i₀, b.memHilbertScale_basis eigval 1 i₀⟩ : HilbertScale b eigval heig 1) := by ext; rfl
  rw [hscale, map_smul, scaleOp_basis, smul_smul, ← add_smul]
  convert zero_smul ℝ (b i₀) using 2; ring

/-- Non-vacuity witness: `expDecayMode` is everywhere nonzero (`expDecayMode b eigval i₀ t ≠ 0`),
showing that the hypotheses of `eq_zero_of_hasDerivAt_add_hilbertScale_eq_zero` without `u T = 0`
are satisfied by genuine nontrivial solutions. -/
theorem expDecayMode_ne_zero (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (i₀ : ι) (t : ℝ) :
    expDecayMode b eigval i₀ t ≠ 0 := by
  intro h0
  have hnorm := congrArg norm h0
  rw [expDecayMode, norm_smul, b.orthonormal.norm_eq_one i₀, mul_one, norm_zero,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hnorm
  exact (Real.exp_pos _).ne' hnorm

/-- Linearly vanishing mode `t ↦ (T - t) • b i₀` in `H`, vanishing at `t = T` while remaining
nonzero on `[0, T)`. -/
noncomputable def linearVanishingMode (b : HilbertBasis ι ℝ H) (i₀ : ι) (T t : ℝ) : H :=
  (T - t) • b i₀

/-- Lift of `linearVanishingMode` to the operator domain `HilbertScale b eigval heig 1`. -/
noncomputable def linearVanishingModeScale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (i₀ : ι) (T t : ℝ) : HilbertScale b eigval heig 1 :=
  ⟨linearVanishingMode b i₀ T t,
    b.memHilbertScale_smul eigval 1 _ (b.memHilbertScale_basis eigval 1 i₀)⟩

/-- Derivative of `linearVanishingMode` in `H`. -/
theorem hasDerivAt_linearVanishingMode (b : HilbertBasis ι ℝ H) (i₀ : ι) (T t : ℝ) :
    HasDerivAt (linearVanishingMode b i₀ T) ((-1 : ℝ) • b i₀) t :=
  (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).congr_deriv (zero_sub 1)).smul_const (b i₀)

/-- Derivative of `linearVanishingModeScale` in `HilbertScale b eigval heig 1`. -/
theorem hasDerivAt_linearVanishingModeScale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (i₀ : ι) (T t : ℝ) :
    HasDerivAt (linearVanishingModeScale b eigval heig i₀ T)
      ((-1 : ℝ) •
        (⟨b i₀, b.memHilbertScale_basis eigval 1 i₀⟩ : HilbertScale b eigval heig 1)) t :=
  (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).congr_deriv (zero_sub 1)).smul_const
    (⟨b i₀, b.memHilbertScale_basis eigval 1 i₀⟩ : HilbertScale b eigval heig 1)

/-- Sharpness witness: `linearVanishingMode b i₀ T` vanishes at the terminal time `t = T`. -/
theorem linearVanishingMode_terminal_eq_zero (b : HilbertBasis ι ℝ H) (i₀ : ι) (T : ℝ) :
    linearVanishingMode b i₀ T T = 0 := by simp [linearVanishingMode]

/-- Sharpness witness: for `T > 0`, `linearVanishingMode b i₀ T 0 ≠ 0`. -/
theorem linearVanishingMode_zero_ne_zero (b : HilbertBasis ι ℝ H) (i₀ : ι) {T : ℝ} (hT : 0 < T) :
    linearVanishingMode b i₀ T 0 ≠ 0 := by
  intro h0
  have hnorm := congrArg norm h0
  rw [linearVanishingMode, sub_zero, norm_smul, b.orthonormal.norm_eq_one i₀, mul_one, norm_zero,
    Real.norm_eq_abs, abs_of_pos hT] at hnorm
  exact hT.ne' hnorm

/-- Sharpness witness: without the differential inequality hypothesis, terminal vanishing
`u(T) = 0` does not force `u ≡ 0` on `[0, T]`; equivalently, for `T > 0` and uniformly positive
spectral weights, no continuous nonnegative `k` on `[0, T]` can bound the evolution residual of
`linearVanishingMode b i₀ T` by `k t * ‖u t‖_{ℍ^(1/2)}` on `(0, T)`. -/
theorem not_forall_linearVanishingMode_residual_le (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c T : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hT : 0 < T) (i₀ : ι) {k : ℝ → ℝ}
    (hk_cont : ContinuousOn k (Icc 0 T)) (hk_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ k t) :
    ¬ ∀ t ∈ Ioo 0 T,
      ‖(-1 : ℝ) • b i₀ +
          b.scaleOp eigval heig (linearVanishingModeScale b eigval heig i₀ T t)‖ ≤
        k t * b.hilbertScaleNorm eigval (1 / 2) (linearVanishingMode b i₀ T t) := by
  intro hall
  have hcont : ContinuousOn (linearVanishingMode b i₀ T) (Icc 0 T) :=
    ((continuousOn_const.sub continuousOn_id).smul continuousOn_const)
  have hzero := b.eq_zero_of_hasDerivAt_add_hilbertScale_eq_zero eigval heig hc hlow hT
    hcont (fun _ _ ↦ rfl)
    (fun t _ ↦ b.hasDerivAt_linearVanishingMode i₀ T t)
    (fun t _ ↦ b.hasDerivAt_linearVanishingModeScale eigval heig i₀ T t)
    hk_cont hk_nonneg hall (b.linearVanishingMode_terminal_eq_zero i₀ T)
  exact b.linearVanishingMode_zero_ne_zero i₀ hT (hzero 0 (left_mem_Icc.mpr hT.le))

end Witnesses

end HilbertBasis
