module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Virtual Element Bilinear Forms, Projected Convection Identities, and Global Assembly

Domain-agnostic algebraic and Hilbert-space foundations of the Virtual Element Method (VEM):
local consistent and variable-coefficient (perturbed) VEM bilinear forms, polynomial consistency,
bilinear Pythagoras decomposition, Cauchy–Schwarz for symmetric positive semidefinite bilinear
forms, local spectral equivalence (stability), skew-symmetric convection forms, orthogonal
projections and exact two-term and three-term projected convection error identities, global
cellwise assembly with Strang-type coercive error bounds, and concrete witnesses on
`EuclideanSpace ℝ (Fin 2)`.

All results are proved under standard Lean axioms.

## Main definitions

- Local VEM forms: `PaperLib.VirtualElement.vemBilin`,
  `PaperLib.VirtualElement.vemPerturbedBilin`.
- Skew-symmetric convection & projections: `PaperLib.VirtualElement.skewSymmBilin`,
  `PaperLib.VirtualElement.IsOrthProj`.
- Global cellwise assembly: `PaperLib.VirtualElement.assembleBilin`.
- Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`: `PaperLib.VirtualElement.coordZeroProj`,
  `PaperLib.VirtualElement.planeInnerBilin`, `PaperLib.VirtualElement.planeAxisOneStab`.

## Main results

- Local VEM forms & consistency: `PaperLib.VirtualElement.vemBilin_def`,
  `PaperLib.VirtualElement.vemBilin_apply`, `PaperLib.VirtualElement.vemBilin_symm`,
  `PaperLib.VirtualElement.vemBilin_self_nonneg`,
  `PaperLib.VirtualElement.vemBilin_eq_of_proj_eq_left`,
  `PaperLib.VirtualElement.vemBilin_eq_of_proj_eq_right`,
  `PaperLib.VirtualElement.vemBilin_poly_consistent`.
- Pythagoras, Cauchy–Schwarz & stability: `PaperLib.VirtualElement.bilin_eq_proj_add_sub`,
  `PaperLib.VirtualElement.bilin_self_eq_proj_add_sub`,
  `PaperLib.VirtualElement.abs_bilin_le_sqrt_mul_sqrt`,
  `PaperLib.VirtualElement.vemBilin_self_bounds`, `PaperLib.VirtualElement.abs_vemBilin_le_sqrt`,
  `PaperLib.VirtualElement.abs_vemBilin_le`.
- Variable-coefficient (perturbed) VEM forms: `PaperLib.VirtualElement.vemPerturbedBilin_def`,
  `PaperLib.VirtualElement.vemPerturbedBilin_apply`,
  `PaperLib.VirtualElement.vemPerturbedBilin_symm`,
  `PaperLib.VirtualElement.vemPerturbedBilin_self_nonneg`,
  `PaperLib.VirtualElement.vemPerturbedBilin_eq_of_proj_eq_left`,
  `PaperLib.VirtualElement.vemPerturbedBilin_eq_of_proj_eq_right`,
  `PaperLib.VirtualElement.vemPerturbedBilin_self_bounds`,
  `PaperLib.VirtualElement.vemPerturbedBilin_self_bounds_of_direct`,
  `PaperLib.VirtualElement.abs_vemPerturbedBilin_le`.
- Skew-symmetric convection & orthogonal projections:
  `PaperLib.VirtualElement.skewSymmBilin_def`, `PaperLib.VirtualElement.skewSymmBilin_apply`,
  `PaperLib.VirtualElement.skewSymmBilin_antisymm`, `PaperLib.VirtualElement.skewSymmBilin_self`,
  `PaperLib.VirtualElement.abs_skewSymmBilin_le_half_add`,
  `PaperLib.VirtualElement.abs_skewSymmBilin_le`,
  `PaperLib.VirtualElement.add_skewSymmBilin_self`, `PaperLib.VirtualElement.isOrthProj_def`,
  `PaperLib.VirtualElement.isOrthProj_iff`, `PaperLib.VirtualElement.IsOrthProj.inner_left`,
  `PaperLib.VirtualElement.IsOrthProj.idem`,
  `PaperLib.VirtualElement.IsOrthProj.inner_sub_proj_eq_zero`,
  `PaperLib.VirtualElement.IsOrthProj.inner_sub_proj_left_eq_zero`,
  `PaperLib.VirtualElement.IsOrthProj.norm_sq_eq_add`,
  `PaperLib.VirtualElement.IsOrthProj.norm_proj_le`,
  `PaperLib.VirtualElement.IsOrthProj.norm_sub_proj_le`,
  `PaperLib.VirtualElement.IsOrthProj.id_sub`,
  `PaperLib.VirtualElement.isOrthProj_starProjection`,
  `PaperLib.VirtualElement.inner_starProjection_sub_eq_zero_of_le`.
- Projected convection error identities:
  `PaperLib.VirtualElement.convection_proj_error_three_term`,
  `PaperLib.VirtualElement.convection_proj_error_two_term`,
  `PaperLib.VirtualElement.convection_proj_error_three_term_adjoint`,
  `PaperLib.VirtualElement.convection_proj_error_two_term_adjoint`,
  `PaperLib.VirtualElement.abs_convection_proj_error_three_term_le`,
  `PaperLib.VirtualElement.abs_convection_proj_error_two_term_le`.
- Global assembly & Strang-type error estimate: `PaperLib.VirtualElement.assembleBilin_def`,
  `PaperLib.VirtualElement.assembleBilin_apply`, `PaperLib.VirtualElement.assembleBilin_symm`,
  `PaperLib.VirtualElement.assembleBilin_self_nonneg`,
  `PaperLib.VirtualElement.sum_bilin_coercive`,
  `PaperLib.VirtualElement.assembleBilin_self_bounds`,
  `PaperLib.VirtualElement.abs_assembleBilin_le_sqrt`,
  `PaperLib.VirtualElement.abs_assembleBilin_le`,
  `PaperLib.VirtualElement.abs_assembleBilin_sub_le_poly_split`,
  `PaperLib.VirtualElement.strang_error_identity`,
  `PaperLib.VirtualElement.norm_sub_interp_le_strang_coercive`,
  `PaperLib.VirtualElement.norm_sub_le_strang_coercive`.
- Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `PaperLib.VirtualElement.coordZeroProj_def`, `PaperLib.VirtualElement.coordZeroProj_apply`,
  `PaperLib.VirtualElement.isOrthProj_coordZeroProj`,
  `PaperLib.VirtualElement.not_isOrthProj_shear`,
  `PaperLib.VirtualElement.planeInnerBilin_def`, `PaperLib.VirtualElement.planeInnerBilin_apply`,
  `PaperLib.VirtualElement.planeAxisOneStab_def`,
  `PaperLib.VirtualElement.planeAxisOneStab_apply`,
  `PaperLib.VirtualElement.vemBilin_coordZero_consistent`,
  `PaperLib.VirtualElement.vemBilin_coordZero_stable`,
  `PaperLib.VirtualElement.not_vemBilin_coordZero_stable_zero`.

## Implementation notes

- All abstract forms and projections are developed over universe-polymorphic real vector spaces
  and real semi-inner-product spaces, independent of concrete finite element mesh data.
- Definitional `*_def` lemmas remain untagged while fully applied `*_apply` evaluation identities
  carry `@[simp, grind =]`; `PaperLib.VirtualElement.isOrthProj_iff` carries `@[grind =]`
  without `@[simp]` so quantified equations are not inserted into the global `simp` set.
- The `EuclideanSpace ℝ (Fin 2)` constructions inhabit the standing hypotheses unconditionally
  and witness loss of coercivity when stabilization vanishes.

## References

- L. Beirão da Veiga, F. Brezzi, A. Cangiani, G. Manzini, L. D. Marini, and A. Russo,
  *Basic principles of virtual element methods*, Math. Models Methods Appl. Sci. (2013),
  `doi:10.1142/s0218202512500492`.
- B. Ahmad, A. Alsaedi, F. Brezzi, L. D. Marini, and A. Russo,
  *Equivalent projectors for virtual element methods*, Comput. Math. Appl. (2013),
  `doi:10.1016/j.camwa.2013.05.015`.
- L. Beirão da Veiga, F. Brezzi, L. D. Marini, and A. Russo,
  *The Hitchhiker's Guide to the Virtual Element Method*, Math. Models Methods Appl. Sci. (2014),
  `doi:10.1142/s021820251440003x`.
- S. C. Brenner and L. R. Scott,
  *The Mathematical Theory of Finite Element Methods*, Springer, 2007,
  `doi:10.1007/978-0-387-75934-0`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
-/

public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.VirtualElement

/-! ### 1. Local Virtual Element Bilinear Form, Consistency, and Stability -/

section LocalVEM

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **local Virtual Element bilinear form**
`a_h(u, v) = a(pi u, pi v) + S(u - pi u, v - pi u)` associated with a continuous-level bilinear
form `a`, a linear projector `pi : V →ₗ[ℝ] V`, and a local stabilization form `S`. -/
def vemBilin (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi : V →ₗ[ℝ] V) (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  a.compl₁₂ pi pi + S.compl₁₂ (LinearMap.id - pi) (LinearMap.id - pi)

/-- Definitional unfolding of `PaperLib.VirtualElement.vemBilin`. -/
theorem vemBilin_def (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi : V →ₗ[ℝ] V) (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    vemBilin a pi S = a.compl₁₂ pi pi + S.compl₁₂ (LinearMap.id - pi) (LinearMap.id - pi) := by
  rfl

/-- Evaluation of `PaperLib.VirtualElement.vemBilin` on vectors `u, v`. -/
@[simp, grind =]
theorem vemBilin_apply (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi : V →ₗ[ℝ] V) (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u v : V) :
    vemBilin a pi S u v = a (pi u) (pi v) + S (u - pi u) (v - pi v) := by
  rfl

/-- Symmetry of `PaperLib.VirtualElement.vemBilin` when both `a` and `S` are symmetric. -/
theorem vemBilin_symm {a S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (pi : V →ₗ[ℝ] V)
    (ha : ∀ x y : V, a x y = a y x) (hS : ∀ x y : V, S x y = S y x) (u v : V) :
    vemBilin a pi S u v = vemBilin a pi S v u := by
  rw [vemBilin_apply, vemBilin_apply, ha, hS]

/-- Positive semidefiniteness of `PaperLib.VirtualElement.vemBilin` when both `a` and `S` are
positive semidefinite. -/
theorem vemBilin_self_nonneg {a S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (pi : V →ₗ[ℝ] V)
    (ha : ∀ x : V, 0 ≤ a x x) (hS : ∀ x : V, 0 ≤ S x x) (u : V) :
    0 ≤ vemBilin a pi S u u :=
  add_nonneg (ha (pi u)) (hS (u - pi u))

/-- **Left consistency** of `PaperLib.VirtualElement.vemBilin`: if `pi q = q` and
`a q (pi v) = a q v`, then `PaperLib.VirtualElement.vemBilin a pi S q v = a q v`. -/
theorem vemBilin_eq_of_proj_eq_left (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi : V →ₗ[ℝ] V)
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {q v : V} (hq : pi q = q) (hproj : a q (pi v) = a q v) :
    vemBilin a pi S q v = a q v := by
  rw [vemBilin_apply, hq, sub_self, map_zero, LinearMap.zero_apply, add_zero, hproj]

/-- **Right consistency** of `PaperLib.VirtualElement.vemBilin`: if `pi q = q` and
`a (pi v) q = a v q`, then `PaperLib.VirtualElement.vemBilin a pi S v q = a v q`. -/
theorem vemBilin_eq_of_proj_eq_right (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi : V →ₗ[ℝ] V)
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {q v : V} (hq : pi q = q) (hproj : a (pi v) q = a v q) :
    vemBilin a pi S v q = a v q := by
  rw [vemBilin_apply, hq, sub_self, map_zero, add_zero, hproj]

/-- **Polynomial consistency** of `PaperLib.VirtualElement.vemBilin`: if `a` is symmetric, `pi` is
`a`-orthogonal (`a (pi x) (y - pi y) = 0`), and `pi q = q`, then
`PaperLib.VirtualElement.vemBilin a pi S` agrees with `a` whenever either argument is `q`. -/
theorem vemBilin_poly_consistent {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi : V →ₗ[ℝ] V}
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSymm : ∀ x y : V, a x y = a y x)
    (hOrth : ∀ x y : V, a (pi x) (y - pi y) = 0) {q : V} (hq : pi q = q) :
    (∀ v : V, vemBilin a pi S q v = a q v) ∧ (∀ v : V, vemBilin a pi S v q = a v q) := by
  have hleft (v : V) : a q (pi v) = a q v := by
    have h0 : a (pi q) (v - pi v) = 0 := hOrth q v
    rw [hq, map_sub] at h0
    linarith
  have hright (v : V) : a (pi v) q = a v q := by
    rw [hSymm (pi v) q, hSymm v q]
    exact hleft v
  exact ⟨fun v ↦ vemBilin_eq_of_proj_eq_left a pi S hq (hleft v),
    fun v ↦ vemBilin_eq_of_proj_eq_right a pi S hq (hright v)⟩

/-- **Full bilinear Pythagoras decomposition** for a symmetric bilinear form `a` and an
`a`-orthogonal linear projector `pi`: `a u v = a (pi u) (pi v) + a (u - pi u) (v - pi v)`. -/
theorem bilin_eq_proj_add_sub {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi : V →ₗ[ℝ] V}
    (hSymm : ∀ x y : V, a x y = a y x) (hOrth : ∀ x y : V, a (pi x) (y - pi y) = 0) (u v : V) :
    a u v = a (pi u) (pi v) + a (u - pi u) (v - pi v) := by
  have h1 : a (pi u) (v - pi v) = 0 := hOrth u v
  have h2 : a (u - pi u) (pi v) = 0 := by
    rw [hSymm]
    exact hOrth v u
  nth_rw 1 [show u = pi u + (u - pi u) by simp, show v = pi v + (v - pi v) by simp]
  simp only [map_add, LinearMap.add_apply, h1, h2]
  ring

/-- **Diagonal Pythagoras decomposition** for a symmetric bilinear form `a` and an `a`-orthogonal
linear projector `pi`: `a v v = a (pi v) (pi v) + a (v - pi v) (v - pi v)`. -/
theorem bilin_self_eq_proj_add_sub {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi : V →ₗ[ℝ] V}
    (hSymm : ∀ x y : V, a x y = a y x) (hOrth : ∀ x y : V, a (pi x) (y - pi y) = 0) (v : V) :
    a v v = a (pi v) (pi v) + a (v - pi v) (v - pi v) :=
  bilin_eq_proj_add_sub hSymm hOrth v v

private lemma sq_bilin_le_mul_self {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hSymm : ∀ x y : V, B x y = B y x) (hNonneg : ∀ x : V, 0 ≤ B x x) (u v : V) :
    (B u v) ^ 2 ≤ B u u * B v v := by
  have hquad (t : ℝ) : 0 ≤ B v v * t ^ 2 + 2 * B u v * t + B u u := by
    have h0 := hNonneg (u + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    rw [hSymm v u] at h0
    linarith
  rcases eq_or_lt_of_le (hNonneg v) with hv0 | hvpos
  · have huv0 : B u v = 0 := by
      by_contra hne
      have hc := hquad (-(B u u + 1) / (2 * B u v))
      rw [← hv0, zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)] at hc
      linarith
    rw [huv0, ← hv0]
    simp
  · have ht := hquad (-(B u v) / B v v)
    rw [show B v v * (-(B u v) / B v v) ^ 2 + 2 * B u v * (-(B u v) / B v v) + B u u =
        (B u u * B v v - (B u v) ^ 2) / B v v by field_simp [hvpos.ne']; ring,
      div_nonneg_iff] at ht
    rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Cauchy–Schwarz inequality for symmetric positive semidefinite bilinear forms**:
`|B u v| ≤ √(B u u) * √(B v v)`. -/
theorem abs_bilin_le_sqrt_mul_sqrt {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hSymm : ∀ x y : V, B x y = B y x) (hNonneg : ∀ x : V, 0 ≤ B x x) (u v : V) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  have hsq := sq_bilin_le_mul_self hSymm hNonneg u v
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
    Real.sq_sqrt (hNonneg u), Real.sq_sqrt (hNonneg v)]
  exact hsq

/-- **Local VEM spectral equivalence (stability theorem)**: if `a` is symmetric positive
semidefinite, `pi` is idempotent and `a`-orthogonal, and `S` is spectrally equivalent to `a` on
`ker pi` with constants `(c₀, c₁)`, then for every `v : V`,
`min 1 c₀ * a v v ≤ PaperLib.VirtualElement.vemBilin a pi S v v ≤ max 1 c₁ * a v v`. -/
theorem vemBilin_self_bounds {a S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi : V →ₗ[ℝ] V} {c₀ c₁ : ℝ}
    (hSymm : ∀ x y : V, a x y = a y x) (hNonneg : ∀ x : V, 0 ≤ a x x)
    (hOrth : ∀ x y : V, a (pi x) (y - pi y) = 0) (hIdem : ∀ x : V, pi (pi x) = pi x)
    (hStab : ∀ w : V, pi w = 0 → c₀ * a w w ≤ S w w ∧ S w w ≤ c₁ * a w w) (v : V) :
    min 1 c₀ * a v v ≤ vemBilin a pi S v v ∧ vemBilin a pi S v v ≤ max 1 c₁ * a v v := by
  have hker : pi (v - pi v) = 0 := by rw [map_sub, hIdem v, sub_self]
  obtain ⟨hSlo, hShi⟩ := hStab (v - pi v) hker
  have hpyth : a v v = a (pi v) (pi v) + a (v - pi v) (v - pi v) :=
    bilin_self_eq_proj_add_sub hSymm hOrth v
  have hap : 0 ≤ a (pi v) (pi v) := hNonneg (pi v)
  have has : 0 ≤ a (v - pi v) (v - pi v) := hNonneg (v - pi v)
  rw [vemBilin_apply, hpyth, mul_add, mul_add]
  constructor
  · exact add_le_add
      (by nlinarith [min_le_left (1 : ℝ) c₀])
      ((mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) c₀) has).trans hSlo)
  · exact add_le_add
      (by nlinarith [le_max_left (1 : ℝ) c₁])
      (hShi.trans (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) c₁) has))

/-- **Cauchy–Schwarz inequality for `PaperLib.VirtualElement.vemBilin`** when `a` and `S` are
symmetric positive semidefinite. -/
theorem abs_vemBilin_le_sqrt {a S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (pi : V →ₗ[ℝ] V)
    (haSymm : ∀ x y : V, a x y = a y x) (haNonneg : ∀ x : V, 0 ≤ a x x)
    (hSSymm : ∀ x y : V, S x y = S y x) (hSNonneg : ∀ x : V, 0 ≤ S x x) (u v : V) :
    |vemBilin a pi S u v| ≤
      Real.sqrt (vemBilin a pi S u u) * Real.sqrt (vemBilin a pi S v v) :=
  abs_bilin_le_sqrt_mul_sqrt (vemBilin_symm pi haSymm hSSymm)
    (vemBilin_self_nonneg pi haNonneg hSNonneg) u v

/-- **Continuity transfer for `PaperLib.VirtualElement.vemBilin`**: from kernel upper stability
`S w w ≤ c₁ * a w w` on `ker pi` and symmetry/PSD of `a, S`, deduce
`|PaperLib.VirtualElement.vemBilin a pi S u v| ≤ max 1 c₁ * √(a u u) * √(a v v)`. -/
theorem abs_vemBilin_le {a S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi : V →ₗ[ℝ] V} {c₁ : ℝ}
    (haSymm : ∀ x y : V, a x y = a y x) (haNonneg : ∀ x : V, 0 ≤ a x x)
    (hSSymm : ∀ x y : V, S x y = S y x) (hSNonneg : ∀ x : V, 0 ≤ S x x)
    (hOrth : ∀ x y : V, a (pi x) (y - pi y) = 0) (hIdem : ∀ x : V, pi (pi x) = pi x)
    (hStabHi : ∀ w : V, pi w = 0 → S w w ≤ c₁ * a w w) (u v : V) :
    |vemBilin a pi S u v| ≤ max 1 c₁ * Real.sqrt (a u u) * Real.sqrt (a v v) := by
  have hmax : 0 ≤ max (1 : ℝ) c₁ := le_trans zero_le_one (le_max_left _ _)
  have hbd (x : V) : Real.sqrt (vemBilin a pi S x x) ≤
      Real.sqrt (max 1 c₁) * Real.sqrt (a x x) := by
    rw [← Real.sqrt_mul hmax]
    refine Real.sqrt_le_sqrt ?_
    exact (vemBilin_self_bounds (c₀ := 0) haSymm haNonneg hOrth hIdem
      (fun w hw ↦ ⟨by rw [zero_mul]; exact hSNonneg w, hStabHi w hw⟩) x).2
  calc
    |vemBilin a pi S u v|
      ≤ Real.sqrt (vemBilin a pi S u u) * Real.sqrt (vemBilin a pi S v v) :=
        abs_vemBilin_le_sqrt pi haSymm haNonneg hSSymm hSNonneg u v
    _ ≤ (Real.sqrt (max 1 c₁) * Real.sqrt (a u u)) *
          (Real.sqrt (max 1 c₁) * Real.sqrt (a v v)) :=
        mul_le_mul (hbd u) (hbd v) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (Real.sqrt (max 1 c₁) * Real.sqrt (max 1 c₁)) *
          Real.sqrt (a u u) * Real.sqrt (a v v) := by ring
    _ = max 1 c₁ * Real.sqrt (a u u) * Real.sqrt (a v v) := by
        rw [Real.mul_self_sqrt hmax]

/-! ### 2. Non-Consistent / Variable-Coefficient Local VEM Bilinear Form -/

/-- A **variable-coefficient (perturbed) local VEM bilinear form**
`m_h(u, v) + S(u - pi_s u, v - pi_s v)` where the leading term `m_h` need not be consistent with
a single constant-coefficient form on the range of `pi_s`. -/
def vemPerturbedBilin (m_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi_s : V →ₗ[ℝ] V) (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  m_h + S.compl₁₂ (LinearMap.id - pi_s) (LinearMap.id - pi_s)

/-- Definitional unfolding of `PaperLib.VirtualElement.vemPerturbedBilin`. -/
theorem vemPerturbedBilin_def (m_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi_s : V →ₗ[ℝ] V)
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    vemPerturbedBilin m_h pi_s S = m_h + S.compl₁₂ (LinearMap.id - pi_s) (LinearMap.id - pi_s) := by
  rfl

/-- Evaluation of `PaperLib.VirtualElement.vemPerturbedBilin` on vectors `u, v`. -/
@[simp, grind =]
theorem vemPerturbedBilin_apply (m_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi_s : V →ₗ[ℝ] V)
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    vemPerturbedBilin m_h pi_s S u v = m_h u v + S (u - pi_s u) (v - pi_s v) := by
  rfl

/-- Symmetry of `PaperLib.VirtualElement.vemPerturbedBilin` when `m_h` and `S` are symmetric. -/
theorem vemPerturbedBilin_symm {m_h S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (pi_s : V →ₗ[ℝ] V)
    (hm : ∀ x y : V, m_h x y = m_h y x) (hS : ∀ x y : V, S x y = S y x) (u v : V) :
    vemPerturbedBilin m_h pi_s S u v = vemPerturbedBilin m_h pi_s S v u := by
  rw [vemPerturbedBilin_apply, vemPerturbedBilin_apply, hm, hS]

/-- Positive semidefiniteness of `PaperLib.VirtualElement.vemPerturbedBilin` when `m_h` and `S` are
positive semidefinite. -/
theorem vemPerturbedBilin_self_nonneg {m_h S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (pi_s : V →ₗ[ℝ] V)
    (hm : ∀ x : V, 0 ≤ m_h x x) (hS : ∀ x : V, 0 ≤ S x x) (u : V) :
    0 ≤ vemPerturbedBilin m_h pi_s S u u :=
  add_nonneg (hm u) (hS (u - pi_s u))

/-- When `pi_s q = q`, the stabilization term vanishes on the left of
`PaperLib.VirtualElement.vemPerturbedBilin`. -/
theorem vemPerturbedBilin_eq_of_proj_eq_left (m_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi_s : V →ₗ[ℝ] V)
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {q : V} (hq : pi_s q = q) (v : V) :
    vemPerturbedBilin m_h pi_s S q v = m_h q v := by
  rw [vemPerturbedBilin_apply, hq, sub_self, map_zero, LinearMap.zero_apply, add_zero]

/-- When `pi_s q = q`, the stabilization term vanishes on the right of
`PaperLib.VirtualElement.vemPerturbedBilin`. -/
theorem vemPerturbedBilin_eq_of_proj_eq_right (m_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (pi_s : V →ₗ[ℝ] V)
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V) {q : V} (hq : pi_s q = q) :
    vemPerturbedBilin m_h pi_s S v q = m_h v q := by
  rw [vemPerturbedBilin_apply, hq, sub_self, map_zero, add_zero]

/-- **Variable-coefficient VEM stability bounds (projected-comparison form)**: if a reference
symmetric PSD form `m` has `pi_s` idempotent and `m`-orthogonal, `m_h` is equivalent to `m` on
projected components with constants `(c_m0, c_m1)`, and `S` is equivalent to `m` on `ker pi_s`
with constants `(c_s0, c_s1)`, then `min c_m0 c_s0 * m v v ≤`
`PaperLib.VirtualElement.vemPerturbedBilin m_h pi_s S v v ≤ max c_m1 c_s1 * m v v`. -/
theorem vemPerturbedBilin_self_bounds {m m_h S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi_s : V →ₗ[ℝ] V}
    {c_m0 c_m1 c_s0 c_s1 : ℝ}
    (hmSymm : ∀ x y : V, m x y = m y x) (hmNonneg : ∀ x : V, 0 ≤ m x x)
    (hOrth : ∀ x y : V, m (pi_s x) (y - pi_s y) = 0) (hIdem : ∀ x : V, pi_s (pi_s x) = pi_s x)
    (hmh : ∀ x : V,
      c_m0 * m (pi_s x) (pi_s x) ≤ m_h x x ∧ m_h x x ≤ c_m1 * m (pi_s x) (pi_s x))
    (hStab : ∀ w : V, pi_s w = 0 → c_s0 * m w w ≤ S w w ∧ S w w ≤ c_s1 * m w w) (v : V) :
    min c_m0 c_s0 * m v v ≤ vemPerturbedBilin m_h pi_s S v v ∧
      vemPerturbedBilin m_h pi_s S v v ≤ max c_m1 c_s1 * m v v := by
  have hker : pi_s (v - pi_s v) = 0 := by rw [map_sub, hIdem v, sub_self]
  obtain ⟨hmlo, hmhi⟩ := hmh v
  obtain ⟨hslo, hshi⟩ := hStab (v - pi_s v) hker
  have hpyth : m v v = m (pi_s v) (pi_s v) + m (v - pi_s v) (v - pi_s v) :=
    bilin_self_eq_proj_add_sub hmSymm hOrth v
  have hmp : 0 ≤ m (pi_s v) (pi_s v) := hmNonneg (pi_s v)
  have hms : 0 ≤ m (v - pi_s v) (v - pi_s v) := hmNonneg (v - pi_s v)
  rw [vemPerturbedBilin_apply, hpyth, mul_add, mul_add]
  constructor
  · exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left c_m0 c_s0) hmp).trans hmlo)
      ((mul_le_mul_of_nonneg_right (min_le_right c_m0 c_s0) hms).trans hslo)
  · exact add_le_add
      (hmhi.trans (mul_le_mul_of_nonneg_right (le_max_left c_m1 c_s1) hmp))
      (hshi.trans (mul_le_mul_of_nonneg_right (le_max_right c_m1 c_s1) hms))

/-- **Variable-coefficient VEM stability bounds (direct-comparison form)**: if `m_h v v` is
directly bounded between `c_m0 * m v v` and `c_m1 * m v v`, and
`0 ≤ S (v - pi_s v) (v - pi_s v) ≤ c_s1 * m v v`, then `c_m0 * m v v ≤`
`PaperLib.VirtualElement.vemPerturbedBilin m_h pi_s S v v ≤ (c_m1 + c_s1) * m v v`. -/
theorem vemPerturbedBilin_self_bounds_of_direct {m m_h S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi_s : V →ₗ[ℝ] V}
    {c_m0 c_m1 c_s1 : ℝ} {v : V}
    (hmh : c_m0 * m v v ≤ m_h v v ∧ m_h v v ≤ c_m1 * m v v)
    (hSlo : 0 ≤ S (v - pi_s v) (v - pi_s v))
    (hShi : S (v - pi_s v) (v - pi_s v) ≤ c_s1 * m v v) :
    c_m0 * m v v ≤ vemPerturbedBilin m_h pi_s S v v ∧
      vemPerturbedBilin m_h pi_s S v v ≤ (c_m1 + c_s1) * m v v := by
  rw [vemPerturbedBilin_apply]
  exact ⟨by linarith [hmh.1], by linarith [hmh.2]⟩

/-- **Continuity transfer for `PaperLib.VirtualElement.vemPerturbedBilin`**: if `m_h` and `S` are
symmetric PSD and `PaperLib.VirtualElement.vemPerturbedBilin m_h pi_s S x x ≤ C * m x x` for all
`x` with `0 ≤ C`, then
`|PaperLib.VirtualElement.vemPerturbedBilin m_h pi_s S u v| ≤ C * √(m u u) * √(m v v)`. -/
theorem abs_vemPerturbedBilin_le {m m_h S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {pi_s : V →ₗ[ℝ] V} {C : ℝ}
    (hmhSymm : ∀ x y : V, m_h x y = m_h y x) (hmhNonneg : ∀ x : V, 0 ≤ m_h x x)
    (hSSymm : ∀ x y : V, S x y = S y x) (hSNonneg : ∀ x : V, 0 ≤ S x x)
    (hC : 0 ≤ C) (hUpper : ∀ x : V, vemPerturbedBilin m_h pi_s S x x ≤ C * m x x) (u v : V) :
    |vemPerturbedBilin m_h pi_s S u v| ≤ C * Real.sqrt (m u u) * Real.sqrt (m v v) := by
  have hbd (x : V) : Real.sqrt (vemPerturbedBilin m_h pi_s S x x) ≤
      Real.sqrt C * Real.sqrt (m x x) := by
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (hUpper x)
  calc
    |vemPerturbedBilin m_h pi_s S u v|
      ≤ Real.sqrt (vemPerturbedBilin m_h pi_s S u u) *
          Real.sqrt (vemPerturbedBilin m_h pi_s S v v) :=
        abs_bilin_le_sqrt_mul_sqrt (vemPerturbedBilin_symm pi_s hmhSymm hSSymm)
          (vemPerturbedBilin_self_nonneg pi_s hmhNonneg hSNonneg) u v
    _ ≤ (Real.sqrt C * Real.sqrt (m u u)) * (Real.sqrt C * Real.sqrt (m v v)) :=
        mul_le_mul (hbd u) (hbd v) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (Real.sqrt C * Real.sqrt C) * Real.sqrt (m u u) * Real.sqrt (m v v) := by ring
    _ = C * Real.sqrt (m u u) * Real.sqrt (m v v) := by rw [Real.mul_self_sqrt hC]

end LocalVEM

/-! ### 3. Skew-Symmetric Convection and Exact Projected Convection Error Identities -/

section SkewSymmBilin

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **skew-symmetric part** of a bilinear form `bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`, defined by
`(u, v) ↦ (1 / 2) * (bTilde u v - bTilde v u)`. -/
def skewSymmBilin (bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (bTilde - bTilde.flip)

/-- Definitional unfolding of `PaperLib.VirtualElement.skewSymmBilin`. -/
theorem skewSymmBilin_def (bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    skewSymmBilin bTilde = (1 / 2 : ℝ) • (bTilde - bTilde.flip) := by
  rfl

/-- Evaluation of `PaperLib.VirtualElement.skewSymmBilin` on vectors `u, v`. -/
@[simp, grind =]
theorem skewSymmBilin_apply (bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    skewSymmBilin bTilde u v = (1 / 2 : ℝ) * (bTilde u v - bTilde v u) := by
  rfl

/-- Antisymmetry of `PaperLib.VirtualElement.skewSymmBilin`. -/
theorem skewSymmBilin_antisymm (bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    skewSymmBilin bTilde u v = -skewSymmBilin bTilde v u := by
  rw [skewSymmBilin_apply, skewSymmBilin_apply]
  ring

/-- Diagonal vanishing of `PaperLib.VirtualElement.skewSymmBilin`:
`PaperLib.VirtualElement.skewSymmBilin bTilde u u = 0`. -/
theorem skewSymmBilin_self (bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    skewSymmBilin bTilde u u = 0 := by
  rw [skewSymmBilin_apply, sub_self, mul_zero]

/-- Pointwise bound on `PaperLib.VirtualElement.skewSymmBilin` in terms of `|bTilde u v|` and
`|bTilde v u|`. -/
theorem abs_skewSymmBilin_le_half_add (bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    |skewSymmBilin bTilde u v| ≤ (1 / 2 : ℝ) * (|bTilde u v| + |bTilde v u|) := by
  rw [skewSymmBilin_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)

/-- Continuity transfer for `PaperLib.VirtualElement.skewSymmBilin`: if
`|bTilde x y| ≤ M * n x * n y` for all `x, y`, then
`|PaperLib.VirtualElement.skewSymmBilin bTilde u v| ≤ M * n u * n v`. -/
theorem abs_skewSymmBilin_le {bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n : V → ℝ} {M : ℝ}
    (hbdd : ∀ x y : V, |bTilde x y| ≤ M * n x * n y) (u v : V) :
    |skewSymmBilin bTilde u v| ≤ M * n u * n v := by
  have h1 := abs_skewSymmBilin_le_half_add bTilde u v
  have h2 := hbdd u v
  have h3 := hbdd v u
  linarith

/-- Adding `PaperLib.VirtualElement.skewSymmBilin bTilde` preserves the diagonal values of any
bilinear form `a`. -/
theorem add_skewSymmBilin_self (a bTilde : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    (a + skewSymmBilin bTilde) u u = a u u := by
  simp

end SkewSymmBilin

section OrthProj

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Predicate asserting that a continuous linear operator `P : H →L[ℝ] H` on a real inner product
space is an **orthogonal projection**: symmetric (`⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ`) and idempotent
(`P (P x) = P x`). -/
def IsOrthProj (P : H →L[ℝ] H) : Prop :=
  (∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) ∧ (∀ x : H, P (P x) = P x)

/-- Definitional unfolding of `PaperLib.VirtualElement.IsOrthProj`. -/
theorem isOrthProj_def (P : H →L[ℝ] H) :
    IsOrthProj P = ((∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) ∧ (∀ x : H, P (P x) = P x)) := by
  rfl

/-- Biconditional characterization of `PaperLib.VirtualElement.IsOrthProj`. -/
@[grind =]
theorem isOrthProj_iff {P : H →L[ℝ] H} :
    IsOrthProj P ↔ (∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) ∧ (∀ x : H, P (P x) = P x) := by
  rfl

namespace IsOrthProj

variable {P : H →L[ℝ] H}

/-- Symmetry `⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ` of an orthogonal projection. -/
theorem inner_left (hP : IsOrthProj P) (x y : H) : ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ :=
  hP.1 x y

/-- Idempotence `P (P x) = P x` of an orthogonal projection. -/
theorem idem (hP : IsOrthProj P) (x : H) : P (P x) = P x :=
  hP.2 x

/-- Orthogonality of range and residual: `⟪P x, y - P y⟫_ℝ = 0`. -/
theorem inner_sub_proj_eq_zero (hP : IsOrthProj P) (x y : H) : ⟪P x, y - P y⟫_ℝ = 0 := by
  have h : ⟪P x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by
    rw [← hP.1 (P x) y, hP.2 x]
  rw [inner_sub_right, h, sub_self]

/-- Orthogonality of residual and range: `⟪x - P x, P y⟫_ℝ = 0`. -/
theorem inner_sub_proj_left_eq_zero (hP : IsOrthProj P) (x y : H) : ⟪x - P x, P y⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact hP.inner_sub_proj_eq_zero y x

/-- Pythagorean norm-squared identity `‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2`. -/
theorem norm_sq_eq_add (hP : IsOrthProj P) (x : H) : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have h0 : ⟪P x, x - P x⟫_ℝ = 0 := hP.inner_sub_proj_eq_zero x x
  have hx : x = P x + (x - P x) := by simp
  nth_rw 1 [hx]
  rw [norm_add_sq_real, h0]
  ring

/-- Contraction bound `‖P x‖ ≤ ‖x‖` for an orthogonal projection. -/
theorem norm_proj_le (hP : IsOrthProj P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [hP.norm_sq_eq_add x, sq_nonneg ‖x - P x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Residual contraction bound `‖x - P x‖ ≤ ‖x‖` for an orthogonal projection. -/
theorem norm_sub_proj_le (hP : IsOrthProj P) (x : H) : ‖x - P x‖ ≤ ‖x‖ := by
  have hsq : ‖x - P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [hP.norm_sq_eq_add x, sq_nonneg ‖P x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The complementary projection `id - P` is also an orthogonal projection. -/
theorem id_sub (hP : IsOrthProj P) : IsOrthProj (ContinuousLinearMap.id ℝ H - P) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right, hP.1 x y]
  · simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hP.2 x]
    abel

end IsOrthProj

/-- Bridge from Mathlib's `Submodule.starProjection`: every subspace orthogonal projection
satisfies `PaperLib.VirtualElement.IsOrthProj`. -/
theorem isOrthProj_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
    IsOrthProj U.starProjection := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ⟪U.starProjection x, y - U.starProjection y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact U.starProjection_inner_eq_zero y (U.starProjection x) (U.starProjection_apply_mem x)
    have h2 : ⟪x - U.starProjection x, U.starProjection y⟫_ℝ = 0 :=
      U.starProjection_inner_eq_zero x (U.starProjection y) (U.starProjection_apply_mem y)
    rw [inner_sub_right] at h1
    rw [inner_sub_left] at h2
    linarith
  · exact Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)

/-- Nested-range orthogonality for subspace projections: if `U₃ ≤ U₂`, then
`⟪U₃.starProjection x, y - U₂.starProjection y⟫_ℝ = 0`. -/
theorem inner_starProjection_sub_eq_zero_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U₂ U₃ : Submodule ℝ E} [U₂.HasOrthogonalProjection]
    [U₃.HasOrthogonalProjection] (hU : U₃ ≤ U₂) (x y : E) :
    ⟪U₃.starProjection x, y - U₂.starProjection y⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact U₂.starProjection_inner_eq_zero y (U₃.starProjection x)
    (hU (U₃.starProjection_apply_mem x))

end OrthProj

section ConvectionError

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Exact 3-term projected convection error identity**: if `B_adj` is the inner-product adjoint
of `B_op`, `P₁` satisfies `PaperLib.VirtualElement.IsOrthProj`, and `range P₃ ⊥ range (I - P₂)`
on `H₂`, then
`⟪B_op M, v⟫_ℝ - ⟪B_op (P₁ M), P₂ v⟫_ℝ = ⟪M - P₁ M, B_adj v - P₁ (B_adj v)⟫_ℝ +`
`⟪B_op (P₁ M - M), v - P₂ v⟫_ℝ + ⟪B_op M - P₃ (B_op M), v - P₂ v⟫_ℝ`. -/
theorem convection_proj_error_three_term (B_op : H₁ →L[ℝ] H₂) (B_adj : H₂ →L[ℝ] H₁)
    (hAdj : ∀ M : H₁, ∀ v : H₂, ⟪B_op M, v⟫_ℝ = ⟪M, B_adj v⟫_ℝ)
    {P₁ : H₁ →L[ℝ] H₁} (hP₁ : IsOrthProj P₁)
    (P₂ P₃ : H₂ →L[ℝ] H₂) (hNested : ∀ x y : H₂, ⟪P₃ x, y - P₂ y⟫_ℝ = 0)
    (M : H₁) (v : H₂) :
    ⟪B_op M, v⟫_ℝ - ⟪B_op (P₁ M), P₂ v⟫_ℝ =
      ⟪M - P₁ M, B_adj v - P₁ (B_adj v)⟫_ℝ +
        ⟪B_op (P₁ M - M), v - P₂ v⟫_ℝ +
        ⟪B_op M - P₃ (B_op M), v - P₂ v⟫_ℝ := by
  have h1 : ⟪M - P₁ M, B_adj v - P₁ (B_adj v)⟫_ℝ = ⟪B_op M, v⟫_ℝ - ⟪B_op (P₁ M), v⟫_ℝ := by
    rw [inner_sub_right, hP₁.inner_sub_proj_left_eq_zero M (B_adj v), sub_zero,
      inner_sub_left, ← hAdj M v, ← hAdj (P₁ M) v]
  have h2 : ⟪B_op (P₁ M - M), v - P₂ v⟫_ℝ =
      ⟪B_op (P₁ M), v⟫_ℝ - ⟪B_op (P₁ M), P₂ v⟫_ℝ - ⟪B_op M, v - P₂ v⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right (B_op (P₁ M))]
  have h3 : ⟪B_op M - P₃ (B_op M), v - P₂ v⟫_ℝ = ⟪B_op M, v - P₂ v⟫_ℝ := by
    rw [inner_sub_left, hNested (B_op M) v, sub_zero]
  rw [h1, h2, h3]
  ring

/-- **Exact 2-term projected convection error identity**: if `B_adj` is the inner-product adjoint
of `B_op` and `P₁` satisfies `PaperLib.VirtualElement.IsOrthProj`, then
`⟪B_op (P₁ M), P₂ v⟫_ℝ - ⟪B_op M, v⟫_ℝ = ⟪B_op (P₁ M), P₂ v - v⟫_ℝ -`
`⟪P₁ M - M, P₁ (B_adj v) - B_adj v⟫_ℝ`. -/
theorem convection_proj_error_two_term (B_op : H₁ →L[ℝ] H₂) (B_adj : H₂ →L[ℝ] H₁)
    (hAdj : ∀ M : H₁, ∀ v : H₂, ⟪B_op M, v⟫_ℝ = ⟪M, B_adj v⟫_ℝ)
    {P₁ : H₁ →L[ℝ] H₁} (hP₁ : IsOrthProj P₁) (P₂ : H₂ →L[ℝ] H₂) (M : H₁) (v : H₂) :
    ⟪B_op (P₁ M), P₂ v⟫_ℝ - ⟪B_op M, v⟫_ℝ =
      ⟪B_op (P₁ M), P₂ v - v⟫_ℝ - ⟪P₁ M - M, P₁ (B_adj v) - B_adj v⟫_ℝ := by
  have h0 : ⟪P₁ M - M, P₁ (B_adj v)⟫_ℝ = 0 := by
    rw [← neg_sub M, inner_neg_left, hP₁.inner_sub_proj_left_eq_zero M (B_adj v), neg_zero]
  have h1 : ⟪P₁ M - M, P₁ (B_adj v) - B_adj v⟫_ℝ = ⟪B_op M, v⟫_ℝ - ⟪B_op (P₁ M), v⟫_ℝ := by
    rw [inner_sub_right, h0, zero_sub, inner_sub_left, ← hAdj (P₁ M) v, ← hAdj M v]
    ring
  rw [inner_sub_right (B_op (P₁ M)), h1]
  ring

/-- **Cauchy–Schwarz upper bound for the 3-term projected convection error**. -/
theorem abs_convection_proj_error_three_term_le (B_op : H₁ →L[ℝ] H₂) (B_adj : H₂ →L[ℝ] H₁)
    (hAdj : ∀ M : H₁, ∀ v : H₂, ⟪B_op M, v⟫_ℝ = ⟪M, B_adj v⟫_ℝ)
    {P₁ : H₁ →L[ℝ] H₁} (hP₁ : IsOrthProj P₁)
    (P₂ P₃ : H₂ →L[ℝ] H₂) (hNested : ∀ x y : H₂, ⟪P₃ x, y - P₂ y⟫_ℝ = 0)
    (M : H₁) (v : H₂) :
    |⟪B_op M, v⟫_ℝ - ⟪B_op (P₁ M), P₂ v⟫_ℝ| ≤
      ‖M - P₁ M‖ * ‖B_adj v - P₁ (B_adj v)‖ +
        ‖B_op‖ * ‖M - P₁ M‖ * ‖v - P₂ v‖ +
        ‖B_op M - P₃ (B_op M)‖ * ‖v - P₂ v‖ := by
  rw [convection_proj_error_three_term B_op B_adj hAdj hP₁ P₂ P₃ hNested M v]
  have h1 : |⟪M - P₁ M, B_adj v - P₁ (B_adj v)⟫_ℝ| ≤
      ‖M - P₁ M‖ * ‖B_adj v - P₁ (B_adj v)‖ := abs_real_inner_le_norm _ _
  have h2 : |⟪B_op (P₁ M - M), v - P₂ v⟫_ℝ| ≤ ‖B_op‖ * ‖M - P₁ M‖ * ‖v - P₂ v‖ := by
    calc
      |⟪B_op (P₁ M - M), v - P₂ v⟫_ℝ|
        ≤ ‖B_op (P₁ M - M)‖ * ‖v - P₂ v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B_op‖ * ‖P₁ M - M‖) * ‖v - P₂ v‖ :=
          mul_le_mul_of_nonneg_right (B_op.le_opNorm _) (norm_nonneg _)
      _ = ‖B_op‖ * ‖M - P₁ M‖ * ‖v - P₂ v‖ := by rw [norm_sub_rev]
  have h3 : |⟪B_op M - P₃ (B_op M), v - P₂ v⟫_ℝ| ≤
      ‖B_op M - P₃ (B_op M)‖ * ‖v - P₂ v‖ := abs_real_inner_le_norm _ _
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- **Cauchy–Schwarz upper bound for the 2-term projected convection error**. -/
theorem abs_convection_proj_error_two_term_le (B_op : H₁ →L[ℝ] H₂) (B_adj : H₂ →L[ℝ] H₁)
    (hAdj : ∀ M : H₁, ∀ v : H₂, ⟪B_op M, v⟫_ℝ = ⟪M, B_adj v⟫_ℝ)
    {P₁ : H₁ →L[ℝ] H₁} (hP₁ : IsOrthProj P₁) (P₂ : H₂ →L[ℝ] H₂) (M : H₁) (v : H₂) :
    |⟪B_op (P₁ M), P₂ v⟫_ℝ - ⟪B_op M, v⟫_ℝ| ≤
      ‖B_op (P₁ M)‖ * ‖v - P₂ v‖ + ‖M - P₁ M‖ * ‖B_adj v - P₁ (B_adj v)‖ := by
  rw [convection_proj_error_two_term B_op B_adj hAdj hP₁ P₂ M v]
  have h1 : |⟪B_op (P₁ M), P₂ v - v⟫_ℝ| ≤ ‖B_op (P₁ M)‖ * ‖v - P₂ v‖ := by
    rw [← norm_sub_rev (P₂ v) v]
    exact abs_real_inner_le_norm _ _
  have h2 : |⟪P₁ M - M, P₁ (B_adj v) - B_adj v⟫_ℝ| ≤
      ‖M - P₁ M‖ * ‖B_adj v - P₁ (B_adj v)‖ := by
    rw [← norm_sub_rev (P₁ M) M, ← norm_sub_rev (P₁ (B_adj v)) (B_adj v)]
    exact abs_real_inner_le_norm _ _
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end ConvectionError

section ConvectionErrorAdjoint

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Hilbert-space adjoint corollary of the 3-term projected convection error identity**, using
`ContinuousLinearMap.adjoint`. -/
theorem convection_proj_error_three_term_adjoint (B_op : H₁ →L[ℝ] H₂)
    {P₁ : H₁ →L[ℝ] H₁} (hP₁ : IsOrthProj P₁)
    (P₂ P₃ : H₂ →L[ℝ] H₂) (hNested : ∀ x y : H₂, ⟪P₃ x, y - P₂ y⟫_ℝ = 0)
    (M : H₁) (v : H₂) :
    ⟪B_op M, v⟫_ℝ - ⟪B_op (P₁ M), P₂ v⟫_ℝ =
      ⟪M - P₁ M, ContinuousLinearMap.adjoint B_op v - P₁ (ContinuousLinearMap.adjoint B_op v)⟫_ℝ +
        ⟪B_op (P₁ M - M), v - P₂ v⟫_ℝ +
        ⟪B_op M - P₃ (B_op M), v - P₂ v⟫_ℝ :=
  convection_proj_error_three_term B_op (ContinuousLinearMap.adjoint B_op)
    (fun x y ↦ (ContinuousLinearMap.adjoint_inner_right B_op x y).symm)
    hP₁ P₂ P₃ hNested M v

/-- **Hilbert-space adjoint corollary of the 2-term projected convection error identity**, using
`ContinuousLinearMap.adjoint`. -/
theorem convection_proj_error_two_term_adjoint (B_op : H₁ →L[ℝ] H₂)
    {P₁ : H₁ →L[ℝ] H₁} (hP₁ : IsOrthProj P₁) (P₂ : H₂ →L[ℝ] H₂) (M : H₁) (v : H₂) :
    ⟪B_op (P₁ M), P₂ v⟫_ℝ - ⟪B_op M, v⟫_ℝ =
      ⟪B_op (P₁ M), P₂ v - v⟫_ℝ -
        ⟪P₁ M - M, P₁ (ContinuousLinearMap.adjoint B_op v) -
          ContinuousLinearMap.adjoint B_op v⟫_ℝ :=
  convection_proj_error_two_term B_op (ContinuousLinearMap.adjoint B_op)
    (fun x y ↦ (ContinuousLinearMap.adjoint_inner_right B_op x y).symm)
    hP₁ P₂ M v

end ConvectionErrorAdjoint

/-! ### 4. Global Cellwise Assembly and Strang-Type Coercive Error Bounds -/

section GlobalAssembly

variable {Cell V : Type*} [Fintype Cell] [AddCommGroup V] [Module ℝ V]

/-- **Globally assembled bilinear form** `∑ K : Cell, localForm K` over a finite cell index set
`Cell`. -/
def assembleBilin (localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ∑ K : Cell, localForm K

/-- Definitional unfolding of `PaperLib.VirtualElement.assembleBilin`. -/
theorem assembleBilin_def (localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)) :
    assembleBilin localForm = ∑ K : Cell, localForm K := by
  rfl

/-- Evaluation of `PaperLib.VirtualElement.assembleBilin` on vectors `u, v`. -/
@[simp, grind =]
theorem assembleBilin_apply (localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)) (u v : V) :
    assembleBilin localForm u v = ∑ K : Cell, localForm K u v := by
  simp [assembleBilin]

/-- Symmetry of `PaperLib.VirtualElement.assembleBilin` when every local form is symmetric. -/
theorem assembleBilin_symm {localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)}
    (hSymm : ∀ K : Cell, ∀ x y : V, localForm K x y = localForm K y x) (u v : V) :
    assembleBilin localForm u v = assembleBilin localForm v u := by
  simp only [assembleBilin_apply]
  exact Finset.sum_congr rfl fun K _ ↦ hSymm K u v

/-- Positive semidefiniteness of `PaperLib.VirtualElement.assembleBilin` when every local form is
positive semidefinite. -/
theorem assembleBilin_self_nonneg {localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)}
    (hNonneg : ∀ K : Cell, ∀ x : V, 0 ≤ localForm K x x) (u : V) :
    0 ≤ assembleBilin localForm u u := by
  rw [assembleBilin_apply]
  exact Finset.sum_nonneg fun K _ ↦ hNonneg K u

/-- **Global coercivity from cellwise coercivity**: if `α * localSeminormSq K v ≤ localForm K v v`
on every cell `K`, then
`α * ∑ K, localSeminormSq K v ≤ PaperLib.VirtualElement.assembleBilin localForm v v`. -/
theorem sum_bilin_coercive {localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)} {localSeminormSq : Cell → V → ℝ}
    {α : ℝ} (hCoer : ∀ K : Cell, ∀ v : V, α * localSeminormSq K v ≤ localForm K v v) (v : V) :
    α * ∑ K : Cell, localSeminormSq K v ≤ assembleBilin localForm v v := by
  rw [assembleBilin_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun K _ ↦ hCoer K v

/-- **Global two-sided spectral equivalence** from cellwise spectral equivalence for
`PaperLib.VirtualElement.assembleBilin`. -/
theorem assembleBilin_self_bounds {a a_h : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)} {c₀ c₁ : ℝ}
    (hBounds : ∀ K : Cell, ∀ v : V,
      c₀ * a K v v ≤ a_h K v v ∧ a_h K v v ≤ c₁ * a K v v) (v : V) :
    c₀ * assembleBilin a v v ≤ assembleBilin a_h v v ∧
      assembleBilin a_h v v ≤ c₁ * assembleBilin a v v := by
  simp only [assembleBilin_apply, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun K _ ↦ (hBounds K v).1,
    Finset.sum_le_sum fun K _ ↦ (hBounds K v).2⟩

/-- **Global Cauchy–Schwarz inequality** for a symmetric positive semidefinite form
`PaperLib.VirtualElement.assembleBilin`. -/
theorem abs_assembleBilin_le_sqrt {localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)}
    (hSymm : ∀ K : Cell, ∀ x y : V, localForm K x y = localForm K y x)
    (hNonneg : ∀ K : Cell, ∀ x : V, 0 ≤ localForm K x x) (u v : V) :
    |assembleBilin localForm u v| ≤
      Real.sqrt (assembleBilin localForm u u) * Real.sqrt (assembleBilin localForm v v) :=
  abs_bilin_le_sqrt_mul_sqrt (assembleBilin_symm hSymm) (assembleBilin_self_nonneg hNonneg) u v

/-- **Global continuity from cellwise continuity**: if `|localForm K u v| ≤ M * s K u * s K v`
with `0 ≤ M`, then
`|PaperLib.VirtualElement.assembleBilin localForm u v| ≤ M * √(∑ K, s K u ^ 2) * √(∑ K, s K v ^ 2)`.
-/
theorem abs_assembleBilin_le {localForm : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ)} {s : Cell → V → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hs : ∀ K : Cell, ∀ x : V, 0 ≤ s K x)
    (hCont : ∀ K : Cell, ∀ x y : V, |localForm K x y| ≤ M * s K x * s K y) (u v : V) :
    |assembleBilin localForm u v| ≤
      M * Real.sqrt (∑ K : Cell, s K u ^ 2) * Real.sqrt (∑ K : Cell, s K v ^ 2) := by
  have hcs_sq : (∑ K : Cell, s K u * s K v) ^ 2 ≤
      (∑ K : Cell, s K u ^ 2) * (∑ K : Cell, s K v ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun K ↦ s K u) (fun K ↦ s K v)
  have hsum_nonneg : 0 ≤ ∑ K : Cell, s K u * s K v :=
    Finset.sum_nonneg fun K _ ↦ mul_nonneg (hs K u) (hs K v)
  have hcs : ∑ K : Cell, s K u * s K v ≤
      Real.sqrt (∑ K : Cell, s K u ^ 2) * Real.sqrt (∑ K : Cell, s K v ^ 2) := by
    rw [← sq_le_sq₀ hsum_nonneg (by positivity), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun K _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun K _ ↦ sq_nonneg _)]
    exact hcs_sq
  calc
    |assembleBilin localForm u v|
      = |∑ K : Cell, localForm K u v| := by rw [assembleBilin_apply]
    _ ≤ ∑ K : Cell, |localForm K u v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K : Cell, M * (s K u * s K v) :=
        Finset.sum_le_sum fun K _ ↦ by simpa only [mul_assoc] using hCont K u v
    _ = M * ∑ K : Cell, s K u * s K v := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (Real.sqrt (∑ K : Cell, s K u ^ 2) * Real.sqrt (∑ K : Cell, s K v ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hM
    _ = M * Real.sqrt (∑ K : Cell, s K u ^ 2) * Real.sqrt (∑ K : Cell, s K v ^ 2) := by ring

/-- **Cellwise polynomial splitting of the VEM consistency defect**: if each cell form `a_h K` is
consistent with `a K` on a local polynomial `u_π K` (`a_h K (u_π K) v = a K (u_π K) v`), then
`|PaperLib.VirtualElement.assembleBilin a u_I v - PaperLib.VirtualElement.assembleBilin a_h u_I v|`
`≤ ∑ K, (|a K (u_I - u_π K) v| + |a_h K (u_I - u_π K) v|)`. -/
theorem abs_assembleBilin_sub_le_poly_split (a a_h : Cell → (V →ₗ[ℝ] V →ₗ[ℝ] ℝ))
    (u_I v : V) (u_π : Cell → V) (hCons : ∀ K : Cell, a_h K (u_π K) v = a K (u_π K) v) :
    |assembleBilin a u_I v - assembleBilin a_h u_I v| ≤
      ∑ K : Cell, (|a K (u_I - u_π K) v| + |a_h K (u_I - u_π K) v|) := by
  have hdiff : assembleBilin a u_I v - assembleBilin a_h u_I v =
      ∑ K : Cell, (a K (u_I - u_π K) v - a_h K (u_I - u_π K) v) := by
    rw [assembleBilin_apply, assembleBilin_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp only [map_sub, LinearMap.sub_apply, hCons K]
    ring
  rw [hdiff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K _ ↦ abs_sub _ _)

end GlobalAssembly

section StrangCoercive

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Exact Strang-type error identity** for a perturbed variational problem `O_h u_h v = L_h v`
approximating `O u v = L v` on a subspace `V_h`: for any `u_I : V` and `v ∈ V_h`,
`O_h (u_h - u_I) v = (L_h v - L v) + O (u - u_I) v + (O u_I v - O_h u_I v)`. -/
theorem strang_error_identity (O O_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L L_h : V →ₗ[ℝ] ℝ)
    (V_h : Submodule ℝ V) {u u_h : V}
    (hu : ∀ v ∈ V_h, O u v = L v) (hu_h : ∀ v ∈ V_h, O_h u_h v = L_h v)
    (u_I : V) {v : V} (hv : v ∈ V_h) :
    O_h (u_h - u_I) v = (L_h v - L v) + O (u - u_I) v + (O u_I v - O_h u_I v) := by
  have h1 : O_h (u_h - u_I) v = L_h v - O_h u_I v := by
    rw [map_sub, LinearMap.sub_apply, hu_h v hv]
  have h2 : O (u - u_I) v = L v - O u_I v := by
    rw [map_sub, LinearMap.sub_apply, hu v hv]
  linarith

end StrangCoercive

section StrangCoerciveNormed

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Discrete-interpolant Strang error bound** on a seminormed space: if `O_h` is `α`-coercive on
`V_h`, `O` is bounded by `M` against `V_h`, and the bilinear/load consistency errors at `u_I ∈ V_h`
are bounded by `δ_O` and `δ_L`, then `‖u_h - u_I‖ ≤ (M * ‖u - u_I‖ + δ_O + δ_L) / α`. -/
theorem norm_sub_interp_le_strang_coercive (O O_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L L_h : V →ₗ[ℝ] ℝ)
    (V_h : Submodule ℝ V) {α M δ_O δ_L : ℝ} (hα : 0 < α)
    (hCoer : ∀ v ∈ V_h, α * ‖v‖ ^ 2 ≤ O_h v v)
    {u u_h u_I : V} (hu_h_mem : u_h ∈ V_h) (hu_I_mem : u_I ∈ V_h)
    (hu : ∀ v ∈ V_h, O u v = L v) (hu_h : ∀ v ∈ V_h, O_h u_h v = L_h v)
    (hM : 0 ≤ M) (hO_bdd : ∀ v ∈ V_h, |O (u - u_I) v| ≤ M * ‖u - u_I‖ * ‖v‖)
    (hδO : 0 ≤ δ_O) (hConsO : ∀ v ∈ V_h, |O u_I v - O_h u_I v| ≤ δ_O * ‖v‖)
    (hδL : 0 ≤ δ_L) (hConsL : ∀ v ∈ V_h, |L_h v - L v| ≤ δ_L * ‖v‖) :
    ‖u_h - u_I‖ ≤ (M * ‖u - u_I‖ + δ_O + δ_L) / α := by
  set δ_h : V := u_h - u_I
  have hδ_mem : δ_h ∈ V_h := V_h.sub_mem hu_h_mem hu_I_mem
  rcases eq_or_lt_of_le (norm_nonneg δ_h) with h0 | hpos
  · rw [← h0]
    exact div_nonneg (by positivity) hα.le
  · have hid := strang_error_identity O O_h L L_h V_h hu hu_h u_I hδ_mem
    have h1 : α * ‖δ_h‖ ^ 2 ≤ O_h δ_h δ_h := hCoer δ_h hδ_mem
    have h2 : O_h δ_h δ_h ≤ (M * ‖u - u_I‖ + δ_O + δ_L) * ‖δ_h‖ := by
      have hL := (le_abs_self _).trans (hConsL δ_h hδ_mem)
      have hO := (le_abs_self _).trans (hO_bdd δ_h hδ_mem)
      have hC := (le_abs_self _).trans (hConsO δ_h hδ_mem)
      linarith
    have h3 : α * ‖δ_h‖ * ‖δ_h‖ ≤ (M * ‖u - u_I‖ + δ_O + δ_L) * ‖δ_h‖ := by
      linarith [show α * ‖δ_h‖ * ‖δ_h‖ = α * ‖δ_h‖ ^ 2 by ring]
    have h4 : α * ‖δ_h‖ ≤ M * ‖u - u_I‖ + δ_O + δ_L := le_of_mul_le_mul_right h3 hpos
    rw [le_div_iff₀ hα, mul_comm]
    exact h4

/-- **Strang's first-lemma-style coercive error bound** on a seminormed space:
`‖u - u_h‖ ≤ (1 + M / α) * ‖u - u_I‖ + (δ_O + δ_L) / α`. -/
theorem norm_sub_le_strang_coercive (O O_h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L L_h : V →ₗ[ℝ] ℝ)
    (V_h : Submodule ℝ V) {α M δ_O δ_L : ℝ} (hα : 0 < α)
    (hCoer : ∀ v ∈ V_h, α * ‖v‖ ^ 2 ≤ O_h v v)
    {u u_h u_I : V} (hu_h_mem : u_h ∈ V_h) (hu_I_mem : u_I ∈ V_h)
    (hu : ∀ v ∈ V_h, O u v = L v) (hu_h : ∀ v ∈ V_h, O_h u_h v = L_h v)
    (hM : 0 ≤ M) (hO_bdd : ∀ v ∈ V_h, |O (u - u_I) v| ≤ M * ‖u - u_I‖ * ‖v‖)
    (hδO : 0 ≤ δ_O) (hConsO : ∀ v ∈ V_h, |O u_I v - O_h u_I v| ≤ δ_O * ‖v‖)
    (hδL : 0 ≤ δ_L) (hConsL : ∀ v ∈ V_h, |L_h v - L v| ≤ δ_L * ‖v‖) :
    ‖u - u_h‖ ≤ (1 + M / α) * ‖u - u_I‖ + (δ_O + δ_L) / α := by
  have htri : ‖u - u_h‖ ≤ ‖u - u_I‖ + ‖u_h - u_I‖ := by
    have hsplit : u - u_h = (u - u_I) - (u_h - u_I) := by abel
    rw [hsplit]
    exact norm_sub_le _ _
  have hdisc := norm_sub_interp_le_strang_coercive O O_h L L_h V_h hα hCoer hu_h_mem hu_I_mem
    hu hu_h hM hO_bdd hδO hConsO hδL hConsL
  have hring : ‖u - u_I‖ + (M * ‖u - u_I‖ + δ_O + δ_L) / α =
      (1 + M / α) * ‖u - u_I‖ + (δ_O + δ_L) / α := by ring
  linarith

end StrangCoerciveNormed

/-! ### 5. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Orthogonal projection onto the first coordinate axis in `EuclideanSpace ℝ (Fin 2)`. -/
def coordZeroProj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Definitional unfolding of `PaperLib.VirtualElement.coordZeroProj`. -/
theorem coordZeroProj_def :
    coordZeroProj =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rfl

/-- Evaluation of `PaperLib.VirtualElement.coordZeroProj` at `x`. -/
@[simp, grind =]
theorem coordZeroProj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordZeroProj x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rfl

/-- Positive `[Nontrivial]` witness for `PaperLib.VirtualElement.IsOrthProj`:
`PaperLib.VirtualElement.coordZeroProj` is an orthogonal projection on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isOrthProj_coordZeroProj : IsOrthProj coordZeroProj := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp [coordZeroProj_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, mul_comm]
  · ext i
    fin_cases i <;> simp [coordZeroProj_apply]

/-- Negative `[Nontrivial]` witness for `PaperLib.VirtualElement.IsOrthProj`: the shear operator
`(x 0, x 1) ↦ (x 0 + x 1, x 1)` is not an orthogonal projection on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isOrthProj_shear :
    ¬ IsOrthProj (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro h
  have hsym := h.1 e1 e0
  have h1 : ⟪(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) e1, e0⟫_ℝ = 1 := by
    simp [e0, e1, inner_add_left, EuclideanSpace.inner_single_left]
  have h2 : ⟪e1, (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) e0⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  linarith

/-- Euclidean inner product as a bilinear form on `EuclideanSpace ℝ (Fin 2)`. -/
def planeInnerBilin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, y⟫_ℝ)
    (fun _ _ _ ↦ inner_add_left _ _ _) (fun _ _ _ ↦ real_inner_smul_left _ _ _)
    (fun _ _ _ ↦ inner_add_right _ _ _) (fun _ _ _ ↦ real_inner_smul_right _ _ _)

/-- Definitional unfolding of `PaperLib.VirtualElement.planeInnerBilin`. -/
theorem planeInnerBilin_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planeInnerBilin x y = ⟪x, y⟫_ℝ := by rfl

/-- Evaluation of `PaperLib.VirtualElement.planeInnerBilin` on `x, y`. -/
@[simp, grind =]
theorem planeInnerBilin_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    planeInnerBilin x y = ⟪x, y⟫_ℝ := by rfl

/-- Second-coordinate stabilization bilinear form `(x, y) ↦ s * x 1 * y 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planeAxisOneStab (s : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ s * x 1 * y 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Definitional unfolding of `PaperLib.VirtualElement.planeAxisOneStab`. -/
theorem planeAxisOneStab_def (s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planeAxisOneStab s x y = s * x 1 * y 1 := by rfl

/-- Evaluation of `PaperLib.VirtualElement.planeAxisOneStab` on `x, y`. -/
@[simp, grind =]
theorem planeAxisOneStab_apply (s : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planeAxisOneStab s x y = s * x 1 * y 1 := by rfl

/-- Concrete consistency witness on `EuclideanSpace ℝ (Fin 2)`: with
`a = PaperLib.VirtualElement.planeInnerBilin`, `pi = PaperLib.VirtualElement.coordZeroProj`, and
`S = PaperLib.VirtualElement.planeAxisOneStab s`, `PaperLib.VirtualElement.vemBilin` is exact on
`ℝ ∙ e_0`. -/
theorem vemBilin_coordZero_consistent (s c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    vemBilin planeInnerBilin coordZeroProj.toLinearMap (planeAxisOneStab s)
        (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) v =
      ⟪c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), v⟫_ℝ := by
  have hproj : coordZeroProj.toLinearMap (c • e0) = c • e0 := by
    ext i; fin_cases i <;> simp [e0]
  have horth : planeInnerBilin (c • e0) (coordZeroProj.toLinearMap v) =
      planeInnerBilin (c • e0) v := by
    simp [coordZeroProj_apply, e0, EuclideanSpace.inner_single_left, mul_comm]
  exact vemBilin_eq_of_proj_eq_left planeInnerBilin coordZeroProj.toLinearMap (planeAxisOneStab s)
    hproj horth

/-- Concrete stability witness on `EuclideanSpace ℝ (Fin 2)`: with stabilization parameter `s > 0`,
`min 1 s * ‖v‖^2 ≤ PaperLib.VirtualElement.vemBilin ... v v ≤ max 1 s * ‖v‖^2` for
`PaperLib.VirtualElement.planeInnerBilin`, `PaperLib.VirtualElement.coordZeroProj`, and
`PaperLib.VirtualElement.planeAxisOneStab s`. -/
theorem vemBilin_coordZero_stable {s : ℝ} (hs : 0 < s) (v : EuclideanSpace ℝ (Fin 2)) :
    0 < min 1 s ∧ 0 < max 1 s ∧
      min 1 s * ‖v‖ ^ 2 ≤
        vemBilin planeInnerBilin coordZeroProj.toLinearMap (planeAxisOneStab s) v v ∧
      vemBilin planeInnerBilin coordZeroProj.toLinearMap (planeAxisOneStab s) v v ≤
        max 1 s * ‖v‖ ^ 2 := by
  refine ⟨lt_min zero_lt_one hs, lt_max_of_lt_left zero_lt_one, ?_⟩
  rw [← show planeInnerBilin v v = ‖v‖ ^ 2 from real_inner_self_eq_norm_sq v]
  refine vemBilin_self_bounds (fun x y ↦ real_inner_comm y x)
    (fun x ↦ by rw [planeInnerBilin_apply]; exact real_inner_self_nonneg)
    (fun x y ↦ isOrthProj_coordZeroProj.inner_sub_proj_eq_zero x y)
    (fun x ↦ isOrthProj_coordZeroProj.idem x) (fun w hw ↦ ?_) v
  have hw0 : w 0 = 0 := by
    have h0 : (coordZeroProj w) 0 = 0 := by
      change (coordZeroProj.toLinearMap w) 0 = 0; rw [hw]; rfl
    simpa [coordZeroProj_apply] using h0
  have ha : planeInnerBilin w w = w 1 ^ 2 := by
    rw [planeInnerBilin_apply, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hw0]; ring
  have hS : planeAxisOneStab s w w = s * w 1 ^ 2 := by rw [planeAxisOneStab_apply]; ring
  rw [ha, hS]
  exact ⟨le_rfl, le_rfl⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: when the stabilization vanishes (`S = 0`),
no positive lower stability constant `c > 0` can satisfy
`c * ‖v‖^2 ≤ PaperLib.VirtualElement.vemBilin PaperLib.VirtualElement.planeInnerBilin ... 0 v v`
for all `v`. -/
theorem not_vemBilin_coordZero_stable_zero {c : ℝ} (hc : 0 < c) :
    ¬ ∀ v : EuclideanSpace ℝ (Fin 2),
      c * ‖v‖ ^ 2 ≤ vemBilin planeInnerBilin coordZeroProj.toLinearMap 0 v v := by
  intro h
  have h1 := h e1
  have hproj : coordZeroProj.toLinearMap e1 = 0 := by ext i; fin_cases i <;> simp [e1]
  have hnorm : ‖e1‖ = 1 := by simp [e1]
  rw [vemBilin_apply, hproj, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
    add_zero, hnorm, one_pow, mul_one] at h1
  linarith

end Witnesses

end PaperLib.VirtualElement

end
