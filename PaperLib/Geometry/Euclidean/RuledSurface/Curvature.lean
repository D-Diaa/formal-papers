module

public import Mathlib.Basic.Real.Sign
public import PaperLib.Geometry.Euclidean.RuledSurface.Basic

import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel

/-!
# Developable Ruled Surfaces, Constant Ruling Normals, and Curve Normal Curvature

Building on `PaperLib.Geometry.Euclidean.RuledSurface.Basic` and
`PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel`, this module develops the
extrinsic curvature theory of developable ruled surfaces, constancy of the unit normal along
regular rulings, normal curvature of space curves relative to a normal vector, and concrete
developable and non-developable witnesses in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Developable surfaces and triple product characterization**:
   `PaperLib.ParametricSurface.IsDevelopableOn` defines developability of a parametrized surface
   $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ on a subset $S \subseteq \mathbb{R}^2$ via vanishing
   Gaussian curvature $K_\sigma(p) = 0$. On a $C^2$ ruled surface $\sigma_{c,d}$, vanishing of
   $[c'(t), d'(t), d(t) - c(t)]$ implies developability unconditionally
   (`PaperLib.ParametricSurface.isDevelopableOn_ruledSurface_of_tripleProduct3`), and at regular
   points ($\nu_{\sigma_{c,d}}(p) \ne 0$) developability is equivalent to vanishing of the scalar
   triple product (`PaperLib.ParametricSurface.gaussCurvature_ruledSurface_eq_zero_iff`,
   `PaperLib.ParametricSurface.isDevelopableOn_ruledSurface_iff`).
2. **Constancy of the unit normal along regular rulings**:
   `PaperLib.ParametricSurface.unitNormal_ruledSurface_const_along_ruling` proves that if
   $[c'(t), d'(t), d(t) - c(t)] = 0$ and the ruling at $t$ is regular on $[0, 1]$
   ($\nu_{\sigma_{c,d}}(t, v) \ne 0$ for all $v \in [0, 1]$), then the unit normal vector
   $N_{\sigma_{c,d}}(t, v)$ is constant along $v \in [0, 1]$.
3. **Normal curvature of space curves**:
   `PaperLib.ParametricSurface.curveNormalCurvature` defines
   $k_n(\gamma, \nu, t) = \langle \gamma''(t), \nu \rangle / \|\gamma'(t)\|^2$, with `HasDerivAt`
   evaluation (`PaperLib.ParametricSurface.curveNormalCurvature_eq_of_hasDerivAt`), sign
   invariance when $\gamma'(t) \ne 0$
   (`PaperLib.ParametricSurface.sign_curveNormalCurvature_of_deriv_ne_zero`), vanishing along
   ruled-surface rulings (`PaperLib.ParametricSurface.curveNormalCurvature_ruledSurface_ruling`),
   and the surface-curve second fundamental form ratio
   (`PaperLib.ParametricSurface.curveNormalCurvature_comp_eq_div`).
4. **Developable cone and non-developable hyperbolic paraboloid witnesses**:
   `PaperLib.ParametricSurface.regularConeDirectrix` and
   `PaperLib.ParametricSurface.regularConeGeneratrix` construct a smooth ruled cone that is regular
   on $\mathbb{R} \times [0, 1]$, developable on all of $\mathbb{R}^2$
   (`PaperLib.ParametricSurface.isDevelopableOn_regularCone`), has constant unit normal along every
   ruling (`PaperLib.ParametricSurface.unitNormal_regularCone_const_along_ruling`), and has nonzero
   normal curvature along its directrix at $t = 0$; in contrast, the hyperbolic paraboloid is not
   developable (`PaperLib.ParametricSurface.not_isDevelopableOn_hyperbolicParaboloid`).

## Main definitions

- `PaperLib.ParametricSurface.IsDevelopableOn`: vanishing Gaussian curvature on a subset of
  $\mathbb{R}^2$.
- `PaperLib.ParametricSurface.curveNormalCurvature`: normal curvature of a space curve relative to a
  normal vector.
- `PaperLib.ParametricSurface.regularConeDirectrix`,
  `PaperLib.ParametricSurface.regularConeGeneratrix`: directrix and generatrix of the regular
  developable cone witness.

## Main results

- `PaperLib.ParametricSurface.isDevelopableOn_def`,
  `PaperLib.ParametricSurface.isDevelopableOn_iff`,
  `PaperLib.ParametricSurface.IsDevelopableOn.mono`,
  `PaperLib.ParametricSurface.IsDevelopableOn.gaussCurvature_eq_zero`.
- `PaperLib.ParametricSurface.gaussCurvature_ruledSurface_eq_zero_iff`,
  `PaperLib.ParametricSurface.gaussCurvature_ruledSurface_eq_zero_iff_at`,
  `PaperLib.ParametricSurface.isDevelopableOn_ruledSurface_of_tripleProduct3`,
  `PaperLib.ParametricSurface.isDevelopableOn_ruledSurface_iff`,
  `PaperLib.ParametricSurface.isDevelopableOn_ruledSurface_cylinder`,
  `PaperLib.ParametricSurface.isDevelopableOn_ruledSurface_cone`.
- `PaperLib.ParametricSurface.unitNormal_ruledSurface_const_along_ruling`,
  `PaperLib.ParametricSurface.unitNormal_ruledSurface_const_along_ruling_deriv`.
- `PaperLib.ParametricSurface.curveNormalCurvature_def`,
  `PaperLib.ParametricSurface.curveNormalCurvature_apply`,
  `PaperLib.ParametricSurface.curveNormalCurvature_eq_of_hasDerivAt`,
  `PaperLib.ParametricSurface.curveNormalCurvature_eq_of_eventually_hasDerivAt`,
  `PaperLib.ParametricSurface.sign_curveNormalCurvature_of_deriv_ne_zero`,
  `PaperLib.ParametricSurface.curveNormalCurvature_ruledSurface_ruling`,
  `PaperLib.ParametricSurface.curveNormalCurvature_comp_eq_div`.
- `PaperLib.ParametricSurface.normalCross_regularCone`,
  `PaperLib.ParametricSurface.normalCross_regularCone_ne_zero`,
  `PaperLib.ParametricSurface.isDevelopableOn_regularCone`,
  `PaperLib.ParametricSurface.unitNormal_regularCone_const_along_ruling`,
  `PaperLib.ParametricSurface.not_isDevelopableOn_hyperbolicParaboloid`,
  `PaperLib.ParametricSurface.curveNormalCurvature_regularConeDirectrix_zero`.

## References

- T. F. Banchoff and S. Lovett, *Differential Geometry of Curves and Surfaces*, CRC Press, 2016,
  doi:10.1201/b18913.
- A. Pressley, *Elementary Differential Geometry*, Springer, 2010,
  doi:10.1007/978-1-84882-891-9.
- J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018,
  doi:10.1007/978-3-319-91755-9.
- S. Izumiya and N. Takeuchi, *Singularities of ruled surfaces in $\mathbb{R}^3$*,
  Math. Proc. Cambridge Philos. Soc., 2001, doi:10.1017/s0305004100004643.
- D. E. Blair and Th. Koufogiorgos, *Ruled surfaces with vanishing second Gaussian curvature*,
  Monatsh. Math., 1992, doi:10.1007/bf01641765.
-/

public section

open Function Matrix ParametricSurface WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma toLp_fin_two_eta (p : ℝ²) : toLp 2 ![p 0, p 1] = p := by
  ext i
  fin_cases i <;> rfl

/-! ### Developable surfaces and triple product characterization -/

section DevelopableSurfaces

/-- A parametrized surface `σ : ℝ² → ℝ³` is **developable on** a subset `S : Set ℝ²` if its
Gaussian curvature vanishes everywhere on `S`. -/
@[expose] def IsDevelopableOn (σ : ℝ² → ℝ³) (S : Set ℝ²) : Prop :=
  ∀ p ∈ S, gaussCurvature σ p = 0

/-- Defining formula for `PaperLib.ParametricSurface.IsDevelopableOn`. -/
theorem isDevelopableOn_def (σ : ℝ² → ℝ³) (S : Set ℝ²) :
    IsDevelopableOn σ S ↔ ∀ p ∈ S, gaussCurvature σ p = 0 := Iff.rfl

/-- Characterization of `PaperLib.ParametricSurface.IsDevelopableOn`. -/
@[grind =]
theorem isDevelopableOn_iff (σ : ℝ² → ℝ³) (S : Set ℝ²) :
    IsDevelopableOn σ S ↔ ∀ p ∈ S, gaussCurvature σ p = 0 := Iff.rfl

/-- Developability on a subset restricts to any smaller subset. -/
theorem IsDevelopableOn.mono {σ : ℝ² → ℝ³} {S T : Set ℝ²}
    (h : IsDevelopableOn σ T) (hST : S ⊆ T) : IsDevelopableOn σ S :=
  fun p hp ↦ h p (hST hp)

/-- Evaluating `PaperLib.ParametricSurface.IsDevelopableOn` at a point `p ∈ S` yields
`gaussCurvature σ p = 0`. -/
theorem IsDevelopableOn.gaussCurvature_eq_zero {σ : ℝ² → ℝ³} {S : Set ℝ²}
    (h : IsDevelopableOn σ S) {p : ℝ²} (hp : p ∈ S) : gaussCurvature σ p = 0 :=
  h p hp

/-- **Pointwise developability characterization at regular points.** At any regular `C²` point
`(t, v)` of `ruledSurface c d`, Gaussian curvature vanishes if and only if the scalar triple
product `[c'(t), d'(t), d(t) - c(t)]` vanishes. -/
theorem gaussCurvature_ruledSurface_eq_zero_iff {c d : ℝ → ℝ³} {t v : ℝ}
    (hc : ContDiffAt ℝ 2 c t) (hd : ContDiffAt ℝ 2 d t)
    (hnc : normalCross (ruledSurface c d) (toLp 2 ![t, v]) ≠ 0) :
    gaussCurvature (ruledSurface c d) (toLp 2 ![t, v]) = 0 ↔
      InnerProductGeometry.tripleProduct3 (deriv c t) (deriv d t) (d t - c t) = 0 := by
  have hnorm : ‖normalCross (ruledSurface c d) (toLp 2 ![t, v])‖ ^ 4 ≠ 0 :=
    pow_ne_zero 4 (norm_ne_zero_iff.mpr hnc)
  rw [gaussCurvature_ruledSurface_eq_neg_div hc hd hnc, div_eq_zero_iff, neg_eq_zero,
    sq_eq_zero_iff, or_iff_left hnorm]

/-- Pointwise coordinate-free form of
`PaperLib.ParametricSurface.gaussCurvature_ruledSurface_eq_zero_iff` at `p : ℝ²`. -/
theorem gaussCurvature_ruledSurface_eq_zero_iff_at {c d : ℝ → ℝ³} {p : ℝ²}
    (hc : ContDiffAt ℝ 2 c (p 0)) (hd : ContDiffAt ℝ 2 d (p 0))
    (hnc : normalCross (ruledSurface c d) p ≠ 0) :
    gaussCurvature (ruledSurface c d) p = 0 ↔
      InnerProductGeometry.tripleProduct3 (deriv c (p 0)) (deriv d (p 0)) (d (p 0) - c (p 0)) =
        0 := by
  rw [← toLp_fin_two_eta p] at hnc ⊢
  exact gaussCurvature_ruledSurface_eq_zero_iff hc hd hnc

/-- **Sufficient condition for developability of a ruled surface.** If `c` and `d` are `C²` at
`p 0` and `[c'(p 0), d'(p 0), d(p 0) - c(p 0)] = 0` for all `p ∈ S`, then `ruledSurface c d` is
developable on `S`. -/
theorem isDevelopableOn_ruledSurface_of_tripleProduct3 {c d : ℝ → ℝ³} {S : Set ℝ²}
    (h : ∀ p ∈ S, ContDiffAt ℝ 2 c (p 0) ∧ ContDiffAt ℝ 2 d (p 0) ∧
      InnerProductGeometry.tripleProduct3 (deriv c (p 0)) (deriv d (p 0))
        (d (p 0) - c (p 0)) = 0) :
    IsDevelopableOn (ruledSurface c d) S := by
  intro p hp
  rcases h p hp with ⟨hc, hd, htp⟩
  rw [← toLp_fin_two_eta p]
  exact gaussCurvature_ruledSurface_eq_zero_of_tripleProduct3_eq_zero hc hd htp

/-- **Developability characterization on regular patches.** If `c` and `d` are `C²` at `p 0` and
`normalCross (ruledSurface c d) p ≠ 0` for all `p ∈ S`, then `ruledSurface c d` is developable on
`S` if and only if `[c'(p 0), d'(p 0), d(p 0) - c(p 0)] = 0` for all `p ∈ S`. -/
theorem isDevelopableOn_ruledSurface_iff {c d : ℝ → ℝ³} {S : Set ℝ²}
    (h : ∀ p ∈ S, ContDiffAt ℝ 2 c (p 0) ∧ ContDiffAt ℝ 2 d (p 0) ∧
      normalCross (ruledSurface c d) p ≠ 0) :
    IsDevelopableOn (ruledSurface c d) S ↔
      ∀ p ∈ S, InnerProductGeometry.tripleProduct3 (deriv c (p 0)) (deriv d (p 0))
        (d (p 0) - c (p 0)) = 0 := by
  refine ⟨fun hdev p hp ↦ ?_, fun htp ↦ ?_⟩
  · rcases h p hp with ⟨hc, hd, hnc⟩
    exact (gaussCurvature_ruledSurface_eq_zero_iff_at hc hd hnc).mp (hdev p hp)
  · exact isDevelopableOn_ruledSurface_of_tripleProduct3 fun p hp ↦
      ⟨(h p hp).1, (h p hp).2.1, htp p hp⟩

/-- Every `C²` generalized cylinder `d t = c t + w` is developable on any subset `S : Set ℝ²`. -/
theorem isDevelopableOn_ruledSurface_cylinder {c : ℝ → ℝ³} {w : ℝ³} {S : Set ℝ²}
    (hc : ∀ p ∈ S, ContDiffAt ℝ 2 c (p 0)) :
    IsDevelopableOn (ruledSurface c (fun s ↦ c s + w)) S := by
  intro p hp
  rw [← toLp_fin_two_eta p]
  exact gaussCurvature_ruledSurface_cylinder (hc p hp)

/-- Every `C²` generalized cone `c t = a` is developable on any subset `S : Set ℝ²`. -/
theorem isDevelopableOn_ruledSurface_cone {d : ℝ → ℝ³} {a : ℝ³} {S : Set ℝ²}
    (hd : ∀ p ∈ S, ContDiffAt ℝ 2 d (p 0)) :
    IsDevelopableOn (ruledSurface (fun _ ↦ a) d) S := by
  intro p hp
  rw [← toLp_fin_two_eta p]
  exact gaussCurvature_ruledSurface_cone (hd p hp)

end DevelopableSurfaces

/-! ### Constancy of the unit normal along regular rulings -/

section ConstantRulingNormal

/-- **Constancy of the unit normal along a regular ruling.** Suppose `c` and `d` have derivatives
`c'` and `d'` at `t` with `[c', d', d(t) - c(t)] = 0`, and the ruling at `t` is regular on
`[0, 1]` (`normalCross (ruledSurface c d) (toLp 2 ![t, v]) ≠ 0` for all `v ∈ Set.Icc 0 1`). Then
`unitNormal (ruledSurface c d) (toLp 2 ![t, v]) = unitNormal (ruledSurface c d) (toLp 2 ![t, 0])`
for every `v ∈ Set.Icc 0 1`. -/
theorem unitNormal_ruledSurface_const_along_ruling {c d : ℝ → ℝ³} {c' d' : ℝ³} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t)
    (htp : InnerProductGeometry.tripleProduct3 c' d' (d t - c t) = 0)
    (hreg : ∀ v ∈ Set.Icc (0 : ℝ) 1, normalCross (ruledSurface c d) (toLp 2 ![t, v]) ≠ 0)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    unitNormal (ruledSurface c d) (toLp 2 ![t, v]) =
      unitNormal (ruledSurface c d) (toLp 2 ![t, 0]) := by
  let r : ℝ³ := d t - c t
  let N₀ : ℝ³ := InnerProductGeometry.cross3 c' r
  let N₁ : ℝ³ := InnerProductGeometry.cross3 d' r
  have hN₀_eq : normalCross (ruledSurface c d) (toLp 2 ![t, 0]) = N₀ :=
    normalCross_ruledSurface_zero_right hc hd
  have hN₀_ne : N₀ ≠ 0 := by
    rw [← hN₀_eq]
    exact hreg 0 ⟨le_rfl, zero_le_one⟩
  have hN₀_norm_ne : ‖N₀‖ ≠ 0 := norm_ne_zero_iff.mpr hN₀_ne
  have hcross : InnerProductGeometry.cross3 N₁ N₀ = 0 := by
    rw [InnerProductGeometry.cross3_cross3_left]
    have hdN₀ : inner ℝ d' N₀ = 0 := by
      rw [← InnerProductGeometry.tripleProduct3_def, InnerProductGeometry.tripleProduct3_swap_left,
        htp, neg_zero]
    have hrN₀ : inner ℝ r N₀ = 0 := InnerProductGeometry.inner_cross3_self c' r
    rw [hdN₀, hrN₀, zero_smul, zero_smul, sub_zero]
  have hlag : ‖N₁‖ ^ 2 * ‖N₀‖ ^ 2 = inner ℝ N₁ N₀ ^ 2 := by
    have hsq := InnerProductGeometry.norm_cross3_sq N₁ N₀
    rw [hcross, norm_zero, sq, mul_zero] at hsq
    linarith
  let lam : ℝ := inner ℝ N₁ N₀ / ‖N₀‖ ^ 2
  have hN₁ : N₁ = lam • N₀ := by
    have hnorm_sub : ‖N₁ - lam • N₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hden : ‖N₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 hN₀_norm_ne
      dsimp only [lam]
      field_simp [hden]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))
  have hnu : ∀ u : ℝ,
      normalCross (ruledSurface c d) (toLp 2 ![t, u]) = (1 - u + u * lam) • N₀ := by
    intro u
    rw [normalCross_ruledSurface hc hd]
    change (1 - u) • N₀ + u • N₁ = (1 - u + u * lam) • N₀
    rw [hN₁]
    module
  have hlam_pos : 0 < lam := by
    by_contra hnot
    have hden_pos : 0 < 1 - lam := by linarith [not_lt.mp hnot]
    let v₀ : ℝ := 1 / (1 - lam)
    have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg zero_le_one hden_pos.le,
        div_le_one_of_le₀ (by linarith [not_lt.mp hnot]) hden_pos.le⟩
    have hcoeff : 1 - v₀ + v₀ * lam = 0 := by
      dsimp only [v₀]
      field_simp [hden_pos.ne']
      ring
    have hzero : normalCross (ruledSurface c d) (toLp 2 ![t, v₀]) = 0 := by
      rw [hnu v₀, hcoeff, zero_smul]
    exact hreg v₀ hv₀ hzero
  have hα_pos : 0 < 1 - v + v * lam := by
    rcases lt_or_eq_of_le hv.2 with hv_lt | rfl
    · linarith [hv_lt, mul_nonneg hv.1 hlam_pos.le]
    · simpa using hlam_pos
  rw [unitNormal_def, unitNormal_def, hnu v, hN₀_eq, norm_smul, Real.norm_of_nonneg hα_pos.le,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one]

/-- Derivative form of
`PaperLib.ParametricSurface.unitNormal_ruledSurface_const_along_ruling`. -/
theorem unitNormal_ruledSurface_const_along_ruling_deriv {c d : ℝ → ℝ³} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d t)
    (htp : InnerProductGeometry.tripleProduct3 (deriv c t) (deriv d t) (d t - c t) = 0)
    (hreg : ∀ v ∈ Set.Icc (0 : ℝ) 1, normalCross (ruledSurface c d) (toLp 2 ![t, v]) ≠ 0)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    unitNormal (ruledSurface c d) (toLp 2 ![t, v]) =
      unitNormal (ruledSurface c d) (toLp 2 ![t, 0]) :=
  unitNormal_ruledSurface_const_along_ruling hc.hasDerivAt hd.hasDerivAt htp hreg hv

end ConstantRulingNormal

/-! ### Normal curvature of space curves -/

section CurveNormalCurvature

/-- The **normal curvature** `k_n(γ, ν, t) = ⟨γ''(t), ν⟩ / ‖γ'(t)‖²` of a space curve
`γ : ℝ → ℝ³` relative to a vector `ν : ℝ³` at parameter `t : ℝ` (defaulting to `0` when
`γ'(t) = 0`). -/
@[expose] noncomputable def curveNormalCurvature (γ : ℝ → ℝ³) (ν : ℝ³) (t : ℝ) : ℝ :=
  inner ℝ (deriv (deriv γ) t) ν / ‖deriv γ t‖ ^ 2

/-- Defining formula for `PaperLib.ParametricSurface.curveNormalCurvature`. -/
theorem curveNormalCurvature_def (γ : ℝ → ℝ³) (ν : ℝ³) (t : ℝ) :
    curveNormalCurvature γ ν t = inner ℝ (deriv (deriv γ) t) ν / ‖deriv γ t‖ ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.ParametricSurface.curveNormalCurvature`. -/
@[simp, grind =]
theorem curveNormalCurvature_apply (γ : ℝ → ℝ³) (ν : ℝ³) (t : ℝ) :
    curveNormalCurvature γ ν t = inner ℝ (deriv (deriv γ) t) ν / ‖deriv γ t‖ ^ 2 := rfl

/-- Evaluation of `PaperLib.ParametricSurface.curveNormalCurvature` from first and second
`HasDerivAt` witnesses `HasDerivAt γ γ' t` and `HasDerivAt (deriv γ) γ'' t`. -/
theorem curveNormalCurvature_eq_of_hasDerivAt {γ : ℝ → ℝ³} {γ' γ'' ν : ℝ³} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hγ' : HasDerivAt (deriv γ) γ'' t) :
    curveNormalCurvature γ ν t = inner ℝ γ'' ν / ‖γ'‖ ^ 2 := by
  rw [curveNormalCurvature_apply, hγ.deriv, hγ'.deriv]

/-- Evaluation of `PaperLib.ParametricSurface.curveNormalCurvature` from a local velocity field
`γ'` satisfying `∀ᶠ s in 𝓝 t, HasDerivAt γ (γ' s) s` and `HasDerivAt γ' γ'' t`. -/
theorem curveNormalCurvature_eq_of_eventually_hasDerivAt {γ γ' : ℝ → ℝ³} {γ'' ν : ℝ³} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, HasDerivAt γ (γ' s) s) (hγ' : HasDerivAt γ' γ'' t) :
    curveNormalCurvature γ ν t = inner ℝ γ'' ν / ‖γ' t‖ ^ 2 := by
  have h0 : HasDerivAt γ (γ' t) t := hγ.self_of_nhds
  have hev : (deriv γ) =ᶠ[𝓝 t] γ' := hγ.mono fun s hs ↦ hs.deriv
  exact curveNormalCurvature_eq_of_hasDerivAt h0 (hγ'.congr_of_eventuallyEq hev)

/-- Whenever `deriv γ t ≠ 0`, `‖deriv γ t‖² > 0`, so `Real.sign (curveNormalCurvature γ ν t)`
equals `Real.sign ⟨γ''(t), ν⟩`. -/
theorem sign_curveNormalCurvature_of_deriv_ne_zero {γ : ℝ → ℝ³} {ν : ℝ³} {t : ℝ}
    (hγ : deriv γ t ≠ 0) :
    Real.sign (curveNormalCurvature γ ν t) = Real.sign (inner ℝ (deriv (deriv γ) t) ν) := by
  have hden : 0 < ‖deriv γ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ)
  rw [curveNormalCurvature_apply]
  rcases lt_trichotomy (inner ℝ (deriv (deriv γ) t) ν) 0 with hn | hz | hp
  · rw [Real.sign_of_neg hn, Real.sign_of_neg (div_neg_of_neg_of_pos hn hden)]
  · rw [hz, zero_div, Real.sign_zero]
  · rw [Real.sign_of_pos hp, Real.sign_of_pos (div_pos hp hden)]

/-- Every ruling `v ↦ ruledSurface c d (toLp 2 ![t, v])` is an asymptotic curve with identically
vanishing normal curvature relative to any normal vector `ν : ℝ³`. -/
theorem curveNormalCurvature_ruledSurface_ruling (c d : ℝ → ℝ³) (ν : ℝ³) (t v : ℝ) :
    curveNormalCurvature (fun u ↦ ruledSurface c d (toLp 2 ![t, u])) ν v = 0 := by
  have hfun : (fun u : ℝ ↦ ruledSurface c d (toLp 2 ![t, u])) =
      fun u : ℝ ↦ c t + u • (d t - c t) := by
    funext u
    exact ruledSurface_eq_add_smul_sub c d t u
  have hd1 : ∀ u : ℝ,
      HasDerivAt (fun s : ℝ ↦ c t + s • (d t - c t)) (d t - c t) u := fun u ↦ by
    simpa using ((hasDerivAt_id u).smul_const (d t - c t)).const_add (c t)
  have hd2 : HasDerivAt (fun _ : ℝ ↦ d t - c t) 0 v := hasDerivAt_const v (d t - c t)
  rw [hfun, curveNormalCurvature_eq_of_eventually_hasDerivAt (Filter.Eventually.of_forall hd1) hd2,
    inner_zero_left, zero_div]

/-- **Meusnier normal curvature ratio on a `C²` surface.** Along a parameter curve `γ : ℝ → ℝ²`
with local velocity `γ' : ℝ → ℝ²` (`∀ᶠ s in 𝓝 t, HasDerivAt γ (γ' s) s`) and acceleration
`HasDerivAt γ' γ'' t` on a `C²` surface `σ : ℝ² → ℝ³`, the normal curvature of `σ ∘ γ` relative
to `unitNormal σ (γ t)` equals the ratio of the second and first fundamental forms evaluated on
`γ' t`. -/
theorem curveNormalCurvature_comp_eq_div {σ : ℝ² → ℝ³} {γ γ' : ℝ → ℝ²} {γ'' : ℝ²} {t : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (γ t))
    (hγ : ∀ᶠ s in 𝓝 t, HasDerivAt γ (γ' s) s) (hγ' : HasDerivAt γ' γ'' t) :
    curveNormalCurvature (σ ∘ γ) (unitNormal σ (γ t)) t =
      (∑ i : Fin 2, ∑ l : Fin 2,
          (γ' t i * γ' t l) * secondFundFormMat σ (γ t) l i) /
        (∑ i : Fin 2, ∑ l : Fin 2,
          (γ' t i * γ' t l) * firstFundForm σ (γ t) i l) := by
  let p : ℝ² := γ t
  let v : ℝ² := γ' t
  let N : ℝ³ := unitNormal σ p
  have hγt : HasDerivAt γ v t := hγ.self_of_nhds
  have hσ_ev : ∀ᶠ q in 𝓝 (γ t), ContDiffAt ℝ 2 σ q := hσ.eventually (by norm_num)
  have hcomp_ev :
      ∀ᶠ s in 𝓝 t, HasDerivAt (σ ∘ γ) (∑ i : Fin 2, γ' s i • paramTangent σ (γ s) i) s := by
    filter_upwards [hγ, hγt.continuousAt.tendsto hσ_ev] with s hγs hσs
    have hσs' : ContDiffAt ℝ 2 σ (γ s) := hσs
    have hdiff : DifferentiableAt ℝ σ (γ s) := hσs'.differentiableAt (by norm_num)
    refine (hdiff.hasFDerivAt.comp_hasDerivAt s hγs).congr_deriv ?_
    exact fderiv_eq_sum_paramTangent σ (γ s) (γ' s)
  have htan_deriv : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ paramTangent σ (γ s) i)
        (∑ l : Fin 2, v l • paramSecondDeriv σ p l i) t := by
    intro i
    have hshift : HasDerivAt (fun h : ℝ ↦ γ (t + h)) v 0 := by
      simpa [Function.comp_def] using
        hγt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add t) (by simp)
    have hcomp0 := hasDerivAt_paramTangent_comp (σ := σ) (γ := fun h ↦ γ (t + h))
      (p := p) (v := v) (by simp [p]) hshift hσ i
    have hsub : HasDerivAt (fun s : ℝ ↦ paramTangent σ (γ (t + (s - t))) i)
        (∑ l : Fin 2, v l • paramSecondDeriv σ p l i) t := by
      simpa [Function.comp_def] using
        hcomp0.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
    simpa [add_sub_cancel] using hsub
  have hcoord_deriv : ∀ i : Fin 2, HasDerivAt (fun s ↦ γ' s i) (γ'' i) t := fun i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ'
  have hterm_deriv : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ γ' s i • paramTangent σ (γ s) i)
        (v i • (∑ l : Fin 2, v l • paramSecondDeriv σ p l i) +
          γ'' i • paramTangent σ p i) t := fun i ↦
    (hcoord_deriv i).smul (htan_deriv i)
  have hsum_deriv :
      HasDerivAt (fun s ↦ ∑ i : Fin 2, γ' s i • paramTangent σ (γ s) i)
        (∑ i : Fin 2, (v i • (∑ l : Fin 2, v l • paramSecondDeriv σ p l i) +
          γ'' i • paramTangent σ p i)) t := by
    have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦ hterm_deriv i
    have hfn : (∑ i : Fin 2, fun s ↦ γ' s i • paramTangent σ (γ s) i) =
        fun s ↦ ∑ i : Fin 2, γ' s i • paramTangent σ (γ s) i := by
      funext s
      simp
    rwa [hfn] at hsum
  rw [curveNormalCurvature_eq_of_eventually_hasDerivAt hcomp_ev hsum_deriv]
  have hnum :
      inner ℝ (∑ i : Fin 2, (v i • (∑ l : Fin 2, v l • paramSecondDeriv σ p l i) +
          γ'' i • paramTangent σ p i)) N =
        ∑ i : Fin 2, ∑ l : Fin 2, (v i * v l) * secondFundFormMat σ p l i := by
    simp only [sum_inner, inner_add_left, real_inner_smul_left, inner_paramTangent_unitNormal,
      mul_zero, add_zero, Finset.mul_sum, secondFundFormMat_apply, N, p]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hden :
      ‖∑ i : Fin 2, v i • paramTangent σ p i‖ ^ 2 =
        ∑ i : Fin 2, ∑ l : Fin 2, (v i * v l) * firstFundForm σ p i l := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      firstFundForm_apply, p]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm (paramTangent σ (γ t) l) (paramTangent σ (γ t) i)]
    ring
  rw [hnum, hden]

end CurveNormalCurvature

/-! ### Developable cone and non-developable hyperbolic paraboloid witnesses -/

section DevelopableWitnesses

/-- Directrix `t ↦ (t, t², 0)` of the regular developable cone witness. -/
@[expose] def regularConeDirectrix (t : ℝ) : ℝ³ := toLp 2 ![t, t ^ 2, 0]

/-- Defining formula for `PaperLib.ParametricSurface.regularConeDirectrix`. -/
theorem regularConeDirectrix_def (t : ℝ) :
    regularConeDirectrix t = toLp 2 ![t, t ^ 2, 0] := rfl

/-- Pointwise evaluation of `PaperLib.ParametricSurface.regularConeDirectrix`. -/
@[simp, grind =]
theorem regularConeDirectrix_apply (t : ℝ) :
    regularConeDirectrix t = toLp 2 ![t, t ^ 2, 0] := rfl

/-- Generatrix `t ↦ (t / 2, t² / 2, 1)` of the regular developable cone witness. -/
@[expose] def regularConeGeneratrix (t : ℝ) : ℝ³ := toLp 2 ![t / 2, t ^ 2 / 2, 1]

/-- Defining formula for `PaperLib.ParametricSurface.regularConeGeneratrix`. -/
theorem regularConeGeneratrix_def (t : ℝ) :
    regularConeGeneratrix t = toLp 2 ![t / 2, t ^ 2 / 2, 1] := rfl

/-- Pointwise evaluation of `PaperLib.ParametricSurface.regularConeGeneratrix`. -/
@[simp, grind =]
theorem regularConeGeneratrix_apply (t : ℝ) :
    regularConeGeneratrix t = toLp 2 ![t / 2, t ^ 2 / 2, 1] := rfl

private lemma regularConeDirectrix_eq_sum :
    regularConeDirectrix = fun s : ℝ ↦
      s • (EuclideanSpace.single 0 1 : ℝ³) +
        (s * s) • (EuclideanSpace.single 1 1 : ℝ³) := by
  funext s
  ext k
  fin_cases k <;> simp [sq]

private lemma regularConeGeneratrix_eq_sum :
    regularConeGeneratrix = fun s : ℝ ↦
      ((1 / 2 : ℝ) * s) • (EuclideanSpace.single 0 1 : ℝ³) +
        ((1 / 2 : ℝ) * (s * s)) • (EuclideanSpace.single 1 1 : ℝ³) +
        EuclideanSpace.single 2 1 := by
  funext s
  ext k
  fin_cases k
  · simp
    ring
  · simp [sq]
    ring
  · simp

private lemma hasDerivAt_regularConeDirectrix (t : ℝ) :
    HasDerivAt regularConeDirectrix (toLp 2 ![1, 2 * t, 0]) t := by
  rw [regularConeDirectrix_eq_sum]
  have h0 := (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := ((hasDerivAt_id t).mul (hasDerivAt_id t)).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  refine (h0.fun_add h1).congr_deriv ?_
  ext k
  fin_cases k <;> simp
  ring

private lemma hasDerivAt_regularConeGeneratrix (t : ℝ) :
    HasDerivAt regularConeGeneratrix (toLp 2 ![1 / 2, t, 0]) t := by
  rw [regularConeGeneratrix_eq_sum]
  have h0 := ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have h2 := hasDerivAt_const t (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine ((h0.fun_add h1).fun_add h2).congr_deriv ?_
  ext k
  fin_cases k <;> simp
  ring

private lemma contDiff_regularConeDirectrix : ContDiff ℝ 2 regularConeDirectrix := by
  rw [regularConeDirectrix_eq_sum]
  exact (contDiff_id.smul contDiff_const).add ((contDiff_id.mul contDiff_id).smul contDiff_const)

private lemma contDiff_regularConeGeneratrix : ContDiff ℝ 2 regularConeGeneratrix := by
  rw [regularConeGeneratrix_eq_sum]
  exact (((contDiff_const.mul contDiff_id).smul contDiff_const).add
    ((contDiff_const.mul (contDiff_id.mul contDiff_id)).smul contDiff_const)).add contDiff_const

/-- **Cross-product normal of the regular cone witness.** At `(t, v)`,
`normalCross (ruledSurface regularConeDirectrix regularConeGeneratrix) (toLp 2 ![t, v])` equals
`(1 - v / 2) • (2t, -1, t² / 2)`. -/
theorem normalCross_regularCone (t v : ℝ) :
    normalCross (ruledSurface regularConeDirectrix regularConeGeneratrix) (toLp 2 ![t, v]) =
      (1 - v / 2) • toLp 2 ![2 * t, -1, t ^ 2 / 2] := by
  rw [normalCross_ruledSurface (hasDerivAt_regularConeDirectrix t)
    (hasDerivAt_regularConeGeneratrix t)]
  ext k
  fin_cases k
  · simp [InnerProductGeometry.cross3_apply_zero]
    ring
  · simp [InnerProductGeometry.cross3_apply_one]
    ring
  · simp [InnerProductGeometry.cross3_apply_two]
    ring

/-- **Regularity of the cone witness on `ℝ × [0, 1]`.** For all `t : ℝ` and
`v ∈ Set.Icc (0 : ℝ) 1`, the cross-product normal of `ruledSurface regularConeDirectrix
regularConeGeneratrix` at `(t, v)` is nonzero. -/
theorem normalCross_regularCone_ne_zero (t : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    normalCross (ruledSurface regularConeDirectrix regularConeGeneratrix)
      (toLp 2 ![t, v]) ≠ 0 := by
  rw [normalCross_regularCone]
  intro h
  have h1 := congrArg (fun x : ℝ³ ↦ x 1) h
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero] at h1
  linarith [hv.2]

private lemma tripleProduct3_regularCone (t : ℝ) :
    InnerProductGeometry.tripleProduct3 (deriv regularConeDirectrix t)
      (deriv regularConeGeneratrix t)
      (regularConeGeneratrix t - regularConeDirectrix t) = 0 := by
  rw [(hasDerivAt_regularConeDirectrix t).deriv, (hasDerivAt_regularConeGeneratrix t).deriv,
    InnerProductGeometry.tripleProduct3_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_one,
    InnerProductGeometry.cross3_apply_two]
  simp

/-- **Global developability of the regular cone witness.** The ruled surface generated by
`regularConeDirectrix` and `regularConeGeneratrix` is developable on all of `ℝ²` (`Set.univ`). -/
theorem isDevelopableOn_regularCone :
    IsDevelopableOn (ruledSurface regularConeDirectrix regularConeGeneratrix) Set.univ :=
  isDevelopableOn_ruledSurface_of_tripleProduct3 fun p _ ↦
    ⟨contDiff_regularConeDirectrix.contDiffAt, contDiff_regularConeGeneratrix.contDiffAt,
      tripleProduct3_regularCone (p 0)⟩

/-- **Constant unit normal along every ruling of the regular cone witness.** For all `t : ℝ` and
`v ∈ Set.Icc (0 : ℝ) 1`, `unitNormal` at `(t, v)` agrees with `unitNormal` at `(t, 0)`. -/
theorem unitNormal_regularCone_const_along_ruling (t : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    unitNormal (ruledSurface regularConeDirectrix regularConeGeneratrix) (toLp 2 ![t, v]) =
      unitNormal (ruledSurface regularConeDirectrix regularConeGeneratrix) (toLp 2 ![t, 0]) :=
  unitNormal_ruledSurface_const_along_ruling_deriv
    (hasDerivAt_regularConeDirectrix t).differentiableAt
    (hasDerivAt_regularConeGeneratrix t).differentiableAt
    (tripleProduct3_regularCone t)
    (fun _ hu ↦ normalCross_regularCone_ne_zero t hu)
    hv

/-- **Non-developability of the hyperbolic paraboloid.** The ruled hyperbolic paraboloid generated
by `hpDirectrix` and `hpGeneratrix` is not developable on `ℝ²` (`Set.univ`). -/
theorem not_isDevelopableOn_hyperbolicParaboloid :
    ¬ IsDevelopableOn (ruledSurface hpDirectrix hpGeneratrix) Set.univ := by
  intro h
  have h0 := h.gaussCurvature_eq_zero (Set.mem_univ (toLp 2 ![0, 0]))
  rw [gaussCurvature_hyperbolicParaboloid_zero] at h0
  norm_num at h0

/-- **Non-zero normal curvature witness along the cone directrix.** At `t = 0`, the directrix
`regularConeDirectrix` has normal curvature `-2` relative to the cone's unit normal at `(0, 0)`.
-/
theorem curveNormalCurvature_regularConeDirectrix_zero :
    curveNormalCurvature regularConeDirectrix
      (unitNormal (ruledSurface regularConeDirectrix regularConeGeneratrix) (toLp 2 ![0, 0])) 0 =
      -2 := by
  have hd2 : HasDerivAt (fun s : ℝ ↦ toLp 2 ![1, 2 * s, 0]) (toLp 2 ![0, 2, 0]) 0 := by
    have hfun : (fun s : ℝ ↦ (toLp 2 ![1, 2 * s, 0] : ℝ³)) =
        fun s : ℝ ↦ EuclideanSpace.single 0 1 + (2 * s) • EuclideanSpace.single 1 1 := by
      funext s
      ext k
      fin_cases k <;> simp
    rw [hfun]
    have h0 := hasDerivAt_const (0 : ℝ) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    refine (h0.fun_add h1).congr_deriv ?_
    ext k
    fin_cases k <;> simp
  rw [curveNormalCurvature_eq_of_eventually_hasDerivAt
    (Filter.Eventually.of_forall hasDerivAt_regularConeDirectrix) hd2]
  have hN : unitNormal (ruledSurface regularConeDirectrix regularConeGeneratrix)
      (toLp 2 ![0, 0]) = toLp 2 ![0, -1, 0] := by
    have hnc : normalCross (ruledSurface regularConeDirectrix regularConeGeneratrix)
        (toLp 2 ![0, 0]) = toLp 2 ![0, -1, 0] := by
      rw [normalCross_regularCone]
      ext k
      fin_cases k <;> simp
    have hnorm : ‖(toLp 2 ![0, -1, 0] : ℝ³)‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [unitNormal_def, hnc, hnorm, inv_one, one_smul]
  have hnorm_v : ‖(toLp 2 ![1, 2 * (0 : ℝ), 0] : ℝ³)‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [hN, hnorm_v, div_one, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]

end DevelopableWitnesses

end PaperLib.ParametricSurface

end
