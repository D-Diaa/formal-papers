/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.LanczosIdentity
public import PaperLib.Geometry.PseudoRiemannian.Conformal.ManifoldLanczos
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Three-Dimensional Weyl Vanishing and Constant Sectional Curvature of 3D Einstein Spaces

Vanishing of algebraic and geometric Weyl curvature tensors in dimension three (and algebraic
vanishing in all dimensions `≤ 3`) over arbitrary metric signature, together with the consequence
that every three-dimensional Einstein pseudo-Riemannian manifold has constant sectional curvature.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with all public declarations in `namespace PaperLib.PseudoRiemannian.Conformal`.

## Main results

- `eq_zero_of_isAlgebraicWeyl_of_finrank_eq_three`,
  `eq_zero_of_isAlgebraicWeyl_of_finrank_le_three`,
  `eq_zero_of_weyl_symmetries_of_finrank_eq_three`:
  vanishing of any algebraic Weyl tensor on a symmetric nondegenerate space `(V, g)` of dimension
  `≤ 3` over any field of characteristic `≠ 2`.
- `weylTensor_eq_zero_of_finrank_eq_three`, `weylEndo_eq_zero_of_finrank_eq_three`,
  `riemannTensor_eq_kulkarniNomizu_schoutenTensor_of_finrank_eq_three`,
  `weylTensor_leviCivita_eq_zero_of_finrank_eq_three`,
  `weylEndo_leviCivita_eq_zero_of_finrank_eq_three`, `weylScalar_eq_zero_of_finrank_eq_three`:
  vanishing of `weylTensor`, `weylEndo`, and `weylScalar` (and the pure Kulkarni–Nomizu
  decomposition `Rm = P ⊙ g`) on any smooth three-dimensional pseudo-Riemannian manifold.
- `curvatureTensor_eq_of_isEinsteinWith_finrank_three`,
  `riemannTensor_eq_of_isEinsteinWith_finrank_three`,
  `sectionalCurvature_eq_of_isEinsteinWith_finrank_three`,
  `curvatureTensor_leviCivita_eq_of_isEinsteinWith_finrank_three`,
  `sectionalCurvature_leviCivita_eq_of_isEinsteinWith_finrank_three`,
  `exists_const_sectionalCurvature_of_isEinstein_finrank_three`,
  `isEinsteinWith_of_curvatureTensor_eq_const`,
  `isEinsteinWith_iff_curvatureTensor_eq_finrank_three`:
  characterization of three-dimensional Einstein spaces as constant sectional curvature spaces
  (`κ = c / 2`).
- `weylTensor_minkowskiMetric3_eq_zero`, `sectionalCurvature_minkowskiMetric3_eq_zero`,
  `exists_isAlgebraicWeyl_ne_zero_finrank_four`:
  three-dimensional Minkowski applications and four-dimensional sharpness.

## References

- John M. Lee, *Introduction to Riemannian Manifolds*, Graduate Texts in Mathematics **176**,
  Springer, 2018, `doi:10.1007/978-3-319-91755-9`.
- Arthur L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete **10**,
  Springer, 1987, `doi:10.1007/978-3-540-74311-8`.
- Toby N. Bailey, Michael G. Eastwood, and A. Rod Gover, *Thomas's Structure Bundle for Conformal,
  Projective and Related Structures*, Rocky Mountain J. Math. **24** (1994), no. 4, 1191–1217,
  `doi:10.1216/rmjm/1181072333`.
- Alberto A. García, Friedrich W. Hehl, Christian Heinicke, and Alfredo Macías, *The Cotton tensor
  in Riemannian spacetimes*, Classical Quantum Gravity **21** (2004), no. 4, 1099–1118,
  `doi:10.1088/0264-9381/21/4/024`.

## Tags

Weyl curvature, Schouten tensor, Einstein manifold, sectional curvature, pseudo-Riemannian geometry,
three dimensions
-/

public section

noncomputable section

namespace PaperLib.PseudoRiemannian.Conformal

open CovariantDerivative LinearMap.BilinForm Manifold TauCeti.Manifold
open TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold

/-! ### 1. Linear-Algebraic Vanishing of Algebraic Weyl Tensors in Dimension `≤ 3` -/

section AlgebraicThreeDimWeyl

variable {K : Type*} [Field K] [NeZero (2 : K)]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [NeZero (2 : K)] [FiniteDimensional K V] in
private lemma dualBasis_of_iIsOrtho {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : LinearMap.BilinForm K V} (hnd : g.Nondegenerate) (b : Module.Basis ι K V)
    (hb : g.iIsOrtho b) (i : ι) :
    g.dualBasis hnd b i = (g (b i) (b i))⁻¹ • b i := by
  have hd : (g.dualBasis hnd b : ι → V) = fun k ↦ (g (b k) (b k))⁻¹ • b k := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff hnd b _).2 fun k j ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hjk
    · subst hjk
      exact inv_mul_cancel₀ (hb.not_isOrtho_basis_self_of_nondegenerate hnd j)
    · rw [hb (Ne.symm hjk), mul_zero]
  exact congrFun hd i

omit [NeZero (2 : K)] in
private lemma sum_ortho_eq_zero_of_isAlgebraicWeyl {ι : Type*} [Fintype ι]
    {g : LinearMap.BilinForm K V} {hnd : g.Nondegenerate}
    {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (hW : g.IsAlgebraicWeyl hnd W)
    (b : Module.Basis ι K V) (hb : g.iIsOrtho b) (u v : V) :
    ∑ m, (g (b m) (b m))⁻¹ * W (b m) u v (b m) = 0 := by
  classical
  have hsum := sum_dualBasis_eq_zero_of_isAlgebraicWeyl hW b u v
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm.trans hsum
  rw [dualBasis_of_iIsOrtho hnd b hb m, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul]

private lemma exists_orthoBasis_fin {n : ℕ} {g : LinearMap.BilinForm K V} (hg : g.IsSymm)
    (hdim : Module.finrank K V = n) :
    ∃ b : Module.Basis (Fin n) K V, g.iIsOrtho b := by
  have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  obtain ⟨b₀, hb₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hg)
  let e : Fin (Module.finrank K V) ≃ Fin n := finCongr hdim
  let b : Module.Basis (Fin n) K V := b₀.reindex e
  refine ⟨b, fun i j hij ↦ ?_⟩
  simp only [b, Module.Basis.coe_reindex]
  exact hb₀ (fun h ↦ hij (e.symm.injective h))

private lemma eq_zero_of_isAlgebraicWeyl_ortho_three
    {g : LinearMap.BilinForm K V} {hnd : g.Nondegenerate}
    {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (hW : g.IsAlgebraicWeyl hnd W)
    (b : Module.Basis (Fin 3) K V) (hb : g.iIsOrtho b) :
    W = 0 := by
  -- Step 1: Set up trace identities and kill off-diagonal mixed terms `W (b i) (b j) (b k) (b i)`.
  let d : Fin 3 → K := fun m ↦ (g (b m) (b m))⁻¹
  have hd (m : Fin 3) : d m ≠ 0 :=
    inv_ne_zero (hb.not_isOrtho_basis_self_of_nondegenerate hnd m)
  have htr (j k : Fin 3) : ∑ m : Fin 3, d m * W (b m) (b j) (b k) (b m) = 0 :=
    sum_ortho_eq_zero_of_isAlgebraicWeyl hW b hb (b j) (b k)
  have hsym (i j : Fin 3) : W (b j) (b i) (b i) (b j) = W (b i) (b j) (b j) (b i) := by
    rw [hW.antisymm_first, hW.antisymm_last, neg_neg]
  have hoff (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      W (b i) (b j) (b k) (b i) = 0 := by
    have ht := htr j k
    have hsum : ∑ m : Fin 3, d m * W (b m) (b j) (b k) (b m) =
        d i * W (b i) (b j) (b k) (b i) := by
      refine Finset.sum_eq_single i (fun m _ hmi ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      have hm : m = j ∨ m = k := by omega
      rcases hm with rfl | rfl
      · rw [hW.self_first, mul_zero]
      · rw [hW.self_last, mul_zero]
    rw [hsum] at ht
    exact (mul_eq_zero.mp ht).resolve_left (hd i)
  -- Step 2: Solve the `3 × 3` diagonal sectional system in characteristic `≠ 2`.
  have ht0 : d 1 * W (b 0) (b 1) (b 1) (b 0) + d 2 * W (b 0) (b 2) (b 2) (b 0) = 0 := by
    have h := htr 0 0
    simp only [Fin.sum_univ_three, hW.self_first, mul_zero, zero_add, hsym 0 1, hsym 0 2] at h
    exact h
  have ht1 : d 0 * W (b 0) (b 1) (b 1) (b 0) + d 2 * W (b 1) (b 2) (b 2) (b 1) = 0 := by
    have h := htr 1 1
    simp only [Fin.sum_univ_three, hW.self_first, mul_zero, add_zero, hsym 1 2] at h
    exact h
  have ht2 : d 0 * W (b 0) (b 2) (b 2) (b 0) + d 1 * W (b 1) (b 2) (b 2) (b 1) = 0 := by
    have h := htr 2 2
    simp only [Fin.sum_univ_three, hW.self_first, mul_zero, add_zero] at h
    exact h
  have h2a : (2 : K) * (d 0 * d 1 * W (b 0) (b 1) (b 1) (b 0)) = 0 := by
    linear_combination d 0 * ht0 + d 1 * ht1 - d 2 * ht2
  have ha : W (b 0) (b 1) (b 1) (b 0) = 0 := by
    have h0 := (mul_eq_zero.mp h2a).resolve_left (NeZero.ne (2 : K))
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (hd 0) (hd 1))
  have hb' : W (b 0) (b 2) (b 2) (b 0) = 0 := by
    rw [ha, mul_zero, zero_add] at ht0
    exact (mul_eq_zero.mp ht0).resolve_left (hd 2)
  have hc : W (b 1) (b 2) (b 2) (b 1) = 0 := by
    rw [ha, mul_zero, zero_add] at ht1
    exact (mul_eq_zero.mp ht1).resolve_left (hd 2)
  -- Step 3: Reduce every basis evaluation `W (b i) (b j) (b k) (b l)` to zero.
  have hdiag (i j : Fin 3) : W (b i) (b j) (b j) (b i) = 0 := by
    fin_cases i <;> fin_cases j
    · exact hW.self_first _ _ _
    · exact ha
    · exact hb'
    · rw [hsym]; exact ha
    · exact hW.self_first _ _ _
    · exact hc
    · rw [hsym]; exact hb'
    · rw [hsym]; exact hc
    · exact hW.self_first _ _ _
  have hentry (i j k l : Fin 3) : W (b i) (b j) (b k) (b l) = 0 := by
    by_cases hij : i = j
    · subst hij; exact hW.self_first _ _ _
    by_cases hkl : k = l
    · subst hkl; exact hW.self_last _ _ _
    by_cases hil : i = l
    · subst hil
      by_cases hjk : j = k
      · subst hjk; exact hdiag i j
      · exact hoff i j k hij (Ne.symm hkl) hjk
    by_cases hik : i = k
    · subst hik
      rw [hW.antisymm_last]
      by_cases hjl : j = l
      · subst hjl; rw [hdiag i j, neg_zero]
      · rw [hoff i j l hij hil hjl, neg_zero]
    · have hjk_or : j = k ∨ j = l := by omega
      rw [hW.antisymm_first]
      rcases hjk_or with hjk | hjl
      · subst hjk
        rw [hW.antisymm_last, hoff j i l (Ne.symm hij) hkl hil, neg_zero, neg_zero]
      · subst hjl
        rw [hoff j i k (Ne.symm hij) (Ne.symm hkl) hik, neg_zero]
  -- Step 4: Conclude `W = 0` by multilinearity on `b`.
  refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
  simpa using hentry i j k l

private lemma eq_zero_of_isAlgebraicWeyl_ortho_two
    {g : LinearMap.BilinForm K V} {hnd : g.Nondegenerate}
    {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (hW : g.IsAlgebraicWeyl hnd W)
    (b : Module.Basis (Fin 2) K V) (hb : g.iIsOrtho b) :
    W = 0 := by
  have hd1 : (g (b 1) (b 1))⁻¹ ≠ 0 :=
    inv_ne_zero (hb.not_isOrtho_basis_self_of_nondegenerate hnd 1)
  have ht0 := sum_ortho_eq_zero_of_isAlgebraicWeyl hW b hb (b 0) (b 0)
  simp only [Fin.sum_univ_two, hW.self_first, mul_zero, zero_add] at ht0
  have h1001 : W (b 1) (b 0) (b 0) (b 1) = 0 := (mul_eq_zero.mp ht0).resolve_left hd1
  have h0110 : W (b 0) (b 1) (b 1) (b 0) = 0 := by
    rw [hW.antisymm_first, hW.antisymm_last, neg_neg]; exact h1001
  have hdiag (i j : Fin 2) : W (b i) (b j) (b j) (b i) = 0 := by
    fin_cases i <;> fin_cases j
    · exact hW.self_first _ _ _
    · exact h0110
    · exact h1001
    · exact hW.self_first _ _ _
  have hentry (i j k l : Fin 2) : W (b i) (b j) (b k) (b l) = 0 := by
    by_cases hij : i = j
    · subst hij; exact hW.self_first _ _ _
    by_cases hkl : k = l
    · subst hkl; exact hW.self_last _ _ _
    by_cases hil : i = l
    · subst hil
      have hjk : j = k := by omega
      subst hjk; exact hdiag i j
    · have hik : i = k := by omega
      have hjl : j = l := by omega
      subst hik; subst hjl
      rw [hW.antisymm_last, hdiag i j, neg_zero]
  refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
  simpa using hentry i j k l

/-- **Linear-algebraic 3D Weyl vanishing**: on any 3-dimensional vector space `V` over a field `K`
of characteristic `≠ 2` equipped with a symmetric nondegenerate bilinear form `g`, every algebraic
Weyl tensor vanishes identically. -/
theorem eq_zero_of_isAlgebraicWeyl_of_finrank_eq_three
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : Module.finrank K V = 3)
    {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (hW : g.IsAlgebraicWeyl hnd W) :
    W = 0 := by
  obtain ⟨b, hb⟩ := exists_orthoBasis_fin hg hdim
  exact eq_zero_of_isAlgebraicWeyl_ortho_three hW b hb

/-- **Linear-algebraic Weyl vanishing in dimension `≤ 3`**: on any vector space `V` of dimension at
most `3` over a field `K` of characteristic `≠ 2` equipped with a symmetric nondegenerate bilinear
form `g`, every algebraic Weyl tensor vanishes identically. -/
theorem eq_zero_of_isAlgebraicWeyl_of_finrank_le_three
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : Module.finrank K V ≤ 3)
    {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (hW : g.IsAlgebraicWeyl hnd W) :
    W = 0 := by
  have hcases : Module.finrank K V ≤ 1 ∨ Module.finrank K V = 2 ∨ Module.finrank K V = 3 := by
    omega
  rcases hcases with h1 | h2 | h3
  · let b := Module.finBasis K V
    refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
    have hij : i = j := by ext; omega
    subst hij; simpa using hW.self_first (b i) (b k) (b l)
  · obtain ⟨b, hb⟩ := exists_orthoBasis_fin hg h2
    exact eq_zero_of_isAlgebraicWeyl_ortho_two hW b hb
  · exact eq_zero_of_isAlgebraicWeyl_of_finrank_eq_three hg hnd h3 hW

/-- Unbundled form of three-dimensional algebraic Weyl vanishing: any quadrilinear form `W` on a
3-dimensional symmetric nondegenerate space `(V, g)` satisfying first-pair antisymmetry, last-pair
antisymmetry, pair-interchange symmetry, and `(1, 4)`-metric trace-freeness is identically zero. -/
theorem eq_zero_of_weyl_symmetries_of_finrank_eq_three
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : Module.finrank K V = 3)
    {W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K}
    (h1 : ∀ u v w z, W u v w z = -W v u w z)
    (h2 : ∀ u v w z, W u v w z = -W u v z w)
    (h3 : ∀ u v w z, W u v w z = W w z u v)
    (htr : ∀ u v, g.metricTrace hnd ((W.flip u).flip v) = 0) :
    W = 0 :=
  eq_zero_of_isAlgebraicWeyl_of_finrank_eq_three hg hnd hdim
    ((LinearMap.BilinForm.isAlgebraicWeyl_iff g hnd W).2 ⟨h1, h2, h3, htr⟩)

end AlgebraicThreeDimWeyl

/-! ### 2. Vanishing of the Weyl Tensor on 3-Dimensional Pseudo-Riemannian Manifolds -/

section ManifoldThreeDimWeyl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Manifold 3D Weyl vanishing**: on any smooth 3-dimensional pseudo-Riemannian manifold `(M, g)`
of arbitrary signature with a smooth torsion-free `g`-compatible connection `cov`, the lowered
`(0, 4)` Weyl curvature tensor vanishes identically. -/
theorem weylTensor_eq_zero_of_finrank_eq_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    g.weylTensor cov x = 0 :=
  eq_zero_of_isAlgebraicWeyl_of_finrank_eq_three (g.symm x) (g.nondegenerate x)
    (by rw [TauCeti.finrank_tangentSpace, hdim])
    (hcov.isAlgebraicWeyl_weylTensor ht (by omega) x)

/-- On any smooth 3-dimensional pseudo-Riemannian manifold `(M, g)` with a smooth torsion-free
`g`-compatible connection `cov`, the `(1, 3)` Weyl endomorphism tensor vanishes identically. -/
theorem weylEndo_eq_zero_of_finrank_eq_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    g.weylEndo cov x = 0 :=
  (g.weylEndo_eq_zero_iff_weylTensor_eq_zero cov x).2
    (weylTensor_eq_zero_of_finrank_eq_three hcov ht hdim x)

/-- **Pure Schouten decomposition in dimension 3**: on any smooth 3-dimensional pseudo-Riemannian
manifold with a smooth torsion-free `g`-compatible connection, the lowered Riemann tensor equals
the Kulkarni–Nomizu product `P ⊙ g` of the Schouten tensor and the metric. -/
theorem riemannTensor_eq_kulkarniNomizu_schoutenTensor_of_finrank_eq_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    g.riemannTensor cov x = kulkarniNomizu (g.schoutenTensor cov x) (g x).toBilinForm := by
  have hW := weylTensor_eq_zero_of_finrank_eq_three hcov ht hdim x
  ext u v w z
  have hz := congr($hW u v w z)
  simpa only [g.weylTensor_apply, LinearMap.zero_apply, sub_eq_zero] using hz

/-- **Levi-Civita 3D Weyl vanishing**: the lowered `(0, 4)` Weyl tensor of the Levi-Civita
connection vanishes identically on any smooth 3-dimensional pseudo-Riemannian manifold. -/
theorem weylTensor_leviCivita_eq_zero_of_finrank_eq_three
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    g.weylTensor g.leviCivitaConnection x = 0 :=
  let hlc := g.isLeviCivitaConnection_leviCivitaConnection
  weylTensor_eq_zero_of_finrank_eq_three hlc.isMetricCompatible hlc.torsion hdim x

/-- The `(1, 3)` Weyl endomorphism tensor of the Levi-Civita connection vanishes identically on any
smooth 3-dimensional pseudo-Riemannian manifold. -/
theorem weylEndo_leviCivita_eq_zero_of_finrank_eq_three
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    g.weylEndo g.leviCivitaConnection x = 0 :=
  (g.weylEndo_eq_zero_iff_weylTensor_eq_zero g.leviCivitaConnection x).2
    (weylTensor_leviCivita_eq_zero_of_finrank_eq_three g hdim x)

/-- The quadratic Weyl curvature scalar `g.weylScalar` vanishes identically on any smooth
3-dimensional pseudo-Riemannian manifold. -/
theorem weylScalar_eq_zero_of_finrank_eq_three
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    g.weylScalar x = 0 := by
  rw [g.weylScalar_def, weylTensor_leviCivita_eq_zero_of_finrank_eq_three g hdim x,
    LinearMap.BilinForm.weylQuadScalar_zero]

/-! ### 3. Three-Dimensional Einstein Manifolds Have Constant Sectional Curvature -/

/-- **Curvature tensor of a 3-dimensional Einstein space**: if `cov` is smooth, torsion-free, and
`g`-compatible in dimension `3` with `Ric = c g`, then
`R(u, v)w = (c / 2) • (g(v, w) • u - g(u, w) • v)` everywhere. -/
theorem curvatureTensor_eq_of_isEinsteinWith_finrank_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 3) {c : ℝ} (hc : g.IsEinsteinWith cov c)
    (x : M) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = (c / 2) • (g x v w • u - g x u w • v) := by
  have hW : g.weylEndo cov x u v w = 0 := by
    rw [weylEndo_eq_zero_of_finrank_eq_three hcov ht hdim x]; simp
  have hP : g.schoutenTensor cov x = (c / 4) • (g x).toBilinForm := by
    have hP0 := schoutenTensor_eq_of_isEinsteinWith hc (by omega) x
    rw [hdim] at hP0
    have hcoeff : c / (2 * ((3 : ℝ) - 1)) = c / 4 := by ring
    simpa only [Nat.cast_ofNat, hcoeff] using hP0
  have hWeq := g.weylEndo_apply cov x u v w
  rw [hW, hP, LinearMap.BilinForm.metricOp_smul, LinearMap.BilinForm.metricOp_self,
    LinearMap.smul_apply, LinearMap.id_apply] at hWeq
  have hcurv : cov.curvatureTensor x u v w =
      g x v w • ((c / 4) • u) + ((c / 4) • (g x).toBilinForm) v w • u -
        ((c / 4) • (g x).toBilinForm) u w • v - g x u w • ((c / 4) • v) :=
    sub_eq_zero.mp hWeq.symm
  rw [hcurv]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, smul_smul,
    smul_sub]
  have h1 : (g x v w * (c / 4)) • u + (c / 4 * g x v w) • u = (c / 2 * g x v w) • u := by
    rw [← add_smul]; congr 1; ring
  have h2 : (c / 4 * g x u w) • v + (g x u w * (c / 4)) • v = (c / 2 * g x u w) • v := by
    rw [← add_smul]; congr 1; ring
  rw [sub_sub, h1, h2]

/-- Lowered `(0, 4)` Riemann tensor formula for a 3-dimensional Einstein space with `Ric = c g`. -/
theorem riemannTensor_eq_of_isEinsteinWith_finrank_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 3) {c : ℝ} (hc : g.IsEinsteinWith cov c)
    (x : M) (u v w z : TangentSpace I x) :
    g.riemannTensor cov x u v w z = (c / 2) * (g x v w * g x u z - g x u w * g x v z) := by
  rw [g.riemannTensor_apply cov x u v w z,
    curvatureTensor_eq_of_isEinsteinWith_finrank_three hcov ht hdim hc x u v w]
  simp only [map_smul, map_sub, smul_apply, _root_.sub_apply, smul_eq_mul]

/-- **3D Einstein implies constant sectional curvature**: if `cov` is smooth, torsion-free, and
`g`-compatible in dimension `3` with `Ric = c g`, then every nondegenerate 2-plane has sectional
curvature `c / 2`. -/
theorem sectionalCurvature_eq_of_isEinsteinWith_finrank_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 3) {c : ℝ} (hc : g.IsEinsteinWith cov c)
    (x : M) {u v : TangentSpace I x} (hnd : g.IsNonDegeneratePlane x u v) :
    g.sectionalCurvature cov x u v = c / 2 :=
  g.sectionalCurvature_eq_of_curvatureTensor cov x (c / 2)
    (fun a b d ↦ curvatureTensor_eq_of_isEinsteinWith_finrank_three hcov ht hdim hc x a b d) hnd

/-- Levi-Civita curvature tensor formula on a 3-dimensional Einstein space with `Ric = c g`. -/
theorem curvatureTensor_leviCivita_eq_of_isEinsteinWith_finrank_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hdim : Module.finrank ℝ E = 3) {c : ℝ}
    (hc : g.IsEinsteinWith g.leviCivitaConnection c)
    (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v w = (c / 2) • (g x v w • u - g x u w • v) :=
  let hlc := g.isLeviCivitaConnection_leviCivitaConnection
  curvatureTensor_eq_of_isEinsteinWith_finrank_three hlc.isMetricCompatible hlc.torsion hdim hc
    x u v w

/-- Levi-Civita sectional curvature on a 3-dimensional Einstein space with `Ric = c g` equals
`c / 2` on every nondegenerate 2-plane. -/
theorem sectionalCurvature_leviCivita_eq_of_isEinsteinWith_finrank_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hdim : Module.finrank ℝ E = 3) {c : ℝ}
    (hc : g.IsEinsteinWith g.leviCivitaConnection c)
    (x : M) {u v : TangentSpace I x} (hnd : g.IsNonDegeneratePlane x u v) :
    g.sectionalCurvature g.leviCivitaConnection x u v = c / 2 :=
  let hlc := g.isLeviCivitaConnection_leviCivitaConnection
  sectionalCurvature_eq_of_isEinsteinWith_finrank_three hlc.isMetricCompatible hlc.torsion hdim hc
    x hnd

/-- **Every 3-dimensional Einstein pseudo-Riemannian manifold has constant sectional curvature**. -/
theorem exists_const_sectionalCurvature_of_isEinstein_finrank_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hdim : Module.finrank ℝ E = 3) (hg : g.IsEinstein) :
    ∃ κ : ℝ, ∀ (x : M) (u v : TangentSpace I x), g.IsNonDegeneratePlane x u v →
      g.sectionalCurvature g.leviCivitaConnection x u v = κ := by
  obtain ⟨c, hc⟩ := g.isEinstein_iff.1 hg
  exact ⟨c / 2, fun x _ _ hnd ↦
    sectionalCurvature_leviCivita_eq_of_isEinsteinWith_finrank_three hdim hc x hnd⟩

/-- **Constant curvature implies Einstein** in arbitrary dimension `n`: if
`R(u, v)w = κ • (g(v, w) • u - g(u, w) • v)` everywhere, then `Ric = ((n - 1) * κ) • g`. -/
theorem isEinsteinWith_of_curvatureTensor_eq_const
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {κ : ℝ}
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    g.IsEinsteinWith cov (((Module.finrank ℝ E : ℝ) - 1) * κ) := by
  rw [g.isEinsteinWith_iff]
  intro x
  ext u v
  -- Step 1: Expand `Ric(u, v)` in a basis `b` and its `g x`-dual basis `d`.
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [g.ricciTensor_eq_sum_riemannTensor_dualBasis cov x b u v]
  change ∑ i, g.riemannTensor cov x (d i) u v (b i) = _
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g.riemannTensor cov x (d i) u v (b i) =
        κ * (g x u v * g x (d i) (b i) - g x (d i) v * g x u (b i)) := by
    rw [g.riemannTensor_apply, hR x (d i) u v]
    simp only [map_smul, map_sub, smul_apply, _root_.sub_apply, smul_eq_mul]
  -- Step 2: Evaluate the two trace sums `∑ i, g x (d i) (b i)` and
  -- `∑ i, g x (d i) v * g x u (b i)`.
  have htr1 : ∑ i, g x (d i) (b i) = (Module.finrank ℝ E : ℝ) := by
    have h := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (g x).toBilinForm
      (g.nondegenerate x) (g x).toBilinForm b
    rw [LinearMap.BilinForm.metricTrace_self] at h
    rw [← TauCeti.finrank_tangentSpace (I := I) x]
    simpa only [ContinuousLinearMap.toBilinForm_apply] using h.symm
  have hrepr : ∑ i, g x (d i) v • b i = v := by
    have hcoord (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        g x (d i) v = b.repr v i := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul]
      have hpair (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
          g x (d i) (b j) = if j = i then 1 else 0 :=
        LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b i j
      simp_rw [hpair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hcoord]; exact b.sum_repr v
  have htr2 : ∑ i, g x (d i) v * g x u (b i) = g x u v := by
    conv_rhs => rw [← hrepr]
    simp only [map_sum, map_smul, smul_eq_mul]
  -- Step 3: Combine the evaluated sums.
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, htr1, htr2]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  ring

/-- **Characterization of 3-dimensional Einstein spaces**: for a smooth torsion-free `g`-compatible
connection on a 3-dimensional pseudo-Riemannian manifold, `Ric = c g` holds everywhere if and only
if `R(u, v)w = (c / 2) • (g(v, w) • u - g(u, w) • v)` everywhere. -/
theorem isEinsteinWith_iff_curvatureTensor_eq_finrank_three
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 3) (c : ℝ) :
    g.IsEinsteinWith cov c ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.curvatureTensor x u v w = (c / 2) • (g x v w • u - g x u w • v) := by
  refine ⟨fun hc ↦ curvatureTensor_eq_of_isEinsteinWith_finrank_three hcov ht hdim hc, fun hR ↦ ?_⟩
  have hE := isEinsteinWith_of_curvatureTensor_eq_const hR
  rw [hdim] at hE
  have hcoeff : (((3 : ℕ) : ℝ) - 1) * (c / 2) = c := by push_cast; ring
  rwa [hcoeff] at hE

end ManifoldThreeDimWeyl

/-! ### 4. Three-Dimensional Minkowski Applications and Four-Dimensional Sharpness -/

section Witnesses

/-- The Levi-Civita Weyl tensor of 3-dimensional Minkowski space vanishes identically. -/
theorem weylTensor_minkowskiMetric3_eq_zero (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.weylTensor minkowskiMetric3.leviCivitaConnection x = 0 :=
  weylTensor_leviCivita_eq_zero_of_finrank_eq_three minkowskiMetric3
    (by simp [finrank_euclideanSpace]) x

/-- Every nondegenerate 2-plane in 3-dimensional Minkowski space has zero sectional curvature. -/
theorem sectionalCurvature_minkowskiMetric3_eq_zero (x : EuclideanSpace ℝ (Fin 3))
    {u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x}
    (hnd : minkowskiMetric3.IsNonDegeneratePlane x u v) :
    minkowskiMetric3.sectionalCurvature minkowskiMetric3.leviCivitaConnection x u v = 0 := by
  have h := sectionalCurvature_leviCivita_eq_of_isEinsteinWith_finrank_three
    (by simp [finrank_euclideanSpace]) isEinsteinWith_minkowskiMetric3 x hnd
  simpa using h

-- Concrete nondegenerate Lorentzian 2-plane sanity check in 3-dimensional Minkowski space.
example (x : EuclideanSpace ℝ (Fin 3)) :
    let e (i : Fin 3) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
      EuclideanSpace.basisFun (Fin 3) ℝ i
    minkowskiMetric3.IsNonDegeneratePlane x (e 0) (e 2) ∧
      minkowskiMetric3.sectionalCurvature minkowskiMetric3.leviCivitaConnection x (e 0) (e 2) =
        0 := by
  intro e
  have hnd : minkowskiMetric3.IsNonDegeneratePlane x (e 0) (e 2) :=
    (minkowskiMetric3_plane_witnesses x).2.2.1
  exact ⟨hnd, sectionalCurvature_minkowskiMetric3_eq_zero x hnd⟩

/-- **Sharpness in dimension 4**: in contrast to dimension `≤ 3`, 4-dimensional Minkowski space
admits a nonzero algebraic Weyl tensor. -/
theorem exists_isAlgebraicWeyl_ne_zero_finrank_four :
    ∃ W : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      LinearMap.BilinForm.minkowskiForm4.IsAlgebraicWeyl
          LinearMap.BilinForm.minkowskiForm4_nondegenerate W ∧ W ≠ 0 := by
  refine ⟨LinearMap.BilinForm.lorentzWeylWitness4,
    LinearMap.BilinForm.isAlgebraicWeyl_lorentzWeylWitness4, fun h0 ↦ ?_⟩
  have hne := LinearMap.BilinForm.weylQuadScalar_lorentzWeylWitness4_ne_zero
  rw [h0, LinearMap.BilinForm.weylQuadScalar_zero] at hne
  exact hne rfl

end Witnesses

end PaperLib.PseudoRiemannian.Conformal

end
