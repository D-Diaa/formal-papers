module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import PaperLib.NumericalAnalysis.SimplicialSobolev.AffineSobolev
public import PaperLib.NumericalAnalysis.SimplicialSobolev.ConformingTriangulation
public import PaperLib.NumericalAnalysis.SimplicialSobolev.PoissonLifting

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Simplicial Degree-`k` Lagrange Interpolation and Conforming `H^1` / `H_0^1` Spaces

Develops planar simplicial degree-`k` (`1 ≤ k`) Lagrange finite element interpolation and
conforming `H^1(Ω)` / `H_0^1(Ω)` finite element spaces on `Vec2 = EuclideanSpace ℝ (Fin 2)`:

1. **Local simplicial degree-`k` Lagrange interpolation**: principal lattice nodes
   `refLagrangeNode` and dual basis `refLagrangeBasis` on the reference triangle `T̂`, affine
   pushforward nodes `triangleLagrangeNode` and interpolant `triangleLagrangeInterp`, affine
   invariance, polynomial reproduction, edge restriction uniqueness, Sobolev–Morrey interpolant
   `triangleLagrangeInterpWkp`, and local error bound `exists_local_lagrangeInterp_approx_bound`.
2. **Global Lagrange interpolant and conforming `H^1` / `H_0^1` spaces**: elementwise-pasted
   interpolant `globalLagrangeInterp` / `globalLagrangeInterpLp`, conforming spaces
   `conformingLagrangeSpace` and `conformingLagrangeZeroSpace` with inter-element edge continuity
   and boundary vanishing characterizations, and Sobolev interpolants `globalLagrangeInterpW1p` /
   `globalLagrangeInterpW1p0`.

## Main declarations

* Local interpolation: `FiniteElement.SimplicialSobolev.refLagrangeNode`,
  `FiniteElement.SimplicialSobolev.refLagrangeBasis`,
  `FiniteElement.SimplicialSobolev.eq_sum_refLagrangeBasis`,
  `FiniteElement.SimplicialSobolev.triangleLagrangeNode`,
  `FiniteElement.SimplicialSobolev.triangleLagrangeInterp`,
  `FiniteElement.SimplicialSobolev.triangleLagrangeInterp_comp_triangleChart`,
  `FiniteElement.SimplicialSobolev.triangleLagrangeInterp_of_mem`,
  `FiniteElement.SimplicialSobolev.eqOn_triangleEdge_triangleLagrangeInterp`,
  `FiniteElement.SimplicialSobolev.triangleLagrangeInterpWkp`,
  `FiniteElement.SimplicialSobolev.exists_local_lagrangeInterp_approx_bound`.
* Global interpolant & conforming spaces: `FiniteElement.SimplicialSobolev.globalLagrangeInterp`,
  `FiniteElement.SimplicialSobolev.globalLagrangeInterpLp`,
  `FiniteElement.SimplicialSobolev.conformingLagrangeSpace`,
  `FiniteElement.SimplicialSobolev.mem_conformingLagrangeSpace_iff_eqOn_interiorEdge`,
  `FiniteElement.SimplicialSobolev.conformingLagrangeZeroSpace`,
  `FiniteElement.SimplicialSobolev.mem_conformingLagrangeZeroSpace_iff_eqOn_boundaryEdge`,
  `FiniteElement.SimplicialSobolev.globalLagrangeInterpW1p`,
  `FiniteElement.SimplicialSobolev.globalLagrangeInterpW1p0`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace Topology

/-! ### 1. Local Simplicial Degree-`k` Lagrange Interpolation -/

section LocalSimplicialLagrange

/-- Reference principal lattice node `x̂_α = (α_0 / k, α_1 / k) ∈ Vec2` on `T̂` for `1 ≤ k`. -/
def refLagrangeNode (k : ℕ) (_hk : 1 ≤ k) (α : MvPolynomial.PrincipalLattice 2 k) : Vec2 :=
  vec2 ((α.1 0 : ℝ) / k) ((α.1 1 : ℝ) / k)

theorem refLagrangeNode_def (k : ℕ) (hk : 1 ≤ k) (α : MvPolynomial.PrincipalLattice 2 k) :
    refLagrangeNode k hk α = vec2 ((α.1 0 : ℝ) / k) ((α.1 1 : ℝ) / k) := by rfl

@[simp, grind =] theorem refLagrangeNode_zero (k : ℕ) (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) :
    refLagrangeNode k hk α 0 = (α.1 0 : ℝ) / k := by simp [refLagrangeNode]

@[simp, grind =] theorem refLagrangeNode_one (k : ℕ) (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) :
    refLagrangeNode k hk α 1 = (α.1 1 : ℝ) / k := by simp [refLagrangeNode]

/-- Coordinate tuple `(refLagrangeNode k hk α).ofLp` equals `MvPolynomial.refSimplexNode α`. -/
theorem ofLp_refLagrangeNode_eq_refSimplexNode (k : ℕ) (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) :
    (refLagrangeNode k hk α).ofLp = MvPolynomial.refSimplexNode α := by
  ext j; fin_cases j <;> simp [MvPolynomial.refSimplexNode_apply_of_pos (by omega : 0 < k)]

/-- Every reference Lagrange node lies in the closed reference triangle `T̂`. -/
theorem refLagrangeNode_mem_closedPolyhedron (k : ℕ) (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) :
    refLagrangeNode k hk α ∈ TauCeti.closedPolyhedron refNormal refOffset := by
  rw [mem_closedPolyhedron_refNormal_iff]; have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le, div_nonneg (Nat.cast_nonneg _) hkpos.le, ?_⟩
  rw [refLagrangeNode_zero, refLagrangeNode_one, ← add_div, div_le_one hkpos]
  exact_mod_cast (by simpa [Fin.sum_univ_two] using α.2 : α.1 0 + α.1 1 ≤ k)

/-- Distinct multi-indices in `PrincipalLattice 2 k` determine distinct reference nodes. -/
theorem refLagrangeNode_injective (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (refLagrangeNode k hk) := by
  intro α β h; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); ext j; fin_cases j
  · have h0 := congrArg (fun x : Vec2 ↦ x 0) h
    simp only [refLagrangeNode_zero] at h0; exact Nat.cast_inj.mp ((div_left_inj₀ hk_ne).mp h0)
  · have h1 := congrArg (fun x : Vec2 ↦ x 1) h
    simp only [refLagrangeNode_one] at h1; exact Nat.cast_inj.mp ((div_left_inj₀ hk_ne).mp h1)

/-- Reference simplicial Lagrange basis function `ℓ̂_α ∈ Module.polyFunSubmodule Vec2 k`. -/
def refLagrangeBasis (k : ℕ) (_hk : 1 ≤ k) (α : MvPolynomial.PrincipalLattice 2 k) :
    Module.polyFunSubmodule Vec2 k :=
  ⟨fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (MvPolynomial.simplicialRefLagrange α),
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.simplicialRefLagrange α,
      MvPolynomial.simplicialRefLagrange_mem_restrictTotalDegree α, fun _ ↦ rfl⟩⟩

theorem refLagrangeBasis_def (k : ℕ) (hk : 1 ≤ k) (α : MvPolynomial.PrincipalLattice 2 k) :
    (refLagrangeBasis k hk α : Vec2 → ℝ) = fun x : Vec2 ↦
      MvPolynomial.eval x.ofLp (MvPolynomial.simplicialRefLagrange α) := by rfl

theorem refLagrangeBasis_apply (k : ℕ) (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) (x : Vec2) : (refLagrangeBasis k hk α : Vec2 → ℝ) x =
      MvPolynomial.eval x.ofLp (MvPolynomial.simplicialRefLagrange α) := by rfl

@[simp, grind =] theorem refLagrangeBasis_apply_self (k : ℕ) (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) :
    (refLagrangeBasis k hk α : Vec2 → ℝ) (refLagrangeNode k hk α) = 1 := by
  rw [refLagrangeBasis_apply, ofLp_refLagrangeNode_eq_refSimplexNode,
    MvPolynomial.eval_simplicialRefLagrange_self]

theorem refLagrangeBasis_apply_of_ne (k : ℕ) (hk : 1 ≤ k)
    {α β : MvPolynomial.PrincipalLattice 2 k} (h : α ≠ β) :
    (refLagrangeBasis k hk α : Vec2 → ℝ) (refLagrangeNode k hk β) = 0 := by
  rw [refLagrangeBasis_apply, ofLp_refLagrangeNode_eq_refSimplexNode]
  exact MvPolynomial.eval_simplicialRefLagrange_of_ne h

theorem refLagrangeBasis_apply_refLagrangeNode (k : ℕ) (hk : 1 ≤ k)
    (α β : MvPolynomial.PrincipalLattice 2 k) :
    (refLagrangeBasis k hk α : Vec2 → ℝ) (refLagrangeNode k hk β) = if α = β then 1 else 0 := by
  rw [refLagrangeBasis_apply, ofLp_refLagrangeNode_eq_refSimplexNode,
    MvPolynomial.eval_simplicialRefLagrange_refSimplexNode]

/-- **Reference Lagrange nodal expansion**: every `q ∈ Module.polyFunSubmodule Vec2 k` expands
as `q = ∑ α, q(x̂_α) • ℓ̂_α`. -/
theorem eq_sum_refLagrangeBasis (k : ℕ) (hk : 1 ≤ k) {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) : q = ∑ α : MvPolynomial.PrincipalLattice 2 k,
      q (refLagrangeNode k hk α) • (refLagrangeBasis k hk α : Vec2 → ℝ) := by
  obtain ⟨p, hp, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  ext x; rw [hpq x, MvPolynomial.eq_sum_simplicialRefLagrange hp, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul, refLagrangeBasis_apply,
    hpq (refLagrangeNode k hk α), ofLp_refLagrangeNode_eq_refSimplexNode]

@[simp] theorem sum_refLagrangeBasis (k : ℕ) (hk : 1 ≤ k) :
    ∑ α : MvPolynomial.PrincipalLattice 2 k, (refLagrangeBasis k hk α : Vec2 → ℝ) = 1 := by
  have hm := MvPolynomial.monomial_mem_restrictTotalDegree (σ := Fin 2) (R := ℝ) (m := k)
    (by simp : (0 : Fin 2 →₀ ℕ).degree ≤ k) (1 : ℝ)
  rw [MvPolynomial.monomial_zero', map_one] at hm
  simpa using (eq_sum_refLagrangeBasis k hk (q := 1)
    (Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨1, hm, fun _ ↦ by simp⟩)).symm

/-- Affine pushforward Lagrange node `x_{T, α} = Φ_T(x̂_α)` on a planar triangle `T`. -/
def triangleLagrangeNode (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    (α : MvPolynomial.PrincipalLattice 2 k) : Vec2 := triangleChart T (refLagrangeNode k hk α)

theorem triangleLagrangeNode_def (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    (α : MvPolynomial.PrincipalLattice 2 k) :
    triangleLagrangeNode k hk T α = triangleChart T (refLagrangeNode k hk α) := by rfl

@[simp] theorem triangleChart_refTriangle_apply (x : Vec2) : triangleChart refTriangle x = x := by
  rw [triangleChart_apply, refTriangle_points_zero, refTriangle_points_one,
    refTriangle_points_two]; ext i; fin_cases i <;> simp

@[simp] theorem triangleChart_refTriangle_symm_apply (x : Vec2) :
    (triangleChart refTriangle).symm x = x := by apply (triangleChart refTriangle).injective; simp

@[simp] theorem triangleLagrangeNode_refTriangle (k : ℕ) (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) : triangleLagrangeNode k hk refTriangle α =
      refLagrangeNode k hk α := by rw [triangleLagrangeNode_def, triangleChart_refTriangle_apply]

theorem triangleLagrangeNode_mem_closedInterior (k : ℕ) (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ Vec2) (α : MvPolynomial.PrincipalLattice 2 k) :
    triangleLagrangeNode k hk T α ∈ T.closedInterior := by
  rw [← triangleChart_image_refClosedPolyhedron T]
  exact ⟨refLagrangeNode k hk α, refLagrangeNode_mem_closedPolyhedron k hk α, rfl⟩

theorem triangleLagrangeNode_injective (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2) :
    Function.Injective (triangleLagrangeNode k hk T) :=
  (triangleChart T).injective.comp (refLagrangeNode_injective k hk)

/-- Local degree-`k` Lagrange interpolation operator `I_T^k v ∈ Module.polyFunSubmodule Vec2 k`
on a planar triangle `T`. -/
def triangleLagrangeInterp (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) :
    Module.polyFunSubmodule Vec2 k :=
  ∑ α : MvPolynomial.PrincipalLattice 2 k, v (triangleLagrangeNode k hk T α) •
    compAffineEquivPolyEquiv (triangleChart T).symm k (refLagrangeBasis k hk α)

theorem triangleLagrangeInterp_def (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    (v : Vec2 → ℝ) : triangleLagrangeInterp k hk T v =
      ∑ α : MvPolynomial.PrincipalLattice 2 k, v (triangleLagrangeNode k hk T α) •
        compAffineEquivPolyEquiv (triangleChart T).symm k (refLagrangeBasis k hk α) := by rfl

theorem triangleLagrangeInterp_apply (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    (v : Vec2 → ℝ) (x : Vec2) : (triangleLagrangeInterp k hk T v : Vec2 → ℝ) x =
      ∑ α : MvPolynomial.PrincipalLattice 2 k, v (triangleLagrangeNode k hk T α) *
        (refLagrangeBasis k hk α : Vec2 → ℝ) ((triangleChart T).symm x) := by
  rw [triangleLagrangeInterp_def, Submodule.coe_sum, Finset.sum_apply]; refine Finset.sum_congr
    rfl fun α _ ↦ by rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      coe_compAffineEquivPolyEquiv_apply, Function.comp_apply]

@[simp] theorem triangleLagrangeInterp_apply_node (k : ℕ) (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) (β : MvPolynomial.PrincipalLattice 2 k) :
    (triangleLagrangeInterp k hk T v : Vec2 → ℝ) (triangleLagrangeNode k hk T β) =
      v (triangleLagrangeNode k hk T β) := by
  classical rw [triangleLagrangeInterp_apply]; simp_rw [triangleLagrangeNode_def,
    AffineEquiv.symm_apply_apply, refLagrangeBasis_apply_refLagrangeNode]; simp

@[simp] theorem triangleLagrangeInterp_zero (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2) :
    triangleLagrangeInterp k hk T 0 = 0 := by ext x; simp [triangleLagrangeInterp_apply]

theorem triangleLagrangeInterp_add (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    (v₁ v₂ : Vec2 → ℝ) : triangleLagrangeInterp k hk T (v₁ + v₂) =
      triangleLagrangeInterp k hk T v₁ + triangleLagrangeInterp k hk T v₂ := by
  ext x; simp [triangleLagrangeInterp_apply, add_mul, Finset.sum_add_distrib]

theorem triangleLagrangeInterp_sub (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    (v₁ v₂ : Vec2 → ℝ) : triangleLagrangeInterp k hk T (v₁ - v₂) =
      triangleLagrangeInterp k hk T v₁ - triangleLagrangeInterp k hk T v₂ := by
  ext x; simp [triangleLagrangeInterp_apply, sub_mul, Finset.sum_sub_distrib]

theorem triangleLagrangeInterp_smul (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    (c : ℝ) (v : Vec2 → ℝ) : triangleLagrangeInterp k hk T (c • v) =
      c • triangleLagrangeInterp k hk T v := by
  ext x; simp [triangleLagrangeInterp_apply, mul_assoc, Finset.mul_sum]

/-- **Affine invariance** of degree-`k` simplicial Lagrange interpolation:
`(I_T^k v) ∘ Φ_T = I_{T̂}^k (v ∘ Φ_T)`. -/
theorem triangleLagrangeInterp_comp_triangleChart (k : ℕ) (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) :
    (triangleLagrangeInterp k hk T v : Vec2 → ℝ) ∘ triangleChart T =
      (triangleLagrangeInterp k hk refTriangle (v ∘ triangleChart T) : Vec2 → ℝ) := by
  ext x; simp [triangleLagrangeInterp_apply, triangleLagrangeNode_def]

/-- **Polynomial reproduction**: `I_T^k q = q` for every `q ∈ Module.polyFunSubmodule Vec2 k`. -/
theorem triangleLagrangeInterp_of_mem (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    (triangleLagrangeInterp k hk T q : Vec2 → ℝ) = q := by
  have href : (triangleLagrangeInterp k hk refTriangle (q ∘ triangleChart T) : Vec2 → ℝ) =
      q ∘ triangleChart T := by
    ext x; rw [triangleLagrangeInterp_apply]; have hsum := congrFun
      (eq_sum_refLagrangeBasis k hk (comp_affineEquiv_mem_polyFunSubmodule hq (triangleChart T))) x
    rw [Finset.sum_apply] at hsum
    exact (Finset.sum_congr rfl fun α _ ↦ by simp [Pi.smul_apply, smul_eq_mul]).trans hsum.symm
  ext x; have hinv := congrFun (triangleLagrangeInterp_comp_triangleChart k hk T q)
    ((triangleChart T).symm x)
  rwa [Function.comp_apply, AffineEquiv.apply_symm_apply, href, Function.comp_apply,
    AffineEquiv.apply_symm_apply] at hinv

private lemma segment_eq_segment_endpoints' {a b c d : Vec2} (hab : a ≠ b)
    (heq : segment ℝ a b = segment ℝ c d) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hpar : ∀ {p q x : Vec2}, x ∈ segment ℝ p q →
      ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q = x := fun hx ↦ by rwa [segment_eq_image] at hx
  obtain ⟨tc, ⟨htc0, htc1⟩, htc⟩ := hpar (heq ▸ left_mem_segment ℝ c d)
  obtain ⟨td, ⟨htd0, htd1⟩, htd⟩ := hpar (heq ▸ right_mem_segment ℝ c d)
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hpar (heq.symm ▸ left_mem_segment ℝ a b)
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hpar (heq.symm ▸ right_mem_segment ℝ a b)
  have ha_s : (1 - u) * tc + u * td = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - u) • c + u • d - a = ((1 - u) * tc + u * td) • (b - a) := by
      rw [← htc, ← htd]; module
    rw [hu, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab.symm)
  have hb_s : (1 - v) * (1 - tc) + v * (1 - td) = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - v) • c + v • d - b = ((1 - v) * (1 - tc) + v * (1 - td)) • (a - b) := by
      rw [← htc, ← htd]; module
    rw [hv, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab)
  have ha_c : tc = 0 ∨ td = 0 := by
    have h2 : u * td = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) htc0, mul_nonneg hu0 htd0]
    rcases eq_or_ne u 0 with rfl | hne
    · exact Or.inl (by linarith)
    · exact Or.inr ((mul_eq_zero.mp h2).resolve_left hne)
  have hb_c : tc = 1 ∨ td = 1 := by
    have h2 : v * (1 - td) = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr htc1),
        mul_nonneg hv0 (sub_nonneg.mpr htd1)]
    rcases eq_or_ne v 0 with rfl | hne
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [(mul_eq_zero.mp h2).resolve_left hne])
  rcases ha_c with htc' | htd' <;> rcases hb_c with htc'' | htd''
  · linarith
  · exact Or.inl ⟨by rw [← htc, htc']; module, by rw [← htd, htd'']; module⟩
  · exact Or.inr ⟨by rw [← htc, htc'']; module, by rw [← htd, htd']; module⟩
  · linarith

private lemma exists_triangleLagrangeNode_on_segment (k : ℕ) (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {a b : Vec2}
    (he : triangleEdge T i = segment ℝ a b) (m : ℕ) (hm : m ≤ k) :
    ∃ α : MvPolynomial.PrincipalLattice 2 k,
      triangleLagrangeNode k hk T α = (1 - (m : ℝ) / k) • a + ((m : ℝ) / k) • b := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_cast : ∀ n ≤ k, ((k - n : ℕ) : ℝ) / k = 1 - (n : ℝ) / k := fun n hn ↦ by
    rw [Nat.cast_sub hn, sub_div, div_self hk_ne]
  have hedge : ∀ (n : ℕ) (hn : n ≤ k), ∃ α : MvPolynomial.PrincipalLattice 2 k,
      triangleLagrangeNode k hk T α =
        (1 - (n : ℝ) / k) • T.points (i + 1) + ((n : ℝ) / k) • T.points (i + 2) := fun n hn ↦ by
    obtain ⟨α, hα⟩ : ∃ α : MvPolynomial.PrincipalLattice 2 k, refLagrangeNode k hk α =
        (1 - (n : ℝ) / k) • refTriangle.points (i + 1) +
          ((n : ℝ) / k) • refTriangle.points (i + 2) := by
      fin_cases i
      · refine ⟨⟨fun j : Fin 2 ↦ if j = 0 then k - n else n, by simp [Fin.sum_univ_two]; omega⟩, ?_⟩
        ext j; fin_cases j <;> simp [refLagrangeNode_zero, refLagrangeNode_one, hsub_cast n hn]
      · refine ⟨⟨fun j : Fin 2 ↦ if j = 0 then 0 else k - n, by simp [Fin.sum_univ_two]⟩, ?_⟩
        ext j; fin_cases j <;> simp [refLagrangeNode_zero, refLagrangeNode_one, hsub_cast n hn]
      · refine ⟨⟨fun j : Fin 2 ↦ if j = 0 then n else 0, by simp; omega⟩, ?_⟩
        ext j; fin_cases j <;> simp [refLagrangeNode_zero, refLagrangeNode_one]
    refine ⟨α, ?_⟩; rw [triangleLagrangeNode_def, hα]
    simpa [AffineMap.lineMap_apply_module, triangleChart_points] using
      (triangleChart T).toAffineMap.apply_lineMap (refTriangle.points (i + 1))
        (refTriangle.points (i + 2)) ((n : ℝ) / k)
  rcases segment_eq_segment_endpoints' (T.independent.injective.ne (by fin_cases i <;> decide) :
        T.points (i + 1) ≠ T.points (i + 2)) (by simpa [triangleEdge_def] using he) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hedge m hm
  · obtain ⟨α, hα⟩ := hedge (k - m) (Nat.sub_le k m)
    exact ⟨α, hα.trans (by rw [hsub_cast m hm]; module)⟩

private lemma exists_univariate_poly_along_line {k : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (a b : Vec2) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ t : ℝ, P.eval t = q ((1 - t) • a + t • b) := by
  obtain ⟨p, hp, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  let φ : Fin 2 → Polynomial ℝ := fun j ↦
    Polynomial.C (a j) * (1 - Polynomial.X) + Polynomial.C (b j) * Polynomial.X
  have hφ_deg : ∀ j : Fin 2, (φ j).natDegree ≤ 1 := fun j ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]; exact (Polynomial.natDegree_sub_le _ _).trans (by
        simp))) (Polynomial.natDegree_mul_le.trans (by simp)))
  refine ⟨MvPolynomial.aeval φ p, ?_, fun t ↦ ?_⟩
  · rw [MvPolynomial.restrictTotalDegree_eq_span] at hp
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
        rw [map_add]; exact (Polynomial.natDegree_add_le _ _).trans (max_le h₁ h₂))
      (fun c _ _ h₁ ↦ by rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_C]; exact (Polynomial.natDegree_C_mul_le c _).trans h₁) hp
    rintro _ ⟨s, hs, rfl⟩; change Finsupp.degree s ≤ k at hs
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    exact (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hφ_deg j))).trans
      (by simpa only [mul_one, Finsupp.degree_apply] using hs))
  · rw [hpq ((1 - t) • a + t • b)]; clear hp hpq; induction p using MvPolynomial.induction_on with
    | C c => simp
    | add _ _ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, ih₁, ih₂, map_add]
    | mul_X _ j ih =>
      rw [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, ih, map_mul, MvPolynomial.eval_X]
      simp only [φ, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]; ring

/-- **Inter-element edge restriction uniqueness**: if `triangleEdge T₁ i₁ = triangleEdge T₂ i₂`
and `v₁`, `v₂` agree pointwise on that shared edge, then `(I_{T₁}^k v₁)` and `(I_{T₂}^k v₂)`
agree pointwise along the entire shared edge. -/
theorem eqOn_triangleEdge_triangleLagrangeInterp (k : ℕ) (hk : 1 ≤ k)
    {T₁ T₂ : Affine.Triangle ℝ Vec2} {i₁ i₂ : Fin 3} (he : triangleEdge T₁ i₁ = triangleEdge T₂ i₂)
    {v₁ v₂ : Vec2 → ℝ} (hv : Set.EqOn v₁ v₂ (triangleEdge T₁ i₁)) :
    Set.EqOn (triangleLagrangeInterp k hk T₁ v₁ : Vec2 → ℝ)
      (triangleLagrangeInterp k hk T₂ v₂ : Vec2 → ℝ) (triangleEdge T₁ i₁) := by
  let a := T₁.points (i₁ + 1); let b := T₁.points (i₁ + 2)
  obtain ⟨P, hdeg, hP⟩ := exists_univariate_poly_along_line (Submodule.sub_mem _
    (triangleLagrangeInterp k hk T₁ v₁).2 (triangleLagrangeInterp k hk T₂ v₂).2) a b
  have hP0 : P = 0 := by
    by_contra hne; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    let S : Finset ℝ := (Finset.range (k + 1)).image (fun m : ℕ ↦ (m : ℝ) / k)
    have hcard : S.card = k + 1 := by rw [Finset.card_image_of_injective _ fun m₁ m₂ h ↦ by
      simp only [div_left_inj₀ hk_ne, Nat.cast_inj] at h; exact h, Finset.card_range]
    have hsub : S ⊆ P.roots.toFinset := by
      intro r hr; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hxm_seg : (1 - (m : ℝ) / k) • a + ((m : ℝ) / k) • b ∈ triangleEdge T₁ i₁ := by
        rw [triangleEdge_def, segment_eq_image]; exact ⟨(m : ℝ) / k,
          ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le, (div_le_one hkpos).mpr (by exact_mod_cast hmk)⟩,
          rfl⟩
      obtain ⟨α₁, hα₁⟩ := exists_triangleLagrangeNode_on_segment k hk T₁ i₁ rfl m hmk
      obtain ⟨α₂, hα₂⟩ := exists_triangleLagrangeNode_on_segment k hk T₂ i₂ he.symm m hmk
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
      rw [Polynomial.IsRoot.def, hP ((m : ℝ) / k), Pi.sub_apply, ← hα₁,
        triangleLagrangeInterp_apply_node, hα₁, ← hα₂,
        triangleLagrangeInterp_apply_node, hα₂, hv hxm_seg, sub_self]
    have hle := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' P)); omega
  intro x hx; rw [triangleEdge_def, segment_eq_image] at hx; obtain ⟨t, _, rfl⟩ := hx
  exact sub_eq_zero.mp ((hP t).symm.trans (by rw [hP0, Polynomial.eval_zero]))

theorem eqOn_triangleEdge_triangleLagrangeInterp_self (k : ℕ) (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {v₁ v₂ : Vec2 → ℝ}
    (hv : Set.EqOn v₁ v₂ (triangleEdge T i)) :
    Set.EqOn (triangleLagrangeInterp k hk T v₁ : Vec2 → ℝ)
      (triangleLagrangeInterp k hk T v₂ : Vec2 → ℝ) (triangleEdge T i) :=
  eqOn_triangleEdge_triangleLagrangeInterp k hk rfl hv

theorem eqOn_zero_triangleEdge_triangleLagrangeInterp (k : ℕ) (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {v : Vec2 → ℝ}
    (hv : Set.EqOn v 0 (triangleEdge T i)) :
    Set.EqOn (triangleLagrangeInterp k hk T v : Vec2 → ℝ) 0 (triangleEdge T i) := fun x hx ↦ by
  simpa using eqOn_triangleEdge_triangleLagrangeInterp_self k hk T i hv hx

/-- Preimage identity `(refOpenPolyhedron : Set Vec2) = (triangleChart T) ⁻¹' openTriangle T`. -/
theorem preimage_triangleChart_openTriangle (T : Affine.Triangle ℝ Vec2) :
    (refOpenPolyhedron : Set Vec2) = (triangleChart T) ⁻¹' (openTriangle T) :=
  (triangleChart_image_refOpenPolyhedron T ▸
    Set.preimage_image_eq _ (triangleChart T).injective).symm

/-- Local Sobolev–Morrey degree-`k` Lagrange interpolant
`I_T^k u ∈ Module.polyFunSubmodule Vec2 k` for `u ∈ W^{m, 2}(openTriangle T)` (`2 ≤ m`). -/
def triangleLagrangeInterpWkp (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    {m : ℕ} (hm : 2 ≤ m) (u : TauCeti.Wkp volume (openTriangleOpens T) 2 m) :
    Module.polyFunSubmodule Vec2 k := ∑ α : MvPolynomial.PrincipalLattice 2 k,
    refMorreyContinuousL (compAffineEquivWkpL (triangleChart T)
        (preimage_triangleChart_openTriangle T) 2 (lowerOrderN (openTriangleOpens T) hm u))
      ⟨refLagrangeNode k hk α, refLagrangeNode_mem_closedPolyhedron k hk α⟩ •
    compAffineEquivPolyEquiv (triangleChart T).symm k (refLagrangeBasis k hk α)

theorem triangleLagrangeInterpWkp_def (k : ℕ) (hk : 1 ≤ k) (T : Affine.Triangle ℝ Vec2)
    {m : ℕ} (hm : 2 ≤ m) (u : TauCeti.Wkp volume (openTriangleOpens T) 2 m) :
    triangleLagrangeInterpWkp k hk T hm u = ∑ α : MvPolynomial.PrincipalLattice 2 k,
        refMorreyContinuousL (compAffineEquivWkpL (triangleChart T)
            (preimage_triangleChart_openTriangle T) 2 (lowerOrderN (openTriangleOpens T) hm u))
          ⟨refLagrangeNode k hk α, refLagrangeNode_mem_closedPolyhedron k hk α⟩ •
        compAffineEquivPolyEquiv (triangleChart T).symm k (refLagrangeBasis k hk α) := by rfl

private def refLagrangeInterpWkpL (k : ℕ) (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.Wkp volume refOpenPolyhedron 2 m →L[ℝ] TauCeti.Wkp volume refOpenPolyhedron 2 m :=
  ∑ α : MvPolynomial.PrincipalLattice 2 k, ((ContinuousMap.evalCLM ℝ
        ⟨refLagrangeNode k hk α, refLagrangeNode_mem_closedPolyhedron k hk α⟩).comp
      (refMorreyContinuousL.comp (lowerOrderNL refOpenPolyhedron hm))).smulRight
      (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m k (refLagrangeBasis k hk α))

private lemma refLagrangeInterpWkpL_fixes_polyFunToWkpLM (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (hm : 2 ≤ m) (hmk : m ≤ k + 1) (q : Module.polyFunSubmodule Vec2 (m - 1)) :
    refLagrangeInterpWkpL k hk hm
        (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) =
      polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q := by
  let qk : Module.polyFunSubmodule Vec2 k :=
    Submodule.inclusion (Module.polyFunSubmodule_mono (by omega : m - 1 ≤ k)) q
  rw [← polyFunToWkpLM_inclusion refOpenPolyhedron isBounded_refOpenPolyhedron m
    (by omega : m - 1 ≤ k) q]
  simp_rw [refLagrangeInterpWkpL, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, ← map_smul, ← map_sum]
  refine congrArg (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m k)
    (Subtype.ext (funext fun x ↦ ?_)); rw [Submodule.coe_sum, Finset.sum_apply]
  have hsum := congrFun (eq_sum_refLagrangeBasis k hk qk.2) x; rw [Finset.sum_apply] at hsum
  refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans hsum.symm
  rw [← lowerOrderN_def, lowerOrderN_polyFunToWkpLM, refMorreyContinuousL_polyFunToWkpLM,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma compAffineEquivWkpL_polyFunToWkpLM_triangleLagrangeInterpWkp (k : ℕ) (hk : 1 ≤ k)
    (T : Affine.Triangle ℝ Vec2) {m : ℕ} (hm : 2 ≤ m)
    (u : TauCeti.Wkp volume (openTriangleOpens T) 2 m) :
    compAffineEquivWkpL (triangleChart T) (preimage_triangleChart_openTriangle T) m
        (polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
          (triangleLagrangeInterpWkp k hk T hm u)) = refLagrangeInterpWkpL k hk hm
        (compAffineEquivWkpL (triangleChart T) (preimage_triangleChart_openTriangle T) m u) := by
  rw [compAffineEquivWkpL_polyFunToWkpLM (triangleChart T) (preimage_triangleChart_openTriangle T)
    isBounded_refOpenPolyhedron (isBounded_openTriangle T) m k]
  simp_rw [refLagrangeInterpWkpL, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, ← map_smul, ← map_sum]
  refine congrArg (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m k)
    (Subtype.ext (funext fun x ↦ ?_))
  change (triangleLagrangeInterpWkp k hk T hm u : Vec2 → ℝ) (triangleChart T x) = _
  rw [triangleLagrangeInterpWkp_def, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_sum,
    Finset.sum_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, coe_compAffineEquivPolyEquiv_apply,
    Function.comp_apply, AffineEquiv.symm_apply_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, ← lowerOrderN_def, lowerOrderN_compAffineEquivWkpL]

/-- **Local simplicial Lagrange interpolation error bound**: for `1 ≤ k`, `2 ≤ m ≤ k + 1`,
`0 ≤ r ≤ m`, and `σ > 0`, there exists `C_Lag > 0` depending only on `k`, `m`, and `σ` such that
for every `σ`-shape-regular planar triangle `T` and every `u ∈ W^{m, 2}(openTriangle T)`,
`|u - I_T^k u|_{W^{r, 2}(openTriangle T)} ≤ C_Lag * h_T^{m - r} * |u|_{W^{m, 2}(openTriangle T)}`.
-/
theorem exists_local_lagrangeInterp_approx_bound (k m r : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hmk : m ≤ k + 1) (hrm : r ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C_Lag > 0, ∀ (T : Affine.Triangle ℝ Vec2), IsShapeRegularTriangle σ T →
      ∀ (u : TauCeti.Wkp volume (openTriangleOpens T) 2 m),
      sobolevSeminorm (openTriangleOpens T) r m hrm
          (u - polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
            (triangleLagrangeInterpWkp k hk T hm u)) ≤ C_Lag * triangleDiam T ^ (m - r) *
          sobolevSeminorm (openTriangleOpens T) m m le_rfl u := by
  obtain ⟨C_ref, hC_ref, hBH⟩ := exists_sobolevSeminorm_sub_le_of_fixes_polyFunToWkpLM
    (by omega : 1 ≤ m) (refLagrangeInterpWkpL k hk hm)
    (refLagrangeInterpWkpL_fixes_polyFunToWkpLM k hk hm hmk)
  refine ⟨triangleScaleConst σ r * C_ref * triangleScaleConst σ m,
    mul_pos (mul_pos (triangleScaleConst_pos hσ r) hC_ref) (triangleScaleConst_pos hσ m),
    fun T hreg u ↦ ?_⟩
  let Φ := triangleChart T; let hpre := preimage_triangleChart_openTriangle T
  let h := triangleDiam T; have hh : 0 < h := triangleDiam_pos T
  have hdet_lo : 2 * h ^ 2 / σ ≤ |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| := by
    rw [abs_det_triangleChart_linear]; have h1 := hreg.triangleDiam_sq_div_le_triangleArea
    dsimp only [h] at *; linarith [show 2 * (h ^ 2 / σ) = 2 * h ^ 2 / σ by ring]
  have hdet_hi : |LinearMap.det (Φ.linear : Vec2 →ₗ[ℝ] Vec2)| ≤ (Real.sqrt 3 / 2) * h ^ 2 := by
    rw [abs_det_triangleChart_linear]
    have h2 := triangleArea_le_sqrt_three_div_four_mul_triangleDiam_sq T
    dsimp only [h] at *; linarith
  let p_T := polyFunToWkpLM (openTriangleOpens T) (isBounded_openTriangle T) m k
    (triangleLagrangeInterpWkp k hk T hm u); let u_hat := compAffineEquivWkpL Φ hpre m u
  have hstep1 := (sobolevSeminorm_compAffineEquivWkpL_shapeRegular_bounds Φ hpre hh hσ
    (opNorm_triangleChart_linear_le T) hreg.opNorm_triangleChart_symm_linear_le
    hdet_lo hdet_hi hrm (u - p_T)).2
  rw [map_sub, compAffineEquivWkpL_polyFunToWkpLM_triangleLagrangeInterpWkp] at hstep1
  have hstep3 := (sobolevSeminorm_compAffineEquivWkpL_shapeRegular_bounds Φ hpre hh hσ
    (opNorm_triangleChart_linear_le T) hreg.opNorm_triangleChart_symm_linear_le
    hdet_lo hdet_hi le_rfl u).1
  have hpow : h ^ (1 - (r : ℤ)) * (h ^ (m : ℤ) * h⁻¹) = h ^ (m - r) := by
    rw [← zpow_natCast h (m - r), Nat.cast_sub hrm, zpow_sub₀ hh.ne', zpow_one,
      zpow_sub₀ hh.ne', zpow_natCast, zpow_natCast]; field_simp [hh.ne']
  have hc0 : 0 ≤ triangleScaleConst σ r * h ^ (1 - (r : ℤ)) :=
    mul_nonneg (triangleScaleConst_pos hσ r).le (zpow_nonneg hh.le _)
  calc sobolevSeminorm (openTriangleOpens T) r m hrm (u - p_T)
      ≤ triangleScaleConst σ r * h ^ (1 - (r : ℤ)) * sobolevSeminorm refOpenPolyhedron r m hrm
          (u_hat - refLagrangeInterpWkpL k hk hm u_hat) := hstep1
    _ ≤ triangleScaleConst σ r * h ^ (1 - (r : ℤ)) * (C_ref *
          sobolevSeminorm refOpenPolyhedron m m le_rfl u_hat) :=
        mul_le_mul_of_nonneg_left (hBH u_hat r hrm) hc0
    _ ≤ triangleScaleConst σ r * h ^ (1 - (r : ℤ)) * (C_ref * (triangleScaleConst σ m *
          h ^ (m : ℤ) * h⁻¹ * sobolevSeminorm (openTriangleOpens T) m m le_rfl u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hC_ref.le) hc0
    _ = (triangleScaleConst σ r * C_ref * triangleScaleConst σ m) * h ^ (m - r) *
          sobolevSeminorm (openTriangleOpens T) m m le_rfl u := by rw [← hpow]; ring
end LocalSimplicialLagrange

/-! ### 2. Global Lagrange Interpolant and Conforming `H^1` / `H_0^1` Spaces -/
section GlobalLagrangeAndConformingSpaces
private abbrev H1 (Omega : Opens Vec2) := TauCeti.W1p volume Omega 2

private abbrev Hm (Omega : Opens Vec2) (m : ℕ) := TauCeti.Wkp volume Omega 2 m

private abbrev Mesh2 := Finset (Affine.Triangle ℝ Vec2)

private abbrev Conf2 (Omega : Opens Vec2) (mesh : Mesh2) :=
  IsConformingTriangulation2D (Omega : Set Vec2) mesh

private lemma openTri_sub {Omega : Opens Vec2} {mesh : Mesh2} (hconf : Conf2 Omega mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
  fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT

private lemma isCompact_closure_of_isConformingTriangulation2D {Omega : Opens Vec2}
    {mesh : Mesh2} (hconf : Conf2 Omega mesh) : IsCompact (closure (Omega : Set Vec2)) :=
  hconf.1 ▸ mesh.isCompact_biUnion fun T _ ↦ T.isCompact_closedInterior

private lemma isFiniteMeasure_restrict_of_isConformingTriangulation2D {Omega : Opens Vec2}
    {mesh : Mesh2} (hconf : Conf2 Omega mesh) :
    IsFiniteMeasure (volume.restrict (Omega : Set Vec2)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt
        (isCompact_closure_of_isConformingTriangulation2D hconf).measure_lt_top⟩

private lemma isCompact_segment' (a b : Vec2) : IsCompact (segment ℝ a b) :=
  segment_eq_image ℝ a b ▸ isCompact_Icc.image (((continuous_const.sub continuous_id).smul
    continuous_const).add (continuous_id.smul continuous_const))

private lemma triangleEdge_subset_closedInterior' (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge T i ⊆ T.closedInterior := by
  rw [triangleEdge_def, ← T.convexHull_eq_closedInterior]; exact (convex_convexHull ℝ
    _).segment_subset (subset_convexHull ℝ _ ⟨i + 1, rfl⟩) (subset_convexHull ℝ _ ⟨i + 2, rfl⟩)

private lemma edge_endpoints_ne (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    T.points (i + 1) ≠ T.points (i + 2) := T.independent.injective.ne (by fin_cases i <;> decide)

private lemma exists_triangleEdge_of_points_ne' (T : Affine.Triangle ℝ Vec2) {a b : Fin 3}
    (hab : a ≠ b) : ∃ l : Fin 3, segment ℝ (T.points a) (T.points b) = triangleEdge T l := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · exact ⟨2, by rw [triangleEdge_def]; rfl⟩
  · exact ⟨1, by rw [triangleEdge_def, segment_symm]; rfl⟩
  · exact ⟨2, by rw [triangleEdge_def, segment_symm]; rfl⟩
  · exact ⟨0, by rw [triangleEdge_def]; rfl⟩
  · exact ⟨1, by rw [triangleEdge_def]; rfl⟩
  · exact ⟨0, by rw [triangleEdge_def, segment_symm]; rfl⟩

private lemma closedInterior_subset_closure_of_mem {Omega : Opens Vec2} {mesh : Mesh2}
    (hconf : Conf2 Omega mesh) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    T.closedInterior ⊆ closure (Omega : Set Vec2) := hconf.1 ▸ subset_biUnion_of_mem hT

/-- Global continuous degree-`k` simplicial Lagrange interpolant `I_h^k v : Vec2 → ℝ` on a
planar mesh, agreeing with `(triangleLagrangeInterp k hk T v)` on `T.closedInterior`. -/
def globalLagrangeInterp (k : ℕ) (hk : 1 ≤ k) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (v : Vec2 → ℝ) (x : Vec2) : ℝ := by
  classical exact if h : ∃ T ∈ mesh, x ∈ T.closedInterior then
    (triangleLagrangeInterp k hk h.choose v : Vec2 → ℝ) x else 0

theorem globalLagrangeInterp_def (k : ℕ) (hk : 1 ≤ k) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (v : Vec2 → ℝ) : globalLagrangeInterp k hk mesh v = fun x : Vec2 ↦ by
      classical exact if h : ∃ T ∈ mesh, x ∈ T.closedInterior then
        (triangleLagrangeInterp k hk h.choose v : Vec2 → ℝ) x else 0 := by rfl

private lemma triangleLagrangeInterp_eq_of_conforming_mem {k : ℕ} (hk : 1 ≤ k) {D : Set Vec2}
    {mesh : Mesh2} (hconf : IsConformingTriangulation2D D mesh) {T₁ T₂ : Affine.Triangle ℝ Vec2}
    (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {x : Vec2} (hx₁ : x ∈ T₁.closedInterior)
    (hx₂ : x ∈ T₂.closedInterior) (v : Vec2 → ℝ) :
    (triangleLagrangeInterp k hk T₁ v : Vec2 → ℝ) x =
      (triangleLagrangeInterp k hk T₂ v : Vec2 → ℝ) x := by
  by_cases hT : T₁ = T₂; · subst hT; rfl
  rcases hconf.2.2 T₁ hT₁ T₂ hT₂ hT with hemp | ⟨i, j, hij, hsing⟩ |
      ⟨i₁, i₂, j₁, j₂, hi12, hj12, hp1, hp2, hseg⟩
  · rw [Set.ext_iff] at hemp; exact False.elim ((hemp x).mp ⟨hx₁, hx₂⟩)
  · have hxi : x = T₁.points i := mem_singleton_iff.mp (hsing ▸ ⟨hx₁, hx₂⟩)
    have hxj : x = T₂.points j := hxi.trans hij
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnode : ∀ (T : Affine.Triangle ℝ Vec2) (l : Fin 3),
        ∃ α : MvPolynomial.PrincipalLattice 2 k, triangleLagrangeNode k hk T α = T.points l :=
      fun T l ↦ by fin_cases l <;>
        [obtain ⟨α, hα⟩ := exists_triangleLagrangeNode_on_segment k hk T 1 rfl k le_rfl;
         obtain ⟨α, hα⟩ := exists_triangleLagrangeNode_on_segment k hk T 2 rfl k le_rfl;
         obtain ⟨α, hα⟩ := exists_triangleLagrangeNode_on_segment k hk T 0 rfl k le_rfl] <;>
        exact ⟨α, hα.trans (by rw [div_self hk_ne]; simp)⟩
    obtain ⟨α₁, hα₁⟩ := hnode T₁ i; obtain ⟨α₂, hα₂⟩ := hnode T₂ j
    rw [hxi, ← hα₁, triangleLagrangeInterp_apply_node, hα₁, ← hxi,
      hxj, ← hα₂, triangleLagrangeInterp_apply_node, hα₂, ← hxj]
  · obtain ⟨l₁, hl₁⟩ := exists_triangleEdge_of_points_ne' T₁ hi12
    obtain ⟨l₂, hl₂⟩ := exists_triangleEdge_of_points_ne' T₂ hj12
    exact eqOn_triangleEdge_triangleLagrangeInterp k hk (by rw [← hl₁, ← hl₂, hp1, hp2])
      (fun _ _ ↦ rfl) (by rw [← hl₁, ← hseg]; exact ⟨hx₁, hx₂⟩)

/-- On any conforming triangulation, `globalLagrangeInterp k hk mesh v` agrees pointwise with
`(triangleLagrangeInterp k hk T v)` on `T.closedInterior` for every `T ∈ mesh`. -/
theorem globalLagrangeInterp_eq_on_closedInterior (k : ℕ) (hk : 1 ≤ k) {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (v : Vec2 → ℝ) :
    Set.EqOn (globalLagrangeInterp k hk mesh v)
      (triangleLagrangeInterp k hk T v : Vec2 → ℝ) T.closedInterior := by
  classical intro x hx; have hex : ∃ T' ∈ mesh, x ∈ T'.closedInterior := ⟨T, hT, hx⟩
  rw [globalLagrangeInterp, dite_eq_left hex]
  exact triangleLagrangeInterp_eq_of_conforming_mem hk hconf hex.choose_spec.1 hT
    hex.choose_spec.2 hx v

/-- Outside `closure (Omega : Set Vec2)`, `globalLagrangeInterp k hk mesh v` vanishes. -/
theorem globalLagrangeInterp_eq_zero_of_notMem_closure (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh) (v : Vec2 → ℝ) {x : Vec2}
    (hx : x ∉ closure (Omega : Set Vec2)) : globalLagrangeInterp k hk mesh v x = 0 := by
  classical rw [globalLagrangeInterp, dite_eq_right]
  rintro ⟨T, hT, hxT⟩; exact hx (closedInterior_subset_closure_of_mem hconf hT hxT)

/-- **Global continuity**: on any conforming triangulation of `Omega`,
`globalLagrangeInterp k hk mesh v` is continuous on `closure (Omega : Set Vec2)`. -/
theorem continuousOn_globalLagrangeInterp (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh) (v : Vec2 → ℝ) :
    ContinuousOn (globalLagrangeInterp k hk mesh v) (closure (Omega : Set Vec2)) := by
  rw [← hconf.1, continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]; intro s hs
  have heq : (⋃ T ∈ mesh, T.closedInterior).domRestrict (globalLagrangeInterp k hk mesh v) ⁻¹' s =
      ⋃ T ∈ mesh, {z : (⋃ T' ∈ mesh, T'.closedInterior) |
        z.1 ∈ T.closedInterior ∧ (triangleLagrangeInterp k hk T v : Vec2 → ℝ) z.1 ∈ s} := by
    ext z; simp only [mem_preimage, Set.domRestrict_apply, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun hzs ↦ let ⟨T, hT, hzT⟩ := mem_iUnion₂.mp z.2; ⟨T, hT, hzT, by
        rwa [← globalLagrangeInterp_eq_on_closedInterior k hk hconf hT v hzT]⟩,
      fun ⟨T, hT, hzT, _⟩ ↦ by rwa [globalLagrangeInterp_eq_on_closedInterior k hk hconf hT v hzT]⟩
  rw [heq]; exact isClosed_biUnion_finset fun T _ ↦
    (T.isCompact_closedInterior.isClosed.preimage continuous_subtype_val).inter
      (hs.preimage ((contDiff_of_mem_polyFunSubmodule
        (triangleLagrangeInterp k hk T v).2).continuous.comp continuous_subtype_val))

/-- Boundary vanishing of `globalLagrangeInterp` when `v` vanishes on `frontier Omega`. -/
theorem globalLagrangeInterp_eq_zero_on_frontier (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {v : Vec2 → ℝ}
    (hv : Set.EqOn v 0 (frontier (Omega : Set Vec2))) :
    Set.EqOn (globalLagrangeInterp k hk mesh v) 0 (frontier (Omega : Set Vec2)) := by
  rw [frontier_eq_biUnion_boundaryEdges hconf hreg]
  intro x hx; obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  obtain ⟨T, hT, i, hi⟩ := mem_meshEdges_iff.mp (boundaryEdges_subset_meshEdges he)
  rw [globalLagrangeInterp_eq_on_closedInterior k hk hconf hT v
    (triangleEdge_subset_closedInterior' T i (hi ▸ hxe))]
  exact eqOn_zero_triangleEdge_triangleLagrangeInterp k hk T i
    (fun y hy ↦ hv ((mem_boundaryEdges_iff.mp he).2 (hi ▸ hy))) (hi ▸ hxe)

private lemma memLp_globalLagrangeInterp (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Mesh2} (hconf : Conf2 Omega mesh) (v : Vec2 → ℝ) :
    MemLp (globalLagrangeInterp k hk mesh v) 2 (volume.restrict (Omega : Set Vec2)) := by
  have hcont := continuousOn_globalLagrangeInterp k hk hconf v
  have := isFiniteMeasure_restrict_of_isConformingTriangulation2D hconf
  obtain ⟨C, hmax⟩ := (isCompact_closure_of_isConformingTriangulation2D
    hconf).exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ((hcont.mono subset_closure).aestronglyMeasurable
    Omega.isOpen.measurableSet) C (ae_restrict_mem Omega.isOpen.measurableSet |>.mono
      fun x hxΩ ↦ hmax x (subset_closure hxΩ))

/-- `L^2(Ω)` element `globalLagrangeInterpLp k hk Omega mesh v` represented by
`globalLagrangeInterp k hk mesh v`. -/
def globalLagrangeInterpLp (k : ℕ) (hk : 1 ≤ k) (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (v : Vec2 → ℝ) :
    Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) := by
  classical exact if h : IsConformingTriangulation2D (Omega : Set Vec2) mesh then
    (memLp_globalLagrangeInterp k hk h v).toLp (globalLagrangeInterp k hk mesh v) else 0

theorem globalLagrangeInterpLp_ae_eq (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh) (v : Vec2 → ℝ) :
    (globalLagrangeInterpLp k hk Omega mesh v : Vec2 → ℝ) =ᵐ[volume.restrict (Omega : Set Vec2)]
      globalLagrangeInterp k hk mesh v := by
  classical rw [globalLagrangeInterpLp, dite_eq_left hconf]; exact MemLp.coeFn_toLp _

private lemma globalLagrangeInterpLp_ae_eq_triangle (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Mesh2} (hconf : Conf2 Omega mesh) (hreg : IsRegularOpen (Omega : Set Vec2))
    (v : Vec2 → ℝ) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    (globalLagrangeInterpLp k hk Omega mesh v : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)]
      (triangleLagrangeInterp k hk T v : Vec2 → ℝ) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (openTri_sub hconf hreg T hT)
      (globalLagrangeInterpLp_ae_eq k hk hconf v),
    ae_restrict_mem (isOpen_openTriangle T).measurableSet] with x hx hxT
  rw [hx]; exact globalLagrangeInterp_eq_on_closedInterior k hk hconf hT v
    (openTriangle_subset_closedInterior T hxT)

/-- `globalLagrangeInterpLp k hk Omega mesh v` belongs to `brokenPolySpace Omega mesh k`. -/
theorem globalLagrangeInterpLp_mem_brokenPolySpace (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (v : Vec2 → ℝ) :
    globalLagrangeInterpLp k hk Omega mesh v ∈ brokenPolySpace Omega mesh k :=
  (mem_brokenPolySpace_iff (openTri_sub hconf hreg)).mpr fun T hT ↦
    ⟨_, (triangleLagrangeInterp k hk T v).2,
      globalLagrangeInterpLp_ae_eq_triangle k hk hconf hreg v hT⟩

/-- Local polynomial restriction of `globalLagrangeInterpLp` on `T ∈ mesh` equals
`triangleLagrangeInterp k hk T v`. -/
theorem brokenPolyAt_globalLagrangeInterpLp (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (v : Vec2 → ℝ)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    brokenPolyAt (⟨globalLagrangeInterpLp k hk Omega mesh v,
      globalLagrangeInterpLp_mem_brokenPolySpace k hk hconf hreg v⟩ :
      brokenPolySpace Omega mesh k) hT = triangleLagrangeInterp k hk T v :=
  brokenPolyAt_unique (openTri_sub hconf hreg) _ hT (triangleLagrangeInterp k hk T v).2
    (globalLagrangeInterpLp_ae_eq_triangle k hk hconf hreg v hT)

/-- Conforming `H^1(Ω)` degree-`k` Lagrange finite element space
`V_h^k = {v ∈ W^{1, 2}(Ω) | v ∈ brokenPolySpace Omega mesh k}`. -/
def conformingLagrangeSpace (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) : Submodule ℝ (TauCeti.W1p volume Omega 2) := (brokenPolySpace Omega mesh k).comap
    (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap

theorem conformingLagrangeSpace_def (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) : conformingLagrangeSpace Omega mesh k = (brokenPolySpace Omega mesh k).comap
      (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap := by rfl

@[simp, grind =] theorem mem_conformingLagrangeSpace_iff {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} {v : TauCeti.W1p volume Omega 2} :
    v ∈ conformingLagrangeSpace Omega mesh k ↔
      TauCeti.W1p.value v ∈ brokenPolySpace Omega mesh k := by
  rw [conformingLagrangeSpace_def, Submodule.mem_comap]; simp [TauCeti.W1p.valueL_apply]

/-- Elementwise weak gradient of `v ∈ conformingLagrangeSpace Omega mesh k` equals the
classical polynomial gradient `∇ (brokenPolyAt u hT)` almost everywhere on `openTriangle T`. -/
theorem gradient_ae_eq_of_mem_conformingLagrangeSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    {v : TauCeti.W1p volume Omega 2} (hv : v ∈ conformingLagrangeSpace Omega mesh k)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    (TauCeti.W1p.gradient v : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)]
      fun x : Vec2 ↦ ∇ (brokenPolyAt ⟨TauCeti.W1p.value v, mem_conformingLagrangeSpace_iff.mp hv⟩
        hT : Vec2 → ℝ) x := by
  let u_bp : brokenPolySpace Omega mesh k :=
    ⟨TauCeti.W1p.value v, mem_conformingLagrangeSpace_iff.mp hv⟩
  let q : Vec2 → ℝ := (brokenPolyAt u_bp hT : Vec2 → ℝ)
  have hw1 : TauCeti.HasWeakFDerivOn volume (openTriangleOpens T) q
      (fun x : Vec2 ↦ innerSL ℝ (TauCeti.W1p.gradient v x)) :=
    ((TauCeti.W1p.hasWeakFDerivOn v).mono (openTri_sub hconf hreg T hT)).congr_ae
      (brokenPolyAt_ae (openTri_sub hconf hreg) u_bp hT)
  have hw2 : TauCeti.HasWeakFDerivOn volume (openTriangleOpens T) q
      (fun x : Vec2 ↦ innerSL ℝ (∇ q x)) := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      ((contDiff_of_mem_polyFunSubmodule (brokenPolyAt u_bp hT).2).of_le (by simp)).contDiffOn
  filter_upwards [hw1.ae_eq hw2] with x hx
  exact (InnerProductSpace.toDual ℝ Vec2).injective (ContinuousLinearMap.ext fun w ↦ by
    simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_comm] using
      DFunLike.congr_fun hx w)

private lemma setIntegral_openTriangle_lineDeriv_mul_add_mul_inner_grad
    (T : Affine.Triangle ℝ Vec2) {φ : Vec2 → ℝ} (hφ : ContDiff ℝ 1 φ) {k : ℕ}
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) (w : Vec2) :
    ∫ x in openTriangle T, (lineDeriv ℝ φ x w * q x + φ x * ⟪∇ q x, w⟫_ℝ) =
      ∑ i : Fin 3, ⟪w, triangleNormal T i⟫_ℝ *
        ∫ y in triangleEdge T i, φ y * q y ∂(μHE[1] : Measure Vec2) := by
  have hq_cd : ContDiff ℝ 1 q := (contDiff_of_mem_polyFunSubmodule hq).of_le (by simp)
  have hgg := TauCeti.setIntegral_openPolyhedron_fderiv_apply (norm_triangleNormal T)
    (pairwise_ne_triangleNormal T) (triangleOffset T)
    (openTriangle_eq_openPolyhedron T ▸ isBounded_openTriangle T) (hφ.mul hq_cd) w
  rw [← openTriangle_eq_openPolyhedron T] at hgg
  have hlhs : ∫ x in openTriangle T, (lineDeriv ℝ φ x w * q x + φ x * ⟪∇ q x, w⟫_ℝ) =
      ∫ x in openTriangle T, fderiv ℝ (fun y : Vec2 ↦ φ y * q y) x w := by
    refine setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦ ?_
    rw [show (fun y : Vec2 ↦ φ y * q y) = φ * q from rfl,
      fderiv_mul (hφ.differentiable one_ne_zero x) (hq_cd.differentiable one_ne_zero x),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      (hφ.differentiable one_ne_zero x).lineDeriv_eq_fderiv, inner_gradient_left]; ring
  rw [hlhs, hgg]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyhedronFacet_triangle_eq_triangleEdge T i, show finrank ℝ Vec2 - 1 = 1 by simp]

private lemma integrableOn_lineDeriv_and_inner {Omega : Opens Vec2}
    (φ : 𝓓(Omega, ℝ)) (ν : Vec2)
    (u : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
    (g : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))) :
    IntegrableOn (fun x : Vec2 ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (u : Vec2 → ℝ) x)
        (Omega : Set Vec2) volume ∧
      IntegrableOn (fun x : Vec2 ↦ (φ : Vec2 → ℝ) x * ⟪(g : Vec2 → Vec2) x, ν⟫_ℝ)
        (Omega : Set Vec2) volume := by
  have hm := TauCeti.memLp_testFunction (mu := volume) 2 (TestFunction.lineDerivCLM ℝ ν φ)
  rw [show ((TestFunction.lineDerivCLM ℝ ν φ : 𝓓(Omega, ℝ)) : Vec2 → ℝ) = fun x ↦
    lineDeriv ℝ (φ : Vec2 → ℝ) x ν from funext fun _ ↦
      TestFunction.lineDerivCLM_apply_of_le le_top] at hm
  exact ⟨hm.integrable_mul (Lp.memLp u), (TauCeti.memLp_testFunction (mu := volume) 2
    φ).integrable_mul (by simpa only [real_inner_comm] using (Lp.memLp g).const_inner ν)⟩

private lemma sum_brokenPoly_edge_ibp_eq_interior_sum {Omega : Opens Vec2} {mesh : Mesh2}
    (hconf : Conf2 Omega mesh) (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (u_bp : brokenPolySpace Omega mesh k) {g : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))}
    (hg : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      (g : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)]
        fun x ↦ ∇ (brokenPolyAt u_bp hT : Vec2 → ℝ) x) (φ : 𝓓(Omega, ℝ)) (ν : Vec2) :
    ∫ x in (Omega : Set Vec2), (lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (u_bp.1 : Vec2 → ℝ) x +
        (φ : Vec2 → ℝ) x * ⟪(g : Vec2 → Vec2) x, ν⟫_ℝ) =
      ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh, ∑ T ∈ (incidentTriangles mesh e).attach,
        ⟪ν, triangleNormal T.1 (edgeIndexOf T.1 e)⟫_ℝ *
          ∫ y in triangleEdge T.1 (edgeIndexOf T.1 e), (φ : Vec2 → ℝ) y *
            (brokenPolyAt u_bp (incidentTriangles_subset T.2 : T.1 ∈ mesh) : Vec2 → ℝ) y
              ∂(μHE[1] : Measure Vec2) := by
  classical
  have := isFiniteMeasure_restrict_of_isConformingTriangulation2D hconf
  let F : Vec2 → ℝ := fun x ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (u_bp.1 : Vec2 → ℝ) x +
    (φ : Vec2 → ℝ) x * ⟪(g : Vec2 → Vec2) x, ν⟫_ℝ
  let F_edge : Affine.Triangle ℝ Vec2 → Fin 3 → ℝ := fun T i ↦
    if hT : T ∈ mesh then ⟪ν, triangleNormal T i⟫_ℝ * ∫ y in triangleEdge T i, (φ : Vec2 → ℝ) y *
        (brokenPolyAt u_bp hT : Vec2 → ℝ) y ∂(μHE[1] : Measure Vec2) else 0
  have hT_int : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      ∫ x in openTriangle T, F x = ∑ i : Fin 3, F_edge T i := fun T hT ↦ by
    have hcongr : ∫ x in openTriangle T, F x = ∫ x in openTriangle T,
        (lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (brokenPolyAt u_bp hT : Vec2 → ℝ) x +
          (φ : Vec2 → ℝ) x * ⟪∇ (brokenPolyAt u_bp hT : Vec2 → ℝ) x, ν⟫_ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [brokenPolyAt_ae (openTri_sub hconf hreg) u_bp hT, hg T hT] with x hxu hxg
      dsimp only [F]; rw [hxu, hxg]
    rw [hcongr, setIntegral_openTriangle_lineDeriv_mul_add_mul_inner_grad T
      ((φ.contDiff : ContDiff ℝ (⊤ : ℕ∞) _).of_le (by simp)) (brokenPolyAt u_bp hT).2 ν]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [F_edge]; rw [dite_eq_left hT]
  let h_int := integrableOn_lineDeriv_and_inner φ ν u_bp.1 g
  have h_int_F : IntegrableOn F (Omega : Set Vec2) volume := h_int.1.add h_int.2
  have hsum_F := setIntegral_openTriangle_sum_eq hconf hreg h_int_F
  dsimp only [F] at hsum_F
  rw [hsum_F, ← Finset.sum_attach mesh (fun T ↦ ∫ x in openTriangle T, F x)]
  have hdecomp : ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1, F x =
      (∑ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, F_edge T (edgeIndexOf T e)) +
      ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, F_edge T (edgeIndexOf T e) := by
    rw [← sum_triangleEdge_eq_boundary_add_interior Omega mesh F_edge,
      ← Finset.sum_attach mesh (fun T ↦ ∑ i : Fin 3, F_edge T i)]
    exact Finset.sum_congr rfl fun T _ ↦ hT_int T.1 T.2
  have hbdry : ∑ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
      ∑ T ∈ incidentTriangles mesh e, F_edge T (edgeIndexOf T e) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun T hT_inc ↦ ?_
    have hT : T ∈ mesh := incidentTriangles_subset hT_inc; dsimp only [F_edge]
    rw [dite_eq_left hT, triangleEdge_edgeIndexOf (mem_incidentTriangles_iff.mp hT_inc).2,
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_, mul_zero]
    have hy_fr := (mem_boundaryEdges_iff.mp he).2 hy
    rw [frontier, Omega.isOpen.interior_eq] at hy_fr
    rw [show (φ : Vec2 → ℝ) y = 0 from by_contra fun hne ↦
      hy_fr.2 (φ.tsupport_subset (subset_tsupport _ hne)), zero_mul]
  rw [hdecomp, hbdry, zero_add]
  refine Finset.sum_congr rfl fun e _ ↦ (Finset.sum_attach _ _).symm.trans (Finset.sum_congr rfl
    fun T _ ↦ by dsimp only [F_edge]; exact dite_eq_left (incidentTriangles_subset T.2))

private lemma sum_attach_pair {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (hne : a ≠ b) (hs : s = {a, b}) (f : s → ℝ) :
    ∑ x ∈ s.attach, f x = f ⟨a, hs ▸ Finset.mem_insert_self a {b}⟩ +
      f ⟨b, hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  have hatt : s.attach = {⟨a, hs ▸ Finset.mem_insert_self a {b}⟩,
      ⟨b, hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_attach, true_iff, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq]
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  rw [hatt, Finset.sum_pair (fun h ↦ hne (congrArg Subtype.val h))]

private lemma weakFDeriv_ibp_zero {Omega : Opens Vec2} (v : H1 Omega)
    (φ : 𝓓(Omega, ℝ)) (ν : Vec2) :
    ∫ y in (Omega : Set Vec2), (lineDeriv ℝ (φ : Vec2 → ℝ) y ν * (TauCeti.W1p.value v : Vec2 → ℝ) y
      + (φ : Vec2 → ℝ) y * ⟪(TauCeti.W1p.gradient v : Vec2 → Vec2) y, ν⟫_ℝ) = 0 := by
  have hid := ((TauCeti.W1p.hasWeakFDerivOn v).hasWeakLineDerivOn
    ν).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ ν,
    ← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ] at hid
  simp_rw [smul_eq_mul, innerSL_apply_apply] at hid
  have h := integrableOn_lineDeriv_and_inner φ ν (TauCeti.W1p.value v) (TauCeti.W1p.gradient v)
  rw [integral_add h.1 h.2, hid]; simp_rw [real_inner_comm]; exact neg_add_cancel _

/-- **Gluing piecewise polynomials with matching interior-edge traces into `H^1(Ω)`**: if
`u ∈ brokenPolySpace Omega mesh k` has matching local polynomial traces across every interior
edge, then there exists `v ∈ conformingLagrangeSpace Omega mesh k` with
`TauCeti.W1p.value v = u`. -/
theorem exists_mem_conformingLagrangeSpace_of_eqOn_interiorEdge
    [DecidableEq (Affine.Triangle ℝ Vec2)] {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    {u : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))} (hu : u ∈ brokenPolySpace Omega mesh k)
    (hedge : ∀ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      ∀ (T₁ T₂ : Affine.Triangle ℝ Vec2) (hinc : incidentTriangles mesh e = {T₁, T₂}),
        Set.EqOn (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset
            (hinc ▸ Finset.mem_insert_self _ _)) : Vec2 → ℝ)
          (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset
            (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) : Vec2 → ℝ) e) :
    ∃ v ∈ conformingLagrangeSpace Omega mesh k, TauCeti.W1p.value v = u := by
  classical
  have := isFiniteMeasure_restrict_of_isConformingTriangulation2D hconf
  let G : Vec2 → Vec2 := fun x ↦ ∑ T ∈ mesh.attach,
    (openTriangle T.1).indicator (fun y ↦ ∇ (brokenPolyAt ⟨u, hu⟩ T.2 : Vec2 → ℝ) y) x
  have hG_on : ∀ {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) {x : Vec2},
      x ∈ openTriangle T → G x = ∇ (brokenPolyAt ⟨u, hu⟩ hT : Vec2 → ℝ) x := fun {T} hT x hx ↦ by
    dsimp only [G]; rw [Finset.sum_eq_single ⟨T, hT⟩]
    · exact Set.indicator_of_mem hx _
    · intro T' _ hne; exact Set.indicator_of_notMem (fun hx' ↦ Set.disjoint_left.mp
        (hconf.2.1 _ T'.2 _ hT (fun h ↦ hne (Subtype.ext h))) hx' hx) _
    · intro hnot; exact False.elim (hnot (Finset.mem_attach mesh ⟨T, hT⟩))
  have hG_cont : ∀ T : mesh,
      Continuous (fun y : Vec2 ↦ ∇ (brokenPolyAt ⟨u, hu⟩ T.2 : Vec2 → ℝ) y) := fun T ↦
    (InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp
      ((contDiff_of_mem_polyFunSubmodule (brokenPolyAt ⟨u, hu⟩ T.2).2).continuous_fderiv (by simp))
  have hG_meas : Measurable G := Finset.measurable_sum mesh.attach fun T _ ↦
    (hG_cont T).measurable.indicator (isOpen_openTriangle T.1).measurableSet
  have hG_bound : ∃ C : ℝ, ∀ x : Vec2, ‖G x‖ ≤ C := by
    have hterm : ∀ T : mesh, ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ x : Vec2, ‖(openTriangle T.1).indicator
          (fun y ↦ ∇ (brokenPolyAt ⟨u, hu⟩ T.2 : Vec2 → ℝ) y) x‖ ≤ C_T := fun T ↦ by
      obtain ⟨C₀, hC₀⟩ :=
        T.1.isCompact_closedInterior.exists_bound_of_continuousOn (hG_cont T).continuousOn
      refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩; by_cases hx : x ∈ openTriangle T.1
      · rw [Set.indicator_of_mem hx]; exact (hC₀ x
          (openTriangle_subset_closedInterior T.1 hx)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
    choose C_T _ hC_le using hterm; exact ⟨∑ T ∈ mesh.attach, C_T T,
      fun x ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ hC_le T x)⟩
  obtain ⟨CG, hCG⟩ := hG_bound; have hG_memLp : MemLp G 2 (volume.restrict (Omega : Set Vec2)) :=
    MemLp.of_bound hG_meas.aestronglyMeasurable CG (Eventually.of_forall hCG)
  let gLp : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) := hG_memLp.toLp G
  have hg_ae : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      (gLp : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)]
        fun x ↦ ∇ (brokenPolyAt ⟨u, hu⟩ hT : Vec2 → ℝ) x := fun T hT ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (openTri_sub hconf hreg T hT)
      hG_memLp.coeFn_toLp, ae_restrict_mem (isOpen_openTriangle T).measurableSet]
      with x hx hxT; rw [hx, hG_on hT hxT]
  have hweak : TauCeti.HasWeakFDerivOn volume Omega (u : Vec2 → ℝ)
      (fun x : Vec2 ↦ innerSL ℝ (gLp x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; refine fun w ↦ (TauCeti.hasWeakLineDerivOn_iff
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp u).integrable (by norm_num)))
      (IntegrableOn.locallyIntegrableOn (by
        have hi : Integrable (fun x ↦ ⟪w, (gLp : Vec2 → Vec2) x⟫_ℝ)
            (volume.restrict (Omega : Set Vec2)) := ((Lp.memLp gLp).const_inner w).integrable
          (by norm_num)
        exact show IntegrableOn (fun x ↦ innerSL ℝ (gLp x) w) (Omega : Set Vec2) volume by
          simpa only [IntegrableOn, innerSL_apply_apply, real_inner_comm] using hi))).mpr
      fun φ hφ_cd hφ_cs hφ_ts ↦ ?_
    let ψ : 𝓓(Omega, ℝ) := ⟨φ, hφ_cd, hφ_cs, hφ_ts⟩
    have hint_ψ := integrableOn_lineDeriv_and_inner ψ w u gLp
    have hsum_zero : ∫ x in (Omega : Set Vec2), (lineDeriv ℝ (ψ : Vec2 → ℝ) x w * (u : Vec2 → ℝ) x +
        (ψ : Vec2 → ℝ) x * ⟪(gLp : Vec2 → Vec2) x, w⟫_ℝ) = 0 := by
      rw [sum_brokenPoly_edge_ibp_eq_interior_sum hconf hreg ⟨u, hu⟩ hg_ae ψ w]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨T₁, _, T₂, _, i₁, i₂, hT12_ne, hinc, hi₁, hi₂, hnorm, _⟩ :=
        exists_two_triangles_of_mem_interiorEdges hconf hreg he
      rw [sum_attach_pair hT12_ne hinc, edgeIndexOf_eq_of_triangleEdge_eq hi₁,
        edgeIndexOf_eq_of_triangleEdge_eq hi₂, hi₁, hi₂, hnorm, inner_neg_right, neg_mul]
      have hint_eq : ∫ y in e, (ψ : Vec2 → ℝ) y * (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset
          (hinc ▸ Finset.mem_insert_self T₁ {T₂})) : Vec2 → ℝ) y ∂(μHE[1] : Measure Vec2) =
          ∫ y in e, (ψ : Vec2 → ℝ) y * (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset
            (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂))) : Vec2 → ℝ) y
            ∂(μHE[1] : Measure Vec2) := setIntegral_congr_fun
          (by rw [← hi₁, triangleEdge_def]; exact (isCompact_segment' _ _).isClosed.measurableSet)
          fun y hy ↦ by rw [hedge e he T₁ T₂ hinc hy]
      dsimp only; rw [hint_eq, add_neg_cancel]
    rw [integral_add hint_ψ.1 hint_ψ.2] at hsum_zero
    change ∫ x, lineDeriv ℝ (ψ : Vec2 → ℝ) x w • (u : Vec2 → ℝ) x =
      -∫ x, (ψ : Vec2 → ℝ) x • innerSL ℝ (gLp x) w
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) ψ w,
      ← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) ψ]
    simp_rw [smul_eq_mul, innerSL_apply_apply, real_inner_comm] at hsum_zero ⊢; linarith
  let v : H1 Omega := TauCeti.W1p.mk u gLp hweak; refine ⟨v, ?_, TauCeti.W1p.value_mk u gLp hweak⟩
  rw [mem_conformingLagrangeSpace_iff, TauCeti.W1p.value_mk]; exact hu

private lemma notMem_triangleEdge_of_convexComb (T : Affine.Triangle ℝ Vec2) {i j : Fin 3}
    (hji : j ≠ i) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • T.points (i + 1) + t • T.points (i + 2) ∉ triangleEdge T j := by
  intro hx_j; rw [triangleEdge_def, segment_eq_image] at hx_j; rcases hx_j with ⟨s, _, hsx⟩
  let w : Fin 3 → ℝ := fun l ↦ (if l = i + 1 then 1 - t else 0) +
    (if l = i + 2 then t else 0) - ((if l = j + 1 then 1 - s else 0) + (if l = j + 2 then s else 0))
  have hw_sum : ∑ l : Fin 3, w l = 0 := by
    simp only [w, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hw_comb : Finset.univ.weightedVSub T.points w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply]; simp only [w, Fin.sum_univ_three, vsub_eq_sub, sub_zero]
    rw [← sub_eq_zero.mpr hsx.symm]; fin_cases i <;> fin_cases j <;> simp <;> module
  have hj_zero := (affineIndependent_iff_of_fintype ℝ T.points).mp T.independent w hw_sum hw_comb j
  simp only [w] at hj_zero; revert hji hj_zero; fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma notMem_triangleEdge_of_mem_relintSegment (T : Affine.Triangle ℝ Vec2)
    {i j : Fin 3} (hji : j ≠ i) {x₀ : Vec2}
    (hx₀ : x₀ ∈ relintSegment (T.points (i + 1)) (T.points (i + 2))) : x₀ ∉ triangleEdge T j :=
  let ⟨_, ⟨ht0, ht1⟩, hx⟩ := mem_relintSegment_iff.mp hx₀
  hx ▸ notMem_triangleEdge_of_convexComb T hji ht0 ht1

private lemma exists_ball_avoiding_meshEdges' (mesh : Mesh2) (x : Vec2) :
    ∃ r > 0, ∀ e ∈ meshEdges mesh, x ∉ e → Disjoint (Metric.ball x r) e := by
  classical
  let F := (meshEdges mesh).filter (fun e ↦ x ∉ e)
  have hop : IsOpen (⋂ e ∈ F, eᶜ) := isOpen_biInter_finset fun e hm ↦ by
    obtain ⟨T, _, i, hi⟩ := mem_meshEdges_iff.mp (Finset.mem_filter.mp hm).1
    rw [← hi, triangleEdge_def]; exact (isCompact_segment' _ _).isClosed.isOpen_compl
  obtain ⟨r, hr, hb⟩ :=
    Metric.isOpen_iff.mp hop x (mem_biInter fun _ he ↦ (Finset.mem_filter.mp he).2)
  exact ⟨r, hr, fun e he hxe ↦ Set.disjoint_left.mpr fun y hy hye ↦
    (mem_iInter₂.mp (hb hy) e (Finset.mem_filter.mpr ⟨he, hxe⟩)) hye⟩

private lemma eqOn_zero_of_segment_integral_sq_eq_zero {a b : Vec2} (hab : a ≠ b)
    {g : Vec2 → ℝ} (hg_cont : ContinuousOn g (segment ℝ a b))
    (hint : ∫ y in segment ℝ a b, g y * g y ∂(μHE[1] : Measure Vec2) = 0) :
    Set.EqOn g 0 (segment ℝ a b) := by
  rw [setIntegral_segment_euclideanHausdorffMeasure_one _ _ hab] at hint
  have hint0 : ∫ t in (0 : ℝ)..1, g ((1 - t) • a + t • b) * g ((1 - t) • a + t • b) = 0 :=
    (smul_eq_zero.mp hint).resolve_left (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hcomp : ContinuousOn (fun t : ℝ ↦ g ((1 - t) • a + t • b)) (Icc 0 1) :=
    hg_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn fun t ht ↦ by
        rw [segment_eq_image]; exact ⟨t, ht, rfl⟩
  intro x hx; rw [segment_eq_image] at hx; obtain ⟨t, ht, rfl⟩ := hx; by_contra hne
  exact (intervalIntegral.integral_pos zero_lt_one (hcomp.mul hcomp)
    (fun s _ ↦ mul_self_nonneg _) ⟨t, ht, mul_self_pos.mpr hne⟩).ne' hint0

private lemma triangle_eq_of_mem_relintSegment_of_isConformingTriangulation2D {D : Set Vec2}
    {mesh : Mesh2} (hconf : IsConformingTriangulation2D D mesh)
    {T₁ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) {i₁ : Fin 3} {x₀ : Vec2}
    (hx₀ : x₀ ∈ relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)))
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (hx₀T : x₀ ∈ T.closedInterior) :
    T = T₁ ∨ ∃ i : Fin 3, triangleEdge T i = triangleEdge T₁ i₁ := by
  by_cases hne : T = T₁; · exact Or.inl hne
  right; have hx₀T₁ : x₀ ∈ T₁.closedInterior :=
    triangleEdge_subset_closedInterior' T₁ i₁ (relintSegment_subset_segment _ _ hx₀)
  rcases hconf.2.2 T₁ hT₁ T hT (Ne.symm hne) with hemp | ⟨k, _, _, hsing⟩ |
      ⟨a₁, a₂, b₁, b₂, ha12, hb12, hp1, hp2, hseg⟩
  · rw [Set.ext_iff] at hemp; exact False.elim ((hemp x₀).mp ⟨hx₀T₁, hx₀T⟩)
  · have hx_pt : x₀ = T₁.points k := mem_singleton_iff.mp (hsing ▸ ⟨hx₀T₁, hx₀T⟩)
    by_cases hki : k + 1 = i₁
    · have hk2 : k + 2 ≠ i₁ := fun h ↦ by rw [← hki] at h; revert h; fin_cases k <;> decide
      exact False.elim (notMem_triangleEdge_of_mem_relintSegment T₁ hk2 hx₀ (by
        rw [triangleEdge_def, hx_pt]; convert left_mem_segment ℝ (T₁.points (k + 2 + 1))
          (T₁.points (k + 2 + 2)) using 2; fin_cases k <;> rfl))
    · exact False.elim (notMem_triangleEdge_of_mem_relintSegment T₁ hki hx₀ (by
        rw [triangleEdge_def, hx_pt]; convert right_mem_segment ℝ (T₁.points (k + 1 + 1))
          (T₁.points (k + 1 + 2)) using 2; fin_cases k <;> rfl))
  · obtain ⟨l₁, hl₁⟩ := exists_triangleEdge_of_points_ne' T₁ ha12
    obtain ⟨l₂, hl₂⟩ := exists_triangleEdge_of_points_ne' T hb12; have hl₁_i₁ : l₁ = i₁ := by
      by_contra hne_l; exact notMem_triangleEdge_of_mem_relintSegment T₁ hne_l hx₀
        (by rw [← hl₁, ← hseg]; exact ⟨hx₀T₁, hx₀T⟩)
    exact ⟨l₂, by rw [← hl₂, ← hp2, ← hp1, hl₁, hl₁_i₁]⟩

private lemma unpack_incidentTriangles_pair [DecidableEq (Affine.Triangle ℝ Vec2)]
    {mesh : Mesh2} {e : Set Vec2} {T₁ T₂ : Affine.Triangle ℝ Vec2}
    (hinc : incidentTriangles mesh e = {T₁, T₂}) :
    T₁ ∈ mesh ∧ T₂ ∈ mesh ∧ (∃ i₁ : Fin 3, triangleEdge T₁ i₁ = e) ∧
      (∃ i₂ : Fin 3, triangleEdge T₂ i₂ = e) :=
  let hm1 := hinc ▸ Finset.mem_insert_self T₁ {T₂}
  let hm2 := hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂)
  ⟨incidentTriangles_subset hm1, incidentTriangles_subset hm2,
    (mem_incidentTriangles_iff.mp hm1).2, (mem_incidentTriangles_iff.mp hm2).2⟩

/-- **Inter-element edge continuity characterization of `conformingLagrangeSpace`**:
a `W^{1,2}(Ω)` function belongs to `conformingLagrangeSpace Omega mesh k` iff its value lies in
`brokenPolySpace Omega mesh k` and its local polynomials agree along every interior mesh edge. -/
theorem mem_conformingLagrangeSpace_iff_eqOn_interiorEdge
    [DecidableEq (Affine.Triangle ℝ Vec2)] {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ} {v : TauCeti.W1p volume Omega 2} :
    v ∈ conformingLagrangeSpace Omega mesh k ↔ ∃ (u : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
        (hu : u ∈ brokenPolySpace Omega mesh k), TauCeti.W1p.value v = u ∧
        ∀ e ∈ interiorEdges (Omega : Set Vec2) mesh,
          ∀ (T₁ T₂ : Affine.Triangle ℝ Vec2) (hinc : incidentTriangles mesh e = {T₁, T₂}),
            Set.EqOn (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset
                (hinc ▸ Finset.mem_insert_self _ _)) : Vec2 → ℝ)
              (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset
                (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) : Vec2 → ℝ) e := by
  classical constructor
  · intro hv; have hu := mem_conformingLagrangeSpace_iff.mp hv
    refine ⟨TauCeti.W1p.value v, hu, rfl, fun e he T₁ T₂ hinc ↦ ?_⟩
    obtain ⟨hT₁, hT₂, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := unpack_incidentTriangles_pair hinc
    let u_bp : brokenPolySpace Omega mesh k := ⟨TauCeti.W1p.value v, hu⟩
    let q₁ : Vec2 → ℝ := (brokenPolyAt u_bp hT₁ : Vec2 → ℝ)
    let q₂ : Vec2 → ℝ := (brokenPolyAt u_bp hT₂ : Vec2 → ℝ)
    have hq₁_cont : Continuous q₁ :=
      (contDiff_of_mem_polyFunSubmodule (brokenPolyAt u_bp hT₁).2).continuous
    have hq₂_cont : Continuous q₂ :=
      (contDiff_of_mem_polyFunSubmodule (brokenPolyAt u_bp hT₂).2).continuous
    have hT12_ne : T₁ ≠ T₂ := fun h_eq ↦ by
      subst h_eq; have hcard := (mem_interiorEdges_iff_card_eq_two hconf hreg).mp he
      rw [hinc, Finset.insert_eq_of_mem (Finset.mem_singleton_self T₁),
        Finset.card_singleton] at hcard; omega
    obtain ⟨T₁', _, _, _, i₁', _, _, _, hi₁', _, _, hrel'⟩ :=
      exists_two_triangles_of_mem_interiorEdges hconf hreg he
    have hrel_zero : ∀ x₀ ∈ relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)),
        (q₁ - q₂) x₀ = 0 := by
      intro x₀ hx₀; by_contra hdiff_ne; have hx₀_om : x₀ ∈ (Omega : Set Vec2) := by
        have hseg_eq : segment ℝ (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) =
            segment ℝ (T₁'.points (i₁' + 1)) (T₁'.points (i₁' + 2)) := by
          rw [← triangleEdge_def, ← triangleEdge_def, hi₁, hi₁']
        rcases segment_eq_segment_endpoints' (edge_endpoints_ne T₁ i₁) hseg_eq with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hrel'; exact hrel' hx₀
        · rw [h1, h2, relintSegment_symm] at hrel'; exact hrel' hx₀
      obtain ⟨r₁, hr₁, hb_om⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀_om
      obtain ⟨r₂, hr₂, hball_edge⟩ := exists_ball_avoiding_meshEdges' mesh x₀
      obtain ⟨r₃, hr₃, hsign⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const
        (continuous_const.mul (hq₁_cont.sub hq₂_cont))) x₀ (mul_self_pos.mpr hdiff_ne)
      let r₀ := min (min r₁ r₂) r₃; let r := r₀ / 2; have hr : 0 < r := by positivity
      have hr0_pos : 0 < r₀ := lt_min (lt_min hr₁ hr₂) hr₃
      have hr_lt1 : r < r₁ := (half_lt_self hr0_pos).trans_le (by grind)
      have hr_le2 : r ≤ r₂ := (half_lt_self hr0_pos).le.trans (by grind)
      have hr_le3 : r ≤ r₃ := (half_lt_self hr0_pos).le.trans (min_le_right _ _)
      let b : ContDiffBump x₀ :=
        { rIn := r / 2, rOut := r, rIn_pos := by positivity, rIn_lt_rOut := half_lt_self hr }
      have hb_ball : ∀ y : Vec2, y ∉ Metric.ball x₀ r → b y = 0 := fun y hy ↦
        b.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball, dist_comm] using hy))
      let φ : 𝓓(Omega, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, by
        rw [b.tsupport_eq]; exact (Metric.closedBall_subset_ball hr_lt1).trans hb_om⟩
      let ν := triangleNormal T₁ i₁
      have := isFiniteMeasure_restrict_of_isConformingTriangulation2D hconf
      have h_ibp := sum_brokenPoly_edge_ibp_eq_interior_sum hconf hreg u_bp
        (fun T hT ↦ gradient_ae_eq_of_mem_conformingLagrangeSpace hconf hreg hv hT) φ ν
      rw [weakFDeriv_ibp_zero v φ ν] at h_ibp
      have hint_single : ∫ z in e, (b : Vec2 → ℝ) z * q₁ z ∂(μHE[1] : Measure Vec2) -
          ∫ z in e, (b : Vec2 → ℝ) z * q₂ z ∂(μHE[1] : Measure Vec2) = 0 := by
        have hzero_edge : ∀ e' ∈ interiorEdges (Omega : Set Vec2) mesh, e' ≠ e →
            (∑ T ∈ (incidentTriangles mesh e').attach, ⟪ν, triangleNormal T.1
                (edgeIndexOf T.1 e')⟫_ℝ * ∫ z in triangleEdge T.1 (edgeIndexOf T.1 e'),
                  (φ : Vec2 → ℝ) z * (brokenPolyAt u_bp (incidentTriangles_subset T.2) :
                    Vec2 → ℝ) z ∂(μHE[1] : Measure Vec2)) = 0 := by
          intro e' he' hne_e'; have hx₀_not_e' : x₀ ∉ e' := fun hx₀_e' ↦ by
            obtain ⟨T', hT', j', hj'⟩ := mem_meshEdges_iff.mp (interiorEdges_subset_meshEdges he')
            rcases triangle_eq_of_mem_relintSegment_of_isConformingTriangulation2D hconf hT₁ hx₀ hT'
                (triangleEdge_subset_closedInterior' T' j' (hj' ▸ hx₀_e')) with rfl | ⟨l, hl⟩
            · exact hne_e' (hj'.symm.trans ((by by_contra hne_j; exact
                notMem_triangleEdge_of_mem_relintSegment T' hne_j hx₀ (hj' ▸ hx₀_e') :
                j' = i₁) ▸ hi₁))
            · have hl_j' : l = j' := by
                by_contra hne_l
                have hseg_l : segment ℝ (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) =
                    segment ℝ (T'.points (l + 1)) (T'.points (l + 2)) :=
                  triangleEdge_def T₁ i₁ ▸ triangleEdge_def T' l ▸ hl.symm
                have hx_rel_l : x₀ ∈ relintSegment (T'.points (l + 1)) (T'.points (l + 2)) := by
                  rcases segment_eq_segment_endpoints' (edge_endpoints_ne T₁ i₁) hseg_l with
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, relintSegment_symm]] <;>
                    exact hx₀
                exact notMem_triangleEdge_of_mem_relintSegment T'
                  (fun h ↦ hne_l h.symm) hx_rel_l (hj' ▸ hx₀_e')
              exact hne_e' (hj'.symm.trans ((hl_j' ▸ hl).trans hi₁))
          have hdisj_e' := Disjoint.mono_left (Metric.ball_subset_ball hr_le2)
            (hball_edge e' (interiorEdges_subset_meshEdges he') hx₀_not_e')
          refine Finset.sum_eq_zero fun T _ ↦ ?_
          rw [triangleEdge_edgeIndexOf (mem_incidentTriangles_iff.mp T.2).2,
            setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
              change (b : Vec2 → ℝ) z * _ = 0
              rw [hb_ball z (Set.disjoint_right.mp hdisj_e' hz), zero_mul], mul_zero]
        rw [Finset.sum_eq_single_of_mem e he hzero_edge, sum_attach_pair hT12_ne hinc,
          edgeIndexOf_eq_of_triangleEdge_eq hi₁, edgeIndexOf_eq_of_triangleEdge_eq hi₂, hi₁, hi₂,
          opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ hT12_ne (hi₁.trans hi₂.symm),
          inner_neg_right, neg_mul, show ⟪ν, triangleNormal T₁ i₁⟫_ℝ = 1 from by
            dsimp only [ν]; rw [real_inner_self_eq_norm_sq, norm_triangleNormal, one_pow],
          one_mul, one_mul] at h_ibp
        change 0 = ∫ z in e, (b : Vec2 → ℝ) z * q₁ z ∂(μHE[1] : Measure Vec2) +
          -(∫ z in e, (b : Vec2 → ℝ) z * q₂ z ∂(μHE[1] : Measure Vec2)) at h_ibp; linarith
      let γ : ℝ → Vec2 := fun t ↦ (1 - t) • T₁.points (i₁ + 1) + t • T₁.points (i₁ + 2)
      have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul
        continuous_const).add (continuous_id.smul continuous_const)
      have hs1 := setIntegral_segment_euclideanHausdorffMeasure_one (T₁.points (i₁ + 1))
        (T₁.points (i₁ + 2)) (edge_endpoints_ne T₁ i₁) (fun z ↦ (b : Vec2 → ℝ) z * q₁ z)
      have hs2 := setIntegral_segment_euclideanHausdorffMeasure_one (T₁.points (i₁ + 1))
        (T₁.points (i₁ + 2)) (edge_endpoints_ne T₁ i₁) (fun z ↦ (b : Vec2 → ℝ) z * q₂ z)
      rw [← hi₁, triangleEdge_def, hs1, hs2, smul_eq_mul, smul_eq_mul, ← mul_sub] at hint_single
      have hint0 : ∫ t in (0 : ℝ)..1, (b : Vec2 → ℝ) (γ t) * (q₁ (γ t) - q₂ (γ t)) = 0 := by
        have hsub_i := (mul_eq_zero.mp hint_single).resolve_left
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (edge_endpoints_ne T₁ i₁).symm))
        have hci : ∀ {q : Vec2 → ℝ}, Continuous q →
            IntervalIntegrable (fun t ↦ (b : Vec2 → ℝ) (γ t) * q (γ t)) volume 0 1 := fun hq ↦
          ((b.continuous.comp hγ_cont).mul (hq.comp hγ_cont)).intervalIntegrable 0 1
        exact (intervalIntegral.integral_congr fun t _ ↦ by
          change (b : Vec2 → ℝ) (γ t) * q₁ (γ t) - (b : Vec2 → ℝ) (γ t) * q₂ (γ t) = _
          ring).symm.trans ((intervalIntegral.integral_sub (hci hq₁_cont) (hci hq₂_cont)).trans
            hsub_i)
      have hpos : 0 < ∫ t in (0 : ℝ)..1, (b : Vec2 → ℝ) (γ t) *
          ((q₁ - q₂) x₀ * (q₁ - q₂) (γ t)) := by
        obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, ht₀⟩ := mem_relintSegment_iff.mp hx₀
        refine intervalIntegral.integral_pos zero_lt_one ((b.continuous.comp hγ_cont).mul
          (continuous_const.mul ((hq₁_cont.sub hq₂_cont).comp hγ_cont))).continuousOn
          (fun t _ ↦ ?_) ⟨t₀, ⟨ht₀0.le, ht₀1.le⟩, ?_⟩
        · by_cases hrt : γ t ∈ Metric.ball x₀ r
          · exact mul_nonneg b.nonneg (hsign (Metric.ball_subset_ball hr_le3 hrt)).le
          · rw [hb_ball _ hrt, zero_mul]
        · dsimp only [γ]; rw [ht₀, b.one_of_mem_closedBall (Metric.mem_closedBall_self
            (by positivity)), one_mul]; exact mul_self_pos.mpr hdiff_ne
      rw [show ∫ t in (0 : ℝ)..1, (b : Vec2 → ℝ) (γ t) * ((q₁ - q₂) x₀ * (q₁ - q₂) (γ t)) =
          (q₁ - q₂) x₀ * ∫ t in (0 : ℝ)..1, (b : Vec2 → ℝ) (γ t) * (q₁ (γ t) - q₂ (γ t)) from
        (intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only [Pi.sub_apply]; ring).trans (intervalIntegral.integral_const_mul _ _),
        hint0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    intro x hx; rw [← hi₁, triangleEdge_def, ← closure_openSegment, ← relintSegment_def] at hx
    exact sub_eq_zero.mp ((isClosed_eq (hq₁_cont.sub hq₂_cont)
      continuous_const).closure_subset_iff.mpr hrel_zero hx)
  · rintro ⟨u, hu, hvu, _⟩; rw [mem_conformingLagrangeSpace_iff, hvu]; exact hu

private lemma eqOn_zero_triangleEdge_of_mem_w1p0Submodule {Omega : Opens Vec2} {mesh : Mesh2}
    (hconf : Conf2 Omega mesh) (hreg : IsRegularOpen (Omega : Set Vec2))
    {v0 : H1 Omega} (hv0 : v0 ∈ TauCeti.w1p0Submodule volume Omega 2)
    {e : Set Vec2} (he : e ∈ boundaryEdges (Omega : Set Vec2) mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) {i : Fin 3} (hi : triangleEdge T i = e)
    {g : Vec2 → ℝ} (hg_cont : ContinuousOn g T.closedInterior)
    (hg_ae : (TauCeti.W1p.value v0 : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] g) :
    Set.EqOn g 0 e := by
  let U_T := TauCeti.openPolyhedronOpens (triangleNormal T) (triangleOffset T)
  have hU_eq : (U_T : Set Vec2) = openTriangle T := (openTriangle_eq_openPolyhedron T).symm
  have hsub : U_T ≤ Omega :=
    show (U_T : Set Vec2) ⊆ _ from hU_eq ▸ openTri_sub hconf hreg T hT
  have hbdd : IsBounded (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) :=
    (openTriangle_eq_openPolyhedron T) ▸ isBounded_openTriangle T
  have hfacet_eq : TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i = e :=
    (polyhedronFacet_triangle_eq_triangleEdge T i).trans hi
  let tr : H1 Omega →L[ℝ] Lp ℝ 2 ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i)) :=
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by simp) hbdd i).comp (TauCeti.W1p.restrictL hsub)
  have hker : v0 ∈ {v : H1 Omega | tr v = 0} := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq tr.continuous continuous_const)
      (fun φ ↦ Lp.ext ?_) hv0
    have htr_φ := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp) hbdd i
      φ.continuous.continuousOn (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
        (Omega := Omega) (p := 2) hsub φ)
    have hmeas_f : MeasurableSet (TauCeti.polyhedronFacet (triangleNormal T)
        (triangleOffset T) i) :=
      hfacet_eq ▸ hi ▸ triangleEdge_def T i ▸ (isCompact_segment' _ _).isClosed.measurableSet
    filter_upwards [htr_φ, Lp.coeFn_zero ℝ 2 _, ae_restrict_mem hmeas_f] with y hy hy0 hyf
    dsimp only [tr]; rw [ContinuousLinearMap.comp_apply, hy, hy0]
    have hy_fr := (mem_boundaryEdges_iff.mp he).2 (hfacet_eq ▸ hyf)
    rw [frontier, Omega.isOpen.interior_eq] at hy_fr
    exact by_contra fun hne ↦ hy_fr.2 (φ.tsupport_subset (subset_tsupport _ hne))
  have htr0 : (tr v0 : Vec2 → ℝ) =ᵐ[(μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i)] 0 := by
    rw [show tr v0 = 0 from hker]; exact Lp.coeFn_zero ℝ 2 _
  have hcl_eq : closure (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) =
      T.closedInterior := (openTriangle_eq_openPolyhedron T) ▸ closure_openTriangle T
  have hval_v0 : TauCeti.W1p.value (TauCeti.W1p.restrictL hsub v0) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T))] g :=
    (TauCeti.W1p.value_restrictL_ae hsub v0).trans (hU_eq ▸ hg_ae)
  have hae_g0 : g =ᵐ[(μHE[1] : Measure Vec2).restrict e] 0 := by
    have hae' : g =ᵐ[(μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (triangleNormal T) (triangleOffset T) i)] 0 :=
      (TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp)
        hbdd i (hcl_eq ▸ hg_cont) hval_v0).symm.trans htr0
    rwa [show finrank ℝ Vec2 - 1 = 1 by simp, hfacet_eq] at hae'
  rw [← hi, triangleEdge_def] at hae_g0 ⊢; refine eqOn_zero_of_segment_integral_sq_eq_zero
    (edge_endpoints_ne T i) (hg_cont.mono (by
      rw [← triangleEdge_def]; exact triangleEdge_subset_closedInterior' T i))
    (setIntegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [(ae_restrict_iff' (isCompact_segment' _ _).isClosed.measurableSet).mp hae_g0]
    with y hy hy_seg; rw [hy hy_seg, Pi.zero_apply, zero_mul]

/-- Conforming `H_0^1(Ω)` degree-`k` Lagrange finite element space
`V_{h, 0}^k = V_h^k ∩ W_0^{1, 2}(Ω)`. -/
def conformingLagrangeZeroSpace (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) : Submodule ℝ (TauCeti.W1p0 volume Omega 2) := (conformingLagrangeSpace Omega
    mesh k).comap (TauCeti.w1p0Submodule volume Omega 2).subtypeL.toLinearMap

theorem conformingLagrangeZeroSpace_def (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    conformingLagrangeZeroSpace Omega mesh k = (conformingLagrangeSpace Omega mesh k).comap
      (TauCeti.w1p0Submodule volume Omega 2).subtypeL.toLinearMap := by rfl

@[simp, grind =] theorem mem_conformingLagrangeZeroSpace_iff {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} {v : TauCeti.W1p0 volume Omega 2} :
    v ∈ conformingLagrangeZeroSpace Omega mesh k ↔
      (v : TauCeti.W1p volume Omega 2) ∈ conformingLagrangeSpace Omega mesh k := by
  rw [conformingLagrangeZeroSpace_def, Submodule.mem_comap]; simp

/-- **Boundary vanishing characterization of `conformingLagrangeZeroSpace`**: an element
`v ∈ W_0^{1, 2}(Ω)` lies in `conformingLagrangeZeroSpace Omega mesh k` iff its value lies in
`brokenPolySpace Omega mesh k` and its local polynomials vanish on every boundary mesh edge. -/
theorem mem_conformingLagrangeZeroSpace_iff_eqOn_boundaryEdge {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ} {v : TauCeti.W1p0 volume Omega 2} :
    v ∈ conformingLagrangeZeroSpace Omega mesh k ↔
      ∃ (u : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) (hu : u ∈ brokenPolySpace Omega mesh k),
        TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) = u ∧
        ∀ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
          ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ incidentTriangles mesh e),
            Set.EqOn (brokenPolyAt ⟨u, hu⟩ (incidentTriangles_subset hT) : Vec2 → ℝ) 0 e := by
  constructor
  · intro hv
    have hu := mem_conformingLagrangeSpace_iff.mp (mem_conformingLagrangeZeroSpace_iff.mp hv)
    refine ⟨TauCeti.W1p.value (v : H1 Omega), hu, rfl, fun e he T hT_inc ↦ ?_⟩
    have hT : T ∈ mesh := incidentTriangles_subset hT_inc
    obtain ⟨_, i, hi⟩ := mem_incidentTriangles_iff.mp hT_inc
    exact eqOn_zero_triangleEdge_of_mem_w1p0Submodule hconf hreg v.2 he hT hi
      (contDiff_of_mem_polyFunSubmodule
        (brokenPolyAt ⟨TauCeti.W1p.value _, hu⟩ hT).2).continuous.continuousOn
      (brokenPolyAt_ae (openTri_sub hconf hreg) ⟨TauCeti.W1p.value _, hu⟩ hT)
  · rintro ⟨u, hu, hvu, _⟩
    rw [mem_conformingLagrangeZeroSpace_iff, mem_conformingLagrangeSpace_iff, hvu]; exact hu

/-- Canonical zero-extended Morrey continuous representative of `u ∈ W^{m, 2}(Ω)` (`2 ≤ m`) on
`closure (Omega : Set Vec2)`, vanishing outside `closure (Omega : Set Vec2)`. -/
def morreyExtFun {Omega : Opens Vec2} (hLip : IsLipschitzPlanarDomain Omega)
    (hOb : IsBounded (Omega : Set Vec2)) {m : ℕ} (hm : 2 ≤ m)
    (u : TauCeti.Wkp volume Omega 2 m) (x : Vec2) : ℝ := by
  classical exact if hx : x ∈ closure (Omega : Set Vec2) then
    morreyContinuousL hLip hOb (lowerOrderN Omega hm u) ⟨x, hx⟩ else 0

theorem morreyExtFun_def {Omega : Opens Vec2} (hLip : IsLipschitzPlanarDomain Omega)
    (hOb : IsBounded (Omega : Set Vec2)) {m : ℕ} (hm : 2 ≤ m) (u : TauCeti.Wkp volume Omega 2 m) :
    morreyExtFun hLip hOb hm u = fun x : Vec2 ↦ by
      classical exact if hx : x ∈ closure (Omega : Set Vec2) then
        morreyContinuousL hLip hOb (lowerOrderN Omega hm u) ⟨x, hx⟩ else 0 := by rfl

private lemma morreyExtFun_eq_refMorreyContinuousL {Omega : Opens Vec2} {mesh : Mesh2}
    (hconf : Conf2 Omega mesh) (hreg : IsRegularOpen (Omega : Set Vec2))
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    {m : ℕ} (hm : 2 ≤ m) (u : Hm Omega m) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    (z : TauCeti.closedPolyhedron refNormal refOffset) :
    morreyExtFun hLip hOb hm u (triangleChart T z.1) = refMorreyContinuousL
        (compAffineEquivWkpL (triangleChart T) (preimage_triangleChart_openTriangle T) 2
          (lowerOrderN (openTriangleOpens T) hm
            (TauCeti.Wkp.restrictL (openTri_sub hconf hreg T hT) m u))) z := by
  classical
  have hsub := openTri_sub hconf hreg T hT
  have hcl_sub := closedInterior_subset_closure_of_mem hconf hT
  have hchart_cl : triangleChart T z.1 ∈ closure (Omega : Set Vec2) :=
    hcl_sub (triangleChart_image_refClosedPolyhedron T ▸ ⟨z.1, z.2, rfl⟩)
  let w_hat := compAffineEquivWkpL (triangleChart T) (preimage_triangleChart_openTriangle T) 2
    (lowerOrderN (openTriangleOpens T) hm (TauCeti.Wkp.restrictL hsub m u))
  let g_hat : C(TauCeti.closedPolyhedron refNormal refOffset, ℝ) :=
    ⟨fun y ↦ morreyContinuousL hLip hOb (lowerOrderN Omega hm u) ⟨triangleChart T y.1,
        hcl_sub (triangleChart_image_refClosedPolyhedron T ▸ ⟨y.1, y.2, rfl⟩)⟩,
      (morreyContinuousL hLip hOb (lowerOrderN Omega hm u)).continuous.comp (Continuous.subtype_mk
          ((contDiff_affineEquiv (triangleChart T)).continuous.comp continuous_subtype_val) _)⟩
  have huniq : g_hat = refMorreyContinuousL w_hat := by
    refine eq_refMorreyContinuousL (u := w_hat) (g := g_hat) ?_
    have hcov := isChangeOfVariables_affineEquiv (U := refOpenPolyhedron) (V := openTriangleOpens T)
      (triangleChart T) (preimage_triangleChart_openTriangle T) 2
    filter_upwards [value_compAffineEquivWkpL_ae (U := refOpenPolyhedron) (V := openTriangleOpens T)
        (triangleChart T) (preimage_triangleChart_openTriangle T) 2
        (lowerOrderN (openTriangleOpens T) hm (TauCeti.Wkp.restrictL hsub m u)),
      hcov.ae_comp (ae_restrict_of_ae_restrict_of_subset hsub
        (morreyContinuousL_apply_ae_restrict hLip hOb (lowerOrderN Omega hm u))),
      hcov.ae_comp (TauCeti.Wkp.value_restrictL_ae hsub m u),
      ae_restrict_mem refOpenPolyhedron.isOpen.measurableSet] with x hx1 hx2 hx3 hx_ref _
    have hx_om : triangleChart T x ∈ (Omega : Set Vec2) :=
      hsub (triangleChart_image_refOpenPolyhedron T ▸ ⟨x, hx_ref, rfl⟩)
    dsimp only [g_hat, w_hat, ContinuousMap.coe_mk]
    exact (hx2 hx_om).trans (by rw [value_lowerOrderN, hx1, value_lowerOrderN, hx3])
  rw [morreyExtFun_def]; dsimp only; rw [dite_eq_left hchart_cl]; exact DFunLike.congr_fun huniq z

private lemma triangleLagrangeInterp_morreyExtFun_eq (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Mesh2} (hconf : Conf2 Omega mesh) (hreg : IsRegularOpen (Omega : Set Vec2))
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    {m : ℕ} (hm : 2 ≤ m) (u : Hm Omega m) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    triangleLagrangeInterp k hk T (morreyExtFun hLip hOb hm u) =
      triangleLagrangeInterpWkp k hk T hm
        (TauCeti.Wkp.restrictL (openTri_sub hconf hreg T hT) m u) := by
  rw [triangleLagrangeInterp_def, triangleLagrangeInterpWkp_def]; refine Finset.sum_congr rfl
    fun α _ ↦ ?_; rw [triangleLagrangeNode_def, morreyExtFun_eq_refMorreyContinuousL hconf hreg hLip
      hOb hm u hT ⟨refLagrangeNode k hk α, refLagrangeNode_mem_closedPolyhedron k hk α⟩]

private lemma exists_conforming_globalLagrangeInterpW1p (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Mesh2} (hconf : Conf2 Omega mesh) (hreg : IsRegularOpen (Omega : Set Vec2))
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    {m : ℕ} (hm : 2 ≤ m) (u : Hm Omega m) :
    ∃ w ∈ conformingLagrangeSpace Omega mesh k, TauCeti.W1p.value w =
      globalLagrangeInterpLp k hk Omega mesh (morreyExtFun hLip hOb hm u) := by
  classical
  let v := morreyExtFun hLip hOb hm u
  refine exists_mem_conformingLagrangeSpace_of_eqOn_interiorEdge hconf hreg
    (globalLagrangeInterpLp_mem_brokenPolySpace k hk hconf hreg v) fun e _ T₁ T₂ hinc x hx ↦ ?_
  obtain ⟨hT₁, hT₂, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := unpack_incidentTriangles_pair hinc
  rw [congrArg Subtype.val (brokenPolyAt_globalLagrangeInterpLp k hk hconf hreg v hT₁),
    congrArg Subtype.val (brokenPolyAt_globalLagrangeInterpLp k hk hconf hreg v hT₂)]
  exact eqOn_triangleEdge_triangleLagrangeInterp k hk (hi₁.trans hi₂.symm)
    (fun _ _ ↦ rfl) (hi₁.symm ▸ hx)

/-- Global conforming `H^1(Ω)` degree-`k` Lagrange interpolant
`I_h^k u ∈ conformingLagrangeSpace Omega mesh k` of `u ∈ W^{m, 2}(Ω)` (`2 ≤ m`) on a bounded
Lipschitz regular-open domain equipped with a conforming triangulation. -/
def globalLagrangeInterpW1p (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hLip : IsLipschitzPlanarDomain Omega)
    (hOb : IsBounded (Omega : Set Vec2)) {m : ℕ} (hm : 2 ≤ m) (u : TauCeti.Wkp volume Omega 2 m) :
    conformingLagrangeSpace Omega mesh k :=
  ⟨(exists_conforming_globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u).choose,
    (exists_conforming_globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u).choose_spec.1⟩

theorem value_globalLagrangeInterpW1p (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hLip : IsLipschitzPlanarDomain Omega)
    (hOb : IsBounded (Omega : Set Vec2)) {m : ℕ} (hm : 2 ≤ m) (u : TauCeti.Wkp volume Omega 2 m) :
    TauCeti.W1p.value (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u :
        TauCeti.W1p volume Omega 2) =
      globalLagrangeInterpLp k hk Omega mesh (morreyExtFun hLip hOb hm u) :=
  (exists_conforming_globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u).choose_spec.2

theorem brokenPolyAt_globalLagrangeInterpW1p (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hLip : IsLipschitzPlanarDomain Omega)
    (hOb : IsBounded (Omega : Set Vec2)) {m : ℕ} (hm : 2 ≤ m) (u : TauCeti.Wkp volume Omega 2 m)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    brokenPolyAt (⟨TauCeti.W1p.value (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u :
        TauCeti.W1p volume Omega 2), mem_conformingLagrangeSpace_iff.mp
        (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u).2⟩ :
      brokenPolySpace Omega mesh k) hT = triangleLagrangeInterpWkp k hk T hm (TauCeti.Wkp.restrictL
        (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT) m u) := by
  have hval := value_globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u
  refine brokenPolyAt_unique (openTri_sub hconf hreg) _ hT
    (triangleLagrangeInterpWkp k hk T hm _).2 ?_
  have hbp_eq := congrArg Subtype.val
    (brokenPolyAt_globalLagrangeInterpLp k hk hconf hreg (morreyExtFun hLip hOb hm u) hT)
  have hae1 := brokenPolyAt_ae (openTri_sub hconf hreg)
    ⟨globalLagrangeInterpLp k hk Omega mesh (morreyExtFun hLip hOb hm u),
      globalLagrangeInterpLp_mem_brokenPolySpace k hk hconf hreg _⟩ hT
  rw [← triangleLagrangeInterp_morreyExtFun_eq k hk hconf hreg hLip hOb hm u hT, ← hbp_eq]
  filter_upwards [hae1] with x hx
  change (TauCeti.W1p.value
    (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u : H1 Omega) : Vec2 → ℝ) x = _
  rw [hval]; exact hx

private lemma morreyExtFun_eq_zero_on_frontier_of_mem_w1p0Submodule {Omega : Opens Vec2}
    {mesh : Mesh2} (hconf : Conf2 Omega mesh) (hreg : IsRegularOpen (Omega : Set Vec2))
    (hLip : IsLipschitzPlanarDomain Omega) (hOb : IsBounded (Omega : Set Vec2))
    {m : ℕ} (hm : 2 ≤ m) {u : Hm Omega m}
    (hu0 : TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega hm u) ∈
      TauCeti.w1p0Submodule volume Omega 2) :
    Set.EqOn (morreyExtFun hLip hOb hm u) 0 (frontier (Omega : Set Vec2)) := by
  classical
  rw [frontier_eq_biUnion_boundaryEdges hconf hreg]
  intro x hx; obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  obtain ⟨T, hT, i, hi⟩ := mem_meshEdges_iff.mp (boundaryEdges_subset_meshEdges he)
  have hcl_sub := closedInterior_subset_closure_of_mem hconf hT
  have hg_cont : ContinuousOn (morreyExtFun hLip hOb hm u) T.closedInterior := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ι : T.closedInterior → closure (Omega : Set Vec2) := fun y ↦ ⟨y.1, hcl_sub y.2⟩
    have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
    rw [show T.closedInterior.domRestrict (morreyExtFun hLip hOb hm u) = (morreyContinuousL hLip hOb
      (lowerOrderN Omega hm u)).comp ⟨ι, hι⟩ from by ext y; simp [morreyExtFun_def, hcl_sub y.2, ι]]
    exact (morreyContinuousL hLip hOb _).continuous.comp hι
  have hg_ae : TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega hm u)) =ᵐ[
      volume.restrict (openTriangle T)] morreyExtFun hLip hOb hm u := by
    have hsub := openTri_sub hconf hreg T hT; rw [TauCeti.Wkp.value_firstOrder]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (morreyContinuousL_apply_ae_restrict hLip hOb (lowerOrderN Omega hm u)),
      ae_restrict_mem (isOpen_openTriangle T).measurableSet] with y hy hym
    rw [morreyExtFun_def]; dsimp only; rw [dite_eq_left (subset_closure (hsub hym)), hy (hsub hym)]
  exact eqOn_zero_triangleEdge_of_mem_w1p0Submodule hconf hreg hu0 he hT hi hg_cont hg_ae hxe

/-- Global conforming `H_0^1(Ω)` degree-`k` Lagrange interpolant
`I_h^k u ∈ conformingLagrangeZeroSpace Omega mesh k` of `u ∈ W^{m, 2}(Ω)` (`2 ≤ m`) with
vanishing trace on `∂Ω`. -/
def globalLagrangeInterpW1p0 (k : ℕ) (hk : 1 ≤ k) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hLip : IsLipschitzPlanarDomain Omega)
    (hOb : IsBounded (Omega : Set Vec2)) {m : ℕ} (hm : 2 ≤ m) (u : TauCeti.Wkp volume Omega 2 m)
    (hu0 : TauCeti.Wkp.firstOrder 1 (lowerOrderN Omega hm u) ∈
      TauCeti.w1p0Submodule volume Omega 2) : conformingLagrangeZeroSpace Omega mesh k := by
  let w : H1 Omega := (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u : H1 Omega)
  have hw0 : w ∈ TauCeti.w1p0Submodule volume Omega 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hOb
      (continuousOn_globalLagrangeInterp k hk hconf (morreyExtFun hLip hOb hm u))
      (globalLagrangeInterp_eq_zero_on_frontier k hk hconf hreg
        (morreyExtFun_eq_zero_on_frontier_of_mem_w1p0Submodule hconf hreg hLip hOb hm hu0)) ?_
    rw [show TauCeti.W1p.value w = _ from value_globalLagrangeInterpW1p k hk hconf hreg hLip
      hOb hm u]; exact globalLagrangeInterpLp_ae_eq k hk hconf _
  exact ⟨⟨w, hw0⟩, mem_conformingLagrangeZeroSpace_iff.mpr
    (globalLagrangeInterpW1p k hk hconf hreg hLip hOb hm u).2⟩
end GlobalLagrangeAndConformingSpaces
end FiniteElement.SimplicialSobolev
end
