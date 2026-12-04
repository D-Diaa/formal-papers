module

public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regular Equilateral Simplices and Guermond–Nazarov Stiffness Integrals

Reusable theory under standard Lean axioms for canonical regular unit-edge $d$-simplices in
`EuclideanSpace ℝ (Fin d)`, their exact barycentric gradient Gram matrix, and the Guermond–Nazarov
affine-mapped stiffness integral identity on arbitrary nondegenerate $d$-simplices:

1. **Canonical unit-edge regular $d$-simplex**: `FiniteElement.unitEquilateralVertex` and
   `FiniteElement.unitEquilateralSimplex` ($d \ge 1$) with unit edge lengths `‖v i - v j‖ = 1`,
   `Affine.Simplex.Equilateral` certificate `FiniteElement.equilateral_unitEquilateralSimplex`,
   and Sherman–Morrison Gram matrix `⟪u_j, u_k⟫ = (1 / 2) (δ_{jk} + 1)`.
2. **Exact barycentric gradient Gram matrix**: closed-form expressions
   `2 • (u_j - ((d : ℝ) + 1)⁻¹ • ∑ k, u_k)` for the barycentric coordinate gradients of
   `unitEquilateralSimplex d` and the exact inner-product identity
   `⟪∇λ̃_j, ∇λ̃_i⟫ = 2 d / (d + 1)` ($i = j$) and `-2 / (d + 1)` ($i \ne j$).
3. **Guermond–Nazarov affine-mapped stiffness identity**: for any nondegenerate $d$-simplex `T`
   and the affine equivalence `equilateralAffineEquiv T` mapping `unitEquilateralSimplex d` to `T`
   with linear Jacobian `J_T`, the adjoint-pulled-back gradients satisfy
   `⟪J_Tᵀ (∇λ_j), J_Tᵀ (∇λ_i)⟫ = 2 d / (d + 1)` ($i = j$) and `-2 / (d + 1)` ($i \ne j$),
   yielding `∫ x in T.closedInterior, ⟪J_Tᵀ (∇λ_j), J_Tᵀ (∇λ_i)⟫ ∂μ =`
   `(if i = j then gnGamma d else -gnAlpha d) * μ.real T.closedInterior`.
4. **Low-dimensional witnesses and sharpness**: exact `(α, γ)` values in `d = 1, 2, 3`, and an
   obtuse planar triangle witness where the raw Euclidean inner product `⟪∇λ_1, ∇λ_0⟫` is strictly
   positive (`3 > 0`), showing that the equilateral pullback factor `J_Tᵀ` is essential.

## Main declarations

* `FiniteElement.unitEquilateralVertex`, `FiniteElement.norm_sub_unitEquilateralVertex`,
  `FiniteElement.inner_unitEquilateralVertex`,
  `FiniteElement.affineIndependent_unitEquilateralVertex`,
  `FiniteElement.unitEquilateralSimplex`,
  `FiniteElement.equilateral_unitEquilateralSimplex`.
* `FiniteElement.gnAlpha`, `FiniteElement.gnGamma`,
  `FiniteElement.gnAlpha_pos`, `FiniteElement.gnGamma_nonneg`, `FiniteElement.gnGamma_pos`,
  `FiniteElement.gnGamma_div_gnAlpha`, `FiniteElement.gnGamma_eq_mul_gnAlpha`,
  `FiniteElement.affineGrad_barycentricCoord_unitEquilateralSimplex_castSucc`,
  `FiniteElement.inner_affineGrad_barycentricCoord_unitEquilateralSimplex`.
* `FiniteElement.equilateralAffineEquiv`, `FiniteElement.equilateralAffineEquiv_apply`,
  `FiniteElement.equilateralAffineEquiv_vertex`,
  `FiniteElement.barycentricCoord_comp_equilateralAffineEquiv`,
  `FiniteElement.adjoint_equilateralAffineEquiv_affineGrad`,
  `FiniteElement.inner_adjoint_equilateralAffineEquiv_barycentricCoord`,
  `FiniteElement.setIntegral_adjoint_equilateralAffineEquiv`.
* `FiniteElement.gnConstants_lowDim`,
  `FiniteElement.exists_obtuseTriangle_inner_barycentricGrad_pos`.
-/

public section

namespace FiniteElement

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### 1. Canonical Unit-Edge Regular $d$-Simplex -/

section UnitEquilateralSimplex

/-- Vertices of the canonical unit-edge regular $d$-simplex in `EuclideanSpace ℝ (Fin d)` for
`d ≥ 1`: the final vertex is `0`, and the `j`-th vertex (`j : Fin d`) is
`(1 / √2) e_j + ((√(d + 1) - 1) / (d √2)) 1_d`. -/
noncomputable def unitEquilateralVertex (d : ℕ) (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  Fin.lastCases 0
    (fun j : Fin d ↦
      (1 / Real.sqrt 2) • EuclideanSpace.single j (1 : ℝ) +
        ((Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt 2)) •
          WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))
    i

/-- Explicit formula for `unitEquilateralVertex d i` via `Fin.lastCases`. -/
theorem unitEquilateralVertex_def (d : ℕ) (i : Fin (d + 1)) :
    unitEquilateralVertex d i =
      Fin.lastCases 0
        (fun j : Fin d ↦
          (1 / Real.sqrt 2) • EuclideanSpace.single j (1 : ℝ) +
            ((Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt 2)) •
              WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))
        i := by rfl

/-- The final vertex `unitEquilateralVertex d (Fin.last d)` is the origin `0`. -/
@[simp, grind =]
theorem unitEquilateralVertex_last (d : ℕ) :
    unitEquilateralVertex d (Fin.last d) = 0 := by
  simp [unitEquilateralVertex_def]

/-- Explicit coordinates of the `j`-th non-origin vertex
`unitEquilateralVertex d (Fin.castSucc j)`. -/
@[simp, grind =]
theorem unitEquilateralVertex_castSucc (d : ℕ) (j : Fin d) :
    unitEquilateralVertex d (Fin.castSucc j) =
      (1 / Real.sqrt 2) • EuclideanSpace.single j (1 : ℝ) +
        ((Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt 2)) •
          WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by
  simp [unitEquilateralVertex_def]

private lemma inner_single_ones_euclideanSpace (d : ℕ) (j : Fin d) :
    ⟪EuclideanSpace.single j (1 : ℝ),
      (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
  simp [EuclideanSpace.inner_single_left]

private lemma inner_ones_self_euclideanSpace (d : ℕ) :
    ⟪(WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin d)),
      (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin d))⟫ = (d : ℝ) := by
  rw [PiLp.inner_apply]; simp

/-- Gram matrix of the edge vectors `unitEquilateralVertex d (Fin.castSucc j)`:
`⟪u_j, u_k⟫ = 1` if `j = k` and `1 / 2` if `j ≠ k`. -/
theorem inner_unitEquilateralVertex (d : ℕ) [NeZero d] (j k : Fin d) :
    ⟪unitEquilateralVertex d (Fin.castSucc j), unitEquilateralVertex d (Fin.castSucc k)⟫ =
      if j = k then 1 else (1 / 2 : ℝ) := by
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  let c : ℝ := (Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt 2)
  let s : ℝ := 1 / Real.sqrt 2
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hd1 : Real.sqrt ((d : ℝ) + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hexp : ⟪s • EuclideanSpace.single j (1 : ℝ) + c • ones,
      s • EuclideanSpace.single k (1 : ℝ) + c • ones⟫ =
      s ^ 2 * (if j = k then (1 : ℝ) else 0) + 2 * s * c + (d : ℝ) * c ^ 2 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have hjk1 : ⟪EuclideanSpace.single j (1 : ℝ), ones⟫ = 1 :=
      inner_single_ones_euclideanSpace d j
    have hjk2 : ⟪ones, EuclideanSpace.single k (1 : ℝ)⟫ = 1 := by
      rw [real_inner_comm]; exact inner_single_ones_euclideanSpace d k
    have hoo : ⟪ones, ones⟫ = (d : ℝ) := inner_ones_self_euclideanSpace d
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul, hjk1, hjk2, hoo]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]; ring
  have htail : 2 * s * c + (d : ℝ) * c ^ 2 = (1 / 2 : ℝ) := by
    dsimp only [s, c]
    field_simp [hd, h2ne]
    nlinarith [h2, hd1]
  have hs2 : s ^ 2 = (1 / 2 : ℝ) := by
    dsimp only [s]
    rw [div_pow, one_pow, h2]
  rw [unitEquilateralVertex_castSucc, unitEquilateralVertex_castSucc]
  change ⟪s • EuclideanSpace.single j (1 : ℝ) + c • ones,
    s • EuclideanSpace.single k (1 : ℝ) + c • ones⟫ = _
  rw [hexp, add_assoc, htail, hs2]
  split_ifs <;> norm_num

/-- Every edge between distinct vertices of `unitEquilateralVertex d` has Euclidean length `1`. -/
theorem norm_sub_unitEquilateralVertex (d : ℕ) [NeZero d] {i j : Fin (d + 1)} (hij : i ≠ j) :
    ‖unitEquilateralVertex d i - unitEquilateralVertex d j‖ = 1 := by
  have hsq : ‖unitEquilateralVertex d i - unitEquilateralVertex d j‖ ^ 2 = 1 := by
    revert hij
    refine Fin.lastCases ?_ (fun a ↦ Fin.lastCases ?_ (fun b ↦ ?_) j) i
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · intro h; exact absurd rfl h
      · intro _hne
        rw [unitEquilateralVertex_last, zero_sub, norm_neg, ← real_inner_self_eq_norm_sq,
          inner_unitEquilateralVertex]
        simp
    · intro _hne
      rw [unitEquilateralVertex_last, sub_zero, ← real_inner_self_eq_norm_sq,
        inner_unitEquilateralVertex]
      simp
    · intro hab_cast
      have hab : a ≠ b := fun h ↦ hab_cast (congrArg Fin.castSucc h)
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_unitEquilateralVertex d a a, inner_unitEquilateralVertex d a b,
        inner_unitEquilateralVertex d b a, inner_unitEquilateralVertex d b b]
      simp only [hab, hab.symm, ↓reduceIte]
      norm_num
  have hn : 0 ≤ ‖unitEquilateralVertex d i - unitEquilateralVertex d j‖ := norm_nonneg _
  nlinarith

/-- The `d + 1` vertices `unitEquilateralVertex d` are affinely independent in
`EuclideanSpace ℝ (Fin d)`. -/
theorem affineIndependent_unitEquilateralVertex (d : ℕ) [NeZero d] :
    AffineIndependent ℝ (unitEquilateralVertex d) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (unitEquilateralVertex d) (Fin.last d)]
  rw [← linearIndependent_equiv (finSuccAboveEquiv (Fin.last d))]
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hsum : (∑ k : Fin d, c k • unitEquilateralVertex d (Fin.castSucc k)) = 0 := by
    simpa [finSuccAboveEquiv_apply, vsub_eq_sub, unitEquilateralVertex_last] using hc
  have hinner :
      ⟪∑ k : Fin d, c k • unitEquilateralVertex d (Fin.castSucc k),
        ∑ m : Fin d, c m • unitEquilateralVertex d (Fin.castSucc m)⟫ = 0 := by
    rw [hsum, inner_zero_left]
  have hexp :
      ⟪∑ k : Fin d, c k • unitEquilateralVertex d (Fin.castSucc k),
        ∑ m : Fin d, c m • unitEquilateralVertex d (Fin.castSucc m)⟫ =
      (1 / 2 : ℝ) * ∑ k : Fin d, c k ^ 2 + (1 / 2 : ℝ) * (∑ k : Fin d, c k) ^ 2 := by
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_unitEquilateralVertex]
    have h1 : ∀ k : Fin d, (∑ m : Fin d, c k * (c m * if k = m then 1 else (1 / 2 : ℝ))) =
        (1 / 2 : ℝ) * c k ^ 2 + (1 / 2 : ℝ) * (c k * ∑ m : Fin d, c m) := fun k ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      have he : ∑ m ∈ Finset.univ.erase k, c k * (c m * if k = m then 1 else (1 / 2 : ℝ)) =
          (1 / 2 : ℝ) * (c k * ∑ m ∈ Finset.univ.erase k, c m) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hkm : k ≠ m := (Finset.mem_erase.mp hm).1.symm
        simp only [hkm, ↓reduceIte]; ring
      have htot : ∑ m : Fin d, c m = c k + ∑ m ∈ Finset.univ.erase k, c m :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      rw [he, htot]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp] at hinner
  have hsq_nonneg : 0 ≤ ∑ k : Fin d, c k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k)
  have hsum_sq_nonneg : 0 ≤ (∑ k : Fin d, c k) ^ 2 := sq_nonneg _
  have hsq_zero : ∑ k : Fin d, c k ^ 2 = 0 := by nlinarith
  have hj_sq : c j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (c k)).mp hsq_zero j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hj_sq

/-- Canonical unit-edge regular $d$-simplex $\widetilde K$ in `EuclideanSpace ℝ (Fin d)` for
`d ≥ 1`. -/
noncomputable def unitEquilateralSimplex (d : ℕ) [NeZero d] :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d where
  points := unitEquilateralVertex d
  independent := affineIndependent_unitEquilateralVertex d

/-- Vertex family of `unitEquilateralSimplex d`. -/
theorem unitEquilateralSimplex_def (d : ℕ) [NeZero d] :
    (unitEquilateralSimplex d).points = unitEquilateralVertex d := by rfl

/-- The `i`-th vertex of `unitEquilateralSimplex d` is `unitEquilateralVertex d i`. -/
@[simp, grind =]
theorem unitEquilateralSimplex_points (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    (unitEquilateralSimplex d).points i = unitEquilateralVertex d i := by rfl

/-- The canonical unit-edge $d$-simplex `unitEquilateralSimplex d` is equilateral in the sense of
`Affine.Simplex.Equilateral`, with common edge length `1`. -/
theorem equilateral_unitEquilateralSimplex (d : ℕ) [NeZero d] :
    (unitEquilateralSimplex d).Equilateral :=
  ⟨1, fun i j hij ↦ by
    rw [unitEquilateralSimplex_points, unitEquilateralSimplex_points, dist_eq_norm]
    exact norm_sub_unitEquilateralVertex d hij⟩

end UnitEquilateralSimplex

/-! ### 2. Guermond–Nazarov Constants and Barycentric Gradient Gram Matrix -/

section GradientGram

/-- Off-diagonal Guermond–Nazarov equilateral simplex constant `α = 2 / (d + 1)`. -/
noncomputable def gnAlpha (d : ℕ) : ℝ := 2 / ((d : ℝ) + 1)

/-- Explicit formula `gnAlpha d = 2 / (d + 1)`. -/
theorem gnAlpha_def (d : ℕ) : gnAlpha d = 2 / ((d : ℝ) + 1) := by rfl

/-- Diagonal Guermond–Nazarov equilateral simplex constant `γ = 2 d / (d + 1)`. -/
noncomputable def gnGamma (d : ℕ) : ℝ := (2 * (d : ℝ)) / ((d : ℝ) + 1)

/-- Explicit formula `gnGamma d = (2 * d) / (d + 1)`. -/
theorem gnGamma_def (d : ℕ) : gnGamma d = (2 * (d : ℝ)) / ((d : ℝ) + 1) := by rfl

/-- Strict positivity `0 < gnAlpha d` in every dimension `d`. -/
theorem gnAlpha_pos (d : ℕ) : 0 < gnAlpha d := by
  rw [gnAlpha_def]; positivity

/-- Nonnegativity `0 ≤ gnGamma d` in every dimension `d`. -/
theorem gnGamma_nonneg (d : ℕ) : 0 ≤ gnGamma d := by
  rw [gnGamma_def]; positivity

/-- Strict positivity `0 < gnGamma d` in positive dimension `d ≥ 1`. -/
theorem gnGamma_pos (d : ℕ) [NeZero d] : 0 < gnGamma d := by
  rw [gnGamma_def]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  positivity

/-- Exact ratio `gnGamma d / gnAlpha d = d` between the diagonal and off-diagonal
Guermond–Nazarov constants. -/
@[simp, grind =]
theorem gnGamma_div_gnAlpha (d : ℕ) : gnGamma d / gnAlpha d = (d : ℝ) := by
  rw [gnGamma_def, gnAlpha_def]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1]

/-- Exact linear relation `gnGamma d = d * gnAlpha d`. -/
theorem gnGamma_eq_mul_gnAlpha (d : ℕ) : gnGamma d = (d : ℝ) * gnAlpha d := by
  rw [gnGamma_def, gnAlpha_def]; ring

private lemma inner_sum_unitEquilateralVertex (d : ℕ) [NeZero d] (m : Fin d) :
    ⟪∑ k : Fin d, unitEquilateralVertex d (Fin.castSucc k),
      unitEquilateralVertex d (Fin.castSucc m)⟫ = ((d : ℝ) + 1) / 2 := by
  rw [sum_inner]
  simp_rw [inner_unitEquilateralVertex]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  simp only [↓reduceIte]
  have hother :
      ∑ k ∈ Finset.univ.erase m, (if k = m then (1 : ℝ) else 1 / 2) =
        ((d : ℝ) - 1) * (1 / 2 : ℝ) := by
    have heq :
        ∑ k ∈ Finset.univ.erase m, (if k = m then (1 : ℝ) else 1 / 2) =
          ∑ _k ∈ Finset.univ.erase m, (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≠ m := Finset.ne_of_mem_erase hk
      simp only [hkm, ↓reduceIte]
    rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos d), Nat.cast_one]
  rw [hother]
  ring

private lemma inner_sum_unitEquilateralVertex_self (d : ℕ) [NeZero d] :
    ⟪∑ k : Fin d, unitEquilateralVertex d (Fin.castSucc k),
      ∑ m : Fin d, unitEquilateralVertex d (Fin.castSucc m)⟫ = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  rw [inner_sum]
  simp_rw [inner_sum_unitEquilateralVertex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private lemma eq_of_forall_inner_unitEquilateralVertex (d : ℕ) [NeZero d]
    {x y : EuclideanSpace ℝ (Fin d)}
    (h : ∀ m : Fin d,
      ⟪x, unitEquilateralVertex d (Fin.castSucc m)⟫ =
        ⟪y, unitEquilateralVertex d (Fin.castSucc m)⟫) :
    x = y := by
  let b := (unitEquilateralSimplex d).edgeBasis (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hb : ∀ m : Fin d, b m = unitEquilateralVertex d (Fin.castSucc m) := fun m ↦ by
    simp [b, unitEquilateralSimplex_points]
  have hzero : x - y = 0 := by
    have hcoeff : ∀ m : Fin d, ⟪x - y, b m⟫ = 0 := fun m ↦ by
      rw [hb m, inner_sub_left, h m, sub_self]
    have hrepr : x - y = ∑ m : Fin d, b.repr (x - y) m • b m := (b.sum_repr (x - y)).symm
    have hnorm : ⟪x - y, x - y⟫ = 0 := by
      nth_rw 2 [hrepr]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [real_inner_smul_right, hcoeff m, mul_zero]
    exact inner_self_eq_zero.mp hnorm
  exact sub_eq_zero.mp hzero

/-- Closed-form Sherman–Morrison expression for the barycentric coordinate gradient
`affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc j))`. -/
theorem affineGrad_barycentricCoord_unitEquilateralSimplex_castSucc (d : ℕ) [NeZero d]
    (j : Fin d) :
    affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc j)) =
      (2 : ℝ) •
        (unitEquilateralVertex d (Fin.castSucc j) -
          ((d : ℝ) + 1)⁻¹ • ∑ k : Fin d, unitEquilateralVertex d (Fin.castSucc k)) := by
  refine eq_of_forall_inner_unitEquilateralVertex d fun m ↦ ?_
  have hL :
      ⟪affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc j)),
        unitEquilateralVertex d (Fin.castSucc m)⟫ =
      if j = m then (1 : ℝ) else 0 := by
    have hsub := inner_affineGrad_sub
      (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc j))
      ((unitEquilateralSimplex d).points (Fin.last d))
      ((unitEquilateralSimplex d).points (Fin.castSucc m))
    rw [barycentricCoord_apply_vertex, barycentricCoord_apply_vertex,
      unitEquilateralSimplex_points, unitEquilateralSimplex_points,
      unitEquilateralVertex_last, sub_zero] at hsub
    have hlast_ne : Fin.castSucc j ≠ Fin.last d := Fin.castSucc_ne_last j
    simp only [hlast_ne, ↓reduceIte, sub_zero, Fin.castSucc_inj] at hsub
    exact hsub
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hR :
      ⟪(2 : ℝ) •
        (unitEquilateralVertex d (Fin.castSucc j) -
          ((d : ℝ) + 1)⁻¹ • ∑ k : Fin d, unitEquilateralVertex d (Fin.castSucc k)),
        unitEquilateralVertex d (Fin.castSucc m)⟫ =
      if j = m then (1 : ℝ) else 0 := by
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_unitEquilateralVertex,
      inner_sum_unitEquilateralVertex]
    split_ifs <;> field_simp [hd1] <;> ring
  rw [hL, hR]

private lemma affineMap_ext_on_simplex {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E}
    (h : ∀ i : Fin (d + 1), f (T.points i) = g (T.points i)) : f = g := by
  ext x
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw f
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, simplexAffineBasis_apply]
  congr 1; ext i; rw [h i]

private lemma affineMap_sum_apply {ι : Type*} {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E))
    (x : EuclideanSpace ℝ (Fin d)) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_affineGrad_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∑ i : Fin (d + 1), affineGrad (barycentricCoord T i) = 0 := by
  rw [← affineGrad_sum]
  have hconst : ∑ i : Fin (d + 1), barycentricCoord T i =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ) := by
    ext x
    change (∑ i : Fin (d + 1), barycentricCoord T i) x = 1
    rw [affineMap_sum_apply, sum_barycentricCoord]
  rw [hconst, affineGrad_const]

private lemma affineGrad_barycentricCoord_last {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    affineGrad (barycentricCoord T (Fin.last d)) =
      -∑ j : Fin d, affineGrad (barycentricCoord T (Fin.castSucc j)) := by
  have h := sum_affineGrad_barycentricCoord T
  rw [Fin.sum_univ_castSucc] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma inner_affineGrad_unitEquilateral_castSucc_castSucc (d : ℕ) [NeZero d]
    (j k : Fin d) :
    ⟪affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc j)),
      affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc k))⟫ =
      if j = k then gnGamma d else -gnAlpha d := by
  rw [affineGrad_barycentricCoord_unitEquilateralSimplex_castSucc,
    affineGrad_barycentricCoord_unitEquilateralSimplex_castSucc]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [inner_unitEquilateralVertex, inner_sum_unitEquilateralVertex,
    real_inner_comm (∑ k : Fin d, unitEquilateralVertex d (Fin.castSucc k)),
    inner_sum_unitEquilateralVertex, inner_sum_unitEquilateralVertex_self]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [gnGamma_def, gnAlpha_def]
  split_ifs <;> field_simp [hd1] <;> ring

/-- **Barycentric gradient inner-product identity** on the regular unit-edge simplex:
`⟪∇λ̃_j, ∇λ̃_i⟫ = 2 d / (d + 1)` if `i = j` and `-2 / (d + 1)` if `i ≠ j`. -/
theorem inner_affineGrad_barycentricCoord_unitEquilateralSimplex (d : ℕ) [NeZero d]
    (i j : Fin (d + 1)) :
    ⟪affineGrad (barycentricCoord (unitEquilateralSimplex d) j),
      affineGrad (barycentricCoord (unitEquilateralSimplex d) i)⟫ =
      if i = j then gnGamma d else -gnAlpha d := by
  have hcast_last : ∀ k : Fin d,
      ⟪affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.last d)),
        affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc k))⟫ =
        -gnAlpha d := fun k ↦ by
    rw [affineGrad_barycentricCoord_last, inner_neg_left, sum_inner]
    simp_rw [inner_affineGrad_unitEquilateral_castSucc_castSucc]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hother :
        ∑ m ∈ Finset.univ.erase k, (if m = k then gnGamma d else -gnAlpha d) =
          ((d : ℝ) - 1) * (-gnAlpha d) := by
      have heq :
          ∑ m ∈ Finset.univ.erase k, (if m = k then gnGamma d else -gnAlpha d) =
            ∑ _m ∈ Finset.univ.erase k, (-gnAlpha d) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≠ k := Finset.ne_of_mem_erase hm
        simp only [hmk, ↓reduceIte]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos d), Nat.cast_one]
    rw [hother, gnGamma_def, gnAlpha_def]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1]; ring
  refine Fin.lastCases ?_ (fun a ↦ Fin.lastCases ?_ (fun b ↦ ?_) j) i
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [↓reduceIte]
      nth_rw 1 [affineGrad_barycentricCoord_last]
      rw [inner_neg_left, sum_inner]
      have hcomm : ∀ k : Fin d,
          ⟪affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.castSucc k)),
            affineGrad (barycentricCoord (unitEquilateralSimplex d) (Fin.last d))⟫ =
            -gnAlpha d := fun k ↦ by
        rw [real_inner_comm]
        exact hcast_last k
      simp_rw [hcomm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        gnGamma_eq_mul_gnAlpha]
      ring
    · rw [real_inner_comm, hcast_last b]
      have hne : Fin.last d ≠ Fin.castSucc b := (Fin.castSucc_ne_last b).symm
      simp only [hne, ↓reduceIte]
  · rw [hcast_last a]
    have hne : Fin.castSucc a ≠ Fin.last d := Fin.castSucc_ne_last a
    simp only [hne, ↓reduceIte]
  · rw [inner_affineGrad_unitEquilateral_castSucc_castSucc]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : Fin.castSucc a ≠ Fin.castSucc b := fun h ↦ hab (Fin.castSucc_inj.mp h)
      simp [Ne.symm hab, hne]

end GradientGram

/-! ### 3. Guermond–Nazarov Affine-Mapped Stiffness Identity -/

section GuermondNazarov

variable {d : ℕ} [NeZero d]

/-- Canonical affine equivalence `Φ_T : ℝ^d ≃ᵃ[ℝ] ℝ^d` mapping `unitEquilateralSimplex d` onto a
given nondegenerate `d`-simplex `T`. -/
noncomputable def equilateralAffineEquiv (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((unitEquilateralSimplex d).refAffineEquiv finrank_euclideanSpace_fin).symm.trans
    (T.refAffineEquiv finrank_euclideanSpace_fin)

/-- Explicit definition of `equilateralAffineEquiv T` as a composite reference affine
equivalence. -/
theorem equilateralAffineEquiv_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    equilateralAffineEquiv T =
      ((unitEquilateralSimplex d).refAffineEquiv finrank_euclideanSpace_fin).symm.trans
        (T.refAffineEquiv finrank_euclideanSpace_fin) := by rfl

/-- Pointwise evaluation formula for `equilateralAffineEquiv T`. -/
theorem equilateralAffineEquiv_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) :
    equilateralAffineEquiv T x =
      T.refAffineEquiv finrank_euclideanSpace_fin
        (((unitEquilateralSimplex d).refAffineEquiv finrank_euclideanSpace_fin).symm x) := by rfl

/-- `equilateralAffineEquiv T` maps the `i`-th vertex `unitEquilateralVertex d i` of
`unitEquilateralSimplex d` to `T.points i`. -/
@[simp, grind =]
theorem equilateralAffineEquiv_vertex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) :
    equilateralAffineEquiv T (unitEquilateralVertex d i) = T.points i := by
  rw [equilateralAffineEquiv_def, AffineEquiv.trans_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [show unitEquilateralVertex d (Fin.last d) =
      (unitEquilateralSimplex d).refAffineEquiv finrank_euclideanSpace_fin 0 from
        ((unitEquilateralSimplex d).refAffineEquiv_zero finrank_euclideanSpace_fin).symm,
      AffineEquiv.symm_apply_apply, T.refAffineEquiv_zero finrank_euclideanSpace_fin]
  · rw [show unitEquilateralVertex d (Fin.castSucc j) =
      (unitEquilateralSimplex d).refAffineEquiv finrank_euclideanSpace_fin (Pi.single j 1) from
        ((unitEquilateralSimplex d).refAffineEquiv_single finrank_euclideanSpace_fin j).symm,
      AffineEquiv.symm_apply_apply, T.refAffineEquiv_single finrank_euclideanSpace_fin j]

/-- Pullback of barycentric coordinates along `equilateralAffineEquiv T` equals the barycentric
coordinates on `unitEquilateralSimplex d`. -/
theorem barycentricCoord_comp_equilateralAffineEquiv
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    barycentricCoord T i (equilateralAffineEquiv T x) =
      barycentricCoord (unitEquilateralSimplex d) i x := by
  let ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    (barycentricCoord T i).comp (equilateralAffineEquiv T).toAffineMap
  have heq : ψ = barycentricCoord (unitEquilateralSimplex d) i := by
    refine affineMap_ext_on_simplex (unitEquilateralSimplex d) fun k ↦ ?_
    change barycentricCoord T i (equilateralAffineEquiv T ((unitEquilateralSimplex d).points k)) =
      barycentricCoord (unitEquilateralSimplex d) i ((unitEquilateralSimplex d).points k)
    rw [unitEquilateralSimplex_points, equilateralAffineEquiv_vertex,
      barycentricCoord_apply_vertex, ← unitEquilateralSimplex_points,
      barycentricCoord_apply_vertex]
  exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ ↦ f x) heq

/-- **Chain rule for equilateral pullback gradients**:
`J_Tᵀ (∇λ_i) = ∇λ̃_i`, where `J_T` is the continuous linear part of `equilateralAffineEquiv T`. -/
theorem adjoint_equilateralAffineEquiv_affineGrad
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    (equilateralAffineEquiv T).toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
        (affineGrad (barycentricCoord T i)) =
      affineGrad (barycentricCoord (unitEquilateralSimplex d) i) := by
  apply ext_inner_right ℝ
  intro w
  let Φc := (equilateralAffineEquiv T).toContinuousAffineEquiv
  rw [ContinuousLinearMap.adjoint_inner_left, inner_affineGrad, inner_affineGrad]
  have hlin : (barycentricCoord T i).linear (Φc.toContinuousAffineMap.contLinear w) =
      barycentricCoord T i (equilateralAffineEquiv T w) -
        barycentricCoord T i (equilateralAffineEquiv T 0) := by
    change (barycentricCoord T i).linear ((equilateralAffineEquiv T).linear w) = _
    have h1 := (equilateralAffineEquiv T).map_vadd 0 w
    have hmv := (barycentricCoord T i).map_vadd (equilateralAffineEquiv T 0)
      ((equilateralAffineEquiv T).linear w)
    simp only [vadd_eq_add, add_zero] at h1
    simp only [vadd_eq_add] at hmv
    rw [h1, hmv, add_sub_cancel_right]
  have hlin2 : (barycentricCoord (unitEquilateralSimplex d) i).linear w =
      barycentricCoord (unitEquilateralSimplex d) i w -
        barycentricCoord (unitEquilateralSimplex d) i 0 := by
    have hmv := (barycentricCoord (unitEquilateralSimplex d) i).map_vadd 0 w
    simp only [vadd_eq_add, add_zero] at hmv
    rw [hmv, add_sub_cancel_right]
  rw [hlin, hlin2, barycentricCoord_comp_equilateralAffineEquiv,
    barycentricCoord_comp_equilateralAffineEquiv]

/-- **Guermond–Nazarov pointwise stiffness integrand identity**:
for any nondegenerate `d`-simplex `T` and vertices `i, j`,
`⟪J_Tᵀ (∇λ_j), J_Tᵀ (∇λ_i)⟫ = gnGamma d` if `i = j` and `-gnAlpha d` if `i ≠ j`. -/
@[simp, grind =]
theorem inner_adjoint_equilateralAffineEquiv_barycentricCoord
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    ⟪(equilateralAffineEquiv T).toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
        (affineGrad (barycentricCoord T j)),
      (equilateralAffineEquiv T).toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
        (affineGrad (barycentricCoord T i))⟫ =
      if i = j then gnGamma d else -gnAlpha d := by
  rw [adjoint_equilateralAffineEquiv_affineGrad, adjoint_equilateralAffineEquiv_affineGrad]
  exact inner_affineGrad_barycentricCoord_unitEquilateralSimplex d i j

/-- **Guermond–Nazarov integral identity**: integrating the equilateral-pulled-back barycentric
gradient inner product over `T.closedInterior` with respect to any measure `μ` yields
`γ μ.real T.closedInterior` (`i = j`) and `-α μ.real T.closedInterior` (`i ≠ j`), with
`α = 2 / (d + 1)` and `γ = 2 d / (d + 1)`. -/
theorem setIntegral_adjoint_equilateralAffineEquiv
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (i j : Fin (d + 1)) :
    ∫ _x in T.closedInterior,
      ⟪(equilateralAffineEquiv T).toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
          (affineGrad (barycentricCoord T j)),
        (equilateralAffineEquiv T).toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
          (affineGrad (barycentricCoord T i))⟫ ∂μ =
      (if i = j then gnGamma d else -gnAlpha d) * μ.real T.closedInterior := by
  rw [inner_adjoint_equilateralAffineEquiv_barycentricCoord, setIntegral_const, smul_eq_mul,
    mul_comm]

end GuermondNazarov

/-! ### 4. Low-Dimensional Witnesses and Sharpness -/

section Witnesses

/-- Exact Guermond–Nazarov constants `(α, γ)` in dimensions `d = 1, 2, 3`. -/
theorem gnConstants_lowDim :
    (gnAlpha 1 = 1 ∧ gnGamma 1 = 1) ∧
      (gnAlpha 2 = 2 / 3 ∧ gnGamma 2 = 4 / 3) ∧
      (gnAlpha 3 = 1 / 2 ∧ gnGamma 3 = 3 / 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [gnAlpha_def, gnGamma_def]

/-- Sharpness witness: without the equilateral pullback Jacobian `J_Tᵀ`, the raw Euclidean gradient
inner product `⟪∇λ_1, ∇λ_0⟫` on an obtuse planar triangle can be strictly positive (`3 > 0`). -/
theorem exists_obtuseTriangle_inner_barycentricGrad_pos :
    ∃ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      0 < ⟪affineGrad (barycentricCoord T 1), affineGrad (barycentricCoord T 0)⟫ := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 4]]
  have hind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
    simp [Fin.sum_univ_two, finSuccAboveEquiv_apply, v] at h0 h1
    fin_cases j
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨v, hind⟩
  have hgrad_coords : ∀ p : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ,
      (affineGrad p).ofLp 0 = p (T.points 1) - p (T.points 0) ∧
      (affineGrad p).ofLp 1 =
        4 * (p (T.points 2) - p (T.points 0)) - 2 * (p (T.points 1) - p (T.points 0)) := by
    intro p
    have h01 := inner_affineGrad_sub p (T.points 0) (T.points 1)
    have h02 := inner_affineGrad_sub p (T.points 0) (T.points 2)
    have hv0 : T.points 0 = 0 := rfl
    have hv1 : T.points 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl
    have hv2 : T.points 2 = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 4] := rfl
    rw [hv0, hv1, sub_zero, PiLp.inner_apply, Fin.sum_univ_two] at h01
    rw [hv0, hv2, sub_zero, PiLp.inner_apply, Fin.sum_univ_two] at h02
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      at h01 h02
    rw [hv0, hv1, hv2]
    exact ⟨by linarith, by linarith⟩
  have h0 := hgrad_coords (barycentricCoord T 0)
  have h1 := hgrad_coords (barycentricCoord T 1)
  simp only [barycentricCoord_apply_vertex, Fin.reduceEq, ↓reduceIte] at h0 h1
  refine ⟨T, ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
    conj_trivial, conj_trivial, h0.1, h0.2, h1.1, h1.2]
  norm_num

end Witnesses

end FiniteElement

end
