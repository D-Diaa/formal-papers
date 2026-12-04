/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Orthogonal Projections onto Definite Subspaces and Sherman–Morrison Dual Frames

This module develops coordinate-free orthogonal projections onto positive-definite subspaces of
indefinite real symmetric bilinear spaces, together with exact Sherman–Morrison rank-1 Gram
perturbations and biorthogonal dual frames, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Orthogonal projections onto definite subspaces**: For a symmetric real bilinear form `B` on a
   finite-dimensional space `V` and a positive-definite subspace `H ≤ V`, `H` and `B.orthogonal H`
   are complementary, yielding `LinearMap.BilinForm.orthoProj` onto `H` along `B.orthogonal H` and
   Pythagoras' identity. When `B` is negative definite on `B.orthogonal H`, any equal-rank
   positive-definite subspace `P ≤ V` maps isomorphically onto `H` via
   `LinearMap.BilinForm.orthoProjEquiv`, and every nonzero nonnegative vector `c` (`0 ≤ B c c`)
   has nonzero projection onto `H`.
2. **Sherman–Morrison rank-1 Gram perturbation and exact dual frames**: Over any symmetric real
   bilinear space `(V, B)`, given an orthonormal family `θ : ι → V`, an orthogonal `-2`-root
   `δ`, unit `x : ι → ℝ` (`∑ i, x i ^ 2 = 1`), and `ε : ℝ`,
   `LinearMap.BilinForm.perturbedFrame` has rank-1 perturbed Gram entries
   `(if i = j then 1 else 0) - (ε ^ 2 / 2) * (x i * x j)`, invariant image under any linear map
   killing `δ`, positive-definite span for `ε ^ 2 < 2` (with sharp isotropic failure at
   `ε = √2`), and an explicit biorthogonal dual frame `LinearMap.BilinForm.dualFrame` for
   `ε ^ 2 ≠ 2` with exact root-wall pairings and non-root stability.
3. **Concrete signature `(3, 1)` witnesses**: `[Nontrivial]` witnesses on `Fin 4 → ℝ` with the
   Lorentzian form of signature `(3, 1)` and `x` on the unit 2-sphere `S^2`.

## Main definitions

* `LinearMap.BilinForm.orthoProj`: the `B`-orthogonal projection `V →ₗ[ℝ] H` onto a
  positive-definite subspace `H` along `B.orthogonal H`.
* `LinearMap.BilinForm.orthoProjEquiv`: the comparison linear equivalence `P ≃ₗ[ℝ] H` between two
  equal-rank positive-definite subspaces when `B.orthogonal H` is negative definite.
* `LinearMap.BilinForm.perturbedFrame`: rank-1 perturbed frame `ω i = θ i - (ε / 2) • (x i • δ)`.
* `LinearMap.BilinForm.dualFrame`: exact Sherman–Morrison biorthogonal dual frame `ω^* j` for
  `ε ^ 2 ≠ 2`.
* `LinearMap.BilinForm.dualFrameStabilityThreshold`: quantitative threshold `ε₀(α) > 0` for
  non-root stability.
* `LinearMap.BilinForm.lorentzThreeOneBilin`, `LinearMap.BilinForm.lorentzThreeOnePosSubspace`,
  `LinearMap.BilinForm.lorentzThreeOneOrthoBasis`, `LinearMap.BilinForm.lorentzThreeOneRoot`:
  standard signature `(3, 1)` bilinear form, 3-plane, orthonormal frame, and `-2`-root on
  `Fin 4 → ℝ`.

## Main results

* `LinearMap.BilinForm.isCompl_orthogonal_of_posDef`, `LinearMap.BilinForm.orthoProj_apply_mem`,
  `LinearMap.BilinForm.orthoProj_apply_of_mem_orthogonal`, `LinearMap.BilinForm.ker_orthoProj`,
  `LinearMap.BilinForm.apply_sub_orthoProj_eq_zero`,
  `LinearMap.BilinForm.apply_orthoProj_self_add_sub`,
  `LinearMap.BilinForm.inf_orthogonal_eq_bot_of_posDef_of_negDef`,
  `LinearMap.BilinForm.orthoProj_ne_zero_of_nonneg`: orthogonal direct-sum decomposition,
  Pythagoras' identity, definiteness separation, and non-vanishing of projections.
* `LinearMap.BilinForm.perturbedFrame_pairing`, `LinearMap.BilinForm.perturbedFrame_orthoProj`,
  `LinearMap.BilinForm.perturbedFrame_quadForm`,
  `LinearMap.BilinForm.mul_le_perturbedFrame_quadForm`,
  `LinearMap.BilinForm.linearIndependent_perturbedFrame`,
  `LinearMap.BilinForm.posDef_restrict_span_perturbedFrame`,
  `LinearMap.BilinForm.not_posDef_restrict_span_perturbedFrame_sqrt_two`: Sherman–Morrison rank-1
  frame perturbation, positive-definiteness criterion, and `√2` sharpness counterexample.
* `LinearMap.BilinForm.perturbedFrame_dualFrame_pairing`,
  `LinearMap.BilinForm.dualFrame_mem_span`,
  `LinearMap.BilinForm.eq_sum_pairing_dualFrame_smul_of_mem_span`,
  `LinearMap.BilinForm.existsUnique_mem_span_pairing_eq`,
  `LinearMap.BilinForm.apply_root_perturbedFrame`, `LinearMap.BilinForm.apply_root_dualFrame`,
  `LinearMap.BilinForm.sum_dualFrame_mul_theta_pos_of_mem_Ioo`: exact biorthogonality, span
  uniqueness, root-wall formulas, and quantitative non-root stability.
* `LinearMap.BilinForm.posDef_perturbedFrame_lorentzThreeOne`,
  `LinearMap.BilinForm.not_posDef_perturbedFrame_lorentzThreeOne_sqrt_two`,
  `LinearMap.BilinForm.lorentzThreeOne_concrete_sphere_witness`: concrete `S^2` and signature
  `(3, 1)` witnesses on `Fin 4 → ℝ`.

## References

* [N. Bourbaki, *Algèbre. Chapitre IX*][bourbaki2007] (2007), Springer, §§1–6,
  ISBN 978-3-540-35338-6.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), 2nd ed., Cambridge University Press,
  §0.7.1 and Ch. 7, ISBN 978-0-521-54823-6.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. XV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

bilinear form, orthogonal projection, positive definite, Sherman–Morrison, dual frame
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

/-! ### Part 1: Orthogonal Projections onto Definite Subspaces -/

section OrthogonalProjection

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- If `B` is a symmetric real bilinear form on a finite-dimensional space `V` and `H ≤ V` is
positive definite (`(B.restrict H).toQuadraticMap.PosDef`), then `H` and `B.orthogonal H` are
complementary submodules of `V`. -/
theorem isCompl_orthogonal_of_posDef (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) : IsCompl H (B.orthogonal H) :=
  B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl
    ((posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate (B.restrict H)
      (hB.restrict H)).mp hH).2

/-- The `B`-orthogonal projection `V →ₗ[ℝ] H` onto a positive-definite subspace `H` along its
`B`-orthogonal complement `B.orthogonal H`. -/
@[expose] noncomputable def orthoProj (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) : V →ₗ[ℝ] H :=
  H.projectionOnto (B.orthogonal H) (B.isCompl_orthogonal_of_posDef hB H hH)

/-- Definitional unfolding of `LinearMap.BilinForm.orthoProj`. -/
theorem orthoProj_def (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) :
    B.orthoProj hB H hH =
      H.projectionOnto (B.orthogonal H) (B.isCompl_orthogonal_of_posDef hB H hH) :=
  rfl

/-- Applying `orthoProj` to a vector coerced from `H` returns that element of `H`. -/
@[simp, grind =]
theorem orthoProj_apply_subtype (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) (x : H) :
    B.orthoProj hB H hH (x : V) = x :=
  H.projectionOnto_apply_left (B.isCompl_orthogonal_of_posDef hB H hH) x

/-- Evaluating `orthoProj` on a vector lying in `H` returns that vector viewed in `H`. -/
theorem orthoProj_apply_mem (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) {x : V} (hx : x ∈ H) :
    B.orthoProj hB H hH x = ⟨x, hx⟩ :=
  H.projectionOnto_apply_of_mem_left (B.isCompl_orthogonal_of_posDef hB H hH) hx

/-- `orthoProj` maps `x` to `0` if and only if `x` lies in `B.orthogonal H`. -/
@[simp, grind =]
theorem orthoProj_apply_eq_zero_iff (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) {x : V} :
    B.orthoProj hB H hH x = 0 ↔ x ∈ B.orthogonal H :=
  H.projectionOnto_apply_eq_zero_iff (B.isCompl_orthogonal_of_posDef hB H hH)

/-- `orthoProj` vanishes on every vector in `B.orthogonal H`. -/
theorem orthoProj_apply_of_mem_orthogonal (B : BilinForm ℝ V) (hB : B.IsSymm)
    (H : Submodule ℝ V) (hH : (B.restrict H).toQuadraticMap.PosDef) {x : V}
    (hx : x ∈ B.orthogonal H) : B.orthoProj hB H hH x = 0 :=
  (B.orthoProj_apply_eq_zero_iff hB H hH).mpr hx

/-- Applying `orthoProj` to a vector coerced from `B.orthogonal H` returns `0`. -/
@[simp, grind =]
theorem orthoProj_apply_orthogonal_subtype (B : BilinForm ℝ V) (hB : B.IsSymm)
    (H : Submodule ℝ V) (hH : (B.restrict H).toQuadraticMap.PosDef) (x : B.orthogonal H) :
    B.orthoProj hB H hH (x : V) = 0 :=
  B.orthoProj_apply_of_mem_orthogonal hB H hH x.2

/-- The kernel of `orthoProj` onto `H` is `B.orthogonal H`. -/
@[simp, grind =]
theorem ker_orthoProj (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) :
    LinearMap.ker (B.orthoProj hB H hH) = B.orthogonal H :=
  H.ker_projectionOnto (B.isCompl_orthogonal_of_posDef hB H hH)

/-- The residual `x - (B.orthoProj hB H hH x : V)` lies in `B.orthogonal H`. -/
theorem sub_orthoProj_mem_orthogonal (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) (x : V) :
    x - (B.orthoProj hB H hH x : V) ∈ B.orthogonal H :=
  H.sub_projection_mem (B.isCompl_orthogonal_of_posDef hB H hH) x

/-- The residual `x - (B.orthoProj hB H hH x : V)` is `B`-orthogonal on the left to every
vector in `H`. -/
theorem apply_sub_orthoProj_eq_zero (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) (x : V) {y : V} (hy : y ∈ H) :
    B (x - (B.orthoProj hB H hH x : V)) y = 0 :=
  hB.eq _ _ ▸ (B.mem_orthogonal_iff.mp (B.sub_orthoProj_mem_orthogonal hB H hH x) y hy)

/-- The residual `x - (B.orthoProj hB H hH x : V)` is `B`-orthogonal on the right to every
vector in `H`. -/
theorem apply_left_sub_orthoProj_eq_zero (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) {y : V} (hy : y ∈ H) (x : V) :
    B y (x - (B.orthoProj hB H hH x : V)) = 0 :=
  B.mem_orthogonal_iff.mp (B.sub_orthoProj_mem_orthogonal hB H hH x) y hy

/-- **Pythagoras' identity for `orthoProj`**: every vector `x` satisfies
`B x x = B (orthoProj x) (orthoProj x) + B (x - orthoProj x) (x - orthoProj x)`. -/
theorem apply_orthoProj_self_add_sub (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef) (x : V) :
    B x x = B (B.orthoProj hB H hH x : V) (B.orthoProj hB H hH x : V) +
      B (x - (B.orthoProj hB H hH x : V)) (x - (B.orthoProj hB H hH x : V)) := by
  let p : V := (B.orthoProj hB H hH x : V)
  let r : V := x - p
  have hx : x = p + r := (add_sub_cancel p x).symm
  have hpr : B p r = 0 := B.apply_left_sub_orthoProj_eq_zero hB H hH (SetLike.coe_mem _) x
  have hrp : B r p = 0 := B.apply_sub_orthoProj_eq_zero hB H hH x (SetLike.coe_mem _)
  conv_lhs => rw [hx]
  simp only [map_add, LinearMap.add_apply, hpr, hrp, add_zero, zero_add]
  rfl

omit [FiniteDimensional ℝ V] in
/-- Any positive-definite subspace `P ≤ V` meets a negative-definite orthogonal complement
`B.orthogonal H` trivially (`P ⊓ B.orthogonal H = ⊥`). -/
theorem inf_orthogonal_eq_bot_of_posDef_of_negDef (B : BilinForm ℝ V) (H : Submodule ℝ V)
    (hneg : (-(B.restrict (B.orthogonal H))).toQuadraticMap.PosDef) (P : Submodule ℝ V)
    (hP : (B.restrict P).toQuadraticMap.PosDef) : P ⊓ B.orthogonal H = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hvP : (⟨v, hv.1⟩ : P) ≠ 0 := by simpa [Subtype.ext_iff] using hv0
  have hvO : (⟨v, hv.2⟩ : B.orthogonal H) ≠ 0 := by simpa [Subtype.ext_iff] using hv0
  have hpos : 0 < B v v := by
    simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hP ⟨v, hv.1⟩ hvP
  have hnegv : 0 < -B v v := by
    simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hneg ⟨v, hv.2⟩ hvO
  linarith

/-- The restriction of `orthoProj` to any positive-definite subspace `P` is injective when `B` is
negative definite on `B.orthogonal H`. -/
theorem orthoProj_comp_subtype_injective (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef)
    (hneg : (-(B.restrict (B.orthogonal H))).toQuadraticMap.PosDef) (P : Submodule ℝ V)
    (hP : (B.restrict P).toQuadraticMap.PosDef) :
    Function.Injective ((B.orthoProj hB H hH).comp P.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hvO : (v : V) ∈ B.orthogonal H :=
    (B.orthoProj_apply_eq_zero_iff hB H hH).mp (by simpa using hv)
  have hvBot : (v : V) ∈ (⊥ : Submodule ℝ V) :=
    (B.inf_orthogonal_eq_bot_of_posDef_of_negDef H hneg P hP) ▸ ⟨v.2, hvO⟩
  exact Subtype.ext (by simpa using hvBot)

/-- **Positive-definite comparison isomorphism**: if `H` is positive definite, `B.orthogonal H`
is negative definite, and `P` is another positive-definite subspace of the same dimension as `H`,
then `orthoProj` restricts to a linear equivalence `P ≃ₗ[ℝ] H`. -/
@[expose] noncomputable def orthoProjEquiv (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef)
    (hneg : (-(B.restrict (B.orthogonal H))).toQuadraticMap.PosDef) (P : Submodule ℝ V)
    (hP : (B.restrict P).toQuadraticMap.PosDef)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ H) : P ≃ₗ[ℝ] H :=
  ((B.orthoProj hB H hH).comp P.subtype).linearEquivOfInjective
    (B.orthoProj_comp_subtype_injective hB H hH hneg P hP) hdim

/-- Applying `orthoProjEquiv` to `v : P` agrees with `orthoProj` evaluated on `(v : V)`. -/
@[simp, grind =]
theorem orthoProjEquiv_apply (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef)
    (hneg : (-(B.restrict (B.orthogonal H))).toQuadraticMap.PosDef) (P : Submodule ℝ V)
    (hP : (B.restrict P).toQuadraticMap.PosDef)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ H) (v : P) :
    B.orthoProjEquiv hB H hH hneg P hP hdim v = B.orthoProj hB H hH (v : V) :=
  rfl

/-- **Nonzero projection of nonnegative vectors**: if `H` is positive definite and `B.orthogonal H`
is negative definite, then every nonzero vector `c` with `0 ≤ B c c` has nonzero `B`-orthogonal
projection onto `H`. -/
theorem orthoProj_ne_zero_of_nonneg (B : BilinForm ℝ V) (hB : B.IsSymm) (H : Submodule ℝ V)
    (hH : (B.restrict H).toQuadraticMap.PosDef)
    (hneg : (-(B.restrict (B.orthogonal H))).toQuadraticMap.PosDef) {c : V} (hc0 : c ≠ 0)
    (hc : 0 ≤ B c c) : B.orthoProj hB H hH c ≠ 0 := by
  intro hzero
  have hcO : c ∈ B.orthogonal H := (B.orthoProj_apply_eq_zero_iff hB H hH).mp hzero
  have hcO_ne : (⟨c, hcO⟩ : B.orthogonal H) ≠ 0 := by simpa [Subtype.ext_iff] using hc0
  have hlt : 0 < -B c c := by
    simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hneg ⟨c, hcO⟩ hcO_ne
  linarith

end OrthogonalProjection

/-! ### Part 2: Sherman–Morrison Rank-1 Gram Perturbation & Exact Dual Frame -/

section ShermanMorrison

private lemma one_sub_sq_div_two_ne_zero {ε : ℝ} (hε : ε ^ 2 ≠ 2) : 1 - ε ^ 2 / 2 ≠ 0 :=
  fun h0 ↦ hε (by linarith)

private lemma sum_mul_const_mul_self_eq {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (c : ℝ) : (∑ k : ι, x k * (c * x k)) = c := by
  calc
    ∑ k : ι, x k * (c * x k) = c * ∑ k : ι, x k ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = c := by rw [hx, mul_one]

section FrameDef

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- Rank-1 perturbed frame `ω i = θ i - (ε / 2) • (x i • δ)` obtained by translating an
orthonormal frame `θ` along a `-2`-root `δ` with coefficient vector `x` and parameter `ε`. -/
@[expose] noncomputable def perturbedFrame (θ : ι → V) (δ : V) (ε : ℝ) (x : ι → ℝ) (i : ι) :
    V :=
  θ i - (ε / 2) • (x i • δ)

/-- Definitional unfolding of `LinearMap.BilinForm.perturbedFrame`. -/
theorem perturbedFrame_def (θ : ι → V) (δ : V) (ε : ℝ) (x : ι → ℝ) (i : ι) :
    perturbedFrame θ δ ε x i = θ i - (ε / 2) • (x i • δ) :=
  rfl

/-- At `ε = 0`, `perturbedFrame` reduces to the unperturbed frame `θ`. -/
@[simp, grind =]
theorem perturbedFrame_zero (θ : ι → V) (δ : V) (x : ι → ℝ) (i : ι) :
    perturbedFrame θ δ 0 x i = θ i := by
  simp [perturbedFrame]

/-- Any linear map killing `δ` sends `perturbedFrame θ δ ε x i` to the image of `θ i`. -/
theorem perturbedFrame_orthoProj {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : V →ₗ[ℝ] W) (θ : ι → V) {δ : V} (hδ : ρ δ = 0) (ε : ℝ) (x : ι → ℝ)
    (i : ι) : ρ (perturbedFrame θ δ ε x i) = ρ (θ i) := by
  simp [perturbedFrame, hδ]

/-- Exact pairing of a `-2`-root `δ` with `perturbedFrame θ δ ε x i`:
`B δ (ω i) = ε * x i`. -/
theorem apply_root_perturbedFrame {B : BilinForm ℝ V} (hB : B.IsSymm) {θ : ι → V} {δ : V}
    (hδ_orth : ∀ i, B (θ i) δ = 0) (hδ_sq : B δ δ = -2) (ε : ℝ) (x : ι → ℝ)
    (i : ι) : B δ (perturbedFrame θ δ ε x i) = ε * x i := by
  simp only [perturbedFrame, map_sub, map_smul, smul_eq_mul, hB.eq δ (θ i), hδ_orth i, hδ_sq]
  ring

/-- Exact Sherman–Morrison dual frame `ω^* j` to `ω i = perturbedFrame θ δ ε x i`:
`dualFrame θ δ ε x j = ω j + (((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * x j) • ∑ k, x k • ω k`.
Well-behaved whenever `ε ^ 2 ≠ 2` (totalized to `ω j` at `ε ^ 2 = 2`). -/
@[expose] noncomputable def dualFrame [Fintype ι] (θ : ι → V) (δ : V) (ε : ℝ) (x : ι → ℝ)
    (j : ι) : V :=
  perturbedFrame θ δ ε x j +
    (((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * x j) •
      ∑ k : ι, x k • perturbedFrame θ δ ε x k

/-- Definitional unfolding of `LinearMap.BilinForm.dualFrame`. -/
theorem dualFrame_def [Fintype ι] (θ : ι → V) (δ : V) (ε : ℝ) (x : ι → ℝ) (j : ι) :
    dualFrame θ δ ε x j = perturbedFrame θ δ ε x j +
      (((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * x j) •
        ∑ k : ι, x k • perturbedFrame θ δ ε x k :=
  rfl

/-- At `ε = 0`, `dualFrame` reduces to the unperturbed frame `θ`. -/
@[simp, grind =]
theorem dualFrame_zero [Fintype ι] (θ : ι → V) (δ : V) (x : ι → ℝ) (j : ι) :
    dualFrame θ δ 0 x j = θ j := by
  simp [dualFrame]

/-- Every dual frame vector `dualFrame θ δ ε x j` lies in the span of
`perturbedFrame θ δ ε x`. -/
theorem dualFrame_mem_span [Fintype ι] (θ : ι → V) (δ : V) (ε : ℝ) (x : ι → ℝ)
    (j : ι) :
    dualFrame θ δ ε x j ∈ Submodule.span ℝ (Set.range (perturbedFrame θ δ ε x)) := by
  refine Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩) ?_
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- For any `α : V`, `∑ i, B α (dualFrame θ δ ε x i) • ω i` lies in
`Submodule.span ℝ (Set.range ω)`. -/
theorem sum_pairing_dualFrame_smul_mem_span [Fintype ι] (B : BilinForm ℝ V) (θ : ι → V)
    (δ : V) (ε : ℝ) (x : ι → ℝ) (α : V) :
    (∑ i, B α (dualFrame θ δ ε x i) • perturbedFrame θ δ ε x i) ∈
      Submodule.span ℝ (Set.range (perturbedFrame θ δ ε x)) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Under `∑ i, x i ^ 2 = 1`, the linear combination
`∑ i, x i • perturbedFrame θ δ ε x i` is never zero for any `ε : ℝ`. -/
theorem sum_smul_perturbedFrame_ne_zero [Fintype ι] [DecidableEq ι] {B : BilinForm ℝ V}
    {θ : ι → V} (hθ : ∀ i j, B (θ i) (θ j) = if i = j then 1 else 0) {δ : V}
    (hδ_orth : ∀ i, B (θ i) δ = 0) (ε : ℝ) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    ∑ i, x i • perturbedFrame θ δ ε x i ≠ 0 := by
  intro hzero
  have hxj : ∀ j : ι, x j = 0 := fun j ↦ by
    have hpair : B (θ j) (∑ i, x i • perturbedFrame θ δ ε x i) = 0 := by
      rw [hzero, map_zero]
    simp only [perturbedFrame, map_sum, map_smul, map_sub, smul_eq_mul, hθ, hδ_orth j,
      mul_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hpair
    exact hpair
  have hsum0 : ∑ i : ι, x i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hxj i]
  linarith

/-- **Exact root-wall formula for the dual frame**: whenever `ε ^ 2 ≠ 2` and
`∑ i, x i ^ 2 = 1`, `B δ (dualFrame θ δ ε x i) = (ε / (1 - ε ^ 2 / 2)) * x i`. -/
theorem apply_root_dualFrame [Fintype ι] {B : BilinForm ℝ V} (hB : B.IsSymm) {θ : ι → V}
    {δ : V} (hδ_orth : ∀ i, B (θ i) δ = 0) (hδ_sq : B δ δ = -2) {ε : ℝ}
    (hε : ε ^ 2 ≠ 2) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (i : ι) :
    B δ (dualFrame θ δ ε x i) = (ε / (1 - ε ^ 2 / 2)) * x i := by
  have hden : 1 - ε ^ 2 / 2 ≠ 0 := one_sub_sq_div_two_ne_zero hε
  simp only [dualFrame, map_add, map_smul, map_sum, smul_eq_mul,
    apply_root_perturbedFrame hB hδ_orth hδ_sq]
  rw [sum_mul_const_mul_self_eq hx ε]
  field_simp [hden]
  ring

end FrameDef

section PairingAndDual

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
  {B : BilinForm ℝ V} (hB : B.IsSymm)
  {θ : ι → V} (hθ : ∀ i j, B (θ i) (θ j) = if i = j then 1 else 0)
  {δ : V} (hδ_orth : ∀ i, B (θ i) δ = 0) (hδ_sq : B δ δ = -2)

include hB hθ hδ_orth hδ_sq

/-- **Sherman–Morrison Gram pairing**: for an orthonormal family `θ`, orthogonal `-2`-root `δ`,
and symmetric `B`, the Gram matrix of `ω = perturbedFrame θ δ ε x` is
`B (ω i) (ω j) = δ_{ij} - (ε ^ 2 / 2) * x i * x j`. -/
theorem perturbedFrame_pairing (ε : ℝ) (x : ι → ℝ) (i j : ι) :
    B (perturbedFrame θ δ ε x i) (perturbedFrame θ δ ε x j) =
      (if i = j then 1 else 0) - (ε ^ 2 / 2) * (x i * x j) := by
  simp only [perturbedFrame, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hθ i j, hδ_orth i, hB.eq δ (θ j), hδ_orth j, hδ_sq]
  ring

/-- **Sherman–Morrison quadratic form**: for any coefficient vector `c : ι → ℝ`,
`B (∑ i, c i • ω i) (∑ i, c i • ω i)` equals
`(∑ i, c i ^ 2) - (ε ^ 2 / 2) * (∑ i, c i * x i) ^ 2`. -/
theorem perturbedFrame_quadForm [Fintype ι] (ε : ℝ) (x c : ι → ℝ) :
    B (∑ i, c i • perturbedFrame θ δ ε x i) (∑ i, c i • perturbedFrame θ δ ε x i) =
      (∑ i, c i ^ 2) - (ε ^ 2 / 2) * (∑ i, c i * x i) ^ 2 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    perturbedFrame_pairing hB hθ hδ_orth hδ_sq, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  have hdiag : (∑ i : ι, ∑ j : ι, c i * (c j * if j = i then (1 : ℝ) else 0)) =
      ∑ i : ι, c i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  have hrank1 : (∑ i : ι, ∑ j : ι, c i * (c j * (ε ^ 2 / 2 * (x j * x i)))) =
      (ε ^ 2 / 2) * (∑ i : ι, c i * x i) ^ 2 := by
    rw [pow_two (∑ i, c i * x i), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag, hrank1]

/-- **Coercivity lower bound** via Finset Cauchy–Schwarz: when `∑ i, x i ^ 2 = 1`,
`(∑ i, c i ^ 2) * (1 - ε ^ 2 / 2) ≤ B (∑ i, c i • ω i) (∑ i, c i • ω i)`
for every `ε : ℝ`. -/
theorem mul_le_perturbedFrame_quadForm [Fintype ι] (ε : ℝ) {x : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (c : ι → ℝ) :
    (∑ i, c i ^ 2) * (1 - ε ^ 2 / 2) ≤
      B (∑ i, c i • perturbedFrame θ δ ε x i)
        (∑ i, c i • perturbedFrame θ δ ε x i) := by
  rw [perturbedFrame_quadForm hB hθ hδ_orth hδ_sq]
  have hcs : (∑ i : ι, c i * x i) ^ 2 ≤ (∑ i : ι, c i ^ 2) * ∑ i : ι, x i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c x
  rw [hx, mul_one] at hcs
  have hmul : (ε ^ 2 / 2) * (∑ i : ι, c i * x i) ^ 2 ≤ (ε ^ 2 / 2) * ∑ i : ι, c i ^ 2 :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  linarith

/-- **Positive-definiteness criterion**: when `ε ^ 2 < 2` and `∑ i, x i ^ 2 = 1`, the restriction
of `B` to `Submodule.span ℝ (Set.range (perturbedFrame θ δ ε x))` is positive definite. -/
theorem posDef_restrict_span_perturbedFrame [Fintype ι] {ε : ℝ} (hε : ε ^ 2 < 2)
    {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    (B.restrict (Submodule.span ℝ
      (Set.range (perturbedFrame θ δ ε x)))).toQuadraticMap.PosDef := by
  intro ⟨v, hv⟩ hv0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  have hv_ne : v ≠ 0 := by simpa [Subtype.ext_iff] using hv0
  have hc_ne : ∃ i, c i ≠ 0 := by
    by_contra! hcz
    exact hv_ne (by simp [← hc, hcz])
  obtain ⟨i₀, hi₀⟩ := hc_ne
  have hcsum_pos : 0 < ∑ i : ι, c i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (c i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hfactor : 0 < 1 - ε ^ 2 / 2 := by linarith
  have hlower := mul_le_perturbedFrame_quadForm hB hθ hδ_orth hδ_sq ε hx c
  rw [hc] at hlower
  simpa [LinearMap.BilinMap.toQuadraticMap_apply] using
    (mul_pos hcsum_pos hfactor).trans_le hlower

/-- **Sharpness at `ε = √2`**: the nonzero vector
`∑ i, x i • perturbedFrame θ δ (Real.sqrt 2) x i` is isotropic (`B v v = 0`). -/
theorem sum_smul_perturbedFrame_sqrt_two_self [Fintype ι] {x : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) :
    B (∑ i, x i • perturbedFrame θ δ (Real.sqrt 2) x i)
      (∑ i, x i • perturbedFrame θ δ (Real.sqrt 2) x i) = 0 := by
  rw [perturbedFrame_quadForm hB hθ hδ_orth hδ_sq]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : (∑ i : ι, x i * x i) = 1 := by simpa [sq] using hx
  rw [hsq, hx, hsum]
  norm_num

/-- **Sharpness counterexample**: at `ε = √2`, `B` restricted to
`Submodule.span ℝ (Set.range (perturbedFrame θ δ (Real.sqrt 2) x))` is NOT positive definite. -/
theorem not_posDef_restrict_span_perturbedFrame_sqrt_two [Fintype ι] {x : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) :
    ¬ (B.restrict (Submodule.span ℝ
      (Set.range (perturbedFrame θ δ (Real.sqrt 2) x)))).toQuadraticMap.PosDef := by
  intro hpos
  let v : V := ∑ i, x i • perturbedFrame θ δ (Real.sqrt 2) x i
  have hv_mem : v ∈ Submodule.span ℝ (Set.range (perturbedFrame θ δ (Real.sqrt 2) x)) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hv_ne : (⟨v, hv_mem⟩ : Submodule.span ℝ
      (Set.range (perturbedFrame θ δ (Real.sqrt 2) x))) ≠ 0 := by
    simpa [Subtype.ext_iff] using sum_smul_perturbedFrame_ne_zero hθ hδ_orth (Real.sqrt 2) hx
  have hlt : 0 < B v v := by
    simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hpos ⟨v, hv_mem⟩ hv_ne
  have hzero := sum_smul_perturbedFrame_sqrt_two_self hB hθ hδ_orth hδ_sq hx
  exact hlt.ne' hzero

/-- **Exact biorthogonality**: whenever `ε ^ 2 ≠ 2` and `∑ i, x i ^ 2 = 1`,
`B (perturbedFrame θ δ ε x i) (dualFrame θ δ ε x j) = if i = j then 1 else 0`. -/
theorem perturbedFrame_dualFrame_pairing [Fintype ι] {ε : ℝ} (hε : ε ^ 2 ≠ 2)
    {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (i j : ι) :
    B (perturbedFrame θ δ ε x i) (dualFrame θ δ ε x j) = if i = j then 1 else 0 := by
  have hden : 1 - ε ^ 2 / 2 ≠ 0 := one_sub_sq_div_two_ne_zero hε
  have hsum : B (perturbedFrame θ δ ε x i) (∑ k : ι, x k • perturbedFrame θ δ ε x k) =
      (1 - ε ^ 2 / 2) * x i := by
    simp only [map_sum, map_smul, smul_eq_mul, perturbedFrame_pairing hB hθ hδ_orth hδ_sq,
      mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hrank1 : (∑ k : ι, x k * ((ε ^ 2 / 2) * (x i * x k))) = (ε ^ 2 / 2) * x i :=
      (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
        (sum_mul_const_mul_self_eq hx ((ε ^ 2 / 2) * x i))
    rw [hrank1]
    ring
  simp only [dualFrame, map_add, map_smul, smul_eq_mul,
    perturbedFrame_pairing hB hθ hδ_orth hδ_sq, hsum]
  field_simp [hden]
  ring

/-- Linear independence of `perturbedFrame θ δ ε x` whenever `ε ^ 2 ≠ 2` and
`∑ i, x i ^ 2 = 1`. -/
theorem linearIndependent_perturbedFrame_of_sq_ne_two [Fintype ι] {ε : ℝ}
    (hε : ε ^ 2 ≠ 2) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    LinearIndependent ℝ (perturbedFrame θ δ ε x) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hpair : B (∑ i, c i • perturbedFrame θ δ ε x i) (dualFrame θ δ ε x j) = 0 := by
    simp [hc]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    perturbedFrame_dualFrame_pairing hB hθ hδ_orth hδ_sq hε hx, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
  exact hpair

/-- Linear independence of `perturbedFrame θ δ ε x` when `ε ^ 2 < 2` and
`∑ i, x i ^ 2 = 1`. -/
theorem linearIndependent_perturbedFrame [Fintype ι] {ε : ℝ} (hε : ε ^ 2 < 2)
    {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    LinearIndependent ℝ (perturbedFrame θ δ ε x) :=
  linearIndependent_perturbedFrame_of_sq_ne_two hB hθ hδ_orth hδ_sq hε.ne hx

/-- For any `α : V` and `ε ^ 2 ≠ 2`, the dual-frame expansion
`∑ i, B α (dualFrame θ δ ε x i) • ω i` has the same `B`-pairing with every `ω j`
as `α`. -/
theorem apply_sum_pairing_dualFrame_smul_perturbedFrame [Fintype ι] {ε : ℝ}
    (hε : ε ^ 2 ≠ 2) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (α : V) (j : ι) :
    B (∑ i, B α (dualFrame θ δ ε x i) • perturbedFrame θ δ ε x i)
        (perturbedFrame θ δ ε x j) = B α (perturbedFrame θ δ ε x j) := by
  have hden : 1 - ε ^ 2 / 2 ≠ 0 := one_sub_sq_div_two_ne_zero hε
  let s : V := ∑ k : ι, x k • perturbedFrame θ δ ε x k
  have hdual_pair : ∀ i : ι, B α (dualFrame θ δ ε x i) =
      B α (perturbedFrame θ δ ε x i) +
        ((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * x i * B α s := fun i ↦ by
    simp only [dualFrame, map_add, map_smul, smul_eq_mul, mul_assoc, s]
  have hsum_x_dual : (∑ i : ι, x i * B α (dualFrame θ δ ε x i)) =
      (1 / (1 - ε ^ 2 / 2)) * B α s := by
    simp_rw [hdual_pair, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, x i * B α (perturbedFrame θ δ ε x i)) = B α s := by
      simp [s, map_sum, map_smul, smul_eq_mul]
    have h2 : (∑ i : ι, x i * (((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * x i * B α s)) =
        ((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * B α s :=
      (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
        (sum_mul_const_mul_self_eq hx (((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * B α s))
    rw [h1, h2]
    field_simp [hden]
    ring
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    perturbedFrame_pairing hB hθ hδ_orth hδ_sq, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsub : (∑ i : ι, B α (dualFrame θ δ ε x i) * ((ε ^ 2 / 2) * (x i * x j))) =
      (ε ^ 2 / 2) * x j * ∑ i : ι, x i * B α (dualFrame θ δ ε x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub, hsum_x_dual, hdual_pair j]
  field_simp [hden]
  ring

/-- **Uniqueness equality in `span(ω)`**: for `ε ^ 2 ≠ 2` and `∑ i, x i ^ 2 = 1`, any
`p ∈ Submodule.span ℝ (Set.range ω)` having the same `B`-pairing with every `ω j` as `α`
equals `∑ i, B α (dualFrame θ δ ε x i) • ω i`. -/
theorem eq_sum_pairing_dualFrame_smul_of_mem_span [Fintype ι] {ε : ℝ} (hε : ε ^ 2 ≠ 2)
    {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (α : V) {p : V}
    (hp : p ∈ Submodule.span ℝ (Set.range (perturbedFrame θ δ ε x)))
    (hpair : ∀ j, B p (perturbedFrame θ δ ε x j) = B α (perturbedFrame θ δ ε x j)) :
    p = ∑ i, B α (dualFrame θ δ ε x i) • perturbedFrame θ δ ε x i := by
  let p₀ : V := ∑ i, B α (dualFrame θ δ ε x i) • perturbedFrame θ δ ε x i
  have hp₀ : p₀ ∈ Submodule.span ℝ (Set.range (perturbedFrame θ δ ε x)) :=
    sum_pairing_dualFrame_smul_mem_span B θ δ ε x α
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (Submodule.sub_mem _ hp hp₀)
  have hdiff : ∀ j, B (p - p₀) (perturbedFrame θ δ ε x j) = 0 := fun j ↦ by
    rw [map_sub, LinearMap.sub_apply, hpair j,
      apply_sum_pairing_dualFrame_smul_perturbedFrame hB hθ hδ_orth hδ_sq hε hx α j, sub_self]
  have hcz : ∀ j, c j = 0 := fun j ↦ by
    have h1 : B (p - p₀) (dualFrame θ δ ε x j) = 0 := by
      simp only [dualFrame, map_add, map_smul, map_sum, smul_eq_mul, hdiff, mul_zero,
        Finset.sum_const_zero, add_zero]
    have h2 : B (p - p₀) (dualFrame θ δ ε x j) = c j := by
      rw [← hc]
      simp [map_sum, map_smul, perturbedFrame_dualFrame_pairing hB hθ hδ_orth hδ_sq hε hx]
    exact h2.symm.trans h1
  exact sub_eq_zero.mp (by rw [← hc]; simp [hcz])

/-- **Uniqueness of the `B`-dual representation in `span(ω)`**: for `ε ^ 2 ≠ 2` and
`∑ i, x i ^ 2 = 1`, `p = ∑ i, B α (dualFrame θ δ ε x i) • ω i` is the unique element of
`Submodule.span ℝ (Set.range ω)` having the same `B`-pairing with every `ω j` as `α`. -/
theorem existsUnique_mem_span_pairing_eq [Fintype ι] {ε : ℝ} (hε : ε ^ 2 ≠ 2)
    {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (α : V) :
    ∃! p : Submodule.span ℝ (Set.range (perturbedFrame θ δ ε x)),
      ∀ j, B p.1 (perturbedFrame θ δ ε x j) = B α (perturbedFrame θ δ ε x j) :=
  ⟨⟨_, sum_pairing_dualFrame_smul_mem_span B θ δ ε x α⟩,
    apply_sum_pairing_dualFrame_smul_perturbedFrame hB hθ hδ_orth hδ_sq hε hx α,
    fun _ hq ↦ Subtype.ext (eq_sum_pairing_dualFrame_smul_of_mem_span hB hθ hδ_orth hδ_sq hε
      hx α (Subtype.coe_prop _) hq)⟩

end PairingAndDual

section Stability

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- Exact algebraic expansion of `∑ i, B α (dualFrame θ δ ε x i) * B α (θ i)` for
`ε ^ 2 ≠ 2`. -/
theorem sum_dualFrame_mul_theta_eq (B : BilinForm ℝ V) (θ : ι → V) (δ : V) {ε : ℝ}
    (hε : ε ^ 2 ≠ 2) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (α : V) :
    ∑ i, B α (dualFrame θ δ ε x i) * B α (θ i) =
      (∑ i, B α (θ i) ^ 2) +
        ((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * (∑ i, x i * B α (θ i)) ^ 2 -
        (ε / (2 * (1 - ε ^ 2 / 2))) * B α δ * (∑ i, x i * B α (θ i)) := by
  have hden : 1 - ε ^ 2 / 2 ≠ 0 := one_sub_sq_div_two_ne_zero hε
  have hω : ∀ k : ι,
      B α (perturbedFrame θ δ ε x k) = B α (θ k) - (ε / 2) * x k * B α δ := fun k ↦ by
    simp only [perturbedFrame, map_sub, map_smul, smul_eq_mul]; ring
  have hsum_ω : (∑ k : ι, x k * B α (perturbedFrame θ δ ε x k)) =
      (∑ k : ι, x k * B α (θ k)) - (ε / 2) * B α δ := by
    simp_rw [hω, mul_sub, Finset.sum_sub_distrib]
    have h2 : (∑ k : ι, x k * ((ε / 2) * x k * B α δ)) = (ε / 2) * B α δ :=
      (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
        (sum_mul_const_mul_self_eq hx ((ε / 2) * B α δ))
    rw [h2]
  have hdual : ∀ i : ι, B α (dualFrame θ δ ε x i) =
      (B α (θ i) - (ε / 2) * x i * B α δ) +
        ((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * x i *
          ((∑ k : ι, x k * B α (θ k)) - (ε / 2) * B α δ) := fun i ↦ by
    simp only [dualFrame, map_add, map_smul, map_sum, smul_eq_mul, hω i]
    rw [← hsum_ω]
  simp_rw [hdual, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  set S : ℝ := ∑ k : ι, x k * B α (θ k)
  have hsq_sum : (∑ i : ι, B α (θ i) * B α (θ i)) = ∑ i : ι, B α (θ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (B α (θ i))).symm
  have hcross1 : (∑ i : ι, (ε / 2) * x i * B α δ * B α (θ i)) = (ε / 2) * B α δ * S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcross2 : (∑ i : ι, ((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * x i * (S - (ε / 2) * B α δ) *
      B α (θ i)) = ((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * (S - (ε / 2) * B α δ) * S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq_sum, hcross1, hcross2]
  field_simp [hden]
  ring

/-- Explicit stability threshold `ε₀` for a non-root vector `α` (`∃ i, B α (θ i) ≠ 0`)
ensuring `0 < ∑ i, B α (dualFrame θ δ ε x i) * B α (θ i)` for all `ε ∈ (0, ε₀)`. -/
@[expose] noncomputable def dualFrameStabilityThreshold (B : BilinForm ℝ V) (θ : ι → V) (δ : V)
    (x : ι → ℝ) (α : V) : ℝ :=
  min 1 ((∑ i : ι, B α (θ i) ^ 2) / (|B α δ * ∑ i : ι, x i * B α (θ i)| + 1))

/-- Definitional unfolding of `LinearMap.BilinForm.dualFrameStabilityThreshold`. -/
theorem dualFrameStabilityThreshold_def (B : BilinForm ℝ V) (θ : ι → V) (δ : V)
    (x : ι → ℝ) (α : V) :
    dualFrameStabilityThreshold B θ δ x α =
      min 1 ((∑ i : ι, B α (θ i) ^ 2) / (|B α δ * ∑ i : ι, x i * B α (θ i)| + 1)) :=
  rfl

/-- Positivity of `dualFrameStabilityThreshold B θ δ x α` whenever `∃ i, B α (θ i) ≠ 0`. -/
theorem dualFrameStabilityThreshold_pos (B : BilinForm ℝ V) (θ : ι → V) (δ : V)
    (x : ι → ℝ) {α : V} (hα : ∃ i, B α (θ i) ≠ 0) :
    0 < dualFrameStabilityThreshold B θ δ x α := by
  obtain ⟨i₀, hi₀⟩ := hα
  have hU : 0 < ∑ i : ι, B α (θ i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hden : 0 < |B α δ * ∑ i : ι, x i * B α (θ i)| + 1 := by positivity
  exact lt_min zero_lt_one (div_pos hU hden)

/-- **Non-root wall quantitative stability**: for any `α : V` and `ε` in the open interval
`(0, dualFrameStabilityThreshold B θ δ x α)`,
`0 < ∑ i, B α (dualFrame θ δ ε x i) * B α (θ i)`. -/
theorem sum_dualFrame_mul_theta_pos_of_mem_Ioo (B : BilinForm ℝ V) (θ : ι → V) (δ : V)
    {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) (α : V) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (dualFrameStabilityThreshold B θ δ x α)) :
    0 < ∑ i, B α (dualFrame θ δ ε x i) * B α (θ i) := by
  have hε0 : 0 < ε := hε.1
  have hε_lt_one : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have hε_lt_div :
      ε < (∑ i : ι, B α (θ i) ^ 2) / (|B α δ * ∑ i : ι, x i * B α (θ i)| + 1) :=
    hε.2.trans_le (min_le_right _ _)
  have hε_sq_lt_one : ε ^ 2 < 1 := by nlinarith
  have hε_sq_ne_two : ε ^ 2 ≠ 2 := by linarith
  have hden_gt : 1 < 2 * (1 - ε ^ 2 / 2) := by linarith
  have hden_pos : 0 < 1 - ε ^ 2 / 2 := by linarith
  rw [sum_dualFrame_mul_theta_eq B θ δ hε_sq_ne_two hx]
  set U : ℝ := ∑ i : ι, B α (θ i) ^ 2
  set S : ℝ := ∑ i : ι, x i * B α (θ i)
  have hquad_nonneg : 0 ≤ ((ε ^ 2 / 2) / (1 - ε ^ 2 / 2)) * S ^ 2 := by positivity
  have hlin_le : (ε / (2 * (1 - ε ^ 2 / 2))) * (B α δ * S) ≤ ε * |B α δ * S| := by
    calc
      (ε / (2 * (1 - ε ^ 2 / 2))) * (B α δ * S)
          ≤ (ε / (2 * (1 - ε ^ 2 / 2))) * |B α δ * S| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ ε * |B α δ * S| :=
        mul_le_mul_of_nonneg_right (div_le_self hε0.le hden_gt.le) (abs_nonneg _)
  have hmul_lt_U : ε * |B α δ * S| < U := by
    have hden_pos' : 0 < |B α δ * S| + 1 := by positivity
    have hlt := (lt_div_iff₀ hden_pos').mp hε_lt_div
    have hle : ε * |B α δ * S| ≤ ε * (|B α δ * S| + 1) := by nlinarith
    exact hle.trans_lt hlt
  have hassoc : (ε / (2 * (1 - ε ^ 2 / 2))) * B α δ * S =
      (ε / (2 * (1 - ε ^ 2 / 2))) * (B α δ * S) := by ring
  linarith

/-- Existential form of non-root wall stability: whenever `∃ i, B α (θ i) ≠ 0`, there exists
`ε₀ > 0` with `0 < ∑ i, B α (dualFrame θ δ ε x i) * B α (θ i)` on `(0, ε₀)`. -/
theorem exists_pos_forall_Ioo_sum_dualFrame_mul_theta_pos (B : BilinForm ℝ V) (θ : ι → V)
    (δ : V) {x : ι → ℝ} (hx : ∑ i, x i ^ 2 = 1) {α : V} (hα : ∃ i, B α (θ i) ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      0 < ∑ i, B α (dualFrame θ δ ε x i) * B α (θ i) :=
  ⟨dualFrameStabilityThreshold B θ δ x α,
    dualFrameStabilityThreshold_pos B θ δ x hα,
    fun _ hε ↦ sum_dualFrame_mul_theta_pos_of_mem_Ioo B θ δ hx α hε⟩

end Stability

end ShermanMorrison

/-! ### Part 3: Concrete Signature `(3, 1)` Witnesses on `Fin 4 → ℝ` -/

section Witnesses

/-- Standard Lorentzian symmetric bilinear form of signature `(3, 1)` on `Fin 4 → ℝ`:
`B u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3`. -/
@[expose] def lorentzThreeOneBilin : BilinForm ℝ (Fin 4 → ℝ) :=
  ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)) +
    ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)) +
    ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 2)) -
    ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 3) (LinearMap.proj 3))

/-- Definitional unfolding of `LinearMap.BilinForm.lorentzThreeOneBilin`. -/
theorem lorentzThreeOneBilin_def :
    lorentzThreeOneBilin =
      ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)) +
        ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)) +
        ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 2)) -
        ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 3) (LinearMap.proj 3)) :=
  rfl

/-- Evaluation formula for `lorentzThreeOneBilin` in standard coordinates on `Fin 4 → ℝ`. -/
@[simp, grind =]
theorem lorentzThreeOneBilin_apply (u v : Fin 4 → ℝ) :
    lorentzThreeOneBilin u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 :=
  rfl

/-- Symmetry of `lorentzThreeOneBilin`. -/
theorem isSymm_lorentzThreeOneBilin : lorentzThreeOneBilin.IsSymm :=
  ⟨fun u v ↦ by simp only [lorentzThreeOneBilin_apply]; ring⟩

/-- The canonical 3-dimensional positive-definite subspace `{v : Fin 4 → ℝ | v 3 = 0}`. -/
@[expose] def lorentzThreeOnePosSubspace : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker (LinearMap.proj 3)

/-- Membership in `lorentzThreeOnePosSubspace` holds if and only if the last coordinate vanishes. -/
@[simp, grind =]
theorem mem_lorentzThreeOnePosSubspace_iff (v : Fin 4 → ℝ) :
    v ∈ lorentzThreeOnePosSubspace ↔ v 3 = 0 :=
  Iff.rfl

/-- `lorentzThreeOnePosSubspace` has dimension `3`. -/
theorem finrank_lorentzThreeOnePosSubspace :
    Module.finrank ℝ lorentzThreeOnePosSubspace = 3 := by
  have hsurj : Function.Surjective (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3) :=
    fun r ↦ ⟨![0, 0, 0, r], by simp⟩
  have hrange : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hdim
  exact Nat.add_left_cancel hdim

/-- `lorentzThreeOneBilin` is positive definite on `lorentzThreeOnePosSubspace`. -/
theorem posDef_lorentzThreeOnePosSubspace :
    (lorentzThreeOneBilin.restrict lorentzThreeOnePosSubspace).toQuadraticMap.PosDef := by
  rintro ⟨v, hv⟩ hv0
  have hv3 : v 3 = 0 := hv
  have hv_ne : v ≠ 0 := by simpa [Subtype.ext_iff] using hv0
  have hex : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    exact hv_ne (by ext i; fin_cases i <;> simp [h, hv3])
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, restrict_apply, LinearMap.domRestrict_apply,
    lorentzThreeOneBilin_apply, hv3, mul_zero, sub_zero]
  rcases hex with h | h | h <;>
    nlinarith [mul_self_pos.mpr h, mul_self_nonneg (v 0), mul_self_nonneg (v 1),
      mul_self_nonneg (v 2)]

/-- `lorentzThreeOneBilin` is negative definite on the orthogonal complement of
`lorentzThreeOnePosSubspace`. -/
theorem negDef_orthogonal_lorentzThreeOnePosSubspace :
    (-(lorentzThreeOneBilin.restrict
      (lorentzThreeOneBilin.orthogonal lorentzThreeOnePosSubspace))).toQuadraticMap.PosDef := by
  rintro ⟨v, hv⟩ hv0
  have hv_orth := mem_orthogonal_iff.mp hv
  have hv0' : v 0 = 0 := by simpa [lorentzThreeOneBilin_apply] using hv_orth ![1, 0, 0, 0] (by simp)
  have hv1' : v 1 = 0 := by simpa [lorentzThreeOneBilin_apply] using hv_orth ![0, 1, 0, 0] (by simp)
  have hv2' : v 2 = 0 := by simpa [lorentzThreeOneBilin_apply] using hv_orth ![0, 0, 1, 0] (by simp)
  have hv_ne : v ≠ 0 := by simpa [Subtype.ext_iff] using hv0
  have hv3' : v 3 ≠ 0 := fun h3 ↦ hv_ne (by ext i; fin_cases i <;> simp [hv0', hv1', hv2', h3])
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.neg_apply, restrict_apply,
    LinearMap.domRestrict_apply, lorentzThreeOneBilin_apply, hv0', hv1', hv2', zero_mul, add_zero,
    zero_sub, neg_neg]
  exact mul_self_pos.mpr hv3'

/-- Canonical orthonormal 3-frame in `lorentzThreeOnePosSubspace`. -/
@[expose] def lorentzThreeOneOrthoBasis (i : Fin 3) : Fin 4 → ℝ :=
  Pi.single i.castSucc 1

/-- Definitional unfolding of `LinearMap.BilinForm.lorentzThreeOneOrthoBasis`. -/
theorem lorentzThreeOneOrthoBasis_def (i : Fin 3) :
    lorentzThreeOneOrthoBasis i = Pi.single i.castSucc 1 :=
  rfl

/-- Canonical `-2`-root in the orthogonal complement of `lorentzThreeOnePosSubspace`. -/
@[expose] noncomputable def lorentzThreeOneRoot : Fin 4 → ℝ :=
  ![0, 0, 0, Real.sqrt 2]

/-- Definitional unfolding of `LinearMap.BilinForm.lorentzThreeOneRoot`. -/
theorem lorentzThreeOneRoot_def :
    lorentzThreeOneRoot = ![0, 0, 0, Real.sqrt 2] :=
  rfl

/-- Orthonormality of `lorentzThreeOneOrthoBasis` for `lorentzThreeOneBilin`. -/
theorem lorentzThreeOneOrthoBasis_pairing (i j : Fin 3) :
    lorentzThreeOneBilin (lorentzThreeOneOrthoBasis i) (lorentzThreeOneOrthoBasis j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [lorentzThreeOneOrthoBasis]

/-- `lorentzThreeOneRoot` is orthogonal to every `lorentzThreeOneOrthoBasis i`. -/
theorem lorentzThreeOneOrthoBasis_root_orthogonal (i : Fin 3) :
    lorentzThreeOneBilin (lorentzThreeOneOrthoBasis i) lorentzThreeOneRoot = 0 := by
  fin_cases i <;>
    simp [lorentzThreeOneOrthoBasis, lorentzThreeOneRoot]

/-- `lorentzThreeOneRoot` has norm squared `-2` under `lorentzThreeOneBilin`. -/
theorem lorentzThreeOneRoot_self :
    lorentzThreeOneBilin lorentzThreeOneRoot lorentzThreeOneRoot = -2 := by
  simp [lorentzThreeOneRoot, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Positive `S^2` family witness on `Fin 4 → ℝ`**: for `x ∈ S^2`
(`∑ i : Fin 3, x i ^ 2 = 1`) and every `ε` with `ε ^ 2 < 2`, the perturbed frame
`ω = perturbedFrame lorentzThreeOneOrthoBasis lorentzThreeOneRoot ε x` spans a 3-dimensional
positive-definite subspace `P` on which `orthoProj` induces a linear equivalence
`P ≃ₗ[ℝ] lorentzThreeOnePosSubspace`. -/
theorem posDef_perturbedFrame_lorentzThreeOne {x : Fin 3 → ℝ} (hx : ∑ i, x i ^ 2 = 1)
    {ε : ℝ} (hε : ε ^ 2 < 2) :
    let ω := perturbedFrame lorentzThreeOneOrthoBasis lorentzThreeOneRoot ε x
    let P := Submodule.span ℝ (Set.range ω)
    (lorentzThreeOneBilin.restrict P).toQuadraticMap.PosDef ∧
      Module.finrank ℝ P = Module.finrank ℝ lorentzThreeOnePosSubspace ∧
      Nonempty (P ≃ₗ[ℝ] lorentzThreeOnePosSubspace) := by
  intro ω P
  have hpos : (lorentzThreeOneBilin.restrict P).toQuadraticMap.PosDef :=
    posDef_restrict_span_perturbedFrame isSymm_lorentzThreeOneBilin
      lorentzThreeOneOrthoBasis_pairing lorentzThreeOneOrthoBasis_root_orthogonal
      lorentzThreeOneRoot_self hε hx
  have hli : LinearIndependent ℝ ω :=
    linearIndependent_perturbedFrame isSymm_lorentzThreeOneBilin
      lorentzThreeOneOrthoBasis_pairing lorentzThreeOneOrthoBasis_root_orthogonal
      lorentzThreeOneRoot_self hε hx
  have hdim : Module.finrank ℝ P = Module.finrank ℝ lorentzThreeOnePosSubspace := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_lorentzThreeOnePosSubspace]
  refine ⟨hpos, hdim, ⟨lorentzThreeOneBilin.orthoProjEquiv isSymm_lorentzThreeOneBilin
    lorentzThreeOnePosSubspace posDef_lorentzThreeOnePosSubspace
    negDef_orthogonal_lorentzThreeOnePosSubspace P hpos hdim⟩⟩

/-- **Negative `S^2` witness on `Fin 4 → ℝ`**: at `ε = √2`, for every `x ∈ S^2`, the
perturbed frame fails to span a positive-definite subspace. -/
theorem not_posDef_perturbedFrame_lorentzThreeOne_sqrt_two {x : Fin 3 → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) :
    ¬ (lorentzThreeOneBilin.restrict (Submodule.span ℝ (Set.range
      (perturbedFrame lorentzThreeOneOrthoBasis lorentzThreeOneRoot
        (Real.sqrt 2) x)))).toQuadraticMap.PosDef :=
  not_posDef_restrict_span_perturbedFrame_sqrt_two isSymm_lorentzThreeOneBilin
    lorentzThreeOneOrthoBasis_pairing lorentzThreeOneOrthoBasis_root_orthogonal
    lorentzThreeOneRoot_self hx

/-- **Concrete numerical `S^2` witness** at `x₀ = ![3 / 5, 4 / 5, 0]`, `ε = 1`, and non-root
`α = ![1, 0, 0, 0]`: certifies `x₀ ∈ S^2`, positive definiteness and exact dual-frame pairing
at `ε = 1`, root-wall pairing `B δ (ω^* i) = 2 * x₀ i`, and strict positivity of the non-root
stability threshold. -/
theorem lorentzThreeOne_concrete_sphere_witness :
    let x₀ : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
    let ω := perturbedFrame lorentzThreeOneOrthoBasis lorentzThreeOneRoot 1 x₀
    let ωDual := dualFrame lorentzThreeOneOrthoBasis lorentzThreeOneRoot 1 x₀
    let α : Fin 4 → ℝ := ![1, 0, 0, 0]
    (∑ i, x₀ i ^ 2 = 1) ∧
      (lorentzThreeOneBilin.restrict (Submodule.span ℝ (Set.range ω))).toQuadraticMap.PosDef ∧
      (∀ i j, lorentzThreeOneBilin (ω i) (ωDual j) = if i = j then 1 else 0) ∧
      (∀ i, lorentzThreeOneBilin lorentzThreeOneRoot (ωDual i) = 2 * x₀ i) ∧
      0 < dualFrameStabilityThreshold lorentzThreeOneBilin lorentzThreeOneOrthoBasis
        lorentzThreeOneRoot x₀ α := by
  intro x₀ ω ωDual α
  have hx₀ : ∑ i : Fin 3, x₀ i ^ 2 = 1 := by
    simp only [x₀, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hε1 : (1 : ℝ) ^ 2 < 2 := by norm_num
  have hε1_ne : (1 : ℝ) ^ 2 ≠ 2 := by norm_num
  have hpos :
      (lorentzThreeOneBilin.restrict (Submodule.span ℝ (Set.range ω))).toQuadraticMap.PosDef :=
    posDef_restrict_span_perturbedFrame isSymm_lorentzThreeOneBilin
      lorentzThreeOneOrthoBasis_pairing lorentzThreeOneOrthoBasis_root_orthogonal
      lorentzThreeOneRoot_self hε1 hx₀
  have hpair : ∀ i j, lorentzThreeOneBilin (ω i) (ωDual j) = if i = j then 1 else 0 :=
    perturbedFrame_dualFrame_pairing isSymm_lorentzThreeOneBilin
      lorentzThreeOneOrthoBasis_pairing lorentzThreeOneOrthoBasis_root_orthogonal
      lorentzThreeOneRoot_self hε1_ne hx₀
  have hroot :
      ∀ i, lorentzThreeOneBilin lorentzThreeOneRoot (ωDual i) = 2 * x₀ i := fun i ↦ by
    have h := apply_root_dualFrame isSymm_lorentzThreeOneBilin
      lorentzThreeOneOrthoBasis_root_orthogonal lorentzThreeOneRoot_self hε1_ne hx₀ i
    simpa [ωDual] using h.trans (by norm_num)
  have hα : ∃ i : Fin 3, lorentzThreeOneBilin α (lorentzThreeOneOrthoBasis i) ≠ 0 :=
    ⟨0, by simp [α, lorentzThreeOneOrthoBasis, lorentzThreeOneBilin_apply]⟩
  exact ⟨hx₀, hpos, hpair, hroot, dualFrameStabilityThreshold_pos lorentzThreeOneBilin
    lorentzThreeOneOrthoBasis lorentzThreeOneRoot x₀ hα⟩

end Witnesses

end LinearMap.BilinForm
