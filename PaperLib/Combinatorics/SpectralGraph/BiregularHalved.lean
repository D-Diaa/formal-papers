module

public import PaperLib.Combinatorics.SimpleGraph.HalvedGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection

/-!
# Spectral Correspondence for Biregular Bipartite Graphs and Their Halved Graphs

This module establishes the Avgustinovich–Mogilnykh spectral correspondence between the halved
graphs of a biregular bipartite graph (`Theorem 1` of Avgustinovich–Mogilnykh 2011):

1. **Matrix-level correspondence (`Matrix`)**: given a real incidence matrix `I : Matrix V₁ V₂ ℝ`
   and matrices `A₁ : Matrix V₁ V₁ ℝ`, `A₂ : Matrix V₂ V₂ ℝ` satisfying
   `I * Iᵀ = c₁ • 1 + m₁ • A₁` and `Iᵀ * I = c₂ • 1 + m₂ • A₂`:
   - every `θ`-eigenvector `u` of `A₁` with `m₁ * θ + c₁ ≠ 0` (`m₂ ≠ 0`) maps via `Iᵀ *ᵥ u` to a
     nonzero `((c₁ - c₂ + m₁ * θ) / m₂)`-eigenvector of `A₂`
     (`Matrix.transpose_mulVec_eigenvector_of_mul_mulTranspose`);
   - `Iᵀ *ᵥ u = 0` holds if and only if `A₁ *ᵥ u = (-c₁ / m₁) • u` (`m₁ ≠ 0`), even for
     `u = 0` (`Matrix.transpose_mulVec_eq_zero_iff_of_mul_mulTranspose`);
   - when `m₁ = 1` and `m₂ = 1` and `θ ≠ -c₁`, `Iᵀ *ᵥ` induces a linear isomorphism between the
     `θ`-eigenspace of `A₁` and the `(c₁ - c₂ + θ)`-eigenspace of `A₂`
     (`Matrix.eigenspaceEquivOfBiregular`).
2. **Biregular bipartite graph specialization (`SimpleGraph.IsBiregularBipartite`)**: for a finite
   simple graph `G` with a `Fin 2`-coloring `col`, halved graphs `G.halvedGraph {x | col x = 0}`
   and `G.halvedGraph {x | col x = 1}`, part degrees `c₀, c₁`, and distance-`2` common-neighbor
   multiplicities `m₀, m₁`, we prove the exact incidence-product identities and lift Parts 1–3 to
   `halvedGraph`.
3. **Concrete `[Nontrivial]` witnesses**: `completeBipartiteGraph (Fin 2) (Fin 3)` (`K_{2,3}`),
   verifying the positive eigenvalue transfer and demonstrating that the nullspace characterization
   applies to `Γ₀` (`K_2`) rather than `Γ₁` (`K_3`).

## Main declarations

- `Matrix.transpose_mulVec_eigenvector_of_mul_mulTranspose`,
  `Matrix.transpose_mulVec_eq_zero_iff_of_mul_mulTranspose`,
  `Matrix.mulVec_eigenvector_of_mul_mulTranspose`,
  `Matrix.mulVec_eq_zero_iff_of_mul_mulTranspose`,
  `Matrix.eigenspaceEquivOfBiregular`
- `SimpleGraph.bipartiteIncidenceMatrix`, `SimpleGraph.bipartiteIncidenceMatrix_def`,
  `SimpleGraph.bipartiteIncidenceMatrix_apply`, `SimpleGraph.IsBiregularBipartite`,
  `SimpleGraph.isBiregularBipartite_iff`,
  `SimpleGraph.IsBiregularBipartite.incidence_mul_transpose`,
  `SimpleGraph.IsBiregularBipartite.transpose_mul_incidence`,
  `SimpleGraph.IsBiregularBipartite.halvedGraph_eigenvector_transpose_mulVec`,
  `SimpleGraph.IsBiregularBipartite.halvedGraph_transpose_mulVec_eq_zero_iff`,
  `SimpleGraph.IsBiregularBipartite.halvedGraphEigenspaceEquiv`
- `SimpleGraph.k23Coloring`, `SimpleGraph.completeBipartite_two_three_isBiregularBipartite`,
  `SimpleGraph.completeBipartite_two_three_nullspace_witness`
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Matrix-Level Biregular Correspondence -/

namespace Matrix

section BiregularMatrix

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

private lemma dotProduct_transpose_mulVec_self (I : Matrix V₁ V₂ ℝ) (u : V₁ → ℝ) :
    (Iᵀ *ᵥ u) ⬝ᵥ (Iᵀ *ᵥ u) = u ⬝ᵥ ((I * Iᵀ) *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Biregular eigenvector transfer (Part 1)**: if `I * Iᵀ = c₁ • 1 + m₁ • A₁`,
`Iᵀ * I = c₂ • 1 + m₂ • A₂`, `A₁ *ᵥ u = θ • u` with `u ≠ 0`, `m₁ * θ + c₁ ≠ 0`, and `m₂ ≠ 0`,
then `Iᵀ *ᵥ u ≠ 0` and `A₂ *ᵥ (Iᵀ *ᵥ u) = ((c₁ - c₂ + m₁ * θ) / m₂) • (Iᵀ *ᵥ u)`. -/
theorem transpose_mulVec_eigenvector_of_mul_mulTranspose [DecidableEq V₁] [DecidableEq V₂]
    {I : Matrix V₁ V₂ ℝ} {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    {c₁ c₂ m₁ m₂ θ : ℝ}
    (hI₁ : I * Iᵀ = c₁ • 1 + m₁ • A₁) (hI₂ : Iᵀ * I = c₂ • 1 + m₂ • A₂)
    {u : V₁ → ℝ} (hu_ne : u ≠ 0) (hu_eig : A₁ *ᵥ u = θ • u)
    (hθ : m₁ * θ + c₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Iᵀ *ᵥ u ≠ 0 ∧ A₂ *ᵥ (Iᵀ *ᵥ u) = ((c₁ - c₂ + m₁ * θ) / m₂) • (Iᵀ *ᵥ u) := by
  have hII_u : (I * Iᵀ) *ᵥ u = (m₁ * θ + c₁) • u := by
    rw [hI₁, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hu_eig, smul_smul, ← add_smul,
      add_comm]
  have hnorm_pos : (Iᵀ *ᵥ u) ⬝ᵥ (Iᵀ *ᵥ u) ≠ 0 := by
    rw [dotProduct_transpose_mulVec_self, hII_u, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hθ (fun h0 ↦ hu_ne (dotProduct_self_eq_zero.mp h0))
  refine ⟨fun h0 ↦ hnorm_pos (by simp [h0]), ?_⟩
  have hstep : Iᵀ *ᵥ ((I * Iᵀ) *ᵥ u) = c₂ • (Iᵀ *ᵥ u) + m₂ • (A₂ *ᵥ (Iᵀ *ᵥ u)) := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec, hI₂, add_mulVec, smul_mulVec,
      one_mulVec, smul_mulVec]
  rw [hII_u, mulVec_smul] at hstep
  have hm_eq : m₂ • (A₂ *ᵥ (Iᵀ *ᵥ u)) = (c₁ - c₂ + m₁ * θ) • (Iᵀ *ᵥ u) := by
    have hsub := congrArg (· - c₂ • (Iᵀ *ᵥ u)) hstep.symm
    rw [add_sub_cancel_left] at hsub
    rw [hsub, ← sub_smul]
    congr 1; ring
  have hinv := congrArg (m₂⁻¹ • ·) hm_eq
  simpa [smul_smul, inv_mul_cancel₀ hm₂, div_eq_inv_mul, mul_comm] using hinv

/-- **Biregular nullspace characterization (Part 2)**: if `I * Iᵀ = c₁ • 1 + m₁ • A₁` and
`m₁ ≠ 0`, then `Iᵀ *ᵥ u = 0` if and only if `A₁ *ᵥ u = (-c₁ / m₁) • u`. -/
theorem transpose_mulVec_eq_zero_iff_of_mul_mulTranspose [DecidableEq V₁]
    {I : Matrix V₁ V₂ ℝ} {A₁ : Matrix V₁ V₁ ℝ} {c₁ m₁ : ℝ}
    (hI₁ : I * Iᵀ = c₁ • 1 + m₁ • A₁) (hm₁ : m₁ ≠ 0) (u : V₁ → ℝ) :
    Iᵀ *ᵥ u = 0 ↔ A₁ *ᵥ u = (-c₁ / m₁) • u := by
  constructor
  · intro h0
    have hzero : (c₁ • (1 : Matrix V₁ V₁ ℝ) + m₁ • A₁) *ᵥ u = 0 := by
      rw [← hI₁, ← mulVec_mulVec, h0, mulVec_zero]
    rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec] at hzero
    have hm_eq : m₁ • (A₁ *ᵥ u) = (-c₁) • u := by
      rw [eq_neg_of_add_eq_zero_right hzero, neg_smul]
    have hinv := congrArg (m₁⁻¹ • ·) hm_eq
    simpa [smul_smul, inv_mul_cancel₀ hm₁, div_eq_inv_mul, mul_comm] using hinv
  · intro hu_eig
    have hII_u : (I * Iᵀ) *ᵥ u = 0 := by
      rw [hI₁, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hu_eig, smul_smul, ← add_smul,
        mul_div_cancel₀ _ hm₁, add_neg_cancel, zero_smul]
    have hdot : (Iᵀ *ᵥ u) ⬝ᵥ (Iᵀ *ᵥ u) = 0 := by
      rw [dotProduct_transpose_mulVec_self, hII_u, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot

/-- Dual version of `transpose_mulVec_eigenvector_of_mul_mulTranspose` mapping eigenvectors of
`A₂` via `I *ᵥ` to eigenvectors of `A₁`. -/
theorem mulVec_eigenvector_of_mul_mulTranspose [DecidableEq V₁] [DecidableEq V₂]
    {I : Matrix V₁ V₂ ℝ} {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    {c₁ c₂ m₁ m₂ θ : ℝ}
    (hI₁ : I * Iᵀ = c₁ • 1 + m₁ • A₁) (hI₂ : Iᵀ * I = c₂ • 1 + m₂ • A₂)
    {w : V₂ → ℝ} (hw_ne : w ≠ 0) (hw_eig : A₂ *ᵥ w = θ • w)
    (hθ : m₂ * θ + c₂ ≠ 0) (hm₁ : m₁ ≠ 0) :
    I *ᵥ w ≠ 0 ∧ A₁ *ᵥ (I *ᵥ w) = ((c₂ - c₁ + m₂ * θ) / m₁) • (I *ᵥ w) := by
  have hI₁' : Iᵀᵀ * Iᵀ = c₁ • 1 + m₁ • A₁ := by simpa using hI₁
  have hI₂' : Iᵀ * Iᵀᵀ = c₂ • 1 + m₂ • A₂ := by simpa using hI₂
  simpa using transpose_mulVec_eigenvector_of_mul_mulTranspose hI₂' hI₁' hw_ne hw_eig hθ hm₁

/-- Dual version of `transpose_mulVec_eq_zero_iff_of_mul_mulTranspose` characterizing `ker (I *ᵥ)`.
-/
theorem mulVec_eq_zero_iff_of_mul_mulTranspose [DecidableEq V₂]
    {I : Matrix V₁ V₂ ℝ} {A₂ : Matrix V₂ V₂ ℝ} {c₂ m₂ : ℝ}
    (hI₂ : Iᵀ * I = c₂ • 1 + m₂ • A₂) (hm₂ : m₂ ≠ 0) (w : V₂ → ℝ) :
    I *ᵥ w = 0 ↔ A₂ *ᵥ w = (-c₂ / m₂) • w := by
  have hI₂' : Iᵀ * Iᵀᵀ = c₂ • 1 + m₂ • A₂ := by simpa using hI₂
  simpa using transpose_mulVec_eq_zero_iff_of_mul_mulTranspose hI₂' hm₂ w

/-- When `m₁ = 1` and `m₂ = 1` (`I * Iᵀ = c₁ • 1 + A₁` and `Iᵀ * I = c₂ • 1 + A₂`), for any
`θ ≠ -c₁` the map `u ↦ Iᵀ *ᵥ u` is a linear equivalence from the `θ`-eigenspace of `A₁` onto the
`(c₁ - c₂ + θ)`-eigenspace of `A₂`. -/
noncomputable def eigenspaceEquivOfBiregular [DecidableEq V₁] [DecidableEq V₂]
    {I : Matrix V₁ V₂ ℝ} {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    {c₁ c₂ θ : ℝ}
    (hI₁ : I * Iᵀ = c₁ • 1 + A₁) (hI₂ : Iᵀ * I = c₂ • 1 + A₂)
    (hθ : θ ≠ -c₁) :
    LinearMap.ker (A₁.mulVecLin - θ • LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (A₂.mulVecLin - (c₁ - c₂ + θ) • LinearMap.id) := by
  have hI₁' : I * Iᵀ = c₁ • 1 + (1 : ℝ) • A₁ := by simpa using hI₁
  have hI₂' : Iᵀ * I = c₂ • 1 + (1 : ℝ) • A₂ := by simpa using hI₂
  have hθ_sum : (1 : ℝ) * θ + c₁ ≠ 0 := by intro h; apply hθ; linarith
  have hθ'_sum : (1 : ℝ) * (c₁ - c₂ + θ) + c₂ ≠ 0 := by intro h; apply hθ; linarith
  have hmem₁ : ∀ u ∈ LinearMap.ker (A₁.mulVecLin - θ • LinearMap.id),
      Iᵀ *ᵥ u ∈ LinearMap.ker (A₂.mulVecLin - (c₁ - c₂ + θ) • LinearMap.id) := by
    intro u hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      mulVecLin_apply, sub_eq_zero] at hu ⊢
    by_cases hu0 : u = 0
    · simp [hu0]
    · have htr := (transpose_mulVec_eigenvector_of_mul_mulTranspose hI₁' hI₂' hu0 hu hθ_sum
        one_ne_zero).2
      simpa using htr
  have hmem₂ : ∀ w ∈ LinearMap.ker (A₂.mulVecLin - (c₁ - c₂ + θ) • LinearMap.id),
      (c₁ + θ)⁻¹ • (I *ᵥ w) ∈ LinearMap.ker (A₁.mulVecLin - θ • LinearMap.id) := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      mulVecLin_apply, sub_eq_zero] at hw ⊢
    by_cases hw0 : w = 0
    · simp [hw0]
    · have htr := (mulVec_eigenvector_of_mul_mulTranspose hI₁' hI₂' hw0 hw hθ'_sum
        one_ne_zero).2
      have hval : (c₂ - c₁ + (1 : ℝ) * (c₁ - c₂ + θ)) / 1 = θ := by ring
      rw [hval] at htr
      rw [mulVec_smul, htr, smul_smul, smul_smul, mul_comm _ (c₁ + θ)⁻¹]
  refine
    { toFun := fun u ↦ ⟨Iᵀ *ᵥ u.1, hmem₁ u.1 u.2⟩
      invFun := fun w ↦ ⟨(c₁ + θ)⁻¹ • (I *ᵥ w.1), hmem₂ w.1 w.2⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [mulVec_add])
      map_smul' := fun r u ↦ Subtype.ext (by simp [mulVec_smul])
      left_inv := fun u ↦ Subtype.ext ?_
      right_inv := fun w ↦ Subtype.ext ?_ }
  · have hu := u.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      mulVecLin_apply, sub_eq_zero] at hu
    dsimp only
    rw [mulVec_mulVec, hI₁, add_mulVec, smul_mulVec, one_mulVec, hu, ← add_smul,
      smul_smul, inv_mul_cancel₀ (by intro h; apply hθ; linarith), one_smul]
  · have hw := w.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      mulVecLin_apply, sub_eq_zero] at hw
    dsimp only
    rw [mulVec_smul, mulVec_mulVec, hI₂, add_mulVec, smul_mulVec, one_mulVec, hw,
      ← add_smul, smul_smul]
    have hcoeff : (c₁ + θ)⁻¹ * (c₂ + (c₁ - c₂ + θ)) = 1 := by
      rw [show c₂ + (c₁ - c₂ + θ) = c₁ + θ by ring]
      exact inv_mul_cancel₀ (by intro h; apply hθ; linarith)
    rw [hcoeff, one_smul]

@[simp, grind =]
theorem eigenspaceEquivOfBiregular_apply [DecidableEq V₁] [DecidableEq V₂]
    {I : Matrix V₁ V₂ ℝ} {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    {c₁ c₂ θ : ℝ}
    (hI₁ : I * Iᵀ = c₁ • 1 + A₁) (hI₂ : Iᵀ * I = c₂ • 1 + A₂)
    (hθ : θ ≠ -c₁) (u : LinearMap.ker (A₁.mulVecLin - θ • LinearMap.id)) :
    (eigenspaceEquivOfBiregular hI₁ hI₂ hθ u).1 = Iᵀ *ᵥ u.1 := rfl

@[simp, grind =]
theorem eigenspaceEquivOfBiregular_symm_apply [DecidableEq V₁] [DecidableEq V₂]
    {I : Matrix V₁ V₂ ℝ} {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    {c₁ c₂ θ : ℝ}
    (hI₁ : I * Iᵀ = c₁ • 1 + A₁) (hI₂ : Iᵀ * I = c₂ • 1 + A₂)
    (hθ : θ ≠ -c₁) (w : LinearMap.ker (A₂.mulVecLin - (c₁ - c₂ + θ) • LinearMap.id)) :
    ((eigenspaceEquivOfBiregular hI₁ hI₂ hθ).symm w).1 = (c₁ + θ)⁻¹ • (I *ᵥ w.1) := rfl

end BiregularMatrix

end Matrix

/-! ### 2. Biregular Bipartite Graphs and Halved Graph Specialization -/

namespace SimpleGraph

section BiregularBipartite

variable {V : Type*}

/-- Real incidence matrix between the two color classes `{x : V // col x = 0}` and
`{y : V // col y = 1}` of a `Fin 2`-colored simple graph `G`. -/
def bipartiteIncidenceMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin 2)) :
    Matrix {x : V // col x = 0} {y : V // col y = 1} ℝ :=
  Matrix.of fun x y ↦ if G.Adj x.1 y.1 then 1 else 0

/-- Definitional unfolding of `SimpleGraph.bipartiteIncidenceMatrix`. -/
theorem bipartiteIncidenceMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin 2)) :
    bipartiteIncidenceMatrix G col = Matrix.of fun x y ↦ if G.Adj x.1 y.1 then 1 else 0 := rfl

@[simp, grind =]
theorem bipartiteIncidenceMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin 2)) (x : {x : V // col x = 0}) (y : {y : V // col y = 1}) :
    bipartiteIncidenceMatrix G col x y = if G.Adj x.1 y.1 then 1 else 0 := rfl

/-- A `Fin 2`-colored finite simple graph `G` is *biregular bipartite* with parameters
`(c₀, c₁, m₀, m₁)` if vertices of color `0` (resp. `1`) have degree `c₀` (resp. `c₁`), and any
pair of vertices at distance `2` in color `0` (resp. `1`) has `m₀` (resp. `m₁`) common
neighbors. -/
structure IsBiregularBipartite [Fintype V] (G : SimpleGraph V)
    (col : G.Coloring (Fin 2)) (c₀ c₁ m₀ m₁ : ℕ) : Prop where
  /-- Degree of every vertex in color class `0`. -/
  deg_zero : ∀ x : V, col x = 0 → (G.neighborSet x).ncard = c₀
  /-- Degree of every vertex in color class `1`. -/
  deg_one : ∀ y : V, col y = 1 → (G.neighborSet y).ncard = c₁
  /-- Common-neighbor multiplicity for distance-`2` pairs in color class `0`. -/
  common_zero : ∀ ⦃x x' : V⦄, col x = 0 → col x' = 0 → G.edist x x' = 2 →
    (G.commonNeighbors x x').ncard = m₀
  /-- Common-neighbor multiplicity for distance-`2` pairs in color class `1`. -/
  common_one : ∀ ⦃y y' : V⦄, col y = 1 → col y' = 1 → G.edist y y' = 2 →
    (G.commonNeighbors y y').ncard = m₁

/-- Characterization of `SimpleGraph.IsBiregularBipartite`. -/
@[simp, grind =]
theorem isBiregularBipartite_iff [Fintype V] (G : SimpleGraph V)
    (col : G.Coloring (Fin 2)) (c₀ c₁ m₀ m₁ : ℕ) :
    G.IsBiregularBipartite col c₀ c₁ m₀ m₁ ↔
      (∀ x : V, col x = 0 → (G.neighborSet x).ncard = c₀) ∧
      (∀ y : V, col y = 1 → (G.neighborSet y).ncard = c₁) ∧
      (∀ ⦃x x' : V⦄, col x = 0 → col x' = 0 → G.edist x x' = 2 →
        (G.commonNeighbors x x').ncard = m₀) ∧
      (∀ ⦃y y' : V⦄, col y = 1 → col y' = 1 → G.edist y y' = 2 →
        (G.commonNeighbors y y').ncard = m₁) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma color_opp_of_adj {G : SimpleGraph V} {col : G.Coloring (Fin 2)} {b : Fin 2}
    {u w : V} (hu : col u = b) (huw : G.Adj u w) :
    col w = if b = 0 then 1 else 0 := by
  have hne : col u ≠ col w := col.valid huw
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have hw : col w = 0 ∨ col w = 1 := by generalize col w = c; fin_cases c <;> simp
  rcases hb with rfl | rfl <;> rcases hw with hw | hw <;> simp_all

private lemma edist_eq_two_of_commonNeighbor_of_color_eq {G : SimpleGraph V}
    {col : G.Coloring (Fin 2)} {u u' w : V} (hne : u ≠ u') (hcol : col u = col u')
    (huw : G.Adj u w) (hu'w : G.Adj u' w) : G.edist u u' = 2 := by
  have hle : G.edist u u' ≤ 2 := by
    have hp : (Walk.cons huw (Walk.cons hu'w.symm Walk.nil)).length = 2 := rfl
    exact (edist_le (Walk.cons huw (Walk.cons hu'w.symm Walk.nil))).trans_eq (by simp [hp])
  have hne0 : G.edist u u' ≠ 0 := by simp [hne]
  have hne1 : G.edist u u' ≠ 1 := by
    intro h1
    have hadj : G.Adj u u' := edist_eq_one_iff_adj.mp h1
    exact col.valid hadj hcol
  have htop : G.edist u u' ≠ ⊤ := fun htop ↦ by simp [htop] at hle
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hk] at hle hne0 hne1 ⊢
  have hk2 : k = 2 := by
    have hk_le : k ≤ 2 := by exact_mod_cast hle
    have hk_ne0 : k ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
    have hk_ne1 : k ≠ 1 := fun h1 ↦ hne1 (by simp [h1])
    omega
  simp [hk2]

private lemma sum_adj_mul_adj_eq_commonNeighbors [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (col : G.Coloring (Fin 2)) (b : Fin 2)
    (u u' : {x : V // col x = b}) :
    (∑ w : {y : V // col y = if b = 0 then 1 else 0},
      (if G.Adj u.1 w.1 then (1 : ℝ) else 0) * (if G.Adj u'.1 w.1 then (1 : ℝ) else 0)) =
      ((G.commonNeighbors u.1 u'.1).ncard : ℝ) := by
  classical
  have hterm : ∀ w : {y : V // col y = if b = 0 then 1 else 0},
      (if G.Adj u.1 w.1 then (1 : ℝ) else 0) * (if G.Adj u'.1 w.1 then (1 : ℝ) else 0) =
        if w.1 ∈ G.commonNeighbors u.1 u'.1 then 1 else 0 := fun w ↦ by
    by_cases h1 : G.Adj u.1 w.1 <;> by_cases h2 : G.Adj u'.1 w.1 <;>
      simp [mem_commonNeighbors, h1, h2]
  simp_rw [hterm, Finset.sum_boole]
  norm_cast
  have hcoe : (Finset.univ.filter fun w : {y : V // col y = if b = 0 then 1 else 0} ↦
      w.1 ∈ G.commonNeighbors u.1 u'.1).card =
      (Subtype.val '' {w : {y : V // col y = if b = 0 then 1 else 0} |
        w.1 ∈ G.commonNeighbors u.1 u'.1}).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext z; simp
  rw [hcoe]
  refine congrArg Set.ncard (Set.ext fun z ↦ ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
  refine ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ?_⟩
  exact ⟨color_opp_of_adj u.2 ((mem_commonNeighbors G).mp hz).1, hz⟩

/-- **First biregular incidence identity**:
`I * Iᵀ = c₀ • 1 + m₀ • A(G.halvedGraph {x | col x = 0})`. -/
theorem IsBiregularBipartite.incidence_mul_transpose [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {col : G.Coloring (Fin 2)} {c₀ c₁ m₀ m₁ : ℕ}
    (hB : G.IsBiregularBipartite col c₀ c₁ m₀ m₁)
    [DecidableRel (G.halvedGraph {x : V | col x = 0}).Adj] :
    let I := bipartiteIncidenceMatrix G col
    I * Iᵀ = (c₀ : ℝ) • 1 +
      (m₀ : ℝ) • (G.halvedGraph {x : V | col x = 0}).adjMatrix ℝ := by
  classical
  intro I
  ext u u'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, bipartiteIncidenceMatrix_apply, I]
  have hsum := sum_adj_mul_adj_eq_commonNeighbors col 0 u u'
  rw [show (if (0 : Fin 2) = 0 then (1 : Fin 2) else 0) = 1 from rfl] at hsum
  rw [hsum]
  by_cases huu' : u = u'
  · subst huu'
    have hcn : G.commonNeighbors u.1 u.1 = G.neighborSet u.1 := by
      ext z; simp [mem_commonNeighbors]
    have hloopless : ¬ (G.halvedGraph {x : V | col x = 0}).Adj u u :=
      (G.halvedGraph {x : V | col x = 0}).loopless.irrefl u
    rw [hcn, hB.deg_zero u.1 u.2]
    simp only [↓reduceIte, mul_one, adjMatrix_apply, hloopless, mul_zero, add_zero]
  · have hne_val : u.1 ≠ u'.1 := fun h ↦ huu' (Subtype.ext h)
    by_cases hadj : (G.halvedGraph {x : V | col x = 0}).Adj u u'
    · have hed : G.edist u.1 u'.1 = 2 := hadj
      rw [hB.common_zero u.2 u'.2 hed]
      simp only [huu', ↓reduceIte, mul_zero, adjMatrix_apply, hadj, mul_one, zero_add]
    · have hed : G.edist u.1 u'.1 ≠ 2 := hadj
      have hcn : G.commonNeighbors u.1 u'.1 = ∅ := by
        ext z; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hed (edist_eq_two_of_commonNeighbor_of_color_eq hne_val (u.2.trans u'.2.symm) h1 h2)
      rw [hcn, Set.ncard_empty]
      simp only [huu', ↓reduceIte, mul_zero, adjMatrix_apply, hadj, add_zero, Nat.cast_zero]

/-- **Second biregular incidence identity**:
`Iᵀ * I = c₁ • 1 + m₁ • A(G.halvedGraph {x | col x = 1})`. -/
theorem IsBiregularBipartite.transpose_mul_incidence [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {col : G.Coloring (Fin 2)} {c₀ c₁ m₀ m₁ : ℕ}
    (hB : G.IsBiregularBipartite col c₀ c₁ m₀ m₁)
    [DecidableRel (G.halvedGraph {y : V | col y = 1}).Adj] :
    let I := bipartiteIncidenceMatrix G col
    Iᵀ * I = (c₁ : ℝ) • 1 +
      (m₁ : ℝ) • (G.halvedGraph {y : V | col y = 1}).adjMatrix ℝ := by
  classical
  intro I
  ext v v'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, bipartiteIncidenceMatrix_apply, I]
  have hsum := sum_adj_mul_adj_eq_commonNeighbors col 1 v v'
  rw [show (if (1 : Fin 2) = 0 then (1 : Fin 2) else 0) = 0 from rfl] at hsum
  have hsum' : (∑ x : {x : V // col x = 0},
      (if G.Adj x.1 v.1 then (1 : ℝ) else 0) * (if G.Adj x.1 v'.1 then (1 : ℝ) else 0)) =
      ((G.commonNeighbors v.1 v'.1).ncard : ℝ) := by
    simpa [adj_comm] using hsum
  rw [hsum']
  by_cases hvv' : v = v'
  · subst hvv'
    have hcn : G.commonNeighbors v.1 v.1 = G.neighborSet v.1 := by
      ext z; simp [mem_commonNeighbors]
    have hloopless : ¬ (G.halvedGraph {y : V | col y = 1}).Adj v v :=
      (G.halvedGraph {y : V | col y = 1}).loopless.irrefl v
    rw [hcn, hB.deg_one v.1 v.2]
    simp only [↓reduceIte, mul_one, adjMatrix_apply, hloopless, mul_zero, add_zero]
  · have hne_val : v.1 ≠ v'.1 := fun h ↦ hvv' (Subtype.ext h)
    by_cases hadj : (G.halvedGraph {y : V | col y = 1}).Adj v v'
    · have hed : G.edist v.1 v'.1 = 2 := hadj
      rw [hB.common_one v.2 v'.2 hed]
      simp only [hvv', ↓reduceIte, mul_zero, adjMatrix_apply, hadj, mul_one, zero_add]
    · have hed : G.edist v.1 v'.1 ≠ 2 := hadj
      have hcn : G.commonNeighbors v.1 v'.1 = ∅ := by
        ext z; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hed (edist_eq_two_of_commonNeighbor_of_color_eq hne_val (v.2.trans v'.2.symm) h1 h2)
      rw [hcn, Set.ncard_empty]
      simp only [hvv', ↓reduceIte, mul_zero, adjMatrix_apply, hadj, add_zero, Nat.cast_zero]

/-- **Biregular halved-graph eigenvector transfer (Part 1)**: a nonzero `θ`-eigenvector `u` of
`G.halvedGraph {x | col x = 0}` with `(m₀ : ℝ) * θ + c₀ ≠ 0` (`m₁ ≠ 0`) maps under
`(bipartiteIncidenceMatrix G col)ᵀ *ᵥ u` to a nonzero `((c₀ - c₁ + m₀ * θ) / m₁)`-eigenvector
of `G.halvedGraph {y | col y = 1}`. -/
theorem IsBiregularBipartite.halvedGraph_eigenvector_transpose_mulVec [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {col : G.Coloring (Fin 2)} {c₀ c₁ m₀ m₁ : ℕ}
    (hB : G.IsBiregularBipartite col c₀ c₁ m₀ m₁)
    [DecidableRel (G.halvedGraph {x : V | col x = 0}).Adj]
    [DecidableRel (G.halvedGraph {y : V | col y = 1}).Adj]
    {θ : ℝ} {u : {x : V // col x = 0} → ℝ}
    (hu_ne : u ≠ 0)
    (hu_eig : (G.halvedGraph {x : V | col x = 0}).adjMatrix ℝ *ᵥ u = θ • u)
    (hθ : (m₀ : ℝ) * θ + c₀ ≠ 0) (hm₁ : m₁ ≠ 0) :
    let I := bipartiteIncidenceMatrix G col
    Iᵀ *ᵥ u ≠ 0 ∧
      (G.halvedGraph {y : V | col y = 1}).adjMatrix ℝ *ᵥ (Iᵀ *ᵥ u) =
        (((c₀ : ℝ) - c₁ + m₀ * θ) / m₁) • (Iᵀ *ᵥ u) := by
  classical
  exact Matrix.transpose_mulVec_eigenvector_of_mul_mulTranspose
    hB.incidence_mul_transpose hB.transpose_mul_incidence hu_ne hu_eig hθ
    (Nat.cast_ne_zero.mpr hm₁)

/-- **Biregular halved-graph nullspace characterization (Part 2)**: for `m₀ ≠ 0`,
`(bipartiteIncidenceMatrix G col)ᵀ *ᵥ u = 0` holds if and only if `u` satisfies the
`(-c₀ / m₀)`-eigenvector equation on `G.halvedGraph {x | col x = 0}`. -/
theorem IsBiregularBipartite.halvedGraph_transpose_mulVec_eq_zero_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {col : G.Coloring (Fin 2)} {c₀ c₁ m₀ m₁ : ℕ}
    (hB : G.IsBiregularBipartite col c₀ c₁ m₀ m₁)
    [DecidableRel (G.halvedGraph {x : V | col x = 0}).Adj]
    (hm₀ : m₀ ≠ 0) (u : {x : V // col x = 0} → ℝ) :
    (bipartiteIncidenceMatrix G col)ᵀ *ᵥ u = 0 ↔
      (G.halvedGraph {x : V | col x = 0}).adjMatrix ℝ *ᵥ u = (-(c₀ : ℝ) / m₀) • u := by
  classical
  exact Matrix.transpose_mulVec_eq_zero_iff_of_mul_mulTranspose
    hB.incidence_mul_transpose (Nat.cast_ne_zero.mpr hm₀) u

/-- **Biregular halved-graph eigenspace isomorphism (`m₀ = m₁ = 1`)**: for `θ ≠ -(c₀ : ℝ)`,
`(bipartiteIncidenceMatrix G col)ᵀ *ᵥ` gives a linear equivalence between the `θ`-eigenspace of
`G.halvedGraph {x | col x = 0}` and the `(c₀ - c₁ + θ)`-eigenspace of
`G.halvedGraph {y | col y = 1}`. -/
noncomputable def IsBiregularBipartite.halvedGraphEigenspaceEquiv [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {col : G.Coloring (Fin 2)} {c₀ c₁ : ℕ}
    (hB : G.IsBiregularBipartite col c₀ c₁ 1 1)
    [DecidableRel (G.halvedGraph {x : V | col x = 0}).Adj]
    [DecidableRel (G.halvedGraph {y : V | col y = 1}).Adj]
    {θ : ℝ} (hθ : θ ≠ -(c₀ : ℝ)) :
    LinearMap.ker (((G.halvedGraph {x : V | col x = 0}).adjMatrix ℝ).mulVecLin -
        θ • LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (((G.halvedGraph {y : V | col y = 1}).adjMatrix ℝ).mulVecLin -
        ((c₀ : ℝ) - c₁ + θ) • LinearMap.id) := by
  classical
  have h1 := hB.incidence_mul_transpose
  have h2 := hB.transpose_mul_incidence
  dsimp only at h1 h2
  rw [Nat.cast_one, one_smul] at h1 h2
  exact Matrix.eigenspaceEquivOfBiregular h1 h2 hθ

end BiregularBipartite

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `K_{2,3}` -/

section Witnesses

/-- Canonical `2`-coloring of `completeBipartiteGraph (Fin 2) (Fin 3)`. -/
def k23Coloring : (completeBipartiteGraph (Fin 2) (Fin 3)).Coloring (Fin 2) :=
  Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {u v} huv ↦ by
    rcases u with u | u <;> rcases v with v | v <;> simp_all [completeBipartiteGraph]

private lemma k23Coloring_inl (x : Fin 2) : k23Coloring (Sum.inl x) = 0 := rfl

private lemma k23Coloring_inr (y : Fin 3) : k23Coloring (Sum.inr y) = 1 := rfl

private instance instDecidableRelCompleteBipartiteAdj {α β : Type*} :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun u v ↦ by
    cases u <;> cases v
    · exact isFalse (by simp [completeBipartiteGraph])
    · exact isTrue (by simp [completeBipartiteGraph])
    · exact isTrue (by simp [completeBipartiteGraph])
    · exact isFalse (by simp [completeBipartiteGraph])

private lemma eq_inr_of_k23Coloring_eq_one {z : Fin 2 ⊕ Fin 3} (hz : k23Coloring z = 1) :
    ∃ y : Fin 3, z = Sum.inr y := by
  rcases z with x | y
  · exfalso; revert hz; simp [k23Coloring_inl]
  · exact ⟨y, rfl⟩

private lemma eq_inl_of_k23Coloring_eq_zero {z : Fin 2 ⊕ Fin 3} (hz : k23Coloring z = 0) :
    ∃ x : Fin 2, z = Sum.inl x := by
  rcases z with x | y
  · exact ⟨x, rfl⟩
  · exfalso; revert hz; simp [k23Coloring_inr]

/-- Concrete `[Nontrivial]` biregular bipartite witness on `K_{2,3}` with parameters
`(c₀, c₁, m₀, m₁) = (3, 2, 3, 2)`. -/
theorem completeBipartite_two_three_isBiregularBipartite :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsBiregularBipartite k23Coloring 3 2 3 2 := by
  classical
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun x x' hx hx' _ ↦ ?_, fun y y' hy hy' _ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eq_inl_of_k23Coloring_eq_zero hx
    have hset : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (Sum.inl x) =
        Set.range Sum.inr := by ext z; rcases z with z | z <;> simp [completeBipartiteGraph]
    rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_fin]
  · obtain ⟨y, rfl⟩ := eq_inr_of_k23Coloring_eq_one hy
    have hset : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (Sum.inr y) =
        Set.range Sum.inl := by ext z; rcases z with z | z <;> simp [completeBipartiteGraph]
    rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_fin]
  · obtain ⟨x, rfl⟩ := eq_inl_of_k23Coloring_eq_zero hx
    obtain ⟨x', rfl⟩ := eq_inl_of_k23Coloring_eq_zero hx'
    have hcn : (completeBipartiteGraph (Fin 2) (Fin 3)).commonNeighbors
        (Sum.inl x) (Sum.inl x') = Set.range Sum.inr := by
      ext z; rcases z with z | z <;> simp [mem_commonNeighbors, completeBipartiteGraph]
    rw [hcn, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_fin]
  · obtain ⟨y, rfl⟩ := eq_inr_of_k23Coloring_eq_one hy
    obtain ⟨y', rfl⟩ := eq_inr_of_k23Coloring_eq_one hy'
    have hcn : (completeBipartiteGraph (Fin 2) (Fin 3)).commonNeighbors
        (Sum.inr y) (Sum.inr y') = Set.range Sum.inl := by
      ext z; rcases z with z | z <;> simp [mem_commonNeighbors, completeBipartiteGraph]
    rw [hcn, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_fin]

/-- Concrete nullspace and sharpness witness on `K_{2,3}`: the vector `u = (1, -1)` on the `2`-part
is a `(-1)`-eigenvector of `Γ₀` (`K_2`) lying in `ker (Iᵀ *ᵥ)`, and the vector `(1, 1)` on the
`2`-part maps via `Iᵀ *ᵥ` to the `2`-eigenvector `(2, 2, 2)` of `Γ₁` (`K_3`). -/
theorem completeBipartite_two_three_nullspace_witness :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    let _ : DecidableRel G.Adj := Classical.decRel _
    let _ : DecidableRel (G.halvedGraph {x | k23Coloring x = 0}).Adj := Classical.decRel _
    let _ : DecidableRel (G.halvedGraph {y | k23Coloring y = 1}).Adj := Classical.decRel _
    let I := G.bipartiteIncidenceMatrix k23Coloring
    let u₀ : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0} → ℝ :=
      fun x ↦ match x.1 with | Sum.inl 0 => 1 | Sum.inl 1 => -1 | Sum.inr _ => 0
    let u₁ : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0} → ℝ := fun _ ↦ 1
    (u₀ ≠ 0 ∧ (G.halvedGraph {x | k23Coloring x = 0}).adjMatrix ℝ *ᵥ u₀ = (-1 : ℝ) • u₀ ∧
      Iᵀ *ᵥ u₀ = 0) ∧
    (u₁ ≠ 0 ∧ Iᵀ *ᵥ u₁ ≠ 0 ∧
      (G.halvedGraph {y | k23Coloring y = 1}).adjMatrix ℝ *ᵥ (Iᵀ *ᵥ u₁) =
        (2 : ℝ) • (Iᵀ *ᵥ u₁)) := by
  classical
  intro G _ _ _ I u₀ u₁
  have hB := completeBipartite_two_three_isBiregularBipartite
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨Sum.inl 0, rfl⟩
    simp [u₀] at h0
  let e : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0} ≃ Fin 2 :=
    { toFun := fun x ↦ match x.1 with | Sum.inl i => i | Sum.inr _ => 0
      invFun := fun i ↦ ⟨Sum.inl i, rfl⟩
      left_inv := fun x ↦ by
        obtain ⟨i, hi⟩ := eq_inl_of_k23Coloring_eq_zero x.2
        exact Subtype.ext (by simp [hi])
      right_inv := fun _ ↦ rfl }
  have hu₀_zero : Iᵀ *ᵥ u₀ = 0 := by
    ext ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := eq_inr_of_k23Coloring_eq_one hy
    have hrow : ∀ x : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0},
        I x ⟨Sum.inr y, hy⟩ * u₀ x = u₀ x := fun x ↦ by
      obtain ⟨i, hi⟩ := eq_inl_of_k23Coloring_eq_zero x.2
      have hxe : x = ⟨Sum.inl i, k23Coloring_inl i⟩ := Subtype.ext hi
      rw [hxe]
      dsimp only [I]
      rw [bipartiteIncidenceMatrix_apply]
      have hadj_xy : G.Adj (Sum.inl i) (Sum.inr y) := by simp [G, completeBipartiteGraph]
      simp [hadj_xy]
    change ∑ x : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0}, I x ⟨Sum.inr y, hy⟩ * u₀ x = 0
    simp_rw [hrow]
    rw [Fintype.sum_equiv e u₀ (fun i ↦ u₀ (e.symm i)) (fun x ↦ by simp)]
    simp [e, Fin.sum_univ_two, u₀]
  have hu₀_eig : (G.halvedGraph {x | k23Coloring x = 0}).adjMatrix ℝ *ᵥ u₀ = (-1 : ℝ) • u₀ := by
    have hiff := hB.halvedGraph_transpose_mulVec_eq_zero_iff (by decide : 3 ≠ 0) u₀
    rw [show (-(3 : ℕ) / ((3 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num] at hiff
    exact hiff.mp hu₀_zero
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨Sum.inl 0, rfl⟩
    simp [u₁] at h0
  have hu₁_eig : (G.halvedGraph {x | k23Coloring x = 0}).adjMatrix ℝ *ᵥ u₁ = (1 : ℝ) • u₁ := by
    ext ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := eq_inl_of_k23Coloring_eq_zero hx
    have hadj : ∀ x' : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0},
        (G.halvedGraph {x | k23Coloring x = 0}).Adj ⟨Sum.inl x, hx⟩ x' ↔
          ⟨Sum.inl x, hx⟩ ≠ x' := fun x' ↦ by
      obtain ⟨i, hi⟩ := eq_inl_of_k23Coloring_eq_zero x'.2
      have hx'_eq : x' = ⟨Sum.inl i, k23Coloring_inl i⟩ := Subtype.ext hi
      constructor
      · intro h heq
        rw [heq] at h
        exact (G.halvedGraph _).loopless.irrefl _ h
      · intro hne
        have hne' : x ≠ i := fun h ↦ hne (Subtype.ext (by simp [h, hi]))
        rw [halvedGraph_adj, hx'_eq]
        refine edist_eq_two_of_commonNeighbor_of_color_eq (col := k23Coloring)
          (by simp [hne']) rfl (w := Sum.inr 0) ?_ ?_ <;> simp [completeBipartiteGraph]
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul, u₁,
      mul_one]
    let f : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0} → ℝ :=
      fun y ↦ if (G.halvedGraph {x | k23Coloring x = 0}).Adj ⟨Sum.inl x, hx⟩ y then 1 else 0
    change ∑ y : {x : Fin 2 ⊕ Fin 3 // k23Coloring x = 0}, f y = 1
    rw [Fintype.sum_equiv e f (fun i ↦ f (e.symm i)) (fun y ↦ by simp)]
    simp only [f, hadj, Fin.sum_univ_two]
    fin_cases x <;> simp [e, Subtype.ext_iff]
  have htr := hB.halvedGraph_eigenvector_transpose_mulVec hu₁_ne hu₁_eig
    (by norm_num) (by decide : 2 ≠ 0)
  dsimp only at htr
  rw [show (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * 1) / ((2 : ℕ) : ℝ) = (2 : ℝ) by
    norm_num] at htr
  exact ⟨⟨hu₀_ne, hu₀_eig, hu₀_zero⟩, ⟨hu₁_ne, htr⟩⟩

end Witnesses

end SimpleGraph

end
