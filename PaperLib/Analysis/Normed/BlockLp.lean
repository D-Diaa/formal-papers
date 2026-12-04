module

public import PaperLib.Analysis.ODE.LogarithmicNorm

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Block-Layer Embeddings, Projections, and Matrix Bridges on $\ell^p$ Product Spaces

Develops canonical block-layer embeddings and projections on finite product $\ell^p$ spaces
`WithLp p ((Fin (m + 1) × Fin n) → ℝ)` ($1 \le p \le \infty$), block-matrix assembly on product
index sets, and the continuous linear isomorphism between bounded linear endomorphisms on
`WithLp p (Fin n → ℝ)` and real `n × n` matrices, verified under standard Lean axioms.

## Main declarations

* `NormedSpace.embedLayer`, `NormedSpace.embedLayer_def`, `NormedSpace.embedLayer_apply_ofLp`:
  isometric embedding of a single layer into a product $\ell^p$ space.
* `NormedSpace.projLayer`, `NormedSpace.projLayer_def`, `NormedSpace.projLayer_apply_ofLp`,
  `NormedSpace.projLayer_embedLayer_self`, `NormedSpace.projLayer_embedLayer_of_ne`,
  `NormedSpace.projLayer_embedLayer_ite`, `NormedSpace.sum_embedLayer_projLayer`,
  `NormedSpace.norm_embedLayer`, `NormedSpace.norm_projLayer_le`,
  `NormedSpace.norm_le_sum_norm_projLayer`:
  block-layer projections, orthogonality/resolution of the identity, and $\ell^p$ norm bounds.
* `Matrix.productBlockMatrix`, `Matrix.productBlockMatrix_def`, `Matrix.productBlockMatrix_apply`,
  `Matrix.projLayer_toLpCLM_productBlockMatrix`, `Matrix.continuous_productBlockMatrix`:
  block-matrix assembly on `Fin (m + 1) × Fin n`, layerwise action, and continuity.
* `Matrix.clmToMatrix`, `Matrix.clmToMatrix_apply`, `Matrix.toLpCLM_clmToMatrix`,
  `Matrix.clmToMatrix_toLpCLM`, `Matrix.clmToMatrix_zero`, `Matrix.clmToMatrix_add`,
  `Matrix.clmToMatrix_smul`, `Matrix.continuous_clmToMatrix`:
  matrix representation of continuous linear endomorphisms on `WithLp p (Fin n → ℝ)`.
* `NormedSpace.blockLp_finTwo_witness`:
  concrete non-degenerate `Fin 2 × Fin 2` witness verifying layerwise block action, isometric
  embedding, and the matrix-operator round-trip identity.
-/

public section

open Filter Function Matrix
open scoped ENNReal NNReal Topology

namespace NormedSpace

/-- Continuous linear embedding of a single layer vector `u : WithLp p (Fin n → ℝ)` into block `k`
of the product space `WithLp p ((Fin (m + 1) × Fin n) → ℝ)`. -/
noncomputable def embedLayer {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1)) :
    WithLp p (Fin n → ℝ) →L[ℝ] WithLp p ((Fin (m + 1) × Fin n) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp p (fun rc ↦ if rc.1 = k then u.ofLp rc.2 else 0)
      map_add' := fun u v ↦ by
        ext ⟨r, a⟩; by_cases hr : r = k <;> simp [hr]
      map_smul' := fun c u ↦ by
        ext ⟨r, a⟩; by_cases hr : r = k <;> simp [hr] }

/-- Definitional unfolding of `embedLayer`. -/
theorem embedLayer_def {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1))
    (u : WithLp p (Fin n → ℝ)) :
    embedLayer p k u = WithLp.toLp p (fun rc ↦ if rc.1 = k then u.ofLp rc.2 else 0) := by rfl

/-- Coordinatewise evaluation of `embedLayer`. -/
@[simp] theorem embedLayer_apply_ofLp {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1))
    (u : WithLp p (Fin n → ℝ)) (r : Fin (m + 1)) (a : Fin n) :
    (embedLayer p k u).ofLp (r, a) = if r = k then u.ofLp a else 0 := by rfl

/-- Continuous linear projection of `z : WithLp p ((Fin (m + 1) × Fin n) → ℝ)` onto layer block
`k : Fin (m + 1)`. -/
noncomputable def projLayer {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1)) :
    WithLp p ((Fin (m + 1) × Fin n) → ℝ) →L[ℝ] WithLp p (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp p (fun a ↦ z.ofLp (k, a))
      map_add' := fun z w ↦ by ext a; simp
      map_smul' := fun c z ↦ by ext a; simp }

/-- Definitional unfolding of `projLayer`. -/
theorem projLayer_def {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1))
    (z : WithLp p ((Fin (m + 1) × Fin n) → ℝ)) :
    projLayer p k z = WithLp.toLp p (fun a ↦ z.ofLp (k, a)) := by rfl

/-- Coordinatewise evaluation of `projLayer`. -/
@[simp] theorem projLayer_apply_ofLp {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1))
    (z : WithLp p ((Fin (m + 1) × Fin n) → ℝ)) (a : Fin n) :
    (projLayer p k z).ofLp a = z.ofLp (k, a) := by rfl

/-- Projecting onto block `k` after embedding into block `k` recovers the original vector. -/
@[simp] theorem projLayer_embedLayer_self {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1))
    (u : WithLp p (Fin n → ℝ)) :
    projLayer p k (embedLayer p k u) = u := by
  ext a; simp

/-- Projecting onto block `k` after embedding into a distinct block `l ≠ k` yields zero. -/
@[simp] theorem projLayer_embedLayer_of_ne {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k l : Fin (m + 1)} (h : l ≠ k) (u : WithLp p (Fin n → ℝ)) :
    projLayer p k (embedLayer p l u) = 0 := by
  ext a; simp [h.symm]

/-- Combined Kronecker-delta formula for `projLayer p k (embedLayer p l u)`. -/
theorem projLayer_embedLayer_ite {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k l : Fin (m + 1)) (u : WithLp p (Fin n → ℝ)) :
    projLayer p k (embedLayer p l u) = if k = l then u else 0 := by
  by_cases h : k = l
  · subst h; simp
  · simp [Ne.symm h, h]

/-- Resolution of the identity into block-layer embeddings and projections. -/
theorem sum_embedLayer_projLayer {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : WithLp p ((Fin (m + 1) × Fin n) → ℝ)) :
    ∑ k : Fin (m + 1), embedLayer p k (projLayer p k z) = z := by
  ext ⟨r, a⟩; simp [WithLp.ofLp_sum]

/-- Each block-layer embedding `embedLayer p k` is an isometry. -/
theorem norm_embedLayer {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1))
    (u : WithLp p (Fin n → ℝ)) :
    ‖embedLayer p k u‖ = ‖u‖ := by
  rcases p.dichotomy with rfl | hp1
  · cases isEmpty_or_nonempty (Fin n) with
    | inl hne =>
      have : Subsingleton (WithLp ∞ (Fin n → ℝ)) :=
        ⟨fun _ _ ↦ by ext a; exact (hne.false a).elim⟩
      have : Subsingleton (WithLp ∞ ((Fin (m + 1) × Fin n) → ℝ)) :=
        ⟨fun _ _ ↦ by ext rc; exact (hne.false rc.2).elim⟩
      rw [Subsingleton.elim (embedLayer ∞ k u) 0, Subsingleton.elim u 0, norm_zero, norm_zero]
    | inr hne =>
      obtain ⟨a₀⟩ := hne
      have : Nonempty (Fin n) := ⟨a₀⟩
      have : Nonempty (Fin (m + 1) × Fin n) := ⟨(k, a₀)⟩
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun ⟨r, a⟩ ↦ ?_) (ciSup_le fun a ↦ ?_)
      · rw [embedLayer_apply_ofLp]
        split_ifs
        · exact le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ ‖u.ofLp j‖)) a
        · simpa using (norm_nonneg (u.ofLp a₀)).trans
            (le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ ‖u.ofLp j‖)) a₀)
      · simpa using le_ciSup (Finite.bddAbove_range fun x : Fin (m + 1) × Fin n ↦
          ‖(embedLayer ⊤ k u).ofLp x‖) (k, a)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    have hsum : ∑ rc : Fin (m + 1) × Fin n, ‖(embedLayer p k u).ofLp rc‖ ^ p.toReal =
        ∑ a : Fin n, ‖u.ofLp a‖ ^ p.toReal := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_eq_single k (fun r _ hr ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ _)).elim))
        |>.trans ?_
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [embedLayer_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ (hr h).elim, norm_zero,
          Real.zero_rpow hp_pos.ne']
      · refine Finset.sum_congr rfl fun a _ ↦ ?_; simp
    rw [hsum]

/-- Each block-layer projection `projLayer p k` is contractive. -/
theorem norm_projLayer_le {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin (m + 1))
    (z : WithLp p ((Fin (m + 1) × Fin n) → ℝ)) :
    ‖projLayer p k z‖ ≤ ‖z‖ := by
  rcases p.dichotomy with rfl | hp1
  · cases isEmpty_or_nonempty (Fin n) with
    | inl hne =>
      have : Subsingleton (WithLp ∞ (Fin n → ℝ)) :=
        ⟨fun _ _ ↦ by ext a; exact (hne.false a).elim⟩
      rw [Subsingleton.elim (projLayer ∞ k z) 0, norm_zero]; exact norm_nonneg _
    | inr hne =>
      obtain ⟨a₀⟩ := hne
      have : Nonempty (Fin n) := ⟨a₀⟩
      have : Nonempty (Fin (m + 1) × Fin n) := ⟨(k, a₀)⟩
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine ciSup_le fun a ↦ ?_
      simpa using
        le_ciSup (Finite.bddAbove_range fun x : Fin (m + 1) × Fin n ↦ ‖z.ofLp x‖) (k, a)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ?_ (by positivity)
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans_le
      (Finset.single_le_sum (f := fun r ↦ ∑ a : Fin n, ‖z.ofLp (r, a)‖ ^ p.toReal)
        (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.mem_univ k))
    simp

/-- The norm of a product-space vector is bounded above by the sum of its layer norms. -/
theorem norm_le_sum_norm_projLayer {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : WithLp p ((Fin (m + 1) × Fin n) → ℝ)) :
    ‖z‖ ≤ ∑ k : Fin (m + 1), ‖projLayer p k z‖ := by
  calc ‖z‖ = ‖∑ k : Fin (m + 1), embedLayer p k (projLayer p k z)‖ := by
        rw [sum_embedLayer_projLayer]
    _ ≤ ∑ k : Fin (m + 1), ‖embedLayer p k (projLayer p k z)‖ := norm_sum_le _ _
    _ = ∑ k : Fin (m + 1), ‖projLayer p k z‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ norm_embedLayer p k _

end NormedSpace

namespace Matrix

/-- Assemble an `(m + 1) × (m + 1)` family of `n × n` real matrices into a single matrix indexed
by the product type `Fin (m + 1) × Fin n`. -/
def productBlockMatrix {m n : ℕ} (B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m + 1) × Fin n) (Fin (m + 1) × Fin n) ℝ :=
  Matrix.of fun rc₁ rc₂ ↦ B rc₁.1 rc₂.1 rc₁.2 rc₂.2

/-- Definitional unfolding of `productBlockMatrix`. -/
theorem productBlockMatrix_def {m n : ℕ}
    (B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    productBlockMatrix B = Matrix.of fun rc₁ rc₂ ↦ B rc₁.1 rc₂.1 rc₁.2 rc₂.2 := by rfl

/-- Entrywise evaluation of `productBlockMatrix`. -/
@[simp] theorem productBlockMatrix_apply {m n : ℕ}
    (B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin (m + 1)) (a b : Fin n) :
    productBlockMatrix B (r, a) (c, b) = B r c a b := by rfl

/-- Layerwise action of the $\ell^p$ continuous linear operator induced by
`productBlockMatrix B`. -/
theorem projLayer_toLpCLM_productBlockMatrix {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (z : WithLp p ((Fin (m + 1) × Fin n) → ℝ)) (r : Fin (m + 1)) :
    NormedSpace.projLayer p r (toLpCLM p (productBlockMatrix B) z) =
      ∑ c : Fin (m + 1), toLpCLM p (B r c) (NormedSpace.projLayer p c z) := by
  ext a
  rw [NormedSpace.projLayer_apply_ofLp, toLpCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toLpCLM_apply, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, productBlockMatrix_apply, NormedSpace.projLayer_apply_ofLp]

/-- Block-matrix assembly `productBlockMatrix` is continuous. -/
theorem continuous_productBlockMatrix {m n : ℕ} :
    Continuous (productBlockMatrix :
      (Fin (m + 1) → Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) →
        Matrix (Fin (m + 1) × Fin n) (Fin (m + 1) × Fin n) ℝ) := by
  change Continuous (fun B rc₁ rc₂ ↦ productBlockMatrix B rc₁ rc₂)
  rw [continuous_pi_iff]
  intro ⟨r, a⟩
  rw [continuous_pi_iff]
  intro ⟨c, b⟩
  simp only [productBlockMatrix_apply]
  exact (continuous_apply b).comp ((continuous_apply a).comp
    ((continuous_apply c).comp (continuous_apply r)))

/-- Matrix representation of a continuous linear endomorphism on `WithLp p (Fin n → ℝ)`. -/
noncomputable def clmToMatrix {n : ℕ} (p : ℝ≥0∞)
    (L : WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ (L (WithLp.toLp p (Pi.single b (1 : ℝ)))).ofLp a

/-- Entrywise evaluation of `clmToMatrix`. -/
theorem clmToMatrix_apply {n : ℕ} (p : ℝ≥0∞)
    (L : WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ)) (a b : Fin n) :
    clmToMatrix p L a b = (L (WithLp.toLp p (Pi.single b (1 : ℝ)))).ofLp a := by rfl

/-- Converting a continuous linear endomorphism to a matrix and back recovers the endomorphism. -/
@[simp] theorem toLpCLM_clmToMatrix {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ)) :
    toLpCLM p (clmToMatrix p L) = L := by
  ext x a
  have hx : x = ∑ b : Fin n, x.ofLp b • WithLp.toLp p (Pi.single b (1 : ℝ)) := by
    ext i
    simp [WithLp.ofLp_sum, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [toLpCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, map_sum,
    WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, clmToMatrix_apply, mul_comm]

/-- Converting a matrix to an $\ell^p$ continuous linear endomorphism and back recovers the
matrix. -/
@[simp] theorem clmToMatrix_toLpCLM {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    clmToMatrix p (toLpCLM p A) = A := by
  ext a b
  simp [clmToMatrix_apply, toLpCLM_apply, Matrix.mulVec_single]

/-- The matrix of the zero endomorphism is the zero matrix. -/
@[simp] theorem clmToMatrix_zero {n : ℕ} (p : ℝ≥0∞) :
    clmToMatrix p (0 : WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ)) = 0 := by
  ext a b; simp [clmToMatrix_apply]

/-- `clmToMatrix` preserves addition of continuous linear endomorphisms. -/
@[simp] theorem clmToMatrix_add {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L₁ L₂ : WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ)) :
    clmToMatrix p (L₁ + L₂) = clmToMatrix p L₁ + clmToMatrix p L₂ := by
  ext a b; simp [clmToMatrix_apply]

/-- `clmToMatrix` preserves scalar multiplication of continuous linear endomorphisms. -/
@[simp] theorem clmToMatrix_smul {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ)
    (L : WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ)) :
    clmToMatrix p (c • L) = c • clmToMatrix p L := by
  ext a b; simp [clmToMatrix_apply]

/-- The matrix representation map `clmToMatrix p` is continuous. -/
theorem continuous_clmToMatrix {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (clmToMatrix p :
      (WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ)) → Matrix (Fin n) (Fin n) ℝ) := by
  change Continuous (fun L a b ↦ clmToMatrix p L a b)
  rw [continuous_pi_iff]
  intro a
  rw [continuous_pi_iff]
  intro b
  have hcomp : (fun L : WithLp p (Fin n → ℝ) →L[ℝ] WithLp p (Fin n → ℝ) ↦
      clmToMatrix p L a b) =
      fun L ↦ (WithLp.ofLp
        (ContinuousLinearMap.apply ℝ (WithLp p (Fin n → ℝ))
          (WithLp.toLp p (Pi.single b (1 : ℝ))) L)) a := by
    ext L; simp [clmToMatrix_apply]
  rw [hcomp]
  exact (continuous_apply a).comp
    ((PiLp.continuous_ofLp (p := p) (β := fun _ : Fin n ↦ ℝ)).comp
      (ContinuousLinearMap.apply ℝ (WithLp p (Fin n → ℝ)) _).continuous)

end Matrix

namespace NormedSpace

/-- Concrete non-degenerate `Fin 2 × Fin 2` witness on $\ell^2$ exhibiting a block matrix family
with nonzero off-diagonal coupling and nonzero layer vectors satisfying the layerwise block-matrix
action identity, isometric layer embedding, and the matrix-operator round-trip identity. -/
theorem blockLp_finTwo_witness :
    ∃ (B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (z : WithLp 2 ((Fin 2 × Fin 2) → ℝ))
      (u : WithLp 2 (Fin 2 → ℝ)),
      u ≠ 0 ∧ B 0 1 ≠ 0 ∧
      ‖embedLayer (m := 1) 2 0 u‖ = ‖u‖ ∧
      ‖u‖ = 5 ∧
      projLayer 2 0 (Matrix.toLpCLM 2 (Matrix.productBlockMatrix B) z) =
        ∑ c : Fin 2, Matrix.toLpCLM 2 (B 0 c) (projLayer 2 c z) ∧
      (projLayer 2 0 (Matrix.toLpCLM 2 (Matrix.productBlockMatrix B) z)).ofLp 0 = 13 ∧
      Matrix.clmToMatrix 2 (Matrix.toLpCLM 2 (B 0 1)) = B 0 1 := by
  let B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![![!![1, 2; 0, 1], !![0, -1; 1, 0]],
      ![!![2, 0; 0, -1], !![1, 0; 3, 1]]]
  let u : WithLp 2 (Fin 2 → ℝ) := WithLp.toLp 2 ![3, 4]
  let v : WithLp 2 (Fin 2 → ℝ) := WithLp.toLp 2 ![1, -2]
  let z : WithLp 2 ((Fin 2 × Fin 2) → ℝ) := embedLayer 2 0 u + embedLayer 2 1 v
  refine ⟨B, z, u, ?_, ?_, norm_embedLayer 2 0 u, ?_,
    Matrix.projLayer_toLpCLM_productBlockMatrix 2 B z 0, ?_,
    Matrix.clmToMatrix_toLpCLM 2 (B 0 1)⟩
  · intro hu
    have h0 : u.ofLp 0 = 0 := by rw [hu]; rfl
    norm_num [u] at h0
  · intro hB
    have h01 : B 0 1 0 1 = 0 := by rw [hB]; rfl
    norm_num [B] at h01
  · rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [Matrix.projLayer_toLpCLM_productBlockMatrix]
    have hz0 : projLayer 2 0 z = u := by simp [z, map_add]
    have hz1 : projLayer 2 1 z = v := by simp [z, map_add]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two, hz0, hz1]
    simp only [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      B, u, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end NormedSpace
