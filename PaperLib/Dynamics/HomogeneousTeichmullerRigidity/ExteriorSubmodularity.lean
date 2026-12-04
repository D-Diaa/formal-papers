module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SpinOppenheim

import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Primitive Integer Submodules, Exterior Covolume Submodularity, and Plücker Finiteness

Under standard Lean axioms, linear-algebraic and lattice-geometric foundations for the
Dani–Margulis /
Kleinbock–Margulis quantitative non-divergence theorem:

1. **Exterior-power Gram geometry** on `EuclideanSpace ℝ (Fin n)`:
   - Gram determinant identity `‖ιMulti ℝ ℓ x‖ ^ 2 = (Matrix.gram ℝ x).det`.
   - Linear-combination scaling `‖ιMulti ℝ ℓ (A x)‖ = |det A| * ‖ιMulti ℝ ℓ x‖`.
   - Orthogonal splitting `‖ι(x ⊕ y)‖ = ‖ι(x)‖ * ‖ι(P ∘ y)‖` for `P = (span x)ᗮ.starProjection`.
   - Projection contraction `‖ι(W.starProjection ∘ z)‖ ≤ ‖ι(z)‖`, Fischer submultiplicativity
     `‖ι(y ⊕ z)‖ ≤ ‖ι(y)‖ * ‖ι(z)‖`, and Hadamard's inequality `‖ι(x)‖ ≤ ∏ i, ‖x i‖`.
2. **Primitive (saturated) integer submodules** of `Fin n → ℤ`:
   - Saturation `satSubmodule M`, rank preservation `finrank ℤ (satSubmodule M) = finrank ℤ M`,
     equivalence with `Dynamics.IsPrimitiveIntFrame`, basis extension for saturated inclusions
     `Δ₀ ≤ Δ`, and strict rank monotonicity.
3. **Exterior covolume `primCovol g Δ`**:
   - Basis independence, `primCovol_pos`, `primCovol_bot`, `primCovol_top`.
   - **Submodularity**: `primCovol g (Δ₁ ⊓ Δ₂) * primCovol g (satSubmodule (Δ₁ ⊔ Δ₂)) ≤
     primCovol g Δ₁ * primCovol g Δ₂`.
   - **Plücker injectivity and compact-interval finiteness**: only finitely many primitive
     submodules attain `primCovol (h t) Δ ≤ R` on a compact interval `[a, b]`.
   - **Polynomiality**: `(primCovol (h t) Δ) ^ 2` is a real polynomial of degree `≤ 2 * (n - 1) * d`
     whenever `IsPolynomialSLMap d h` and `finrank ℤ Δ ≤ n - 1`.

## Main declarations

- `Dynamics.IsPrimitiveSubmodule`, `Dynamics.satSubmodule`, `Dynamics.slFrameWedge`,
  `Dynamics.primCovol`.
- `Dynamics.primCovol_submodular`: submodularity of exterior covolumes.
- `Dynamics.finite_primitive_primCovol_le`: finiteness of primitive submodules with bounded
  covolume along a polynomial `SL(n, ℝ)` curve on `[a, b]`.
- `Dynamics.exists_poly_primCovol_sq`: polynomiality of `(primCovol (h t) Δ) ^ 2`.
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped Matrix MatrixGroups Polynomial RealInnerProductSpace

namespace Dynamics

/-! ### 1. Exterior-power Gram geometry on `EuclideanSpace ℝ (Fin n)` -/

section ExteriorGramGeometry

private lemma norm_ιMulti_sq_eq_det_gram {n ℓ : ℕ} (x : Fin ℓ → EuclideanSpace ℝ (Fin n)) :
    ‖exteriorPower.ιMulti ℝ ℓ x‖ ^ 2 = (Matrix.gram ℝ x).det := by
  rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self]

private lemma gram_linearCombination {n : ℕ} {ι : Type*} [Fintype ι]
    (v w : ι → EuclideanSpace ℝ (Fin n)) (A : Matrix ι ι ℝ)
    (hw : ∀ i, w i = ∑ j, A i j • v j) :
    Matrix.gram ℝ w = A * Matrix.gram ℝ v * Aᵀ := by
  ext i k
  simp only [Matrix.gram_apply, hw, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma norm_ιMulti_linearCombination {n ℓ : ℕ} (v w : Fin ℓ → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hw : ∀ i, w i = ∑ j, A i j • v j) :
    ‖exteriorPower.ιMulti ℝ ℓ w‖ = |A.det| * ‖exteriorPower.ιMulti ℝ ℓ v‖ := by
  have hsq : ‖exteriorPower.ιMulti ℝ ℓ w‖ ^ 2 = (|A.det| * ‖exteriorPower.ιMulti ℝ ℓ v‖) ^ 2 := by
    rw [norm_ιMulti_sq_eq_det_gram, gram_linearCombination v w A hw, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, ← norm_ιMulti_sq_eq_det_gram, mul_pow, sq_abs]
    ring
  have h1 : 0 ≤ ‖exteriorPower.ιMulti ℝ ℓ w‖ := norm_nonneg _
  have h2 : 0 ≤ |A.det| * ‖exteriorPower.ιMulti ℝ ℓ v‖ := by positivity
  nlinarith

private lemma norm_ιMulti_append_eq {n k r : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n))
    (y : Fin r → EuclideanSpace ℝ (Fin n)) :
    ‖exteriorPower.ιMulti ℝ (k + r) (Fin.append x y)‖ =
      ‖exteriorPower.ιMulti ℝ k x‖ *
        ‖exteriorPower.ιMulti ℝ r ((Submodule.span ℝ (range x))ᗮ.starProjection ∘ y)‖ := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (range x)
  let P := Uᗮ.starProjection
  let z₁ : Fin k ⊕ Fin r → EuclideanSpace ℝ (Fin n) := Sum.elim x y
  let z₂ : Fin k ⊕ Fin r → EuclideanSpace ℝ (Fin n) := Sum.elim x (P ∘ y)
  have happ : Fin.append x y = z₁ ∘ finSumFinEquiv.symm := by
    ext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s <;> simp [z₁]
  have hdet_eq : (Matrix.gram ℝ (Fin.append x y)).det = (Matrix.gram ℝ z₁).det := by
    rw [happ]
    have hsub : Matrix.gram ℝ (z₁ ∘ finSumFinEquiv.symm) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.gram ℝ z₁) := by
      ext i j; simp [Matrix.gram_apply, Matrix.reindex_apply]
    rw [hsub, Matrix.det_reindex_self]
  have hdecomp : ∀ j : Fin r, ∃ c : Fin k → ℝ, y j - P (y j) = ∑ i : Fin k, c i • x i := by
    intro j
    have hmem : y j - P (y j) ∈ U := by
      have hsum := U.starProjection_add_starProjection_orthogonal (y j)
      have heq : y j - P (y j) = U.starProjection (y j) := (eq_sub_of_add_eq hsum).symm
      rw [heq]; exact Submodule.starProjection_apply_mem U (y j)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    exact ⟨c, hc.symm⟩
  choose C hC using hdecomp
  let M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ := Matrix.fromBlocks 1 0 (Matrix.of C) 1
  have hM_det : M.det = 1 := by
    simp [M]
  have hz12 : ∀ a : Fin k ⊕ Fin r, z₁ a = ∑ b : Fin k ⊕ Fin r, M a b • z₂ b := by
    intro a
    rw [Fintype.sum_sum_type]
    cases a with
    | inl i =>
      simp [M, z₁, z₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    | inr j =>
      simp only [M, z₁, z₂, Sum.elim_inr, Function.comp_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Sum.elim_inl]
      rw [← hC j, sub_add_cancel]
  have hgram1 : (Matrix.gram ℝ z₁).det = (Matrix.gram ℝ z₂).det := by
    rw [gram_linearCombination z₂ z₁ M hz12, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hM_det, one_mul, mul_one]
  have hgram2 : Matrix.gram ℝ z₂ =
      Matrix.fromBlocks (Matrix.gram ℝ x) 0 0 (Matrix.gram ℝ (P ∘ y)) := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl i' => simp [z₂, Matrix.gram_apply, Matrix.fromBlocks_apply₁₁]
      | inr j =>
        simp only [z₂, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.gram_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hxU : x i ∈ U := Submodule.subset_span ⟨i, rfl⟩
        have hPU : P (y j) ∈ Uᗮ := Submodule.starProjection_apply_mem Uᗮ (y j)
        exact hPU (x i) hxU
    | inr j =>
      cases b with
      | inl i =>
        simp only [z₂, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.gram_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hxU : x i ∈ U := Submodule.subset_span ⟨i, rfl⟩
        have hPU : P (y j) ∈ Uᗮ := Submodule.starProjection_apply_mem Uᗮ (y j)
        rw [real_inner_comm]
        exact hPU (x i) hxU
      | inr j' => simp [z₂, Matrix.gram_apply, Matrix.fromBlocks_apply₂₂]
  have hsq : ‖exteriorPower.ιMulti ℝ (k + r) (Fin.append x y)‖ ^ 2 =
      (‖exteriorPower.ιMulti ℝ k x‖ * ‖exteriorPower.ιMulti ℝ r (P ∘ y)‖) ^ 2 := by
    rw [norm_ιMulti_sq_eq_det_gram, hdet_eq, hgram1, hgram2, Matrix.det_fromBlocks_zero₁₂,
      ← norm_ιMulti_sq_eq_det_gram, ← norm_ιMulti_sq_eq_det_gram, mul_pow]
  have h1 : 0 ≤ ‖exteriorPower.ιMulti ℝ (k + r) (Fin.append x y)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖exteriorPower.ιMulti ℝ k x‖ * ‖exteriorPower.ιMulti ℝ r (P ∘ y)‖ := by positivity
  nlinarith

private lemma norm_ιMulti_starProjection_le {n r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (z : Fin r → EuclideanSpace ℝ (Fin n)) :
    ‖exteriorPower.ιMulti ℝ r (W.starProjection ∘ z)‖ ≤ ‖exteriorPower.ιMulti ℝ r z‖ := by
  let bW := stdOrthonormalBasis ℝ W
  let bWp := stdOrthonormalBasis ℝ Wᗮ
  let m := Module.finrank ℝ W
  let p := Module.finrank ℝ Wᗮ
  let u : Fin (m + p) → EuclideanSpace ℝ (Fin n) :=
    Fin.append (fun i ↦ (bW i : EuclideanSpace ℝ (Fin n)))
      (fun j ↦ (bWp j : EuclideanSpace ℝ (Fin n)))
  have hu_on : Orthonormal ℝ u := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
      cases sa with
      | inl i =>
        simp only [u, finSumFinEquiv_apply_left, Fin.append_left]
        exact bW.orthonormal.1 i
      | inr j =>
        simp only [u, finSumFinEquiv_apply_right, Fin.append_right]
        exact bWp.orthonormal.1 j
    · obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
      cases sa with
      | inl ia =>
        cases sb with
        | inl ib =>
          simp only [u, finSumFinEquiv_apply_left, Fin.append_left]
          exact bW.orthonormal.2 fun h ↦ hab (by simp [h])
        | inr jb =>
          simp only [u, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
            Fin.append_right]
          exact (bWp jb).2 (bW ia : EuclideanSpace ℝ (Fin n)) (bW ia).2
      | inr ja =>
        cases sb with
        | inl ib =>
          simp only [u, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
            Fin.append_right]
          rw [real_inner_comm]
          exact (bWp ja).2 (bW ib : EuclideanSpace ℝ (Fin n)) (bW ib).2
        | inr jb =>
          simp only [u, finSumFinEquiv_apply_right, Fin.append_right]
          exact bWp.orthonormal.2 fun h ↦ hab (by simp [h])
  have hu_sp : (Submodule.span ℝ (range u))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hvW : v ∈ Wᗮ := by
      intro w hw
      have hw_sum := bW.sum_repr ⟨w, hw⟩
      have hw_eq : w = ∑ i : Fin m, (bW.repr ⟨w, hw⟩ i) • (bW i : EuclideanSpace ℝ (Fin n)) := by
        simpa using congrArg Subtype.val hw_sum.symm
      rw [hw_eq, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left]
      have hmem : (bW i : EuclideanSpace ℝ (Fin n)) ∈ Submodule.span ℝ (range u) :=
        Submodule.subset_span ⟨Fin.castAdd p i, by simp [u]⟩
      rw [hv _ hmem, mul_zero]
    have hvWp : v ∈ Wᗮᗮ := by
      intro w hw
      have hw_sum := bWp.sum_repr ⟨w, hw⟩
      have hw_eq : w = ∑ j : Fin p, (bWp.repr ⟨w, hw⟩ j) • (bWp j : EuclideanSpace ℝ (Fin n)) := by
        simpa using congrArg Subtype.val hw_sum.symm
      rw [hw_eq, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_left]
      have hmem : (bWp j : EuclideanSpace ℝ (Fin n)) ∈ Submodule.span ℝ (range u) :=
        Submodule.subset_span ⟨Fin.natAdd m j, by simp [u]⟩
      rw [hv _ hmem, mul_zero]
    exact inner_self_eq_zero.mp (hvWp v hvW)
  let b : OrthonormalBasis (Fin (m + p)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hu_on hu_sp
  have hb_proj : ∀ k : Fin (m + p), W.starProjection (b k) = b k ∨ W.starProjection (b k) = 0 := by
    intro k
    obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
    cases sk with
    | inl i =>
      left
      rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
      simp [u]
    | inr j =>
      right
      rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
      simpa [u] using W.starProjection_apply_eq_zero_iff.mpr (bWp j).2
  let B := b.exteriorPower r
  have hcoord_le : ∀ s : Set.powersetCard (Fin (m + p)) r,
      ‖B.repr (exteriorPower.ιMulti ℝ r (W.starProjection ∘ z)) s‖ ^ 2 ≤
        ‖B.repr (exteriorPower.ιMulti ℝ r z) s‖ ^ 2 := by
    intro s
    have hrepr (y : Fin r → EuclideanSpace ℝ (Fin n)) :
        B.repr (exteriorPower.ιMulti ℝ r y) s =
          (Matrix.of fun i j : Fin r ↦
            ⟪b (Set.powersetCard.ofFinEmbEquiv.symm s j), y i⟫).det := by
      rw [← B.coe_toBasis_repr_apply, OrthonormalBasis.toBasis_exteriorPower,
        exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
      refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
      simp [b.repr_apply_apply]
    rw [hrepr (W.starProjection ∘ z), hrepr z]
    by_cases hall : ∀ j : Fin r,
        W.starProjection (b (Set.powersetCard.ofFinEmbEquiv.symm s j)) =
          b (Set.powersetCard.ofFinEmbEquiv.symm s j)
    · have hmat : (Matrix.of fun i j : Fin r ↦
          ⟪b (Set.powersetCard.ofFinEmbEquiv.symm s j), (W.starProjection ∘ z) i⟫) =
          (Matrix.of fun i j : Fin r ↦
            ⟪b (Set.powersetCard.ofFinEmbEquiv.symm s j), z i⟫) := by
        ext i j
        simp only [Matrix.of_apply, Function.comp_apply,
          ← Submodule.inner_starProjection_left_eq_right, hall j]
      rw [hmat]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hj₀_zero : W.starProjection (b (Set.powersetCard.ofFinEmbEquiv.symm s j₀)) = 0 :=
        (hb_proj _).resolve_left hj₀
      have hdet0 : (Matrix.of fun i j : Fin r ↦
          ⟪b (Set.powersetCard.ofFinEmbEquiv.symm s j), (W.starProjection ∘ z) i⟫).det = 0 := by
        refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ ?_
        simp only [Matrix.of_apply, Function.comp_apply,
          ← Submodule.inner_starProjection_left_eq_right, hj₀_zero, inner_zero_left]
      rw [hdet0, norm_zero, sq, zero_mul]
      exact sq_nonneg _
  have hsq : ‖exteriorPower.ιMulti ℝ r (W.starProjection ∘ z)‖ ^ 2 ≤
      ‖exteriorPower.ιMulti ℝ r z‖ ^ 2 := by
    rw [← B.repr.norm_map, ← B.repr.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun s _ ↦ hcoord_le s
  have h1 : 0 ≤ ‖exteriorPower.ιMulti ℝ r (W.starProjection ∘ z)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖exteriorPower.ιMulti ℝ r z‖ := norm_nonneg _
  nlinarith

private lemma norm_ιMulti_append_le {n r₁ r₂ : ℕ} (y : Fin r₁ → EuclideanSpace ℝ (Fin n))
    (z : Fin r₂ → EuclideanSpace ℝ (Fin n)) :
    ‖exteriorPower.ιMulti ℝ (r₁ + r₂) (Fin.append y z)‖ ≤
      ‖exteriorPower.ιMulti ℝ r₁ y‖ * ‖exteriorPower.ιMulti ℝ r₂ z‖ := by
  rw [norm_ιMulti_append_eq]
  exact mul_le_mul_of_nonneg_left (norm_ιMulti_starProjection_le _ z) (norm_nonneg _)

private lemma norm_ιMulti_zero {n : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    ‖exteriorPower.ιMulti ℝ 0 x‖ = 1 := by
  have hsq : ‖exteriorPower.ιMulti ℝ 0 x‖ ^ 2 = 1 := by
    rw [norm_ιMulti_sq_eq_det_gram, Matrix.det_isEmpty]
  nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ 0 x)]

private lemma norm_ιMulti_one {n : ℕ} (x : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    ‖exteriorPower.ιMulti ℝ 1 x‖ = ‖x 0‖ := by
  have hsq : ‖exteriorPower.ιMulti ℝ 1 x‖ ^ 2 = ‖x 0‖ ^ 2 := by
    rw [norm_ιMulti_sq_eq_det_gram, Matrix.det_unique]
    simp [Matrix.gram_apply]
  nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ 1 x), norm_nonneg (x 0)]

private lemma norm_ιMulti_le_prod_norm {n : ℕ} :
    ∀ {ℓ : ℕ} (x : Fin ℓ → EuclideanSpace ℝ (Fin n)),
      ‖exteriorPower.ιMulti ℝ ℓ x‖ ≤ ∏ i : Fin ℓ, ‖x i‖
  | 0, x => by simp [norm_ιMulti_zero]
  | ℓ + 1, x => by
    let x' : Fin ℓ → EuclideanSpace ℝ (Fin n) := fun i ↦ x i.castSucc
    let y' : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ x (Fin.last ℓ)
    have hxeq : x = Fin.append x' y' := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [show Fin.last ℓ = Fin.natAdd ℓ 0 from rfl, Fin.append_right]; rfl
      · rw [show j.castSucc = Fin.castAdd 1 j from rfl, Fin.append_left]; rfl
    rw [hxeq]
    calc ‖exteriorPower.ιMulti ℝ (ℓ + 1) (Fin.append x' y')‖
        ≤ ‖exteriorPower.ιMulti ℝ ℓ x'‖ * ‖exteriorPower.ιMulti ℝ 1 y'‖ :=
          norm_ιMulti_append_le x' y'
      _ ≤ (∏ i : Fin ℓ, ‖x' i‖) * ‖x (Fin.last ℓ)‖ := by
          rw [norm_ιMulti_one]; exact mul_le_mul_of_nonneg_right (norm_ιMulti_le_prod_norm x')
            (norm_nonneg _)
      _ = ∏ i : Fin (ℓ + 1), ‖Fin.append x' y' i‖ := by
          rw [Fin.prod_univ_castSucc, ← hxeq]

end ExteriorGramGeometry

/-! ### 2. Primitive (saturated) integer submodules of `Fin n → ℤ` -/

section PrimitiveSubmodules

/-- A `ℤ`-submodule `Δ ≤ (Fin n → ℤ)` is **primitive (saturated)** if `k • z ∈ Δ` with `k ≠ 0`
implies `z ∈ Δ`. -/
def IsPrimitiveSubmodule {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) : Prop :=
  ∀ k : ℤ, k ≠ 0 → ∀ z : Fin n → ℤ, k • z ∈ Δ → z ∈ Δ

theorem isPrimitiveSubmodule_def {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) :
    IsPrimitiveSubmodule Δ = (∀ k : ℤ, k ≠ 0 → ∀ z : Fin n → ℤ, k • z ∈ Δ → z ∈ Δ) := by rfl

@[simp, grind =] theorem isPrimitiveSubmodule_iff {n : ℕ} {Δ : Submodule ℤ (Fin n → ℤ)} :
    IsPrimitiveSubmodule Δ ↔ ∀ k : ℤ, k ≠ 0 → ∀ z : Fin n → ℤ, k • z ∈ Δ → z ∈ Δ := Iff.rfl

/-- Saturation `{z | ∃ k ≠ 0, k • z ∈ M}` of a `ℤ`-submodule `M ≤ (Fin n → ℤ)`. -/
def satSubmodule {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) where
  carrier := {z : Fin n → ℤ | ∃ k : ℤ, k ≠ 0 ∧ k • z ∈ M}
  add_mem' := by
    rintro x y ⟨k₁, hk₁, h1⟩ ⟨k₂, hk₂, h2⟩
    refine ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, ?_⟩
    rw [smul_add, mul_smul, mul_smul]
    exact M.add_mem (by rw [smul_comm k₁ k₂]; exact M.smul_mem k₂ h1) (M.smul_mem k₁ h2)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨k, hk, hx⟩
    exact ⟨k, hk, by rw [smul_comm]; exact M.smul_mem c hx⟩

theorem satSubmodule_def {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    (satSubmodule M : Set (Fin n → ℤ)) = {z : Fin n → ℤ | ∃ k : ℤ, k ≠ 0 ∧ k • z ∈ M} := by rfl

@[simp, grind =] theorem mem_satSubmodule_iff {n : ℕ} {M : Submodule ℤ (Fin n → ℤ)}
    {z : Fin n → ℤ} : z ∈ satSubmodule M ↔ ∃ k : ℤ, k ≠ 0 ∧ k • z ∈ M := Iff.rfl

theorem le_satSubmodule {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) : M ≤ satSubmodule M :=
  fun _ hz ↦ ⟨1, one_ne_zero, by simpa using hz⟩

theorem isPrimitiveSubmodule_satSubmodule {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    IsPrimitiveSubmodule (satSubmodule M) := by
  rintro k hk z ⟨m, hm, hmz⟩
  exact ⟨m * k, mul_ne_zero hm hk, by rwa [mul_smul]⟩

theorem satSubmodule_le_iff {n : ℕ} {M Δ : Submodule ℤ (Fin n → ℤ)}
    (hΔ : IsPrimitiveSubmodule Δ) : satSubmodule M ≤ Δ ↔ M ≤ Δ :=
  ⟨(le_satSubmodule M).trans, fun hM _ ⟨k, hk, hkz⟩ ↦ hΔ k hk _ (hM hkz)⟩

theorem isPrimitiveSubmodule_bot (n : ℕ) : IsPrimitiveSubmodule (⊥ : Submodule ℤ (Fin n → ℤ)) := by
  intro k hk z hz
  rw [Submodule.mem_bot] at hz ⊢
  ext i
  exact (mul_eq_zero.mp (congrFun hz i)).resolve_left hk

theorem isPrimitiveSubmodule_top (n : ℕ) : IsPrimitiveSubmodule (⊤ : Submodule ℤ (Fin n → ℤ)) :=
  fun _ _ _ _ ↦ trivial

theorem isPrimitiveSubmodule_inf {n : ℕ} {Δ₁ Δ₂ : Submodule ℤ (Fin n → ℤ)}
    (h₁ : IsPrimitiveSubmodule Δ₁) (h₂ : IsPrimitiveSubmodule Δ₂) :
    IsPrimitiveSubmodule (Δ₁ ⊓ Δ₂) :=
  fun k hk z hz ↦ ⟨h₁ k hk z hz.1, h₂ k hk z hz.2⟩

private lemma submodule_finite_int {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) : Module.Finite ℤ Δ :=
  Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Δ)

private lemma submodule_free_int {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) : Module.Free ℤ Δ := by
  have _ := submodule_finite_int Δ
  have _ : IsTorsionFree ℤ Δ := inferInstance
  exact Module.free_of_finite_type_torsion_free'

/-- Canonical `ℤ`-basis of a submodule `Δ ≤ (Fin n → ℤ)`. -/
noncomputable def primBasis {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) :
    Fin (Module.finrank ℤ Δ) → (Fin n → ℤ) :=
  have _ := submodule_free_int Δ
  have _ := submodule_finite_int Δ
  fun j ↦ (Module.finBasis ℤ Δ j : Fin n → ℤ)

private lemma primBasis_mem {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ))
    (j : Fin (Module.finrank ℤ Δ)) : primBasis Δ j ∈ Δ := by
  have _ := submodule_free_int Δ
  have _ := submodule_finite_int Δ
  exact (Module.finBasis ℤ Δ j).2

theorem linearIndependent_primBasis {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) :
    LinearIndependent ℤ (primBasis Δ) := by
  have _ := submodule_free_int Δ
  have _ := submodule_finite_int Δ
  exact (Module.finBasis ℤ Δ).linearIndependent.map' Δ.subtype Δ.ker_subtype

theorem span_primBasis {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) :
    Submodule.span ℤ (range (primBasis Δ)) = Δ := by
  have _ := submodule_free_int Δ
  have _ := submodule_finite_int Δ
  have hrange : range (primBasis Δ) = Δ.subtype '' range (Module.finBasis ℤ Δ) := by
    ext x; simp [primBasis]
  rw [hrange, ← Submodule.map_span, (Module.finBasis ℤ Δ).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem finrank_le_of_intSubmodule {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) :
    Module.finrank ℤ Δ ≤ n := by
  have h := (linearIndependent_primBasis Δ).fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using h

theorem isPrimitiveIntFrame_iff_isPrimitiveSubmodule {n ℓ : ℕ} {v : Fin ℓ → (Fin n → ℤ)}
    (hv : LinearIndependent ℤ v) :
    IsPrimitiveIntFrame v ↔ IsPrimitiveSubmodule (Submodule.span ℤ (range v)) := by
  rw [isPrimitiveIntFrame_iff, isPrimitiveSubmodule_iff]
  constructor
  · rintro ⟨_, hsat⟩ k hk z hkz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hkz
    refine hsat z ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr
      ⟨fun j ↦ (c j : ℝ) / (k : ℝ), ?_⟩)
    ext i
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hci : ∑ j : Fin ℓ, (c j : ℝ) * (v j i : ℝ) = (k : ℝ) * (z i : ℝ) := by
      have := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin ℓ, (c j : ℝ) / (k : ℝ) * (v j i : ℝ)
        = (∑ j : Fin ℓ, (c j : ℝ) * (v j i : ℝ)) / (k : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (k : ℝ) * (z i : ℝ) / (k : ℝ) := by rw [hci]
      _ = (z i : ℝ) := mul_div_cancel_left₀ _ hkR
  · intro hprim
    refine ⟨hv, fun z hzR ↦ ?_⟩
    let vQ : Fin ℓ → (Fin n → ℚ) := fun j i ↦ (v j i : ℚ)
    let zQ : Fin n → ℚ := fun i ↦ (z i : ℚ)
    let SQ : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (range vQ)
    have hzQ : zQ ∈ SQ := by
      by_contra hnot
      obtain ⟨T, hST⟩ := SQ.exists_isCompl
      have hne : (T.projectionOnto SQ hST.symm) zQ ≠ 0 := fun h0 ↦
        hnot ((Submodule.projectionOnto_apply_eq_zero_iff hST.symm).mp h0)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n,
          ((T.projectionOnto SQ hST.symm) zQ : Fin n → ℚ) i₀ ≠ 0 := by
        by_contra! hall; exact hne (Subtype.ext (funext hall))
      let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
        (LinearMap.proj i₀).comp (T.subtype.comp (T.projectionOnto SQ hST.symm))
      have hφ_v (j : Fin ℓ) : φ (vQ j) = 0 := by
        have hvS : vQ j ∈ SQ := Submodule.subset_span ⟨j, rfl⟩
        simp [φ, Submodule.projectionOnto_apply_of_mem_right hST.symm hvS]
      have hφ_z : φ zQ ≠ 0 := hi₀
      let q : Fin n → ℚ := fun i ↦ φ (Pi.single i 1)
      have hφ_eq (x : Fin n → ℚ) : φ x = ∑ i : Fin n, q i * x i := by
        conv_lhs => rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℚ) by
          ext j; simp [Pi.single_apply]]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzR
      have hsumR : ∑ i : Fin n, (q i : ℝ) * (z i : ℝ) = 0 := by
        have hz_eq (i : Fin n) : (z i : ℝ) = ∑ j : Fin ℓ, c j * (v j i : ℝ) := by
          have := congrFun hc i
          simpa [Finset.sum_apply] using this.symm
        calc ∑ i : Fin n, (q i : ℝ) * (z i : ℝ)
            = ∑ i : Fin n, (q i : ℝ) * ∑ j : Fin ℓ, c j * (v j i : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i]
          _ = ∑ j : Fin ℓ, c j * ∑ i : Fin n, (q i : ℝ) * (v j i : ℝ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
              have h0 : ∑ i : Fin n, (q i : ℝ) * (v j i : ℝ) = 0 := by
                have hq0 : ∑ i : Fin n, q i * (v j i : ℚ) = 0 := by
                  rw [← hφ_eq (vQ j), hφ_v j]
                exact_mod_cast hq0
              rw [h0, mul_zero]
      have hsumQ : ∑ i : Fin n, q i * zQ i = 0 := by
        have : ((∑ i : Fin n, q i * zQ i : ℚ) : ℝ) = 0 := by simpa [zQ] using hsumR
        exact Rat.cast_eq_zero.mp this
      exact hφ_z (by rwa [hφ_eq])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hzQ
    let D : ℕ := ∏ j : Fin ℓ, (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (c j).pos
    let m : Fin ℓ → ℤ := fun j ↦ (c j).num * ((D / (c j).den : ℕ) : ℤ)
    have hm_cast (j : Fin ℓ) : (m j : ℚ) = (D : ℚ) * c j := by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k : Fin ℓ ↦ (c k).den) (Finset.mem_univ j)
      change (((c j).num * ((D / (c j).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * c j
      rw [show D / (c j).den = q by dsimp only [D]; rw [hq, Nat.mul_div_cancel_left _ (c j).pos],
        show (D : ℚ) = ((c j).den : ℚ) * (q : ℚ) by dsimp only [D]; rw [hq]; push_cast; rfl]
      push_cast; rw [← (c j).mul_den_eq_num]; ring
    have hDz : (D : ℤ) • z ∈ Submodule.span ℤ (range v) := by
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨m, ?_⟩
      ext i
      have hci : (D : ℚ) * ∑ j : Fin ℓ, c j * (v j i : ℚ) = (D : ℚ) * (z i : ℚ) := by
        simpa [Finset.sum_apply, vQ, zQ] using congrArg ((D : ℚ) * ·) (congrFun hc i)
      rw [Finset.mul_sum] at hci
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Int.cast_injective (α := ℚ) <| by
        push_cast
        exact (Finset.sum_congr rfl fun j _ ↦ by rw [hm_cast j, mul_assoc]).trans hci
    exact hprim (D : ℤ) (Int.natCast_ne_zero.mpr hD_pos.ne') z hDz

theorem exists_basis_extension_of_isPrimitive {n : ℕ} {Δ₀ Δ : Submodule ℤ (Fin n → ℤ)}
    (hle : Δ₀ ≤ Δ) (hprim : IsPrimitiveSubmodule Δ₀) :
    ∃ (r : ℕ) (a : Fin r → (Fin n → ℤ)),
      LinearIndependent ℤ (Fin.append (primBasis Δ₀) a) ∧
      Submodule.span ℤ (range (Fin.append (primBasis Δ₀) a)) = Δ ∧
      Module.finrank ℤ Δ = Module.finrank ℤ Δ₀ + r := by
  let K : Submodule ℤ Δ := Δ₀.comap Δ.subtype
  let Q := Δ ⧸ K
  have _ := submodule_finite_int Δ
  have _ : Module.Finite ℤ Q := Module.Finite.quotient ℤ K
  have _ : IsTorsionFree ℤ Q := by
    refine isTorsionFree_iff_smul_eq_zero.mpr fun {c x} hcx ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K x
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcx
      exact (Submodule.Quotient.mk_eq_zero K).mpr (hprim c hc y.1 hcx)
  have _ : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let r := Module.finrank ℤ Q
  let bQ := Module.finBasis ℤ Q
  have hlift : ∀ j : Fin r, ∃ y : Δ, Submodule.Quotient.mk y = bQ j :=
    fun j ↦ Submodule.Quotient.mk_surjective K (bQ j)
  choose aΔ haΔ using hlift
  let a : Fin r → (Fin n → ℤ) := fun j ↦ (aΔ j : Fin n → ℤ)
  have hli : LinearIndependent ℤ (Fin.append (primBasis Δ₀) a) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c₀ : Fin (Module.finrank ℤ Δ₀) → ℤ := fun i ↦ c (Fin.castAdd r i)
    let c₁ : Fin r → ℤ := fun j ↦ c (Fin.natAdd (Module.finrank ℤ Δ₀) j)
    have hsplit : ∑ i : Fin (Module.finrank ℤ Δ₀), c₀ i • primBasis Δ₀ i +
        ∑ j : Fin r, c₁ j • a j = 0 := by
      simpa [c₀, c₁, Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hc
    have hmemK : (∑ j : Fin r, c₁ j • aΔ j : Δ) ∈ K := by
      change ((∑ j : Fin r, c₁ j • aΔ j : Δ) : Fin n → ℤ) ∈ Δ₀
      have hval : ((∑ j : Fin r, c₁ j • aΔ j : Δ) : Fin n → ℤ) =
          -(∑ i : Fin (Module.finrank ℤ Δ₀), c₀ i • primBasis Δ₀ i) := by
        have : ∑ j : Fin r, c₁ j • a j =
            -(∑ i : Fin (Module.finrank ℤ Δ₀), c₀ i • primBasis Δ₀ i) :=
          eq_neg_of_add_eq_zero_right hsplit
        simpa [a] using this
      rw [hval]
      exact Δ₀.neg_mem (Δ₀.sum_mem fun i _ ↦ Δ₀.smul_mem _ (primBasis_mem Δ₀ i))
    have hq0 : ∑ j : Fin r, c₁ j • bQ j = 0 := by
      have hmk : K.mkQ (∑ j : Fin r, c₁ j • aΔ j) = 0 :=
        (Submodule.Quotient.mk_eq_zero K).mpr hmemK
      rw [map_sum] at hmk
      simpa [map_smul, haΔ] using hmk
    have hc₁ : ∀ j : Fin r, c₁ j = 0 :=
      (Fintype.linearIndependent_iff.mp bQ.linearIndependent) c₁ hq0
    have hsum0 : ∑ i : Fin (Module.finrank ℤ Δ₀), c₀ i • primBasis Δ₀ i = 0 := by
      simpa [hc₁] using hsplit
    have hc₀ : ∀ i : Fin (Module.finrank ℤ Δ₀), c₀ i = 0 :=
      (Fintype.linearIndependent_iff.mp (linearIndependent_primBasis Δ₀)) c₀ hsum0
    intro idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i => exact hc₀ i
    | inr j => exact hc₁ j
  have hspan : Submodule.span ℤ (range (Fin.append (primBasis Δ₀) a)) = Δ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
      cases s with
      | inl i =>
        simp only [finSumFinEquiv_apply_left, Fin.append_left]
        exact hle (primBasis_mem Δ₀ i)
      | inr j =>
        simp only [finSumFinEquiv_apply_right, Fin.append_right]
        exact (aΔ j).2
    · intro x hx
      let y : Δ := ⟨x, hx⟩
      have hrep := bQ.sum_repr (Submodule.Quotient.mk y)
      let c₁ : Fin r → ℤ := fun j ↦ bQ.repr (Submodule.Quotient.mk y) j
      have hdiff_mem : y - ∑ j : Fin r, c₁ j • aΔ j ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change K.mkQ (y - ∑ j : Fin r, c₁ j • aΔ j) = 0
        rw [map_sub, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, haΔ, c₁]
        rw [hrep, sub_self]
      have hdiff0 : (x - ∑ j : Fin r, c₁ j • a j) ∈ Submodule.span ℤ (range (primBasis Δ₀)) := by
        rw [span_primBasis]
        simpa [y, a, K] using hdiff_mem
      obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hdiff0
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨Fin.append c₀ c₁, ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hc₀, sub_add_cancel]
  have hfinrank : Module.finrank ℤ Δ = Module.finrank ℤ Δ₀ + r := by
    have _ := submodule_free_int Δ
    let bΔ : Module.Basis (Fin (Module.finrank ℤ Δ₀ + r)) ℤ Δ :=
      (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
    rw [Module.finrank_eq_card_basis bΔ, Fintype.card_fin]
  exact ⟨r, a, hli, hspan, hfinrank⟩

theorem finrank_lt_of_lt_isPrimitive {n : ℕ} {Δ₁ Δ₂ : Submodule ℤ (Fin n → ℤ)}
    (h12 : Δ₁ < Δ₂) (h₁ : IsPrimitiveSubmodule Δ₁) :
    Module.finrank ℤ Δ₁ < Module.finrank ℤ Δ₂ := by
  obtain ⟨r, a, _, hspan, hfr⟩ := exists_basis_extension_of_isPrimitive h12.le h₁
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr : r = 0 := by omega
    subst hr
    have heq : Δ₁ = Δ₂ := by
      rw [← span_primBasis Δ₁, ← hspan]
      congr 1; ext z; simp only [mem_range]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨Fin.castAdd 0 i, by rw [Fin.append_left]; exact hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨Fin.cast (add_zero _) i, ?_⟩
        have hcast : Fin.castAdd 0 (Fin.cast (add_zero _) i) = i := Fin.ext rfl
        rw [← hcast, Fin.append_left] at hi
        exact hi
    exact h12.ne heq
  omega

theorem finrank_eq_zero_iff_bot {n : ℕ} {Δ : Submodule ℤ (Fin n → ℤ)} :
    Module.finrank ℤ Δ = 0 ↔ Δ = ⊥ := by
  constructor
  · intro h0
    rw [← span_primBasis Δ, Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 (h0 ▸ i)
  · rintro rfl
    have _ := submodule_free_int (⊥ : Submodule ℤ (Fin n → ℤ))
    exact finrank_bot ℤ (Fin n → ℤ)

theorem finrank_eq_n_iff_top {n : ℕ} {Δ : Submodule ℤ (Fin n → ℤ)}
    (hΔ : IsPrimitiveSubmodule Δ) : Module.finrank ℤ Δ = n ↔ Δ = ⊤ := by
  constructor
  · intro hn
    by_contra hne
    have hlt : Δ < ⊤ := lt_of_le_of_ne le_top hne
    have := finrank_lt_of_lt_isPrimitive hlt hΔ
    have htop : Module.finrank ℤ (⊤ : Submodule ℤ (Fin n → ℤ)) = n := by
      rw [finrank_top, Module.finrank_fin_fun]
    omega
  · rintro rfl; rw [finrank_top, Module.finrank_fin_fun]

theorem finrank_satSubmodule {n : ℕ} (M : Submodule ℤ (Fin n → ℤ)) :
    Module.finrank ℤ (satSubmodule M) = Module.finrank ℤ M := by
  have _ := submodule_free_int M
  have _ := submodule_finite_int M
  have _ := submodule_free_int (satSubmodule M)
  have _ := submodule_finite_int (satSubmodule M)
  have hle1 : Module.finrank ℤ M ≤ Module.finrank ℤ (satSubmodule M) := by
    let f : Fin (Module.finrank ℤ M) → satSubmodule M :=
      fun j ↦ ⟨primBasis M j, le_satSubmodule M (primBasis_mem M j)⟩
    have hf : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact (Fintype.linearIndependent_iff.mp (linearIndependent_primBasis M)) c
        (by simpa [f] using congrArg Subtype.val hc)
    simpa using hf.fintype_card_le_finrank
  have hle2 : Module.finrank ℤ (satSubmodule M) ≤ Module.finrank ℤ M := by
    let s := Module.finrank ℤ (satSubmodule M)
    have hmul : ∀ j : Fin s, ∃ k : ℤ, k ≠ 0 ∧ k • primBasis (satSubmodule M) j ∈ M :=
      fun j ↦ mem_satSubmodule_iff.mp (primBasis_mem (satSubmodule M) j)
    choose k hk_ne hk_mem using hmul
    let K : ℤ := ∏ j : Fin s, k j
    have hK_ne : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hk_ne j
    have hK_mem (j : Fin s) : K • primBasis (satSubmodule M) j ∈ M := by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ j)
      rw [show K = q * k j by rw [mul_comm]; exact hq, mul_smul]
      exact M.smul_mem q (hk_mem j)
    let g : Fin s → M := fun j ↦ ⟨K • primBasis (satSubmodule M) j, hK_mem j⟩
    have hg : LinearIndependent ℤ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : K • ∑ j : Fin s, c j • primBasis (satSubmodule M) j = 0 := by
        rw [Finset.smul_sum]
        have hval := congrArg Subtype.val hc
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, g] at hval
        rw [← hval]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      have h0 : ∑ j : Fin s, c j • primBasis (satSubmodule M) j = 0 := by
        ext i; exact (mul_eq_zero.mp (congrFun hsum i)).resolve_left hK_ne
      exact (Fintype.linearIndependent_iff.mp (linearIndependent_primBasis (satSubmodule M))) c h0
    simpa [s] using hg.fintype_card_le_finrank
  exact le_antisymm hle2 hle1

end PrimitiveSubmodules

/-! ### 3. Exterior covolume, submodularity, Plücker finiteness, and polynomiality -/

section ExteriorCovolume

/-- Exterior wedge product of `g ∈ SL(n, ℝ)` on an integer frame `v : Fin ℓ → (Fin n → ℤ)`. -/
noncomputable def slFrameWedge {n ℓ : ℕ} (g : SL(n, ℝ)) (v : Fin ℓ → (Fin n → ℤ)) :
    ⋀[ℝ]^ℓ (EuclideanSpace ℝ (Fin n)) :=
  exteriorPower.ιMulti ℝ ℓ fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (v j i : ℝ))

theorem slFrameWedge_def {n ℓ : ℕ} (g : SL(n, ℝ)) (v : Fin ℓ → (Fin n → ℤ)) :
    slFrameWedge g v =
      exteriorPower.ιMulti ℝ ℓ fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (v j i : ℝ)) := by rfl

theorem norm_slFrameWedge_one {n : ℕ} (g : SL(n, ℝ)) (z : Fin n → ℤ) :
    ‖slFrameWedge g (fun _ : Fin 1 ↦ z)‖ =
      ‖WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ))‖ := by
  rw [slFrameWedge_def, norm_ιMulti_one]

/-- Exterior covolume `‖⋀^{rk Δ} g (v_Δ)‖` of `Δ ≤ (Fin n → ℤ)` under `g ∈ SL(n, ℝ)`. -/
noncomputable def primCovol {n : ℕ} (g : SL(n, ℝ)) (Δ : Submodule ℤ (Fin n → ℤ)) : ℝ :=
  ‖slFrameWedge g (primBasis Δ)‖

theorem primCovol_def {n : ℕ} (g : SL(n, ℝ)) (Δ : Submodule ℤ (Fin n → ℤ)) :
    primCovol g Δ = ‖slFrameWedge g (primBasis Δ)‖ := by rfl

private lemma det_int_ne_zero_of_linearIndependent {n ℓ : ℕ} {v w : Fin ℓ → (Fin n → ℤ)}
    (hw : LinearIndependent ℤ w) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ)
    (hAw : ∀ i, w i = ∑ j, A i j • v j) : A.det ≠ 0 := by
  intro hdet0
  let AQ : Matrix (Fin ℓ) (Fin ℓ) ℚ := (Int.castRingHom ℚ).mapMatrix A
  have hAQ_det : AQ.det = 0 := by
    rw [← RingHom.map_det (Int.castRingHom ℚ) A, hdet0, map_zero]
  have hAQ_T : AQᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAQ_T
  let D : ℕ := ∏ i : Fin ℓ, (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
  let m : Fin ℓ → ℤ := fun i ↦ (c i).num * ((D / (c i).den : ℕ) : ℤ)
  have hm_cast (i : Fin ℓ) : (m i : ℚ) = (D : ℚ) * c i := by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k : Fin ℓ ↦ (c k).den) (Finset.mem_univ i)
    change (((c i).num * ((D / (c i).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * c i
    rw [show D / (c i).den = q by dsimp only [D]; rw [hq, Nat.mul_div_cancel_left _ (c i).pos],
      show (D : ℚ) = ((c i).den : ℚ) * (q : ℚ) by dsimp only [D]; rw [hq]; push_cast; rfl]
    push_cast; rw [← (c i).mul_den_eq_num]; ring
  have hm_sum (j : Fin ℓ) : ∑ i : Fin ℓ, m i * A i j = 0 := by
    have hqj : (D : ℚ) * (AQᵀ.mulVec c j) = 0 := by rw [hc_mul]; simp
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, AQ, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum] at hqj
    exact Int.cast_eq_zero (α := ℚ).mp <| by
      push_cast; exact (Finset.sum_congr rfl fun i _ ↦ by rw [hm_cast i]; ring).trans hqj
  have hw_sum : ∑ i : Fin ℓ, m i • w i = 0 := by
    simp_rw [hAw, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show ∑ i : Fin ℓ, m i • A i j • v j = (∑ i : Fin ℓ, m i * A i j) • v j by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]]
    rw [hm_sum j, zero_smul]
  have hm0 := (Fintype.linearIndependent_iff.mp hw) m hw_sum
  apply hc_ne; ext i
  exact (mul_eq_zero.mp (by rw [← hm_cast i, hm0 i, Int.cast_zero])).resolve_left
    (Nat.cast_ne_zero.mpr hD_pos.ne')

private lemma slFrameWedge_linearCombination {n ℓ : ℕ} (g : SL(n, ℝ))
    (v w : Fin ℓ → (Fin n → ℤ)) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ)
    (hw : ∀ i, w i = ∑ j, A i j • v j) :
    ‖slFrameWedge g w‖ = |(A.det : ℝ)| * ‖slFrameWedge g v‖ := by
  let gv : Fin ℓ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (v j i : ℝ))
  let gw : Fin ℓ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (w j i : ℝ))
  let AR : Matrix (Fin ℓ) (Fin ℓ) ℝ := (Int.castRingHom ℝ).mapMatrix A
  have hgw : ∀ i, gw i = ∑ j, AR i j • gv j := fun i ↦ by
    ext r
    simp only [gw, gv, AR, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom, hw i, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hdet : AR.det = (A.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) A).symm
  simpa [slFrameWedge, gv, gw, hdet] using norm_ιMulti_linearCombination gv gw AR hgw

theorem norm_slFrameWedge_eq_primCovol {n ℓ : ℕ} (g : SL(n, ℝ))
    {v : Fin ℓ → (Fin n → ℤ)} (hv : LinearIndependent ℤ v) {Δ : Submodule ℤ (Fin n → ℤ)}
    (hspan : Submodule.span ℤ (range v) = Δ) :
    ‖slFrameWedge g v‖ = primCovol g Δ := by
  have _ := submodule_free_int Δ
  have _ := submodule_finite_int Δ
  have hℓ : Module.finrank ℤ Δ = ℓ := by
    let b : Module.Basis (Fin ℓ) ℤ Δ := (Module.Basis.span hv).map (LinearEquiv.ofEq _ _ hspan)
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let w : Fin ℓ → (Fin n → ℤ) := primBasis Δ ∘ finCongr hℓ.symm
  have hw_span : Submodule.span ℤ (range w) = Δ := by
    rw [show range w = range (primBasis Δ) from
      Function.Surjective.range_comp (finCongr hℓ.symm).surjective _, span_primBasis]
  have hv_in : ∀ i, v i ∈ Submodule.span ℤ (range w) := fun i ↦ by
    rw [hw_span, ← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  have hw_in : ∀ i, w i ∈ Submodule.span ℤ (range v) := fun i ↦ by
    rw [hspan, ← hw_span]; exact Submodule.subset_span ⟨i, rfl⟩
  choose A hA using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hv_in i)
  choose B hB using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hw_in i)
  have hAB : Matrix.of A * Matrix.of B = 1 := by
    ext i k
    have hv_eq : ∑ j : Fin ℓ, (Matrix.of A * Matrix.of B) i j • v j =
        ∑ j : Fin ℓ, (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) i j • v j := by
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      calc ∑ j : Fin ℓ, (Matrix.of A * Matrix.of B) i j • v j
          = ∑ m : Fin ℓ, A i m • ∑ j : Fin ℓ, B m j • v j := by
            simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum,
              smul_smul]
            exact Finset.sum_comm
        _ = ∑ m : Fin ℓ, A i m • w m := Finset.sum_congr rfl fun m _ ↦ by rw [hB m]
        _ = v i := hA i
    have hdiff : ∑ j : Fin ℓ,
        ((Matrix.of A * Matrix.of B) i j - (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) i j) • v j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hv_eq, sub_self]
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hv) _ hdiff k)
  have hdet_mul : (Matrix.of A).det * (Matrix.of B).det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have habs1 : |((Matrix.of A).det : ℝ)| = 1 := by
    have h1 : (Matrix.of A).det = 1 ∨ (Matrix.of A).det = -1 :=
      Int.eq_one_or_neg_one_of_mul_eq_one hdet_mul
    rcases h1 with h | h <;> simp [h]
  have hnorm_v : ‖slFrameWedge g v‖ = ‖slFrameWedge g w‖ := by
    rw [slFrameWedge_linearCombination g w v (Matrix.of A) (fun i ↦ (hA i).symm), habs1, one_mul]
  have hnorm_w : ‖slFrameWedge g w‖ = primCovol g Δ := by
    rw [primCovol_def]
    have hsq : ‖slFrameWedge g w‖ ^ 2 = ‖slFrameWedge g (primBasis Δ)‖ ^ 2 := by
      rw [slFrameWedge_def, slFrameWedge_def, norm_ιMulti_sq_eq_det_gram,
        norm_ιMulti_sq_eq_det_gram]
      have hre : Matrix.gram ℝ (fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (w j i : ℝ))) =
          Matrix.reindex (finCongr hℓ) (finCongr hℓ)
            (Matrix.gram ℝ (fun j ↦
              WithLp.toLp 2 (g.1.mulVec fun i ↦ (primBasis Δ j i : ℝ)))) := by
        ext i j; simp [w, Matrix.gram_apply, Matrix.reindex_apply]
      rw [hre, Matrix.det_reindex_self]
    nlinarith [norm_nonneg (slFrameWedge g w), norm_nonneg (slFrameWedge g (primBasis Δ))]
  exact hnorm_v.trans hnorm_w

theorem primCovol_le_of_same_finrank {n ℓ : ℕ} (g : SL(n, ℝ))
    {v : Fin ℓ → (Fin n → ℤ)} (hv : LinearIndependent ℤ v) {Δ : Submodule ℤ (Fin n → ℤ)}
    (hsub : Submodule.span ℤ (range v) ≤ Δ) (hℓ : Module.finrank ℤ Δ = ℓ) :
    primCovol g Δ ≤ ‖slFrameWedge g v‖ := by
  let w : Fin ℓ → (Fin n → ℤ) := primBasis Δ ∘ finCongr hℓ.symm
  have hw_span : Submodule.span ℤ (range w) = Δ := by
    rw [show range w = range (primBasis Δ) from
      Function.Surjective.range_comp (finCongr hℓ.symm).surjective _, span_primBasis]
  have hv_in : ∀ i, v i ∈ Submodule.span ℤ (range w) := fun i ↦ by
    rw [hw_span]; exact hsub (Submodule.subset_span ⟨i, rfl⟩)
  choose A hA using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hv_in i)
  have hdet_ne : (Matrix.of A).det ≠ 0 :=
    det_int_ne_zero_of_linearIndependent hv (Matrix.of A) fun i ↦ (hA i).symm
  have h1le : (1 : ℝ) ≤ |((Matrix.of A).det : ℝ)| := by
    have hint : (1 : ℤ) ≤ |(Matrix.of A).det| := Int.one_le_abs hdet_ne
    exact_mod_cast hint
  have hnorm_w : ‖slFrameWedge g w‖ = primCovol g Δ :=
    norm_slFrameWedge_eq_primCovol g
      ((linearIndependent_primBasis Δ).comp _ (finCongr hℓ.symm).injective) hw_span
  rw [slFrameWedge_linearCombination g w v (Matrix.of A) (fun i ↦ (hA i).symm), hnorm_w]
  exact le_mul_of_one_le_left (norm_nonneg _) h1le

theorem primCovol_pos {n : ℕ} (g : SL(n, ℝ)) (Δ : Submodule ℤ (Fin n → ℤ)) :
    0 < primCovol g Δ := by
  have h1 := one_le_norm_intFrameWedge (linearIndependent_primBasis Δ)
  have hgram0 :
      (Matrix.gram ℝ (fun j ↦ WithLp.toLp 2 (fun i : Fin n ↦ (primBasis Δ j i : ℝ)))).det ≠ 0 := by
    rw [← norm_ιMulti_sq_eq_det_gram, ← intFrameWedge_def]
    nlinarith
  have hli0 :
      LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (fun i : Fin n ↦ (primBasis Δ j i : ℝ))) :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mp hgram0
  let fg : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 (g.1.mulVec v.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hfg_inj : Function.Injective fg := fun x y hxy ↦ by
    have hmul : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ g⁻¹.1.mulVec v.ofLp) hxy
    dsimp only [fg, LinearMap.coe_mk, AddHom.coe_mk] at h'
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
      Matrix.one_mulVec] at h'
    exact WithLp.ofLp_injective 2 h'
  have hlig : LinearIndependent ℝ
      (fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i : Fin n ↦ (primBasis Δ j i : ℝ))) :=
    hli0.map' fg (LinearMap.ker_eq_bot.mpr hfg_inj)
  have hdetg : (Matrix.gram ℝ
      (fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i : Fin n ↦ (primBasis Δ j i : ℝ)))).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hlig
  rw [primCovol_def]
  have hne : ‖slFrameWedge g (primBasis Δ)‖ ≠ 0 := fun h0 ↦ hdetg <| by
    rw [← norm_ιMulti_sq_eq_det_gram, ← slFrameWedge_def, h0, zero_pow two_ne_zero]
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)

theorem primCovol_bot {n : ℕ} (g : SL(n, ℝ)) :
    primCovol g (⊥ : Submodule ℤ (Fin n → ℤ)) = 1 := by
  have hli : LinearIndependent ℤ (Fin.elim0 : Fin 0 → (Fin n → ℤ)) := linearIndependent_empty_type
  have hsp : Submodule.span ℤ (range (Fin.elim0 : Fin 0 → (Fin n → ℤ))) = ⊥ := by simp
  rw [← norm_slFrameWedge_eq_primCovol g hli hsp, slFrameWedge_def, norm_ιMulti_zero]

theorem primCovol_top {n : ℕ} (g : SL(n, ℝ)) :
    primCovol g (⊤ : Submodule ℤ (Fin n → ℤ)) = 1 := by
  let e : Fin n → (Fin n → ℤ) := Pi.basisFun ℤ (Fin n)
  have hli : LinearIndependent ℤ e := (Pi.basisFun ℤ (Fin n)).linearIndependent
  have hsp : Submodule.span ℤ (range e) = ⊤ := (Pi.basisFun ℤ (Fin n)).span_eq
  rw [← norm_slFrameWedge_eq_primCovol g hli hsp]
  have hsq : ‖slFrameWedge g e‖ ^ 2 = 1 := by
    rw [slFrameWedge_def, norm_ιMulti_sq_eq_det_gram]
    have hgram : Matrix.gram ℝ (fun j ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (e j i : ℝ))) =
        g.1ᵀ * g.1 := by
      ext j k
      simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Matrix.mulVec, e, Pi.basisFun_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Pi.single_apply, mul_comm]
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, g.2, one_mul]
  nlinarith [norm_nonneg (slFrameWedge g e)]

/-- **Submodularity of exterior covolumes** on primitive submodules of `ℤ^n`:
for any `g ∈ SL(n, ℝ)` and any two primitive submodules `Δ₁, Δ₂ ≤ ℤ^n`,
`primCovol g (Δ₁ ⊓ Δ₂) * primCovol g (satSubmodule (Δ₁ ⊔ Δ₂)) ≤ primCovol g Δ₁ * primCovol g Δ₂`. -/
theorem primCovol_submodular {n : ℕ} (g : SL(n, ℝ)) {Δ₁ Δ₂ : Submodule ℤ (Fin n → ℤ)}
    (h₁ : IsPrimitiveSubmodule Δ₁) (h₂ : IsPrimitiveSubmodule Δ₂) :
    primCovol g (Δ₁ ⊓ Δ₂) * primCovol g (satSubmodule (Δ₁ ⊔ Δ₂)) ≤
      primCovol g Δ₁ * primCovol g Δ₂ := by
  let Δ₀ := Δ₁ ⊓ Δ₂
  have h₀ : IsPrimitiveSubmodule Δ₀ := isPrimitiveSubmodule_inf h₁ h₂
  obtain ⟨r₁, a, hli₁, hsp₁, _⟩ := exists_basis_extension_of_isPrimitive inf_le_left h₀
  obtain ⟨r₂, b, hli₂, hsp₂, _⟩ := exists_basis_extension_of_isPrimitive inf_le_right h₀
  let k := Module.finrank ℤ Δ₀
  let u : Fin k → (Fin n → ℤ) := primBasis Δ₀
  let w : Fin (k + (r₁ + r₂)) → (Fin n → ℤ) := Fin.append u (Fin.append a b)
  have ha_mem (j : Fin r₁) : a j ∈ Δ₁ := by
    rw [← hsp₁]
    exact Submodule.subset_span ⟨Fin.natAdd k j, Fin.append_right u a j⟩
  have hb_mem (j : Fin r₂) : b j ∈ Δ₂ := by
    rw [← hsp₂]
    exact Submodule.subset_span ⟨Fin.natAdd k j, Fin.append_right u b j⟩
  have hw_li : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let cu : Fin k → ℤ := fun i ↦ c (Fin.castAdd (r₁ + r₂) i)
    let cab : Fin (r₁ + r₂) → ℤ := fun j ↦ c (Fin.natAdd k j)
    let ca : Fin r₁ → ℤ := fun j ↦ cab (Fin.castAdd r₂ j)
    let cb : Fin r₂ → ℤ := fun j ↦ cab (Fin.natAdd r₁ j)
    have hsplit : ∑ i : Fin k, cu i • u i +
        (∑ j : Fin r₁, ca j • a j + ∑ j : Fin r₂, cb j • b j) = 0 := by
      simpa [w, cu, cab, ca, cb, Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hc
    have hb_in_Δ₁ : ∑ j : Fin r₂, cb j • b j ∈ Δ₁ := by
      have heq : ∑ j : Fin r₂, cb j • b j =
          -(∑ i : Fin k, cu i • u i + ∑ j : Fin r₁, ca j • a j) := by
        have : (∑ i : Fin k, cu i • u i + ∑ j : Fin r₁, ca j • a j) +
            ∑ j : Fin r₂, cb j • b j = 0 := by rwa [add_assoc]
        exact eq_neg_of_add_eq_zero_right this
      rw [heq]
      refine Δ₁.neg_mem (Δ₁.add_mem ?_ ?_)
      · exact Δ₁.sum_mem fun i _ ↦ Δ₁.smul_mem _ (primBasis_mem Δ₀ i).1
      · exact Δ₁.sum_mem fun j _ ↦ Δ₁.smul_mem _ (ha_mem j)
    have hb_in_Δ₂ : ∑ j : Fin r₂, cb j • b j ∈ Δ₂ :=
      Δ₂.sum_mem fun j _ ↦ Δ₂.smul_mem _ (hb_mem j)
    have hb_in_Δ₀ : ∑ j : Fin r₂, cb j • b j ∈ Submodule.span ℤ (range u) := by
      rw [span_primBasis]; exact ⟨hb_in_Δ₁, hb_in_Δ₂⟩
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hb_in_Δ₀
    have h2 : ∑ idx : Fin (k + r₂), Fin.append (-d) cb idx • Fin.append u b idx = 0 := by
      rw [Fin.sum_univ_add]
      have hL : ∑ i : Fin k, Fin.append (-d) cb (Fin.castAdd r₂ i) •
          Fin.append u b (Fin.castAdd r₂ i) = -(∑ i : Fin k, d i • u i) := by
        simp only [Fin.append_left, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      have hR : ∑ j : Fin r₂, Fin.append (-d) cb (Fin.natAdd k j) •
          Fin.append u b (Fin.natAdd k j) = ∑ j : Fin r₂, cb j • b j := by
        simp only [Fin.append_right]
      rw [hL, hR, hd, neg_add_cancel]
    have hcb : ∀ j : Fin r₂, cb j = 0 := fun j ↦ by
      have h := (Fintype.linearIndependent_iff.mp hli₂) (Fin.append (-d) cb) h2 (Fin.natAdd k j)
      rwa [Fin.append_right] at h
    have h1 : ∑ idx : Fin (k + r₁), Fin.append cu ca idx • Fin.append u a idx = 0 := by
      rw [Fin.sum_univ_add]
      have hL : ∑ i : Fin k, Fin.append cu ca (Fin.castAdd r₁ i) •
          Fin.append u a (Fin.castAdd r₁ i) = ∑ i : Fin k, cu i • u i := by
        simp only [Fin.append_left]
      have hR : ∑ j : Fin r₁, Fin.append cu ca (Fin.natAdd k j) •
          Fin.append u a (Fin.natAdd k j) = ∑ j : Fin r₁, ca j • a j := by
        simp only [Fin.append_right]
      rw [hL, hR]
      simpa [hcb] using hsplit
    have hcu : ∀ i : Fin k, cu i = 0 := fun i ↦ by
      have h := (Fintype.linearIndependent_iff.mp hli₁) (Fin.append cu ca) h1 (Fin.castAdd r₁ i)
      rwa [Fin.append_left] at h
    have hca : ∀ j : Fin r₁, ca j = 0 := fun j ↦ by
      have h := (Fintype.linearIndependent_iff.mp hli₁) (Fin.append cu ca) h1 (Fin.natAdd k j)
      rwa [Fin.append_right] at h
    intro idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i => exact hcu i
    | inr s' =>
      obtain ⟨s'', rfl⟩ := finSumFinEquiv.surjective s'
      cases s'' with
      | inl j => exact hca j
      | inr j => exact hcb j
  have hw_span : Submodule.span ℤ (range w) = Δ₁ ⊔ Δ₂ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
      cases s with
      | inl i =>
        simp only [w, finSumFinEquiv_apply_left, Fin.append_left]
        exact Submodule.mem_sup_left (primBasis_mem Δ₀ i).1
      | inr s' =>
        obtain ⟨s'', rfl⟩ := finSumFinEquiv.surjective s'
        cases s'' with
        | inl j =>
          simp only [w, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.append_right,
            Fin.append_left]
          exact Submodule.mem_sup_left (ha_mem j)
        | inr j =>
          simp only [w, finSumFinEquiv_apply_right, Fin.append_right]
          exact Submodule.mem_sup_right (hb_mem j)
    · refine sup_le ?_ ?_
      · rw [← hsp₁, Submodule.span_le]
        rintro _ ⟨idx, rfl⟩
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
        cases s with
        | inl i =>
          refine Submodule.subset_span ⟨Fin.castAdd (r₁ + r₂) i, ?_⟩
          simp only [w, u, finSumFinEquiv_apply_left, Fin.append_left]; rfl
        | inr j =>
          refine Submodule.subset_span ⟨Fin.natAdd k (Fin.castAdd r₂ j), ?_⟩
          simp only [w, finSumFinEquiv_apply_right, Fin.append_right, Fin.append_left]
      · rw [← hsp₂, Submodule.span_le]
        rintro _ ⟨idx, rfl⟩
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
        cases s with
        | inl i =>
          refine Submodule.subset_span ⟨Fin.castAdd (r₁ + r₂) i, ?_⟩
          simp only [w, u, finSumFinEquiv_apply_left, Fin.append_left]; rfl
        | inr j =>
          refine Submodule.subset_span ⟨Fin.natAdd k (Fin.natAdd r₁ j), ?_⟩
          simp only [w, finSumFinEquiv_apply_right, Fin.append_right]
  have hfr_sat : Module.finrank ℤ (satSubmodule (Δ₁ ⊔ Δ₂)) = k + (r₁ + r₂) := by
    rw [finrank_satSubmodule]
    have _ := submodule_free_int (Δ₁ ⊔ Δ₂)
    let b12 : Module.Basis (Fin (k + (r₁ + r₂))) ℤ ↥(Δ₁ ⊔ Δ₂) :=
      (Module.Basis.span hw_li).map (LinearEquiv.ofEq _ _ hw_span)
    rw [Module.finrank_eq_card_basis b12, Fintype.card_fin]
  have hsat_le : primCovol g (satSubmodule (Δ₁ ⊔ Δ₂)) ≤ ‖slFrameWedge g w‖ :=
    primCovol_le_of_same_finrank g hw_li (hw_span ▸ le_satSubmodule (Δ₁ ⊔ Δ₂)) hfr_sat
  let gu : Fin k → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ WithLp.toLp 2 (g.1.mulVec fun m ↦ (u i m : ℝ))
  let ga : Fin r₁ → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ WithLp.toLp 2 (g.1.mulVec fun m ↦ (a i m : ℝ))
  let gb : Fin r₂ → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ WithLp.toLp 2 (g.1.mulVec fun m ↦ (b i m : ℝ))
  let P := (Submodule.span ℝ (range gu))ᗮ.starProjection
  have hgw_eq : (fun j ↦ WithLp.toLp 2 (g.1.mulVec fun m ↦ (w j m : ℝ))) =
      Fin.append gu (Fin.append ga gb) := by
    ext idx r
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i => simp [w, gu]
    | inr s' =>
      obtain ⟨s'', rfl⟩ := finSumFinEquiv.surjective s'
      cases s'' <;> simp [w, ga, gb]
  have hga_eq : (fun j ↦ WithLp.toLp 2 (g.1.mulVec fun m ↦ (Fin.append u a j m : ℝ))) =
      Fin.append gu ga := by
    ext idx r
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i => simp only [finSumFinEquiv_apply_left, Fin.append_left, gu]
    | inr j => simp only [finSumFinEquiv_apply_right, Fin.append_right, ga]
  have hgb_eq : (fun j ↦ WithLp.toLp 2 (g.1.mulVec fun m ↦ (Fin.append u b j m : ℝ))) =
      Fin.append gu gb := by
    ext idx r
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i => simp only [finSumFinEquiv_apply_left, Fin.append_left, gu]
    | inr j => simp only [finSumFinEquiv_apply_right, Fin.append_right, gb]
  have hP_app : P ∘ Fin.append ga gb = Fin.append (P ∘ ga) (P ∘ gb) := by
    ext idx r
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s <;> simp
  have h1_eq : primCovol g Δ₁ =
      ‖exteriorPower.ιMulti ℝ k gu‖ * ‖exteriorPower.ιMulti ℝ r₁ (P ∘ ga)‖ := by
    rw [← norm_slFrameWedge_eq_primCovol g hli₁ hsp₁, slFrameWedge_def, hga_eq,
      norm_ιMulti_append_eq]
  have h2_eq : primCovol g Δ₂ =
      ‖exteriorPower.ιMulti ℝ k gu‖ * ‖exteriorPower.ιMulti ℝ r₂ (P ∘ gb)‖ := by
    rw [← norm_slFrameWedge_eq_primCovol g hli₂ hsp₂, slFrameWedge_def, hgb_eq,
      norm_ιMulti_append_eq]
  have hw_eq : ‖slFrameWedge g w‖ =
      ‖exteriorPower.ιMulti ℝ k gu‖ *
        ‖exteriorPower.ιMulti ℝ (r₁ + r₂) (Fin.append (P ∘ ga) (P ∘ gb))‖ := by
    rw [slFrameWedge_def, hgw_eq, norm_ιMulti_append_eq, hP_app]
  have hfisch : ‖exteriorPower.ιMulti ℝ (r₁ + r₂) (Fin.append (P ∘ ga) (P ∘ gb))‖ ≤
      ‖exteriorPower.ιMulti ℝ r₁ (P ∘ ga)‖ * ‖exteriorPower.ιMulti ℝ r₂ (P ∘ gb)‖ :=
    norm_ιMulti_append_le (P ∘ ga) (P ∘ gb)
  have h0_eq : primCovol g Δ₀ = ‖exteriorPower.ιMulti ℝ k gu‖ := rfl
  calc primCovol g Δ₀ * primCovol g (satSubmodule (Δ₁ ⊔ Δ₂))
      ≤ primCovol g Δ₀ * ‖slFrameWedge g w‖ :=
        mul_le_mul_of_nonneg_left hsat_le (primCovol_pos g Δ₀).le
    _ = ‖exteriorPower.ιMulti ℝ k gu‖ *
          (‖exteriorPower.ιMulti ℝ k gu‖ *
            ‖exteriorPower.ιMulti ℝ (r₁ + r₂) (Fin.append (P ∘ ga) (P ∘ gb))‖) := by
        rw [h0_eq, hw_eq]
    _ ≤ ‖exteriorPower.ιMulti ℝ k gu‖ *
          (‖exteriorPower.ιMulti ℝ k gu‖ *
            (‖exteriorPower.ιMulti ℝ r₁ (P ∘ ga)‖ * ‖exteriorPower.ιMulti ℝ r₂ (P ∘ gb)‖)) := by
        gcongr
    _ = primCovol g Δ₁ * primCovol g Δ₂ := by rw [h1_eq, h2_eq]; ring

private lemma plucker_injective {n ℓ : ℕ} {Δ₁ Δ₂ : Submodule ℤ (Fin n → ℤ)}
    (h₁ : IsPrimitiveSubmodule Δ₁) (h₂ : IsPrimitiveSubmodule Δ₂)
    (hℓ₁ : Module.finrank ℤ Δ₁ = ℓ) (hℓ₂ : Module.finrank ℤ Δ₂ = ℓ)
    (heq : slFrameWedge (1 : SL(n, ℝ)) (primBasis Δ₁ ∘ finCongr hℓ₁.symm) =
      slFrameWedge (1 : SL(n, ℝ)) (primBasis Δ₂ ∘ finCongr hℓ₂.symm)) :
    Δ₁ = Δ₂ := by
  let v₁ : Fin ℓ → (Fin n → ℤ) := primBasis Δ₁ ∘ finCongr hℓ₁.symm
  let v₂ : Fin ℓ → (Fin n → ℤ) := primBasis Δ₂ ∘ finCongr hℓ₂.symm
  let e₁ : Fin ℓ → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun i ↦ (v₁ j i : ℝ)
  let e₂ : Fin ℓ → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun i ↦ (v₂ j i : ℝ)
  have hv₁_li : LinearIndependent ℤ v₁ :=
    (linearIndependent_primBasis Δ₁).comp _ (finCongr hℓ₁.symm).injective
  have hv₂_li : LinearIndependent ℤ v₂ :=
    (linearIndependent_primBasis Δ₂).comp _ (finCongr hℓ₂.symm).injective
  have hv₁_sp : Submodule.span ℤ (range v₁) = Δ₁ := by
    rw [show range v₁ = range (primBasis Δ₁) from
      Function.Surjective.range_comp (finCongr hℓ₁.symm).surjective _, span_primBasis]
  have hv₂_sp : Submodule.span ℤ (range v₂) = Δ₂ := by
    rw [show range v₂ = range (primBasis Δ₂) from
      Function.Surjective.range_comp (finCongr hℓ₂.symm).surjective _, span_primBasis]
  have heq' : exteriorPower.ιMulti ℝ ℓ e₁ = exteriorPower.ιMulti ℝ ℓ e₂ := by
    simpa [slFrameWedge, e₁, e₂, v₁, v₂] using heq
  have he₁_li : LinearIndependent ℝ e₁ := by
    have h1 := one_le_norm_intFrameWedge hv₁_li
    have hd : (Matrix.gram ℝ e₁).det ≠ 0 := by
      rw [← norm_ιMulti_sq_eq_det_gram, ← intFrameWedge_def]; nlinarith
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mp hd
  have he₂_li : LinearIndependent ℝ e₂ := by
    have h1 := one_le_norm_intFrameWedge hv₂_li
    have hd : (Matrix.gram ℝ e₂).det ≠ 0 := by
      rw [← norm_ιMulti_sq_eq_det_gram, ← intFrameWedge_def]; nlinarith
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mp hd
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (range e₁)
  let V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (range e₂)
  have hdim₁ : Module.finrank ℝ V₁ = ℓ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.span he₁_li), Fintype.card_fin]
  have hdim₂ : Module.finrank ℝ V₂ = ℓ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.span he₂_li), Fintype.card_fin]
  let b₁ := (stdOrthonormalBasis ℝ V₁).reindex (finCongr hdim₁)
  let u₁ : Fin ℓ → EuclideanSpace ℝ (Fin n) := fun j ↦ (b₁ j : EuclideanSpace ℝ (Fin n))
  have hu₁_on : Orthonormal ℝ u₁ := ⟨fun i ↦ b₁.orthonormal.1 i, fun i j hij ↦ b₁.orthonormal.2 hij⟩
  have hu₁_norm : ‖exteriorPower.ιMulti ℝ ℓ u₁‖ = 1 := by
    have hsq : ‖exteriorPower.ιMulti ℝ ℓ u₁‖ ^ 2 = 1 := by
      rw [norm_ιMulti_sq_eq_det_gram, Matrix.gram_eq_one_iff_orthonormal.mpr hu₁_on, Matrix.det_one]
    nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ ℓ u₁)]
  let P := V₂.starProjection
  have hP_e₂ : P ∘ e₂ = e₂ := funext fun j ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨j, rfl⟩)
  have hP_e₁ : exteriorPower.ιMulti ℝ ℓ (P ∘ e₁) = exteriorPower.ιMulti ℝ ℓ e₁ := by
    have hmap := congrArg (exteriorPower.map ℓ P.toLinearMap) heq'
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti] at hmap
    simpa [hP_e₂, heq'] using hmap
  have hu₁_in : ∀ i, u₁ i ∈ Submodule.span ℝ (range e₁) := fun i ↦ (b₁ i).2
  choose C hC using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hu₁_in i)
  have hP_u₁_norm : ‖exteriorPower.ιMulti ℝ ℓ (P ∘ u₁)‖ = 1 := by
    have hP_lin : ∀ i, (P ∘ u₁) i = ∑ j : Fin ℓ, C i j • (P ∘ e₁) j := fun i ↦ by
      simp only [Function.comp_apply, ← hC i, map_sum, map_smul]
    have hnorm_P := norm_ιMulti_linearCombination (P ∘ e₁) (P ∘ u₁) (Matrix.of C) hP_lin
    have hnorm_id := norm_ιMulti_linearCombination e₁ u₁ (Matrix.of C) (fun i ↦ (hC i).symm)
    rw [hP_e₁] at hnorm_P
    rw [hnorm_P, ← hnorm_id, hu₁_norm]
  have hprod_le : (1 : ℝ) ≤ ∏ i : Fin ℓ, ‖P (u₁ i)‖ := by
    rw [← hP_u₁_norm]; exact norm_ιMulti_le_prod_norm (P ∘ u₁)
  have hu₁_mem_V₂ : ∀ i : Fin ℓ, u₁ i ∈ V₂ := fun i ↦ by
    have hnorm_eq : ‖P (u₁ i)‖ = ‖u₁ i‖ := by
      have hle_i : ‖P (u₁ i)‖ ≤ 1 :=
        (Submodule.norm_starProjection_apply_le V₂ (u₁ i)).trans (hu₁_on.1 i).le
      have hge_i : 1 ≤ ‖P (u₁ i)‖ := by
        by_contra hlt
        push Not at hlt
        have hprod_lt : ∏ j : Fin ℓ, ‖P (u₁ j)‖ < 1 := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖P (u₁ j)‖) (Finset.mem_univ i)]
          have hrest : ∏ j ∈ Finset.univ.erase i, ‖P (u₁ j)‖ ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
              (Submodule.norm_starProjection_apply_le V₂ (u₁ j)).trans (hu₁_on.1 j).le
          have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, ‖P (u₁ j)‖ :=
            Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
          nlinarith [norm_nonneg (P (u₁ i))]
        linarith
      rw [hu₁_on.1 i]; exact le_antisymm hle_i hge_i
    exact (Submodule.mem_iff_norm_starProjection V₂ (u₁ i)).mpr hnorm_eq
  have hV₁_le_V₂ : V₁ ≤ V₂ := by
    intro x hx
    have hx_eq : x = ∑ i : Fin ℓ, (b₁.repr ⟨x, hx⟩ i) • u₁ i := by
      simpa [u₁] using congrArg Subtype.val (b₁.sum_repr ⟨x, hx⟩).symm
    rw [hx_eq]; exact V₂.sum_mem fun i _ ↦ V₂.smul_mem _ (hu₁_mem_V₂ i)
  have hV_eq : V₁ = V₂ := Submodule.eq_of_le_of_finrank_eq hV₁_le_V₂ (hdim₁.trans hdim₂.symm)
  have hspanR_eq : Submodule.span ℝ (range fun j : Fin ℓ ↦ fun i : Fin n ↦ (v₁ j i : ℝ)) =
      Submodule.span ℝ (range fun j : Fin ℓ ↦ fun i : Fin n ↦ (v₂ j i : ℝ)) := by
    let eLp := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
    have h1 : Submodule.span ℝ (range fun j : Fin ℓ ↦ fun i : Fin n ↦ (v₁ j i : ℝ)) =
        V₁.map eLp.toLinearMap := by rw [Submodule.map_span, ← range_comp]; rfl
    have h2 : Submodule.span ℝ (range fun j : Fin ℓ ↦ fun i : Fin n ↦ (v₂ j i : ℝ)) =
        V₂.map eLp.toLinearMap := by rw [Submodule.map_span, ← range_comp]; rfl
    rw [h1, h2, hV_eq]
  have hfr₁ := (isPrimitiveIntFrame_iff_isPrimitiveSubmodule hv₁_li).mpr (hv₁_sp ▸ h₁)
  have hfr₂ := (isPrimitiveIntFrame_iff_isPrimitiveSubmodule hv₂_li).mpr (hv₂_sp ▸ h₂)
  ext z
  rw [← hv₁_sp, ← hv₂_sp]
  have liftR {v : Fin ℓ → (Fin n → ℤ)} (hz : z ∈ Submodule.span ℤ (range v)) :
      (fun i : Fin n ↦ (z i : ℝ)) ∈
        Submodule.span ℝ (range fun j : Fin ℓ ↦ fun i : Fin n ↦ (v j i : ℝ)) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun j ↦ (c j : ℝ), ?_⟩
    ext i
    have := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact_mod_cast this
  exact ⟨fun hz ↦ (isPrimitiveIntFrame_iff.mp hfr₂).2 z (hspanR_eq ▸ liftR hz),
    fun hz ↦ (isPrimitiveIntFrame_iff.mp hfr₁).2 z (hspanR_eq.symm ▸ liftR hz)⟩

/-- Only finitely many primitive submodules of `ℤ^n` attain `primCovol (h t) Δ ≤ R` at some point
of a compact interval `[a, b]` along a polynomial `SL(n, ℝ)` map `h`. -/
theorem finite_primitive_primCovol_le {n d : ℕ} {h : ℝ → SL(n, ℝ)} (hh : IsPolynomialSLMap d h)
    (a b R : ℝ) :
    {Δ : Submodule ℤ (Fin n → ℤ) |
      IsPrimitiveSubmodule Δ ∧ ∃ t ∈ Icc a b, primCovol (h t) Δ ≤ R}.Finite := by
  have hcont_h : Continuous fun t : ℝ ↦ (h t).1 := continuous_matrix fun i j ↦ by
    obtain ⟨P, _, hP⟩ := isPolynomialSLMap_iff.mp hh i j
    simpa [← funext hP] using P.continuous
  have hinv_eq (g : SL(n, ℝ)) : g⁻¹.1 = g.1.adjugate := by
    have hmul : g.1 * g.1.adjugate = 1 := by rw [Matrix.mul_adjugate, g.2, one_smul]
    calc g⁻¹.1 = (g⁻¹.1 * g.1) * g.1.adjugate := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
      _ = g.1.adjugate := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hcont_inv : Continuous fun t : ℝ ↦ (h t)⁻¹.1 := by
    simp_rw [hinv_eq]
    exact continuous_matrix fun i j ↦ by
      rw [show (fun t ↦ (h t).1.adjugate i j) = fun t ↦
          (h t).1.updateRow j (Pi.single i 1) |>.det from funext fun t ↦ by
        rw [Matrix.adjugate_apply]]
      refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply_apply r c).comp hcont_h
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ i j : Fin n, |(h t)⁻¹.1 i j| ≤ M := by
    have hcont_sum : Continuous fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, |(h t)⁻¹.1 i j| :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((continuous_apply_apply i j).comp hcont_inv).abs
    obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hcont_sum.continuousOn)
    refine ⟨max 0 M, le_max_left _ _, fun t ht i j ↦ ?_⟩
    have hle1 : |(h t)⁻¹.1 i j| ≤ ∑ i' : Fin n, ∑ j' : Fin n, |(h t)⁻¹.1 i' j'| := by
      have hj : |(h t)⁻¹.1 i j| ≤ ∑ j' : Fin n, |(h t)⁻¹.1 i j'| :=
        Finset.single_le_sum (f := fun j' ↦ |(h t)⁻¹.1 i j'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      exact hj.trans (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, |(h t)⁻¹.1 i' j'|)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    exact (hle1.trans (hM ⟨t, ht, rfl⟩)).trans (le_max_right _ _)
  obtain ⟨M, hM_nn, hM_bd⟩ := hM_exists
  have hsub_union :
      {Δ : Submodule ℤ (Fin n → ℤ) |
        IsPrimitiveSubmodule Δ ∧ ∃ t ∈ Icc a b, primCovol (h t) Δ ≤ R} ⊆
      ⋃ ℓ ∈ Finset.range (n + 1),
        {Δ : Submodule ℤ (Fin n → ℤ) |
          IsPrimitiveSubmodule Δ ∧ Module.finrank ℤ Δ = ℓ ∧
            ∃ t ∈ Icc a b, primCovol (h t) Δ ≤ R} := by
    intro Δ ⟨hprim, ht⟩
    exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_le_of_intSubmodule Δ)))
      ⟨hprim, rfl, ht⟩
  refine ((Finset.range (n + 1)).finite_toSet.biUnion fun ℓ _ ↦ ?_).subset hsub_union
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower ℓ
  let K : ℝ := max 0 R * (Fintype.card (Set.powersetCard (Fin n) ℓ) : ℝ) *
    (Real.sqrt n * M) ^ ℓ
  have hK_nn : 0 ≤ K := by positivity
  let bound : ℤ := Int.ceil K
  let box : Finset (Set.powersetCard (Fin n) ℓ → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-bound) bound
  let coordOf (Δ : Submodule ℤ (Fin n → ℤ)) : Set.powersetCard (Fin n) ℓ → ℤ :=
    if hℓ : Module.finrank ℤ Δ = ℓ then
      fun s ↦ (Matrix.of fun i j : Fin ℓ ↦
        (primBasis Δ ∘ finCongr hℓ.symm) i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det
    else 0
  have hcoord_repr (Δ : Submodule ℤ (Fin n → ℤ)) (hℓ : Module.finrank ℤ Δ = ℓ)
      (s : Set.powersetCard (Fin n) ℓ) :
      b.repr (slFrameWedge (1 : SL(n, ℝ)) (primBasis Δ ∘ finCongr hℓ.symm)) s =
        (coordOf Δ s : ℝ) := by
    simp only [coordOf, hℓ, ↓reduceDIte]
    rw [← b.coe_toBasis_repr_apply, OrthonormalBasis.toBasis_exteriorPower, slFrameWedge_def,
      exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    let Mℤ : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of fun i j ↦
      (primBasis Δ ∘ finCongr hℓ.symm) i (Set.powersetCard.ofFinEmbEquiv.symm s j)
    have hmat : (Matrix.of fun i j : Fin ℓ ↦
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord
          (Set.powersetCard.ofFinEmbEquiv.symm s j)
          (WithLp.toLp 2 ((1 : SL(n, ℝ)).1.mulVec fun k ↦
            ((primBasis Δ ∘ finCongr hℓ.symm) i k : ℝ)))) =
        (Int.castRingHom ℝ).mapMatrix Mℤ := by
      ext i j; simp [Mℤ, EuclideanSpace.basisFun_repr]
    rw [hmat, ← RingHom.map_det (Int.castRingHom ℝ) Mℤ]; rfl
  refine Set.Finite.of_finite_image (f := coordOf) (box.finite_toSet.subset ?_) ?_
  · rintro _ ⟨Δ, ⟨_, hℓ, t, ht, hcov⟩, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro s
    rw [Finset.mem_Icc]
    let v : Fin ℓ → (Fin n → ℤ) := primBasis Δ ∘ finCongr hℓ.symm
    let finv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun x ↦ WithLp.toLp 2 ((h t)⁻¹.1.mulVec x.ofLp)
        map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }
    have hmap_eq : exteriorPower.map ℓ finv (slFrameWedge (h t) v) =
        slFrameWedge (1 : SL(n, ℝ)) v := by
      rw [slFrameWedge_def, slFrameWedge_def, exteriorPower.map_apply_ιMulti]
      congr 1; ext j i
      have hmul : (h t)⁻¹.1 * (h t).1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      change ((h t)⁻¹.1.mulVec ((h t).1.mulVec fun k ↦ (v j k : ℝ))) i =
        ((1 : SL(n, ℝ)).1.mulVec fun k ↦ (v j k : ℝ)) i
      rw [Matrix.mulVec_mulVec, hmul, Matrix.SpecialLinearGroup.coe_one]
    have hnorm_v : ‖slFrameWedge (h t) v‖ = primCovol (h t) Δ :=
      norm_slFrameWedge_eq_primCovol (h t)
        ((linearIndependent_primBasis Δ).comp _ (finCongr hℓ.symm).injective)
        (by rw [show range v = range (primBasis Δ) from
          Function.Surjective.range_comp (finCongr hℓ.symm).surjective _, span_primBasis])
    have hnorm_b (s' : Set.powersetCard (Fin n) ℓ) :
        ‖exteriorPower.map ℓ finv (b s')‖ ≤ (Real.sqrt n * M) ^ ℓ := by
      let idx := Set.powersetCard.ofFinEmbEquiv.symm s'
      let eB := EuclideanSpace.basisFun (Fin n) ℝ
      have hbs' : b s' = exteriorPower.ιMulti ℝ ℓ (fun j ↦ eB (idx j)) := by
        rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
          exteriorPower.coe_basis, exteriorPower.ιMulti_family]; rfl
      rw [hbs', exteriorPower.map_apply_ιMulti]
      refine (norm_ιMulti_le_prod_norm _).trans ?_
      calc ∏ j : Fin ℓ, ‖finv (eB (idx j))‖
          ≤ ∏ _j : Fin ℓ, (Real.sqrt n * M) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
            have hcol : ‖finv (eB (idx j))‖ ^ 2 ≤ (Real.sqrt n * M) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              have hentry (i : Fin n) : ‖(finv (eB (idx j))).ofLp i‖ ^ 2 ≤ M ^ 2 := by
                have hval : (finv (eB (idx j))).ofLp i = (h t)⁻¹.1 i (idx j) := by
                  simp [finv, eB, EuclideanSpace.basisFun_apply]
                rw [hval, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hM_bd t ht i (idx j)) 2
              calc ∑ i : Fin n, ‖(finv (eB (idx j))).ofLp i‖ ^ 2
                  ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ hentry i
                _ = (n : ℝ) * M ^ 2 := by simp
                _ = (Real.sqrt n * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
            nlinarith [norm_nonneg (finv (eB (idx j))), mul_nonneg (Real.sqrt_nonneg n) hM_nn]
        _ = (Real.sqrt n * M) ^ ℓ := by simp
    have hnorm_1 : ‖slFrameWedge (1 : SL(n, ℝ)) v‖ ≤ K := by
      rw [← hmap_eq, ← b.sum_repr (slFrameWedge (h t) v), map_sum]
      simp_rw [map_smul]
      calc ‖∑ s' : Set.powersetCard (Fin n) ℓ,
            b.repr (slFrameWedge (h t) v) s' • exteriorPower.map ℓ finv (b s')‖
          ≤ ∑ s' : Set.powersetCard (Fin n) ℓ,
            ‖b.repr (slFrameWedge (h t) v) s' • exteriorPower.map ℓ finv (b s')‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _s' : Set.powersetCard (Fin n) ℓ, max 0 R * (Real.sqrt n * M) ^ ℓ := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hc_le : |b.repr (slFrameWedge (h t) v) s'| ≤ max 0 R := by
              have hle1 : |b.repr (slFrameWedge (h t) v) s'| ≤
                  ‖b.repr (slFrameWedge (h t) v)‖ := by
                simpa [Real.norm_eq_abs] using
                  PiLp.norm_apply_le (b.repr (slFrameWedge (h t) v)) s'
              rw [b.repr.norm_map, hnorm_v] at hle1
              exact hle1.trans (hcov.trans (le_max_right 0 R))
            exact mul_le_mul hc_le (hnorm_b s') (norm_nonneg _) (le_max_left 0 R)
        _ = K := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [K]; ring
    have hcoord_abs : |(coordOf Δ s : ℝ)| ≤ K := by
      rw [← hcoord_repr Δ hℓ s]
      calc |b.repr (slFrameWedge (1 : SL(n, ℝ)) v) s|
          ≤ ‖b.repr (slFrameWedge (1 : SL(n, ℝ)) v)‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (b.repr (slFrameWedge (1 : SL(n, ℝ)) v)) s
        _ = ‖slFrameWedge (1 : SL(n, ℝ)) v‖ := b.repr.norm_map _
        _ ≤ K := hnorm_1
    have hceil : (coordOf Δ s : ℝ) ≤ (bound : ℝ) ∧ -(bound : ℝ) ≤ (coordOf Δ s : ℝ) := by
      have hK_le : K ≤ (bound : ℝ) := Int.le_ceil K
      rw [abs_le] at hcoord_abs
      exact ⟨hcoord_abs.2.trans hK_le, (neg_le_neg hK_le).trans hcoord_abs.1⟩
    exact ⟨by exact_mod_cast hceil.2, by exact_mod_cast hceil.1⟩
  · intro Δ₁ hΔ₁ Δ₂ hΔ₂ heq
    refine plucker_injective hΔ₁.1 hΔ₂.1 hΔ₁.2.1 hΔ₂.2.1 ?_
    apply b.repr.injective
    ext s
    rw [hcoord_repr Δ₁ hΔ₁.2.1 s, hcoord_repr Δ₂ hΔ₂.2.1 s, heq]

private lemma natDegree_det_le_of_entry_le {ℓ k : ℕ} (G : Matrix (Fin ℓ) (Fin ℓ) ℝ[X])
    (hG : ∀ i j, (G i j).natDegree ≤ k) : G.det.natDegree ≤ ℓ * k := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin ℓ, G (σ i) i).natDegree ≤
      (∏ i : Fin ℓ, G (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1, one_smul]
    · rw [hm1, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin ℓ, (G (σ i) i).natDegree
      ≤ ∑ _i : Fin ℓ, k := Finset.sum_le_sum fun i _ ↦ hG (σ i) i
    _ = ℓ * k := by simp

private lemma eval_det_poly_matrix {ℓ : ℕ} (G : Matrix (Fin ℓ) (Fin ℓ) ℝ[X]) (t : ℝ) :
    G.det.eval t = (G.map (Polynomial.eval t)).det := by
  simpa [RingHom.mapMatrix_apply] using RingHom.map_det (Polynomial.evalRingHom t) G

/-- For a polynomial `SL(n, ℝ)` map `h` of degree `≤ d` and any submodule `Δ ≤ ℤ^n` of rank
`≤ n - 1`, `(primCovol (h t) Δ) ^ 2` is a real polynomial of degree at most `2 * (n - 1) * d`. -/
theorem exists_poly_primCovol_sq {n d : ℕ} {h : ℝ → SL(n, ℝ)} (hh : IsPolynomialSLMap d h)
    {Δ : Submodule ℤ (Fin n → ℤ)} (hℓ : Module.finrank ℤ Δ ≤ n - 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 2 * (n - 1) * d ∧ ∀ t : ℝ, (primCovol (h t) Δ) ^ 2 = Q.eval t := by
  let ℓ := Module.finrank ℤ Δ
  let v := primBasis Δ
  choose Pmat hPdeg hPeval using isPolynomialSLMap_iff.mp hh
  let hvPoly : Fin ℓ → Fin n → ℝ[X] := fun j r ↦
    ∑ m : Fin n, Polynomial.C (v j m : ℝ) * Pmat r m
  have hvPoly_deg (j : Fin ℓ) (r : Fin n) : (hvPoly j r).natDegree ≤ d := by
    dsimp only [hvPoly]
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun m _ ↦ ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hPdeg r m)
  have hvPoly_eval (j : Fin ℓ) (r : Fin n) (t : ℝ) :
      (hvPoly j r).eval t = (h t).1.mulVec (fun m ↦ (v j m : ℝ)) r := by
    simp only [hvPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      hPeval, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  let GPoly : Matrix (Fin ℓ) (Fin ℓ) ℝ[X] :=
    Matrix.of fun i j ↦ ∑ r : Fin n, hvPoly i r * hvPoly j r
  have hGPoly_deg (i j : Fin ℓ) : (GPoly i j).natDegree ≤ 2 * d := by
    dsimp only [GPoly, Matrix.of_apply]
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun r _ ↦ ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := hvPoly_deg i r
    have h2 := hvPoly_deg j r
    omega
  have hQ_deg : GPoly.det.natDegree ≤ 2 * (n - 1) * d := by
    calc GPoly.det.natDegree ≤ ℓ * (2 * d) := natDegree_det_le_of_entry_le GPoly hGPoly_deg
      _ ≤ (n - 1) * (2 * d) := Nat.mul_le_mul_right _ hℓ
      _ = 2 * (n - 1) * d := by ring
  refine ⟨GPoly.det, hQ_deg, fun t ↦ ?_⟩
  rw [primCovol_def, slFrameWedge_def, norm_ιMulti_sq_eq_det_gram, eval_det_poly_matrix]
  have hmat :
      Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 ((h t).1.mulVec fun k ↦ (v i k : ℝ))) =
        GPoly.map (Polynomial.eval t) := by
    ext i j
    simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.map_apply, GPoly, Matrix.of_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      hvPoly_eval]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  exact congrArg Matrix.det hmat

end ExteriorCovolume

end Dynamics
