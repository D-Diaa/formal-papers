module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LSum
import PaperLib.Analysis.InnerProductSpace.Parrott

/-!
# Vectorial Nehari Theorem via Iterative Parrott Extension

Proves the vectorial Nehari theorem on `lp (fun _ : ℤ ↦ E) 2` over an `RCLike` field `𝕜` via
iterative Parrott `2 × 2` block contraction extensions, under standard Lean axioms.

## Main definitions

* `PaperLib.BlockToeplitz.vecShift`, `PaperLib.BlockToeplitz.posEmbed`,
  `PaperLib.BlockToeplitz.negEmbed`, `PaperLib.BlockToeplitz.consLpEquiv`: bilateral shift,
  half-line embeddings, and head–tail isometric splitting on `ℓ²` sequence spaces.
* `PaperLib.BlockToeplitz.IsShiftInvariant`, `PaperLib.BlockToeplitz.toeplitzKernel`,
  `PaperLib.BlockToeplitz.IsCausalToeplitz`, `PaperLib.BlockToeplitz.IsStrictlyCausalToeplitz`:
  shift-invariant bounded operators, Toeplitz kernels, and causality conditions.
* `PaperLib.BlockToeplitz.hankelOp`, `PaperLib.BlockToeplitz.shiftedHankelOp`: vectorial Hankel
  and shifted Hankel operators.

## Main results

* `PaperLib.BlockToeplitz.adjoint_posEmbed_apply`,
  `PaperLib.BlockToeplitz.adjoint_negEmbed_apply`: coordinate formulas for half-line embedding
  adjoints.
* `PaperLib.BlockToeplitz.isShiftInvariant_iff_single`,
  `PaperLib.BlockToeplitz.isCausalToeplitz_iff_vanish`,
  `PaperLib.BlockToeplitz.isStrictlyCausalToeplitz_iff_vanish`: atomwise and time-domain
  vanishing characterizations of shift invariance and causality.
* `PaperLib.BlockToeplitz.hankelOp_single_apply`,
  `PaperLib.BlockToeplitz.norm_hankelOp_le_norm_sub_of_isCausal`,
  `PaperLib.BlockToeplitz.norm_shiftedHankelOp_le_norm_sub_of_isStrictlyCausal`: Hankel matrix
  entries and Nehari lower bounds for causal and strictly causal approximation.
* `PaperLib.BlockToeplitz.vecNehari_exists_causal_approximation`,
  `PaperLib.BlockToeplitz.vecNehari_exists_causal_approximation_eq`,
  `PaperLib.BlockToeplitz.vecNehari_exists_strictlyCausal_approximation`,
  `PaperLib.BlockToeplitz.vecNehari_exists_strictlyCausal_approximation_eq`: existence of optimal
  causal and strictly causal shift-invariant approximations attaining the Hankel operator norm.

## References

* Z. Nehari, *On Bounded Bilinear Forms*, Annals of Mathematics (1957), `doi:10.2307/1969670`.
* S. Parrott, *On a quotient norm and the Sz.-Nagy-Foiaş lifting theorem*, Journal of Functional
  Analysis (1978), `doi:10.1016/0022-1236(78)90060-5`.
* L. B. Page, *Bounded and Compact Vectorial Hankel Operators*, Transactions of the American
  Mathematical Society (1970), `doi:10.1090/s0002-9947-1970-0273449-3`.
* V. V. Peller, *Hankel Operators and Their Applications*, Springer, 2003,
  `doi:10.1007/978-0-387-21681-2`.

## Tags

Nehari theorem, Hankel operator, Toeplitz operator, Parrott lifting, shift-invariant operator
-/

public section

open scoped ENNReal InnerProductSpace InnerProduct

namespace PaperLib.BlockToeplitz

private lemma two_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma two_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma lp_norm_sq {α E : Type*} [NormedAddCommGroup E] (ξ : lp (fun _ : α ↦ E) 2) :
    ‖ξ‖ ^ 2 = ∑' i : α, ‖ξ i‖ ^ 2 := by
  simpa [two_eq, Real.rpow_two] using lp.norm_rpow_eq_tsum two_pos ξ

private lemma lp_norm_eq_of_tsum {α β E : Type*} [NormedAddCommGroup E]
    {ξ : lp (fun _ : α ↦ E) 2} {η : lp (fun _ : β ↦ E) 2}
    (h : ∑' i : α, ‖ξ i‖ ^ 2 = ∑' j : β, ‖η j‖ ^ 2) : ‖ξ‖ = ‖η‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg η)).mp <| by rw [lp_norm_sq ξ, lp_norm_sq η, h]

section NormHelpers
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
private lemma opNorm_isom_comp_le (U : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) :
    ‖U.toContinuousLinearMap ∘L T‖ ≤ ‖T‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
  simpa using mul_le_mul_of_nonneg_right U.norm_toContinuousLinearMap_le (norm_nonneg T)

private lemma opNorm_comp_isom_le (T : F →L[𝕜] G) (U : E →ₗᵢ[𝕜] F) :
    ‖T ∘L U.toContinuousLinearMap‖ ≤ ‖T‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
  simpa using mul_le_mul_of_nonneg_left U.norm_toContinuousLinearMap_le (norm_nonneg T)
end NormHelpers

private noncomputable def injEmbed {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ι : ℕ → ℤ) (inv : ℤ → ℕ) (p : ℤ → Prop)
    [DecidablePred p] (hinj : Function.Injective ι) (hmem : ∀ k, p k ↔ ∃ n, ι n = k)
    (hinv : ∀ n, inv (ι n) = n) : lp (fun _ : ℕ ↦ E) 2 →ₗᵢ[𝕜] lp (fun _ : ℤ ↦ E) 2 :=
  have spec (η : lp (fun _ : ℕ ↦ E) 2) : Memℓp (fun k : ℤ ↦ if p k then η (inv k) else 0) 2 ∧
      ∑' k : ℤ, ‖if p k then η (inv k) else 0‖ ^ 2 = ∑' n : ℕ, ‖η n‖ ^ 2 := by
    have hval n : (if p (ι n) then η (inv (ι n)) else 0) = η n := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hmem _).mpr ⟨n, rfl⟩) h, hinv]
    have h0 k (hk : k ∉ Set.range ι) : (if p k then η (inv k) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd ((hmem k).mp h) fun ⟨n, hn⟩ ↦ hk ⟨n, hn⟩
    refine ⟨memℓp_gen ((hinj.summable_iff (f := fun k ↦ ‖if p k then η (inv k) else 0‖ ^
        (2 : ℝ≥0∞).toReal) fun k hk ↦ by simp [h0 k hk]).mp
      (((lp.memℓp η).summable two_pos).congr fun n ↦ by simp [hval])), ?_⟩
    simpa [hval] using (hinj.tsum_eq (f := fun k : ℤ ↦ ‖if p k then η (inv k) else 0‖ ^ 2)
      fun k hk ↦ by_contra fun hnot ↦ hk (by simp [h0 k hnot])).symm
  { toFun := fun ξ ↦ ⟨fun k ↦ if p k then ξ (inv k) else 0, (spec ξ).1⟩
    map_add' := fun _ _ ↦ by ext; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun _ _ ↦ by
      ext; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
    norm_map' := fun ξ ↦ lp_norm_eq_of_tsum (spec ξ).2 }

private lemma consLp_memℓp {E : Type*} [NormedAddCommGroup E] (x : E) (ξ : lp (fun _ : ℕ ↦ E) 2) :
    Memℓp (fun n : ℕ ↦ Nat.casesOn (motive := fun _ ↦ E) n x fun k ↦ ξ k) 2 :=
  memℓp_gen <| (summable_nat_add_iff (f := fun n : ℕ ↦
    ‖Nat.casesOn (motive := fun _ ↦ E) n x fun k ↦ ξ k‖ ^ (2 : ℝ≥0∞).toReal) 1).mp <| by
    simpa using (lp.memℓp ξ).summable two_pos

/-! ### Bilateral shift and half-line `ℓ²` embeddings -/

section BilateralShift
variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Bilateral right shift on `lp (fun _ : ℤ ↦ E) 2`, `(vecShift 𝕜 E ξ) k = ξ (k - 1)`. -/
noncomputable def vecShift : lp (fun _ : ℤ ↦ E) 2 ≃ₗᵢ[𝕜] lp (fun _ : ℤ ↦ E) 2 where
  toFun ξ := ⟨fun k ↦ ξ (k - 1), memℓp_gen <|
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp ξ).summable two_pos)⟩
  invFun ξ := ⟨fun k ↦ ξ (k + 1), memℓp_gen <|
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp ξ).summable two_pos)⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' ξ := lp_norm_eq_of_tsum <| (Equiv.subRight (1 : ℤ)).tsum_eq (fun k ↦ ‖ξ k‖ ^ 2)

@[simp, grind =] theorem vecShift_apply (ξ : lp (fun _ : ℤ ↦ E) 2) (k : ℤ) :
    vecShift 𝕜 E ξ k = ξ (k - 1) := by rfl

@[simp, grind =] theorem vecShift_symm_apply (ξ : lp (fun _ : ℤ ↦ E) 2) (k : ℤ) :
    (vecShift 𝕜 E).symm ξ k = ξ (k + 1) := by rfl

/-- Action of `vecShift` on a basis vector `lp.single 2 k x`. -/
@[simp] theorem vecShift_single (k : ℤ) (x : E) :
    vecShift 𝕜 E (lp.single 2 k x) = lp.single 2 (k + 1) x := by
  ext; simp only [vecShift_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> first | rfl | omega

/-- Action of `(vecShift 𝕜 E).symm` on a basis vector `lp.single 2 k x`. -/
@[simp] theorem vecShift_symm_single (k : ℤ) (x : E) :
    (vecShift 𝕜 E).symm (lp.single 2 k x) = lp.single 2 (k - 1) x := by
  ext; simp only [vecShift_symm_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> first | rfl | omega

private lemma vecShift_clm (ξ : lp (fun _ : ℤ ↦ E) 2) :
    (vecShift 𝕜 E).toLinearIsometry.toContinuousLinearMap ξ = vecShift 𝕜 E ξ := rfl

private lemma vecShift_symm_clm (ξ : lp (fun _ : ℤ ↦ E) 2) :
    (vecShift 𝕜 E).symm.toLinearIsometry.toContinuousLinearMap ξ = (vecShift 𝕜 E).symm ξ := rfl

/-- Isometric embedding of `lp (fun _ : ℕ ↦ E) 2` into nonnegative coordinates `n ↦ (n : ℤ)`. -/
noncomputable def posEmbed : lp (fun _ : ℕ ↦ E) 2 →ₗᵢ[𝕜] lp (fun _ : ℤ ↦ E) 2 :=
  injEmbed Nat.cast Int.toNat (fun k ↦ 0 ≤ k) Nat.cast_injective
    (fun k ↦ ⟨fun h ↦ ⟨k.toNat, Int.toNat_of_nonneg h⟩, fun ⟨_, hn⟩ ↦ by omega⟩) (by simp)

theorem posEmbed_apply (ξ : lp (fun _ : ℕ ↦ E) 2) (k : ℤ) :
    posEmbed 𝕜 E ξ k = if 0 ≤ k then ξ k.toNat else 0 := by rfl

@[simp, grind =] theorem posEmbed_apply_nat (ξ : lp (fun _ : ℕ ↦ E) 2) (n : ℕ) :
    posEmbed 𝕜 E ξ (n : ℤ) = ξ n := by simp [posEmbed_apply]

@[simp] theorem posEmbed_apply_neg (ξ : lp (fun _ : ℕ ↦ E) 2) {k : ℤ} (hk : k < 0) :
    posEmbed 𝕜 E ξ k = 0 := by simp [posEmbed_apply, not_le.mpr hk]

/-- `posEmbed` sends `lp.single 2 n x` to `lp.single 2 (n : ℤ) x`. -/
@[simp] theorem posEmbed_single (n : ℕ) (x : E) :
    posEmbed 𝕜 E (lp.single 2 n x) = lp.single 2 (n : ℤ) x := by
  ext; simp only [posEmbed_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> first | rfl | omega

/-- Isometric embedding of `lp (fun _ : ℕ ↦ F) 2` into negative coordinates `n ↦ -(n + 1 : ℤ)`. -/
noncomputable def negEmbed : lp (fun _ : ℕ ↦ F) 2 →ₗᵢ[𝕜] lp (fun _ : ℤ ↦ F) 2 :=
  injEmbed (fun n : ℕ ↦ -(n + 1 : ℤ)) (fun k ↦ (-1 - k).toNat) (fun k ↦ k < 0)
    (fun _ _ h ↦ by dsimp only at h; omega)
    (fun k ↦ ⟨fun h ↦ ⟨(-1 - k).toNat, by omega⟩, fun ⟨_, hn⟩ ↦ by omega⟩) (fun _ ↦ by omega)

theorem negEmbed_apply (η : lp (fun _ : ℕ ↦ F) 2) (k : ℤ) :
    negEmbed 𝕜 F η k = if k < 0 then η (-1 - k).toNat else 0 := by rfl

@[simp, grind =] theorem negEmbed_apply_neg (η : lp (fun _ : ℕ ↦ F) 2) (n : ℕ) :
    negEmbed 𝕜 F η (-(n + 1 : ℤ)) = η n := by
  rw [negEmbed_apply, ite_eq_left_iff.mpr (by omega), show (-1 - -(n + 1 : ℤ)).toNat = n by omega]

@[simp] theorem negEmbed_apply_nonneg (η : lp (fun _ : ℕ ↦ F) 2) {k : ℤ} (hk : 0 ≤ k) :
    negEmbed 𝕜 F η k = 0 := by simp [negEmbed_apply, not_lt.mpr hk]

/-- `negEmbed` sends `lp.single 2 n y` to `lp.single 2 (-(n + 1 : ℤ)) y`. -/
@[simp] theorem negEmbed_single (n : ℕ) (y : F) :
    negEmbed 𝕜 F (lp.single 2 n y) = lp.single 2 (-(n + 1 : ℤ)) y := by
  ext; simp only [negEmbed_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> first | rfl | omega

/-- Head-tail linear isometric equivalence between `WithLp 2 (E × lp (fun _ : ℕ ↦ E) 2)` and
`lp (fun _ : ℕ ↦ E) 2`. -/
noncomputable def consLpEquiv :
    WithLp 2 (E × lp (fun _ : ℕ ↦ E) 2) ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ E) 2 where
  toFun p := ⟨fun n ↦ Nat.casesOn (motive := fun _ ↦ E) n p.fst fun k ↦ p.snd k,
    consLp_memℓp p.fst p.snd⟩
  invFun ξ := WithLp.toLp 2 (ξ 0, ⟨fun n ↦ ξ (n + 1), memℓp_gen <|
    (summable_nat_add_iff (f := fun n : ℕ ↦ ‖ξ n‖ ^ (2 : ℝ≥0∞).toReal) 1).mpr
      ((lp.memℓp ξ).summable two_pos)⟩)
  left_inv _ := WithLp.ofLp_injective 2 <| by ext <;> rfl
  right_inv _ := by ext n; cases n <;> rfl
  map_add' _ _ := by ext n; cases n <;> rfl
  map_smul' _ _ := by ext n; cases n <;> rfl
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [lp_norm_sq, WithLp.prod_norm_sq_eq_of_L2, lp_norm_sq]
    have hs : Summable fun n ↦ ‖Nat.casesOn (motive := fun _ ↦ E) n p.fst fun k ↦ p.snd k‖ ^ 2 :=
      by simpa [two_eq] using (consLp_memℓp p.fst p.snd).summable two_pos
    simpa using hs.tsum_eq_zero_add

theorem consLpEquiv_apply (p : WithLp 2 (E × lp (fun _ : ℕ ↦ E) 2)) (n : ℕ) :
    consLpEquiv 𝕜 E p n = Nat.casesOn (motive := fun _ ↦ E) n p.fst fun k ↦ p.snd k := by rfl

@[simp, grind =] theorem consLpEquiv_apply_zero (p : WithLp 2 (E × lp (fun _ : ℕ ↦ E) 2)) :
    consLpEquiv 𝕜 E p 0 = p.fst := by rfl

@[simp, grind =] theorem consLpEquiv_apply_succ (p : WithLp 2 (E × lp (fun _ : ℕ ↦ E) 2))
    (n : ℕ) : consLpEquiv 𝕜 E p (n + 1) = p.snd n := by rfl

@[simp, grind =] theorem consLpEquiv_symm_fst (ξ : lp (fun _ : ℕ ↦ E) 2) :
    ((consLpEquiv 𝕜 E).symm ξ).fst = ξ 0 := by rfl

@[simp, grind =] theorem consLpEquiv_symm_snd_apply (ξ : lp (fun _ : ℕ ↦ E) 2) (n : ℕ) :
    ((consLpEquiv 𝕜 E).symm ξ).snd n = ξ (n + 1) := by rfl

/-- `consLpEquiv` maps `(x, 0)` to `lp.single 2 0 x`. -/
@[simp] theorem consLpEquiv_single_zero (x : E) :
    consLpEquiv 𝕜 E (WithLp.toLp 2 (x, (0 : lp (fun _ : ℕ ↦ E) 2))) = lp.single 2 0 x := by
  ext n; cases n <;> simp

/-- `consLpEquiv` maps `(0, lp.single 2 n x)` to `lp.single 2 (n + 1) x`. -/
@[simp] theorem consLpEquiv_single_succ (n : ℕ) (x : E) :
    consLpEquiv 𝕜 E (WithLp.toLp 2 ((0 : E), lp.single 2 n x)) = lp.single 2 (n + 1) x := by
  ext m; cases m with | zero => simp | succ k =>
    simp only [consLpEquiv_apply_succ, WithLp.toLp_snd, lp.single_apply, Pi.single_apply]
    split_ifs <;> first | rfl | omega

/-- `(consLpEquiv 𝕜 E).symm` maps `lp.single 2 0 x` to `(x, 0)`. -/
@[simp] theorem consLpEquiv_symm_single_zero (x : E) : (consLpEquiv 𝕜 E).symm (lp.single 2 0 x) =
    WithLp.toLp 2 (x, (0 : lp (fun _ : ℕ ↦ E) 2)) := by
  rw [← consLpEquiv_single_zero 𝕜 E x, LinearIsometryEquiv.symm_apply_apply]

/-- `(consLpEquiv 𝕜 E).symm` maps `lp.single 2 (n + 1) x` to `(0, lp.single 2 n x)`. -/
@[simp] theorem consLpEquiv_symm_single_succ (n : ℕ) (x : E) : (consLpEquiv 𝕜 E).symm
    (lp.single 2 (n + 1) x) = WithLp.toLp 2 ((0 : E), lp.single 2 n x) := by
  rw [← consLpEquiv_single_succ 𝕜 E n x, LinearIsometryEquiv.symm_apply_apply]
end BilateralShift

section EmbedAdjoints
variable (𝕜 : Type*) [RCLike 𝕜]

private lemma adjoint_embed_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (U : lp (fun _ : ℕ ↦ E) 2 →ₗᵢ[𝕜] lp (fun _ : ℤ ↦ E) 2) (n : ℕ) (k : ℤ)
    (hU : ∀ x : E, U (lp.single 2 n x) = lp.single 2 k x) (ξ : lp (fun _ : ℤ ↦ E) 2) :
    U.toContinuousLinearMap.adjoint ξ n = ξ k := by
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [← lp.inner_single_right (G := fun _ : ℕ ↦ E) n x _, ContinuousLinearMap.adjoint_inner_left,
    LinearIsometry.coe_toContinuousLinearMap, hU]
  exact lp.inner_single_right (G := fun _ : ℤ ↦ E) k x ξ

/-- Adjoint of `posEmbed` restricts a sequence to nonnegative coordinates `n ↦ ξ (n : ℤ)`. -/
@[simp, grind =] theorem adjoint_posEmbed_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (ξ : lp (fun _ : ℤ ↦ E) 2) (n : ℕ) :
    (posEmbed 𝕜 E).toContinuousLinearMap.adjoint ξ n = ξ (n : ℤ) :=
  adjoint_embed_apply 𝕜 (posEmbed 𝕜 E) n n (posEmbed_single 𝕜 E n) ξ

/-- Adjoint of `negEmbed` extracts reversed negative coordinates `n ↦ η (-(n + 1 : ℤ))`. -/
@[simp, grind =] theorem adjoint_negEmbed_apply (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [CompleteSpace F] (η : lp (fun _ : ℤ ↦ F) 2) (n : ℕ) :
    (negEmbed 𝕜 F).toContinuousLinearMap.adjoint η n = η (-(n + 1 : ℤ)) :=
  adjoint_embed_apply 𝕜 (negEmbed 𝕜 F) n (-(n + 1 : ℤ)) (negEmbed_single 𝕜 F n) η
end EmbedAdjoints

/-! ### Shift-invariant and causal block Toeplitz operators -/

section ShiftInvariant
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Bounded shift-invariant operator intertwining the bilateral shifts on `E` and `F`. -/
def IsShiftInvariant (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) : Prop :=
  T ∘L (vecShift 𝕜 E).toLinearIsometry.toContinuousLinearMap =
    (vecShift 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L T

theorem isShiftInvariant_def (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    IsShiftInvariant T = (T ∘L (vecShift 𝕜 E).toLinearIsometry.toContinuousLinearMap =
      (vecShift 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L T) := by rfl

theorem isShiftInvariant_iff (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    IsShiftInvariant T ↔ T ∘L (vecShift 𝕜 E).toLinearIsometry.toContinuousLinearMap =
      (vecShift 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L T := Iff.rfl

/-- The zero operator is shift-invariant. -/
theorem isShiftInvariant_zero :
    IsShiftInvariant (0 : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) := by
  simp [isShiftInvariant_def]

/-- Sums of shift-invariant operators are shift-invariant. -/
theorem IsShiftInvariant.add {S T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) (hT : IsShiftInvariant T) : IsShiftInvariant (S + T) := by
  rw [isShiftInvariant_iff, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hS, hT]

/-- Differences of shift-invariant operators are shift-invariant. -/
theorem IsShiftInvariant.sub {S T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) (hT : IsShiftInvariant T) : IsShiftInvariant (S - T) := by
  rw [isShiftInvariant_iff, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hS, hT]

/-- Postcomposing a shift-invariant operator with `vecShift` preserves shift-invariance. -/
theorem IsShiftInvariant.comp_vecShift {T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hT : IsShiftInvariant T) : IsShiftInvariant
      ((vecShift 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L T) := by
  rw [isShiftInvariant_iff, ContinuousLinearMap.comp_assoc, hT]

/-- Postcomposing with `(vecShift 𝕜 F).symm` preserves shift-invariance. -/
theorem IsShiftInvariant.comp_vecShift_symm {T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hT : IsShiftInvariant T) : IsShiftInvariant
      ((vecShift 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L T) := by
  rw [isShiftInvariant_iff, ContinuousLinearMap.comp_assoc, hT]; ext
  simp [vecShift_clm, vecShift_symm_clm]

/-- A shift-invariant operator intertwines the inverse bilateral shifts `(vecShift _ _).symm`. -/
theorem IsShiftInvariant.intertwine_symm {T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hT : IsShiftInvariant T) : T ∘L (vecShift 𝕜 E).symm.toLinearIsometry.toContinuousLinearMap =
      (vecShift 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L T := by
  ext ξ i; simpa [vecShift_clm, vecShift_symm_clm] using (congrArg (fun η : lp (fun _ : ℤ ↦ F) 2
    ↦ η (i + 1)) <| DFunLike.congr_fun hT ((vecShift 𝕜 E).symm ξ)).symm

/-- The `k`-th Toeplitz kernel `E →L[𝕜] F`, `toeplitzKernel T k x = T (lp.single 2 0 x) k`. -/
noncomputable def toeplitzKernel (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2)
    (k : ℤ) : E →L[𝕜] F :=
  lp.evalCLM 𝕜 (fun _ : ℤ ↦ F) 2 k ∘L T ∘L lp.singleContinuousLinearMap 𝕜 (fun _ : ℤ ↦ E) 2 0

theorem toeplitzKernel_def (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) (k : ℤ) :
    toeplitzKernel T k = lp.evalCLM 𝕜 (fun _ : ℤ ↦ F) 2 k ∘L T ∘L
      lp.singleContinuousLinearMap 𝕜 (fun _ : ℤ ↦ E) 2 0 := by rfl

@[simp, grind =] theorem toeplitzKernel_apply
    (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) (k : ℤ) (x : E) :
    toeplitzKernel T k x = T (lp.single 2 0 x) k := by rfl

/-- Postcomposing with `vecShift` shifts Toeplitz kernel indices by `-1`. -/
theorem toeplitzKernel_comp_vecShift (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2)
    (k : ℤ) : toeplitzKernel ((vecShift 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L T) k =
      toeplitzKernel T (k - 1) := by ext; simp [vecShift_clm]

/-- Postcomposing with `(vecShift 𝕜 F).symm` shifts Toeplitz kernel indices by `+1`. -/
theorem toeplitzKernel_comp_vecShift_symm (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2)
    (k : ℤ) : toeplitzKernel ((vecShift 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L T) k =
      toeplitzKernel T (k + 1) := by ext; simp [vecShift_symm_clm]

/-- Matrix-entry action `T (lp.single 2 j x) i = toeplitzKernel T (i - j) x`. -/
theorem isShiftInvariant_single {T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hT : IsShiftInvariant T) (j i : ℤ) (x : E) :
    T (lp.single 2 j x) i = toeplitzKernel T (i - j) x := by
  induction j using Int.induction_on generalizing i with
  | zero => simp
  | succ k ih =>
    rw [← vecShift_single 𝕜 E (k : ℤ) x, ← vecShift_clm, ← ContinuousLinearMap.comp_apply,
      DFunLike.congr_fun hT, ContinuousLinearMap.comp_apply, vecShift_clm, vecShift_apply,
      ih (i - 1), show i - 1 - (k : ℤ) = i - (k + 1) by omega]
  | pred k ih =>
    rw [← vecShift_symm_single 𝕜 E (-k : ℤ) x, ← vecShift_symm_clm,
      ← ContinuousLinearMap.comp_apply, DFunLike.congr_fun hT.intertwine_symm,
      ContinuousLinearMap.comp_apply, vecShift_symm_clm, vecShift_symm_apply, ih (i + 1),
      show i + 1 - (-k : ℤ) = i - (-k - 1) by omega]

/-- A bounded operator is shift-invariant iff it acts via its Toeplitz kernel on atoms. -/
theorem isShiftInvariant_iff_single (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    IsShiftInvariant T ↔
      ∀ j i : ℤ, ∀ x : E, T (lp.single 2 j x) i = toeplitzKernel T (i - j) x := by
  refine ⟨isShiftInvariant_single, fun h ↦ ?_⟩; rw [isShiftInvariant_iff]
  refine lp.ext_continuousLinearMap (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top fun j ↦ ?_; ext x i
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, vecShift_clm,
    vecShift_single, vecShift_apply]
  rw [h (j + 1) i x, h j (i - 1) x, show i - (j + 1) = i - 1 - j by omega]

/-- A shift-invariant operator `T` is causal if `toeplitzKernel T k = 0` for all `k < 0`. -/
def IsCausalToeplitz (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) : Prop :=
  ∀ k : ℤ, k < 0 → toeplitzKernel T k = 0

theorem isCausalToeplitz_def (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    IsCausalToeplitz T = (∀ k : ℤ, k < 0 → toeplitzKernel T k = 0) := by rfl

/-- A shift-invariant operator `T` is strictly causal if `toeplitzKernel T k = 0` for `k ≤ 0`. -/
def IsStrictlyCausalToeplitz (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) : Prop :=
  ∀ k : ℤ, k ≤ 0 → toeplitzKernel T k = 0

theorem isStrictlyCausalToeplitz_def (T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    IsStrictlyCausalToeplitz T = (∀ k : ℤ, k ≤ 0 → toeplitzKernel T k = 0) := by rfl

private lemma toeplitz_vanish_iff {T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hT : IsShiftInvariant T) (r : ℤ → ℤ → Prop) (hdiff : ∀ j t : ℤ, r j t ↔ r 0 (t - j)) :
    (∀ k : ℤ, r 0 k → toeplitzKernel T k = 0) ↔
      ∀ (t : ℤ) (w : lp (fun _ : ℤ ↦ E) 2), (∀ i, ¬ r i t → w i = 0) → T w t = 0 := by
  refine ⟨fun hC t w hw ↦ ?_, fun hv k hk ↦ ?_⟩
  · let φ := lp.evalCLM 𝕜 (fun _ : ℤ ↦ F) 2 t ∘L T
    have hsum := (lp.hasSum_single (E := fun _ : ℤ ↦ E) (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top w).map
      φ φ.continuous
    have hzero : (⇑φ ∘ fun j : ℤ ↦ lp.single 2 j (w j)) = 0 := by
      ext j; change T (lp.single 2 j (w j)) t = 0; rw [isShiftInvariant_single hT j t (w j)]
      by_cases hj : r j t
      · rw [hC (t - j) ((hdiff j t).mp hj), zero_apply]
      · rw [hw j hj, map_zero]
    rw [hzero] at hsum; exact hsum.unique hasSum_zero
  · ext x; refine hv k (lp.single 2 0 x) fun i hi ↦ ?_; rw [lp.single_apply]
    exact Pi.single_eq_of_ne (fun h0 ↦ hi (by subst h0; rw [hdiff, sub_zero]; exact hk)) _

/-- Shift-invariant `T` is causal iff `T w t = 0` whenever `w` vanishes on `i ≤ t`. -/
theorem isCausalToeplitz_iff_vanish {T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hT : IsShiftInvariant T) : IsCausalToeplitz T ↔
      ∀ (t : ℤ) (w : lp (fun _ : ℤ ↦ E) 2), (∀ i ≤ t, w i = 0) → T w t = 0 := by
  simpa [isCausalToeplitz_def, not_lt] using toeplitz_vanish_iff hT (fun j t ↦ t < j)
    fun _ _ ↦ by omega

/-- Shift-invariant `T` is strictly causal iff `T w t = 0` whenever `w` vanishes on `i < t`. -/
theorem isStrictlyCausalToeplitz_iff_vanish
    {T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2} (hT : IsShiftInvariant T) :
    IsStrictlyCausalToeplitz T ↔
      ∀ (t : ℤ) (w : lp (fun _ : ℤ ↦ E) 2), (∀ i < t, w i = 0) → T w t = 0 := by
  simpa [isStrictlyCausalToeplitz_def, not_le] using toeplitz_vanish_iff hT (fun j t ↦ t ≤ j)
    fun _ _ ↦ by omega
end ShiftInvariant

/-! ### Hankel operators and lower bounds -/

section HankelOperator
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Hankel operator mapping future inputs (`n ↦ (n : ℤ)`) to past outputs (`n ↦ -(n + 1 : ℤ)`). -/
noncomputable def hankelOp (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2 :=
  (negEmbed 𝕜 F).toContinuousLinearMap.adjoint ∘L S ∘L (posEmbed 𝕜 E).toContinuousLinearMap

theorem hankelOp_def (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) : hankelOp S =
    (negEmbed 𝕜 F).toContinuousLinearMap.adjoint ∘L S ∘L (posEmbed 𝕜 E).toContinuousLinearMap := by
  rfl

@[simp, grind =] theorem hankelOp_apply (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2)
    (w : lp (fun _ : ℕ ↦ E) 2) (a : ℕ) :
    hankelOp S w a = S (posEmbed 𝕜 E w) (-(a + 1 : ℤ)) := by simp [hankelOp_def]

/-- Matrix entries of `hankelOp S` on basis vectors `lp.single 2 b x`. -/
theorem hankelOp_single_apply {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) (a b : ℕ) (x : E) :
    hankelOp S (lp.single 2 b x) a = toeplitzKernel S (-(a + b + 1 : ℤ)) x := by
  rw [hankelOp_apply, posEmbed_single, isShiftInvariant_single hS,
    show -(a + 1 : ℤ) - b = -(a + b + 1 : ℤ) by omega]

/-- Subtraction compatibility `hankelOp (S - T) = hankelOp S - hankelOp T`. -/
theorem hankelOp_sub (S T : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    hankelOp (S - T) = hankelOp S - hankelOp T := by
  simp only [hankelOp_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

/-- The Hankel operator of any causal shift-invariant operator vanishes. -/
theorem hankelOp_eq_zero_of_isCausal {L : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hL : IsShiftInvariant L) (hC : IsCausalToeplitz L) : hankelOp L = 0 := by
  refine lp.ext_continuousLinearMap (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top fun b ↦ ?_; ext x a
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    hankelOp_single_apply hL, zero_apply, lp.coeFn_zero, Pi.zero_apply]
  rw [hC (-(a + b + 1 : ℤ)) (by omega), zero_apply]

/-- The Hankel operator norm satisfies `‖hankelOp S‖ ≤ ‖S‖`. -/
theorem norm_hankelOp_le_norm (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    ‖hankelOp S‖ ≤ ‖S‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul (by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact (negEmbed 𝕜 F).norm_toContinuousLinearMap_le)
    (opNorm_comp_isom_le S _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Nehari lower bound for causal approximations: `‖hankelOp S‖ ≤ ‖L - S‖`. -/
theorem norm_hankelOp_le_norm_sub_of_isCausal
    {S L : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hL : IsShiftInvariant L) (hC : IsCausalToeplitz L) : ‖hankelOp S‖ ≤ ‖L - S‖ := by
  rw [← norm_neg (hankelOp S), show -hankelOp S = hankelOp (L - S) by
    rw [hankelOp_sub, hankelOp_eq_zero_of_isCausal hL hC, zero_sub]]
  exact norm_hankelOp_le_norm (L - S)

/-- Shifted Hankel operator
`hankelOp ((vecShift 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L S)`. -/
noncomputable def shiftedHankelOp (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2 :=
  hankelOp ((vecShift 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L S)

theorem shiftedHankelOp_def (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    shiftedHankelOp S =
      hankelOp ((vecShift 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L S) := by rfl

@[simp, grind =] theorem shiftedHankelOp_apply
    (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) (w : lp (fun _ : ℕ ↦ E) 2) (a : ℕ) :
    shiftedHankelOp S w a = S (posEmbed 𝕜 E w) (-a : ℤ) := by
  rw [shiftedHankelOp_def, hankelOp_apply]
  simp only [ContinuousLinearMap.comp_apply, vecShift_symm_clm, vecShift_symm_apply]
  rw [show -(a + 1 : ℤ) + 1 = -a by omega]

/-- Matrix entries of `shiftedHankelOp S` on basis vectors `lp.single 2 b x`. -/
theorem shiftedHankelOp_single_apply {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) (a b : ℕ) (x : E) :
    shiftedHankelOp S (lp.single 2 b x) a = toeplitzKernel S (-(a + b : ℤ)) x := by
  rw [shiftedHankelOp_apply, posEmbed_single, isShiftInvariant_single hS,
    show (-a : ℤ) - b = -(a + b : ℤ) by omega]

/-- Nehari lower bound for strictly causal approximations: `‖shiftedHankelOp S‖ ≤ ‖L - S‖`. -/
theorem norm_shiftedHankelOp_le_norm_sub_of_isStrictlyCausal
    {S L : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hL : IsShiftInvariant L) (hSC : IsStrictlyCausalToeplitz L) :
    ‖shiftedHankelOp S‖ ≤ ‖L - S‖ := by
  let V := (vecShift 𝕜 F).symm.toLinearIsometry
  refine (norm_hankelOp_le_norm_sub_of_isCausal hL.comp_vecShift_symm fun k hk ↦ by
    rw [toeplitzKernel_comp_vecShift_symm]; exact hSC (k + 1) (by omega)).trans ?_
  rw [show V.toContinuousLinearMap ∘L L - V.toContinuousLinearMap ∘L S =
    V.toContinuousLinearMap ∘L (L - S) by ext; simp [V]]
  exact opNorm_isom_comp_le V (L - S)
end HankelOperator

/-! ### Iterative Parrott extension and Vectorial Nehari Theorem -/

section VectorNehariHelpers
section Defs
variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
private noncomputable def shiftRightNatCLM : lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ E) 2 :=
  (consLpEquiv 𝕜 E).toLinearIsometry.toContinuousLinearMap ∘L
    WithLp.inrL 2 𝕜 E (lp (fun _ : ℕ ↦ E) 2)

private noncomputable def finsuppToLp : (ℤ →₀ E) →ₗ[𝕜] lp (fun _ : ℤ ↦ E) 2 :=
  Finsupp.lsum 𝕜 fun j : ℤ ↦ (lp.singleContinuousLinearMap 𝕜 (fun _ : ℤ ↦ E) 2 j).toLinearMap
end Defs
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
private lemma shiftRightNatCLM_single (n : ℕ) (x : E) :
    shiftRightNatCLM 𝕜 E (lp.single 2 n x) = lp.single 2 (n + 1) x := by
  simp [shiftRightNatCLM, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]

private lemma finsuppToLp_single (j : ℤ) (x : E) :
    finsuppToLp 𝕜 E (Finsupp.single j x) = lp.single 2 j x := by simp [finsuppToLp, Finsupp.lsum]

private lemma finsuppToLp_norm_sq (w : ℤ →₀ E) :
    ‖finsuppToLp 𝕜 E w‖ ^ 2 = ∑ j ∈ w.support, ‖w j‖ ^ 2 := by
  rw [show finsuppToLp 𝕜 E w = ∑ j ∈ w.support, lp.single 2 j (w j) by
    simp [finsuppToLp, Finsupp.lsum, Finsupp.sum]]
  simpa [two_eq, Real.rpow_two] using
    lp.norm_sum_single (E := fun _ : ℤ ↦ E) two_pos (fun j ↦ w j) w.support

private lemma denseRange_finsuppToLp : DenseRange (finsuppToLp 𝕜 E) := fun u ↦ by
  refine mem_closure_of_tendsto
    (lp.hasSum_single (E := fun _ : ℤ ↦ E) (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top u) ?_
  filter_upwards with s; exact ⟨∑ j ∈ s, Finsupp.single j (u j), by simp [finsuppToLp_single]⟩
end VectorNehariHelpers

section VectorNehari
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma exists_parrott_ext (H : lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2)
    (C : E →L[𝕜] lp (fun _ : ℕ ↦ F) 2) (R : lp (fun _ : ℕ ↦ E) 2 →L[𝕜] F)
    (D : lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2) :
    ∃ X : E →L[𝕜] F, ‖ContinuousLinearMap.rowBlockOp C D‖ ≤ ‖H‖ →
      ‖ContinuousLinearMap.colBlockOp R D‖ ≤ ‖H‖ →
      ‖ContinuousLinearMap.blockOp X R C D‖ ≤ ‖H‖ := by
  by_cases h :
      ‖ContinuousLinearMap.rowBlockOp C D‖ ≤ ‖H‖ ∧ ‖ContinuousLinearMap.colBlockOp R D‖ ≤ ‖H‖
  · obtain ⟨X, hX⟩ := ContinuousLinearMap.parrott_block_contraction (norm_nonneg H) C R D h.1 h.2
    exact ⟨X, fun _ _ ↦ hX⟩
  · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩

private noncomputable def hankelStep (H : lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2) :
    lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2 :=
  let C := H ∘L lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ E) 2 0
  let R := lp.evalCLM 𝕜 (fun _ : ℕ ↦ F) 2 0 ∘L H; let D := H ∘L shiftRightNatCLM 𝕜 E
  (consLpEquiv 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L
    ContinuousLinearMap.blockOp (Classical.choose (exists_parrott_ext H C R D)) R C D ∘L
    (consLpEquiv 𝕜 E).symm.toLinearIsometry.toContinuousLinearMap

private noncomputable def hankelSeq (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2) :
    ℕ → (lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2)
  | 0 => hankelOp S | n + 1 => hankelStep (hankelSeq S n)

private noncomputable def nehariKernel (S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2)
    (k : ℤ) : E →L[𝕜] F :=
  if 0 ≤ k then lp.evalCLM 𝕜 (fun _ : ℕ ↦ F) 2 0 ∘L hankelSeq S (k.toNat + 1) ∘L
    lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ E) 2 0
  else toeplitzKernel S k

private lemma hankelStep_props {H : lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ F) 2}
    (hhank : ∀ a b : ℕ, ∀ x : E, H (lp.single 2 (b + 1) x) a = H (lp.single 2 b x) (a + 1)) :
    ‖hankelStep H‖ ≤ ‖H‖ ∧
      (∀ b : ℕ, ∀ x : E, hankelStep H (lp.single 2 (b + 1) x) 0 = H (lp.single 2 b x) 0) ∧
      (∀ a : ℕ, ∀ x : E, hankelStep H (lp.single 2 0 x) (a + 1) = H (lp.single 2 0 x) a) ∧
      (∀ a b : ℕ, ∀ x : E,
        hankelStep H (lp.single 2 (b + 1) x) (a + 1) = H (lp.single 2 (b + 1) x) a) := by
  let C := H ∘L lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ E) 2 0
  let R := lp.evalCLM 𝕜 (fun _ : ℕ ↦ F) 2 0 ∘L H; let D := H ∘L shiftRightNatCLM 𝕜 E
  have hrow : ‖ContinuousLinearMap.rowBlockOp C D‖ ≤ ‖H‖ := by
    rw [show ContinuousLinearMap.rowBlockOp C D =
        H ∘L (consLpEquiv 𝕜 E).toLinearIsometry.toContinuousLinearMap by
      ext p a
      have hp : consLpEquiv 𝕜 E p = lp.single 2 0 p.fst + shiftRightNatCLM 𝕜 E p.snd := by
        ext n; cases n <;> simp [shiftRightNatCLM, LinearIsometry.coe_toContinuousLinearMap]
      simp [C, D, ContinuousLinearMap.rowBlockOp_apply, LinearIsometry.coe_toContinuousLinearMap,
        hp]]
    exact opNorm_comp_isom_le H (consLpEquiv 𝕜 E).toLinearIsometry
  have hcol : ‖ContinuousLinearMap.colBlockOp R D‖ ≤ ‖H‖ := by
    rw [show ContinuousLinearMap.colBlockOp R D =
        (consLpEquiv 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L H by
      refine lp.ext_continuousLinearMap (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top fun b ↦ ?_
      ext x; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [R, LinearIsometry.coe_toContinuousLinearMap]; rfl
      · ext a; simp [D, LinearIsometry.coe_toContinuousLinearMap, shiftRightNatCLM_single,
          hhank a b x]]
    exact opNorm_isom_comp_le (consLpEquiv 𝕜 F).symm.toLinearIsometry H
  have hX := Classical.choose_spec (exists_parrott_ext H C R D) hrow hcol
  refine ⟨(opNorm_isom_comp_le (consLpEquiv 𝕜 F).toLinearIsometry _).trans
      ((opNorm_comp_isom_le _ (consLpEquiv 𝕜 E).symm.toLinearIsometry).trans hX),
    fun b x ↦ ?_, fun a x ↦ ?_, fun a b x ↦ ?_⟩
  · simp [hankelStep, LinearIsometry.coe_toContinuousLinearMap, shiftRightNatCLM_single]; rfl
  · simp [hankelStep, LinearIsometry.coe_toContinuousLinearMap]
  · simp [hankelStep, LinearIsometry.coe_toContinuousLinearMap, shiftRightNatCLM_single]

private lemma hankelSeq_spec {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) (n : ℕ) : ‖hankelSeq S n‖ ≤ ‖hankelOp S‖ ∧
      ∀ a b : ℕ, ∀ x : E,
        hankelSeq S n (lp.single 2 b x) a = nehariKernel S ((n : ℤ) - 1 - (a + b)) x := by
  induction n with
  | zero =>
    refine ⟨le_rfl, fun a b x ↦ ?_⟩; rw [hankelSeq, hankelOp_single_apply hS a b x]
    dsimp [nehariKernel]; rw [ite_eq_right_iff.mpr (by omega)]; congr 2; omega
  | succ n ih =>
    obtain ⟨ih_norm, ih_entry⟩ := ih
    obtain ⟨hnorm, h0s, hs0, hss⟩ := hankelStep_props fun a b x ↦ by
      rw [ih_entry a (b + 1) x, ih_entry (a + 1) b x]; congr 2; push_cast; omega
    refine ⟨hnorm.trans ih_norm, fun a b x ↦ ?_⟩
    change hankelStep (hankelSeq S n) (lp.single 2 b x) a = _
    cases a <;> cases b
    · dsimp [nehariKernel]
      rw [ite_eq_left_iff.mpr (by omega), show (n : ℤ) + 1 - 1 - 0 = n by omega,
        Int.toNat_natCast]; rfl
    · rw [h0s _ x, ih_entry 0 _ x]; congr 2; push_cast; omega
    · rw [hs0 _ x, ih_entry _ 0 x]; congr 2; push_cast; omega
    · rw [hss _ _ x, ih_entry _ (_ + 1) x]; congr 2; push_cast; omega

private lemma nehariPre_finset_bound {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) (w : ℤ →₀ E) (s : Finset ℤ) :
    ∑ i ∈ s, ‖w.sum fun j x ↦ nehariKernel S (i - j) x‖ ^ 2 ≤
      (‖hankelOp S‖ * ‖finsuppToLp 𝕜 E w‖) ^ 2 := by
  let M : ℕ := (w.support ∪ s).sup Int.natAbs
  let aIdx (i : ℤ) : ℕ := ((M : ℤ) - i).toNat; let bIdx (j : ℤ) : ℕ := ((M : ℤ) + j).toNat
  have hb j (hj : j ∈ w.support) : (bIdx j : ℤ) = (M : ℤ) + j :=
    have := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left s hj); by dsimp [bIdx]; omega
  have ha i (hi : i ∈ s) : (aIdx i : ℤ) = (M : ℤ) - i :=
    have := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_right w.support hi)
    by dsimp [aIdx]; omega
  have hb_inj : Set.InjOn bIdx w.support :=
    fun j₁ h₁ j₂ h₂ _ ↦ by have := hb j₁ h₁; have := hb j₂ h₂; omega
  have ha_inj : Set.InjOn aIdx s :=
    fun i₁ h₁ i₂ h₂ _ ↦ by have := ha i₁ h₁; have := ha i₂ h₂; omega
  obtain ⟨hH_norm, hH_entry⟩ := hankelSeq_spec hS (2 * M + 1)
  let H := hankelSeq S (2 * M + 1); let g : ℕ → E := fun b ↦ w ((b : ℤ) - M)
  have hg j (hj : j ∈ w.support) : g (bIdx j) = w j := by
    have := hb j hj; simp [g, show (bIdx j : ℤ) - M = j by omega]
  let u : lp (fun _ : ℕ ↦ E) 2 := ∑ b ∈ w.support.image bIdx, lp.single 2 b (g b)
  have hu_norm : ‖u‖ = ‖finsuppToLp 𝕜 E w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h1 := lp.norm_sum_single (E := fun _ : ℕ ↦ E) two_pos g (w.support.image bIdx)
    simp only [two_eq, Real.rpow_two, Finset.sum_image hb_inj] at h1
    dsimp only [u]; rw [Finset.sum_image hb_inj, h1, finsuppToLp_norm_sq]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hg j hj]
  have hsum_eq : ∑ i ∈ s, ‖w.sum fun j x ↦ nehariKernel S (i - j) x‖ ^ 2 =
      ∑ a ∈ s.image aIdx, ‖H u a‖ ^ 2 := by
    rw [Finset.sum_image ha_inj]; refine Finset.sum_congr rfl fun i hi ↦ ?_; congr 2
    rw [show H u = ∑ b ∈ w.support.image bIdx, H (lp.single 2 b (g b)) from map_sum H _ _,
      lp.coeFn_sum, Finset.sum_apply, Finset.sum_image hb_inj, Finsupp.sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hg j hj, hH_entry (aIdx i) (bIdx j) (w j)]; have := ha i hi; have := hb j hj; congr 2
    omega
  have hbound1 : ∑ a ∈ s.image aIdx, ‖H u a‖ ^ 2 ≤ ‖H u‖ ^ 2 := by
    simpa only [two_eq, Real.rpow_two] using lp.sum_rpow_le_norm_rpow two_pos (H u) (s.image aIdx)
  exact hsum_eq ▸ hbound1.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr <|
    (H.le_opNorm u).trans <| (mul_le_mul_of_nonneg_right hH_norm (norm_nonneg u)).trans_eq <| by
      rw [hu_norm])

private noncomputable def nehariPre {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) : (ℤ →₀ E) →ₗ[𝕜] lp (fun _ : ℤ ↦ F) 2 where
  toFun w := ⟨fun i ↦ w.sum fun j x ↦ nehariKernel S (i - j) x,
    memℓp_gen' fun s ↦ by simpa [two_eq, Real.rpow_two] using nehariPre_finset_bound hS w s⟩
  map_add' _ _ := by
    ext; exact Finsupp.sum_add_index' (fun _ ↦ map_zero _) (fun _ _ _ ↦ map_add _ _ _)
  map_smul' c w := by
    ext i; change (c • w).sum (fun j x ↦ nehariKernel S (i - j) x) =
      c • w.sum (fun j x ↦ nehariKernel S (i - j) x)
    rw [Finsupp.sum_smul_index' (fun _ ↦ map_zero _)]; simp [Finsupp.sum, Finset.smul_sum]

private lemma nehariPre_norm_le {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2}
    (hS : IsShiftInvariant S) (w : ℤ →₀ E) :
    ‖nehariPre hS w‖ ≤ ‖hankelOp S‖ * ‖finsuppToLp 𝕜 E w‖ :=
  lp.norm_le_of_forall_sum_le two_pos (by positivity) fun s ↦ by
    simpa [nehariPre, two_eq, Real.rpow_two] using nehariPre_finset_bound hS w s

/-- **Vectorial Nehari theorem (causal approximation):** for any shift-invariant `S`, there
exists a causal shift-invariant `L` with `‖L - S‖ ≤ ‖hankelOp S‖`. -/
theorem vecNehari_exists_causal_approximation
    {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2} (hS : IsShiftInvariant S) :
    ∃ L : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2,
      IsShiftInvariant L ∧ IsCausalToeplitz L ∧ ‖L - S‖ ≤ ‖hankelOp S‖ := by
  let B := (nehariPre hS).extendOfNorm (finsuppToLp 𝕜 E)
  have hB_single (j i : ℤ) (x : E) : B (lp.single 2 j x) i = nehariKernel S (i - j) x := by
    have heq := LinearMap.extendOfNorm_eq (f := nehariPre hS) (e := finsuppToLp 𝕜 E)
      denseRange_finsuppToLp ⟨‖hankelOp S‖, nehariPre_norm_le hS⟩ (Finsupp.single j x)
    rw [finsuppToLp_single] at heq
    simpa [B, nehariPre, Finsupp.sum_single_index] using
      congrArg (fun ξ : lp (fun _ : ℤ ↦ F) 2 ↦ ξ i) heq
  refine ⟨S - B, hS.sub ((isShiftInvariant_iff_single B).mpr fun j i x ↦ by
      rw [hB_single j i x, toeplitzKernel_apply, hB_single 0 (i - j) x, sub_zero]),
    fun k hk ↦ ?_, ?_⟩
  · ext x; rw [toeplitzKernel_apply, sub_apply, lp.coeFn_sub, Pi.sub_apply, hB_single 0 k x,
      sub_zero]; simp [nehariKernel, not_le.mpr hk]
  · simpa [sub_sub_cancel_left, norm_neg] using LinearMap.opNorm_extendOfNorm_le
      (f := nehariPre hS) (e := finsuppToLp 𝕜 E) denseRange_finsuppToLp (norm_nonneg _)
      (nehariPre_norm_le hS)

/-- Equality form of `vecNehari_exists_causal_approximation`. -/
theorem vecNehari_exists_causal_approximation_eq
    {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2} (hS : IsShiftInvariant S) :
    ∃ L : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2,
      IsShiftInvariant L ∧ IsCausalToeplitz L ∧ ‖L - S‖ = ‖hankelOp S‖ :=
  let ⟨L, hL, hC, hle⟩ := vecNehari_exists_causal_approximation hS
  ⟨L, hL, hC, le_antisymm hle (norm_hankelOp_le_norm_sub_of_isCausal hL hC)⟩

/-- **Vectorial Nehari theorem (strictly causal approximation):** for any shift-invariant `S`,
there exists a strictly causal shift-invariant `L` with `‖L - S‖ ≤ ‖shiftedHankelOp S‖`. -/
theorem vecNehari_exists_strictlyCausal_approximation
    {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2} (hS : IsShiftInvariant S) :
    ∃ L : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2,
      IsShiftInvariant L ∧ IsStrictlyCausalToeplitz L ∧ ‖L - S‖ ≤ ‖shiftedHankelOp S‖ := by
  let S' := (vecShift 𝕜 F).symm.toLinearIsometry.toContinuousLinearMap ∘L S
  obtain ⟨L', hL', hC', hnorm'⟩ := vecNehari_exists_causal_approximation hS.comp_vecShift_symm
  let V := (vecShift 𝕜 F).toLinearIsometry
  refine ⟨V.toContinuousLinearMap ∘L L', hL'.comp_vecShift, fun k hk ↦ ?_, ?_⟩
  · rw [toeplitzKernel_comp_vecShift]; exact hC' (k - 1) (by omega)
  · rw [show V.toContinuousLinearMap ∘L L' - S = V.toContinuousLinearMap ∘L (L' - S') by
      ext; simp [V, S', vecShift_clm, vecShift_symm_clm]]
    exact (opNorm_isom_comp_le V (L' - S')).trans <|
      hnorm'.trans_eq (congrArg norm (shiftedHankelOp_def S).symm)

/-- Equality form of `vecNehari_exists_strictlyCausal_approximation`. -/
theorem vecNehari_exists_strictlyCausal_approximation_eq
    {S : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2} (hS : IsShiftInvariant S) :
    ∃ L : lp (fun _ : ℤ ↦ E) 2 →L[𝕜] lp (fun _ : ℤ ↦ F) 2,
      IsShiftInvariant L ∧ IsStrictlyCausalToeplitz L ∧ ‖L - S‖ = ‖shiftedHankelOp S‖ :=
  let ⟨L, hL, hSC, hle⟩ := vecNehari_exists_strictlyCausal_approximation hS
  ⟨L, hL, hSC, le_antisymm hle (norm_shiftedHankelOp_le_norm_sub_of_isStrictlyCausal hL hSC)⟩
end VectorNehari

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses
private lemma lp_add_apply {E : Type*} [NormedAddCommGroup E] (f g : lp (fun _ : ℤ ↦ E) 2)
    (k : ℤ) : (f + g) k = f k + g k := rfl

private lemma lp_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (f : lp (fun _ : ℤ ↦ E) 2) (k : ℤ) : (c • f) k = c • f k := rfl

private noncomputable def witnessVec : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1

private lemma witnessVec_norm : ‖witnessVec‖ = 1 := by rw [witnessVec, PiLp.norm_single]; norm_num

private lemma witness_kernel_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : lp (fun _ : ℤ ↦ E) 2 →L[ℝ] lp (fun _ : ℤ ↦ E) 2} {k : ℤ} (c : ℝ) {e : E}
    (hc : c ≠ 0) (he : ‖e‖ = 1) (hk : toeplitzKernel T k e = c • e) : toeplitzKernel T k ≠ 0 :=
  fun h0 ↦ hc <| by
    have hn := congrArg norm (hk.symm.trans (DFunLike.congr_fun h0 e))
    rw [zero_apply, norm_zero, norm_smul, he, mul_one, norm_eq_zero] at hn; exact hn

private lemma witness_L_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S L : lp (fun _ : ℤ ↦ E) 2 →L[ℝ] lp (fun _ : ℤ ↦ E) 2} {c : ℝ} (hdist : ‖L - S‖ = c)
    {e : E} (he : ‖e‖ = 1) {i : ℤ} (hbig : c < ‖S (lp.single 2 0 e) i‖) : L ≠ 0 := fun h0 ↦ by
  have h1 : ‖S‖ ≤ c := by simpa [h0, norm_neg] using hdist.le
  have h2 := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (S (lp.single 2 0 e)) i).trans
    (S.le_opNorm (lp.single 2 0 e))
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), he, mul_one] at h2; linarith

private lemma rank1_smul_hankel_opNorm {H : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 →L[ℝ]
      lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2} {c : ℝ} (hc : 0 ≤ c)
    (hH0 : ∀ w, H w 0 = c • w 0) (hHs : ∀ w a, H w (a + 1) = 0) : ‖H‖ = c := by
  have hH w : H w = lp.single 2 0 (c • w 0) := Subtype.ext <| funext fun a ↦ by
    cases a with | zero => simpa using hH0 w | succ a => simpa [lp.single_apply] using hHs w a
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hc fun w ↦ ?_) ?_
  · rw [hH w, lp.norm_single (by norm_num), norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) w 0) hc
  · have hle := H.le_opNorm (lp.single 2 0 witnessVec)
    rw [hH, lp.single_apply_self, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_smul,
      Real.norm_of_nonneg hc, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), witnessVec_norm,
      mul_one, mul_one] at hle
    exact hle

private theorem exists_vecNehari_causal_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ S : lp (fun _ : ℤ ↦ E) 2 →L[ℝ] lp (fun _ : ℤ ↦ E) 2,
      IsShiftInvariant S ∧ ¬ IsCausalToeplitz S ∧ ‖hankelOp S‖ = 2 ∧
        (∃ L : lp (fun _ : ℤ ↦ E) 2 →L[ℝ] lp (fun _ : ℤ ↦ E) 2,
          IsShiftInvariant L ∧ IsCausalToeplitz L ∧ L ≠ 0 ∧ L ≠ S ∧ ‖L - S‖ = 2) ∧
        (∀ L' : lp (fun _ : ℤ ↦ E) 2 →L[ℝ] lp (fun _ : ℤ ↦ E) 2,
          IsShiftInvariant L' → IsCausalToeplitz L' → 2 ≤ ‖L' - S‖) := by
  dsimp only
  let S : lp (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 2)) 2 →L[ℝ]
      lp (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 2)) 2 := (5 : ℝ) • ContinuousLinearMap.id ℝ _ +
    (2 : ℝ) • (vecShift ℝ (EuclideanSpace ℝ (Fin 2))).symm.toLinearIsometry.toContinuousLinearMap
  have hS : IsShiftInvariant S := IsShiftInvariant.add (by rw [isShiftInvariant_iff]; ext; simp)
    (by rw [isShiftInvariant_iff]; ext; simp [vecShift_symm_clm])
  have hnotC : ¬ IsCausalToeplitz S := fun hC ↦ witness_kernel_ne_zero 2 (by norm_num)
    witnessVec_norm (by rw [toeplitzKernel_apply]; simp [S, lp_add_apply, lp_smul_apply,
      vecShift_symm_clm]) (hC (-1) (by omega))
  have hH_norm : ‖hankelOp S‖ = 2 := rank1_smul_hankel_opNorm (by norm_num)
    (fun w ↦ by simp [S, lp_add_apply, lp_smul_apply, vecShift_symm_clm, posEmbed_apply])
    (fun w a ↦ by
      simp only [hankelOp_apply, S, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        lp_add_apply, lp_smul_apply, vecShift_symm_clm, vecShift_symm_apply]
      rw [posEmbed_apply_neg ℝ _ w (by omega), posEmbed_apply_neg ℝ _ w (by omega)]; simp)
  obtain ⟨L, hL, hC, hdist⟩ := vecNehari_exists_causal_approximation_eq hS; rw [hH_norm] at hdist
  have hL_ne : L ≠ 0 := witness_L_ne_zero hdist witnessVec_norm (i := 0) <| by
    suffices 2 < ‖(5 : ℝ) • witnessVec‖ by
      simpa [S, lp_add_apply, lp_smul_apply, vecShift_symm_clm]
    rw [norm_smul, witnessVec_norm]; norm_num
  exact ⟨S, hS, hnotC, hH_norm, ⟨L, hL, hC, hL_ne, fun h ↦ hnotC (h ▸ hC), hdist⟩,
    fun L' hL' hC' ↦ by rw [← hH_norm]; exact norm_hankelOp_le_norm_sub_of_isCausal hL' hC'⟩

private theorem exists_vecNehari_strictlyCausal_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ S : lp (fun _ : ℤ ↦ E) 2 →L[ℝ] lp (fun _ : ℤ ↦ E) 2,
      IsShiftInvariant S ∧ IsCausalToeplitz S ∧ ¬ IsStrictlyCausalToeplitz S ∧
        ‖hankelOp S‖ = 0 ∧ ‖shiftedHankelOp S‖ = 3 ∧
        ∃ L : lp (fun _ : ℤ ↦ E) 2 →L[ℝ] lp (fun _ : ℤ ↦ E) 2,
          IsShiftInvariant L ∧ IsStrictlyCausalToeplitz L ∧ L ≠ 0 ∧ L ≠ S ∧ ‖L - S‖ = 3 := by
  dsimp only
  let S : lp (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 2)) 2 →L[ℝ]
      lp (fun _ : ℤ ↦ EuclideanSpace ℝ (Fin 2)) 2 :=
    (5 : ℝ) • (vecShift ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry.toContinuousLinearMap +
      (3 : ℝ) • ContinuousLinearMap.id ℝ _
  have hS : IsShiftInvariant S := IsShiftInvariant.add
    (by rw [isShiftInvariant_iff]; ext; simp) (by rw [isShiftInvariant_iff]; ext; simp)
  have hSCausal : IsCausalToeplitz S := fun k hk ↦ ContinuousLinearMap.ext fun x ↦ by
    simp [toeplitzKernel_apply, S, lp_add_apply, lp_smul_apply, vecShift_clm,
      show k ≠ 1 by omega, show k ≠ 0 by omega]
  have hnotSC : ¬ IsStrictlyCausalToeplitz S := fun hSC ↦ witness_kernel_ne_zero 3 (by norm_num)
    witnessVec_norm (by rw [toeplitzKernel_apply]; simp [S, lp_add_apply, lp_smul_apply,
      vecShift_clm]) (hSC 0 le_rfl)
  have hSH_norm : ‖shiftedHankelOp S‖ = 3 := rank1_smul_hankel_opNorm (by norm_num)
    (fun w ↦ by simp [S, lp_add_apply, lp_smul_apply, vecShift_clm, posEmbed_apply])
    (fun w a ↦ by
      simp only [shiftedHankelOp_apply, S, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        lp_add_apply, lp_smul_apply, vecShift_clm, vecShift_apply]
      rw [posEmbed_apply_neg ℝ _ w (by omega), posEmbed_apply_neg ℝ _ w (by omega)]; simp)
  obtain ⟨L, hL, hSC, hdist⟩ := vecNehari_exists_strictlyCausal_approximation_eq hS
  rw [hSH_norm] at hdist
  have hL_ne : L ≠ 0 := witness_L_ne_zero hdist witnessVec_norm (i := 1) <| by
    suffices 3 < ‖(5 : ℝ) • witnessVec‖ by simpa [S, lp_add_apply, lp_smul_apply, vecShift_clm]
    rw [norm_smul, witnessVec_norm]; norm_num
  exact ⟨S, hS, hSCausal, hnotSC, by rw [hankelOp_eq_zero_of_isCausal hS hSCausal, norm_zero],
    hSH_norm, L, hL, hSC, hL_ne, fun h ↦ hnotSC (h ▸ hSC), hdist⟩
end Witnesses

end PaperLib.BlockToeplitz
