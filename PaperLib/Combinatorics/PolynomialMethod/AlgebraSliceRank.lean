module

public import PaperLib.Combinatorics.PolynomialMethod.TrilinearSliceRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.Basic

import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Algebra Slice Rank and Matrix Algebra Products

This module specializes vanishing-subspace trilinear slice rank to the multiplication tensor of
associative algebras over a field and proves the Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans
(BCCGU) exact formula for the slice rank of finite direct products of matrix algebras over an
arbitrary field under standard Lean axioms.

1. **Algebra Slice Rank (`Algebra.mulTrilinearForm`, `Algebra.algSliceRank`)**:
   - Defined as the Tao–Sawin trilinear slice rank of `x ↦ y ↦ φ ↦ φ (x * y)`.
   - Bounded above by `Module.finrank K A` (`Algebra.algSliceRank_le_finrank`), invariant under
     `AlgEquiv` (`AlgEquiv.algSliceRank_eq`), non-increasing under field extension
     (`Algebra.algSliceRank_baseChange_le`), and equal to the coordinate tensor `sliceRank` in
     any finite basis (`Algebra.sliceRank_basis_eq_algSliceRank`).
   - Satisfies `2 ≤ Algebra.algSliceRank K A` whenever `2 ≤ Module.finrank K A`
     (`Algebra.two_le_algSliceRank`), and equals `2` for every finite-dimensional trivial
     square-zero extension `TrivSqZeroExt K (ι → K)` on a nonempty finite index type `ι`
     (`Algebra.algSliceRank_trivSqZeroExt_pi`).
2. **Matrix Algebra Products (`Algebra.algSliceRank_pi_matrix`, `Algebra.algSliceRank_pi_end`)**:
   - For any field `K`, finite index type `ι`, and block sizes `d : ι → ℕ`,
     `Algebra.algSliceRank K (∀ i, Matrix (Fin (d i)) (Fin (d i)) K) = ∑ i, (d i) ^ 2`, and
     `Algebra.algSliceRank K (∀ i, Module.End K (V i)) = ∑ i, (Module.finrank K (V i)) ^ 2`.
   - Proved elementarily over infinite fields via simultaneous block-rank maximization, an
     adjugate polynomial minor identity around `Matrix.exists_rank_normal_form`, and the
     nondegenerate off-diagonal block-trace pairing `(B, C) ↦ ∑ i, ((C i * B' i).trace +
     (C' i * B i).trace)` (valid in all characteristics, including `char K = 2`), then extended to
     arbitrary fields via scalar extension to `AlgebraicClosure K`.
3. **Non-Vacuity and Sharpness Witnesses**:
   - Concrete evaluation `Algebra.algSliceRank_pi_matrix_rat_one_two` (`5` on `M₁(ℚ) × M₂(ℚ)`),
     prime-field and unconditional characteristic-2 witnesses (`Algebra.algSliceRank_matrix_zmod`,
     `Algebra.exists_char_two_algSliceRank_matrix_finTwo`), and strict-inequality witness
     `Algebra.algSliceRank_trivSqZeroExt_rat_finTwo` (`finrank = 3` and `algSliceRank = 2` on
     `TrivSqZeroExt ℚ (Fin 2 → ℚ)`).

## Main declarations

* `Algebra.mulTrilinearForm`, `Algebra.mulTrilinearForm_def`, `Algebra.algSliceRank`,
  `Algebra.algSliceRank_def`
* `Algebra.algSliceRank_le_finrank`, `Algebra.sliceRank_basis_eq_algSliceRank`,
  `AlgEquiv.algSliceRank_eq`, `Algebra.algSliceRank_baseChange_le`
* `Algebra.two_le_algSliceRank`, `Algebra.algSliceRank_trivSqZeroExt_pi`
* `Algebra.algSliceRank_pi_matrix`, `Algebra.algSliceRank_matrix`, `Algebra.algSliceRank_pi_end`
* `Algebra.algSliceRank_pi_matrix_rat_one_two`, `Algebra.algSliceRank_matrix_zmod`,
  `Algebra.exists_char_two_algSliceRank_matrix_finTwo`,
  `Algebra.algSliceRank_trivSqZeroExt_rat_finTwo`

## Source correspondence

* Tao and Sawin (2016), *Notes on the "slice rank" of tensors*
  (`\ref{def:algebra-slice-rank}`, `\ref{prop:algebra-slice-rank-basic}`).
* Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and Umans (2017), *On cap sets and the
  group-theoretic approach to matrix multiplication*, Discrete Anal. 2017:3, Appendix B,
  Proposition B.6 (`\ref{thm:alg-slice-rank-pi-matrix}`, `\ref{cor:alg-slice-rank-pi-end}`).
-/

public section

open scoped TensorProduct

/-! ### 1. Multiplication Tensor, Algebra Slice Rank, and Square-Zero Extensions -/

namespace Algebra

section AlgSliceRank

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

/-- The multiplication trilinear form `x ↦ y ↦ φ ↦ φ (x * y)` of a `K`-algebra `A`. -/
def mulTrilinearForm : A →ₗ[K] A →ₗ[K] Module.Dual K A →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun φ ↦ φ (x * y)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_add' := fun y₁ y₂ ↦ by ext φ; simp [mul_add]
      map_smul' := fun k y ↦ by ext φ; simp }
  map_add' x₁ x₂ := by ext y φ; simp [add_mul]
  map_smul' k x := by ext y φ; simp

/-- Definitional expansion of `Algebra.mulTrilinearForm`. -/
theorem mulTrilinearForm_def :
    mulTrilinearForm K A =
      { toFun := fun x ↦
          { toFun := fun y ↦
              { toFun := fun φ ↦ φ (x * y)
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            map_add' := fun y₁ y₂ ↦ by ext φ; simp [mul_add]
            map_smul' := fun k y ↦ by ext φ; simp }
        map_add' := fun x₁ x₂ ↦ by ext y φ; simp [add_mul]
        map_smul' := fun k x ↦ by ext y φ; simp } := by
  rfl

@[simp, grind =]
theorem mulTrilinearForm_apply (x y : A) (φ : Module.Dual K A) :
    mulTrilinearForm K A x y φ = φ (x * y) := by
  rfl

/-- **Algebra Slice Rank**: the Tao–Sawin trilinear slice rank of the multiplication tensor
of a `K`-algebra `A`. -/
noncomputable def algSliceRank : ℕ :=
  (mulTrilinearForm K A).trilinearSliceRank

/-- Definitional expansion of `Algebra.algSliceRank`. -/
theorem algSliceRank_def :
    algSliceRank K A = (mulTrilinearForm K A).trilinearSliceRank := by
  rfl

variable {K A}

/-- The algebra slice rank of a finite-dimensional algebra is at most its vector-space
dimension. -/
theorem algSliceRank_le_finrank [Module.Finite K A] :
    algSliceRank K A ≤ Module.finrank K A := by
  rw [algSliceRank_def]
  exact (mulTrilinearForm K A).trilinearSliceRank_le_finrank_left

/-- In any finite basis `b` of `A`, `algSliceRank K A` equals Tao's `sliceRank` of the structure
constants tensor `fun i j l ↦ b.repr (b i * b j) l`. -/
theorem sliceRank_basis_eq_algSliceRank {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K A) :
    sliceRank (fun i j l ↦ b.repr (b i * b j) l) = algSliceRank K A := by
  classical
  rw [algSliceRank_def, ← LinearMap.sliceRank_basis_eq_trilinearSliceRank b b b.dualBasis]
  congr 1
  ext i j l
  simp

end AlgSliceRank

end Algebra

section AlgEquivInvariance

/-- Algebra slice rank is invariant under `AlgEquiv`. -/
theorem AlgEquiv.algSliceRank_eq {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    Algebra.algSliceRank K A = Algebra.algSliceRank K B := by
  rw [Algebra.algSliceRank_def, Algebra.algSliceRank_def]
  let eDual : Module.Dual K A ≃ₗ[K] Module.Dual K B := e.toLinearEquiv.symm.dualMap
  have hcomp : (Algebra.mulTrilinearForm K B).compl₁₂₃
      e.toLinearMap e.toLinearMap eDual.toLinearMap = Algebra.mulTrilinearForm K A := by
    ext x y φ
    simp [eDual, ← map_mul]
  rw [← hcomp]
  exact LinearMap.trilinearSliceRank_equiv_eq
    (Algebra.mulTrilinearForm K B) e.toLinearEquiv e.toLinearEquiv eDual

end AlgEquivInvariance

namespace Algebra

section AlgBaseChangeAndSquareZero

private lemma hasSliceRankLe_map_ringHom {I K L : Type*} [CommSemiring K] [CommSemiring L]
    (φ : K →+* L) {T : I → I → I → K} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (fun i j l ↦ φ (T i j l)) r := by
  rw [hasSliceRankLe_def] at h ⊢
  rcases h with ⟨r₁, r₂, r₃, hle, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
  refine ⟨r₁, r₂, r₃, hle,
    (fun a x ↦ φ (f₁ a x)), (fun a y z ↦ φ (g₁ a y z)),
    (fun b y ↦ φ (f₂ b y)), (fun b x z ↦ φ (g₂ b x z)),
    (fun c z ↦ φ (f₃ c z)), (fun c x y ↦ φ (g₃ c x y)), fun x y z ↦ ?_⟩
  simp [hT x y z]

/-- Extending scalars from `K` to an extension field `L` cannot increase `algSliceRank` for
finite-dimensional algebras. -/
theorem algSliceRank_baseChange_le {K L A : Type*} [Field K] [Field L] [Algebra K L]
    [Ring A] [Algebra K A] [Module.Finite K A] :
    algSliceRank L (L ⊗[K] A) ≤ algSliceRank K A := by
  let b := Module.finBasis K A
  let bL := b.baseChange L
  rw [← sliceRank_basis_eq_algSliceRank b,
    ← sliceRank_basis_eq_algSliceRank bL, sliceRank_le_iff]
  have hcoord : (fun i j l ↦ bL.repr (bL i * bL j) l) =
      fun i j l ↦ algebraMap K L (b.repr (b i * b j) l) := by
    ext i j l
    simp [bL, Algebra.algebraMap_eq_smul_one]
  rw [hcoord]
  exact hasSliceRankLe_map_ringHom (algebraMap K L) (hasSliceRankLe_sliceRank _)

private lemma finrank_dual_eq (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] :
    Module.finrank K (Module.Dual K V) = Module.finrank K V :=
  (LinearEquiv.finrank_eq (Module.finBasis K V).toDualEquiv).symm

private lemma eq_top_of_finrank_quotient_eq_zero {K U : Type*} [Field K] [AddCommGroup U]
    [Module K U] (V : Submodule K U) [Module.Finite K (U ⧸ V)]
    (h0 : Module.finrank K (U ⧸ V) = 0) : V = ⊤ := by
  have hsub : Subsingleton (U ⧸ V) := Module.finrank_zero_iff.mp h0
  exact Submodule.Quotient.subsingleton_iff.mp hsub

/-- Every unital `K`-algebra of vector-space dimension at least `2` has algebra slice rank at
least `2`. -/
theorem two_le_algSliceRank {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] (hdim : 2 ≤ Module.finrank K A) :
    2 ≤ algSliceRank K A := by
  rw [algSliceRank_def, LinearMap.le_trilinearSliceRank_iff]
  intro s hs hbad
  have hs1 : s ≤ 1 := by omega
  have h1 := hbad.mono hs1
  rcases (LinearMap.hasTrilinearSliceRankLe_def _ 1).mp h1 with
    ⟨V₁, V₂, V₃, hvan, hfin₁, hfin₂, hfin₃, hsum⟩
  have hvan' := (LinearMap.isVanishingTriple_iff _ _ _ _).mp hvan
  let d₁ := Module.finrank K (A ⧸ V₁)
  let d₂ := Module.finrank K (A ⧸ V₂)
  let d₃ := Module.finrank K (Module.Dual K A ⧸ V₃)
  have hd : d₁ + d₂ + d₃ ≤ 1 := hsum
  have hcases : (d₁ = 0 ∧ d₂ = 0) ∨ (d₁ = 0 ∧ d₃ = 0) ∨ (d₂ = 0 ∧ d₃ = 0) := by omega
  rcases hcases with ⟨h10, h20⟩ | ⟨h10, h30⟩ | ⟨h20, h30⟩
  · have hV₁ : V₁ = ⊤ := eq_top_of_finrank_quotient_eq_zero V₁ h10
    have hV₂ : V₂ = ⊤ := eq_top_of_finrank_quotient_eq_zero V₂ h20
    have hV₃ : V₃ = ⊥ := by
      rw [eq_bot_iff]
      intro φ hφ
      rw [Submodule.mem_bot]
      ext y
      simpa using hvan' 1 (hV₁ ▸ Submodule.mem_top) y (hV₂ ▸ Submodule.mem_top) φ hφ
    have hd₃ : d₃ = Module.finrank K A := by
      dsimp [d₃]
      rw [hV₃, LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl), finrank_dual_eq]
    omega
  · have hV₁ : V₁ = ⊤ := eq_top_of_finrank_quotient_eq_zero V₁ h10
    have hV₃ : V₃ = ⊤ := eq_top_of_finrank_quotient_eq_zero V₃ h30
    have hV₂ : V₂ = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_bot, ← Module.forall_dual_apply_eq_zero_iff K]
      intro φ
      simpa using hvan' 1 (hV₁ ▸ Submodule.mem_top) y hy φ (hV₃ ▸ Submodule.mem_top)
    have hd₂ : d₂ = Module.finrank K A := by
      dsimp [d₂]
      rw [hV₂, LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl)]
    omega
  · have hV₂ : V₂ = ⊤ := eq_top_of_finrank_quotient_eq_zero V₂ h20
    have hV₃ : V₃ = ⊤ := eq_top_of_finrank_quotient_eq_zero V₃ h30
    have hV₁ : V₁ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot, ← Module.forall_dual_apply_eq_zero_iff K]
      intro φ
      simpa using hvan' x hx 1 (hV₂ ▸ Submodule.mem_top) φ (hV₃ ▸ Submodule.mem_top)
    have hd₁ : d₁ = Module.finrank K A := by
      dsimp [d₁]
      rw [hV₁, LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl)]
    omega

private def trivSqZeroExtLinearEquiv (K M : Type*) [CommSemiring K] [AddCommMonoid M]
    [Module K M] : TrivSqZeroExt K M ≃ₗ[K] K × M where
  toFun z := (z.fst, z.snd)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext
    · simp
    · simp
  right_inv p := by
    ext <;> simp

/-- For any field `K` and nonempty finite index type `ι`, the trivial square-zero extension
`TrivSqZeroExt K (ι → K)` has vector-space dimension `1 + Fintype.card ι` and algebra slice rank
`2`. -/
theorem algSliceRank_trivSqZeroExt_pi (K ι : Type*) [Field K] [Fintype ι] [Nonempty ι] :
    Module.finrank K (TrivSqZeroExt K (ι → K)) = 1 + Fintype.card ι ∧
      algSliceRank K (TrivSqZeroExt K (ι → K)) = 2 := by
  let e := trivSqZeroExtLinearEquiv K (ι → K)
  have hfin : Module.Finite K (TrivSqZeroExt K (ι → K)) := Module.Finite.equiv e.symm
  have hdim : Module.finrank K (TrivSqZeroExt K (ι → K)) = 1 + Fintype.card ι := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self, Module.finrank_pi]
  refine ⟨hdim, le_antisymm ?_ ?_⟩
  · rw [algSliceRank_def, LinearMap.trilinearSliceRank_le_iff]
    let f : TrivSqZeroExt K (ι → K) →ₗ[K] K := (TrivSqZeroExt.fstHom K K (ι → K)).toLinearMap
    let V : Submodule K (TrivSqZeroExt K (ι → K)) := LinearMap.ker f
    have hvan : (mulTrilinearForm K (TrivSqZeroExt K (ι → K))).IsVanishingTriple V V ⊤ := by
      rw [LinearMap.isVanishingTriple_iff]
      intro x hx y hy φ _
      have hx_eq : x = TrivSqZeroExt.inr x.snd := by
        have hx0 : x.fst = 0 := hx
        ext <;> simp [hx0]
      have hy_eq : y = TrivSqZeroExt.inr y.snd := by
        have hy0 : y.fst = 0 := hy
        ext <;> simp [hy0]
      rw [mulTrilinearForm_apply, hx_eq, hy_eq, TrivSqZeroExt.inr_mul_inr, map_zero]
    let eqV : (TrivSqZeroExt K (ι → K) ⧸ V) ≃ₗ[K] LinearMap.range f := f.quotKerEquivRange
    have hle1 : Module.finrank K (TrivSqZeroExt K (ι → K) ⧸ V) ≤ 1 :=
      (LinearEquiv.finrank_eq eqV).trans_le
        ((Submodule.finrank_le _).trans_eq (Module.finrank_self K))
    have htop0 : Module.finrank K
        (Module.Dual K (TrivSqZeroExt K (ι → K)) ⧸
          (⊤ : Submodule K (Module.Dual K (TrivSqZeroExt K (ι → K))))) = 0 := by
      have : Subsingleton (Module.Dual K (TrivSqZeroExt K (ι → K)) ⧸
          (⊤ : Submodule K (Module.Dual K (TrivSqZeroExt K (ι → K))))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.finrank_zero_of_subsingleton
    exact (LinearMap.hasTrilinearSliceRankLe_def _ 2).mpr
      ⟨V, V, ⊤, hvan, Module.Finite.equiv eqV.symm, Module.Finite.equiv eqV.symm,
        inferInstance, by omega⟩
  · have hpos : 0 < Fintype.card ι := Fintype.card_pos
    exact two_le_algSliceRank (by omega)

end AlgBaseChangeAndSquareZero

/-! ### 2. Nondegenerate Pairings and Block-Polynomial Minor Identity -/

section MatrixAlgebraHelpers

private lemma finrank_add_finrank_le_of_ker_eq_bot {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module K M₁] [Module K M₂]
    [Module.Finite K M₁] [Module.Finite K M₂]
    (B : M₁ →ₗ[K] M₂ →ₗ[K] K)
    (hker : LinearMap.ker B = ⊥)
    (hdim : Module.finrank K M₁ = Module.finrank K M₂)
    (U₁ : Submodule K M₁) (U₂ : Submodule K M₂)
    (horth : ∀ x ∈ U₁, ∀ y ∈ U₂, B x y = 0) :
    Module.finrank K U₁ + Module.finrank K U₂ ≤ Module.finrank K M₁ := by
  have hB_inj : Function.Injective B := LinearMap.ker_eq_bot.mp hker
  have hdim_dual : Module.finrank K M₁ = Module.finrank K (Module.Dual K M₂) :=
    hdim.trans (finrank_dual_eq K M₂).symm
  have hB_surj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dual).mp hB_inj
  obtain ⟨g, hg⟩ := U₂.subtype.exists_leftInverse_of_injective U₂.ker_subtype
  let q : M₁ →ₗ[K] Module.Dual K U₂ := U₂.subtype.dualMap.comp B
  have hq_surj : Function.Surjective q := by
    intro ψ
    obtain ⟨x, hx⟩ := hB_surj (ψ.comp g)
    refine ⟨x, ?_⟩
    ext y
    have hgy : g (U₂.subtype y) = y := LinearMap.congr_fun hg y
    change B x (U₂.subtype y) = ψ y
    rw [hx, LinearMap.comp_apply, hgy]
  have hrange : Module.finrank K (LinearMap.range q) = Module.finrank K U₂ := by
    rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, finrank_dual_eq]
  have hle_ker : U₁ ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext y
    exact horth x hx y.1 y.2
  have hker_le : Module.finrank K U₁ ≤ Module.finrank K (LinearMap.ker q) :=
    Submodule.finrank_mono hle_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker q
  omega

private lemma card_le_rank_of_det_submatrix_ne_zero {K m n κ : Type*} [Field K]
    [Finite m] [Fintype n] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n K) (r : κ ↪ m) (c : κ ↪ n)
    (hdet : (A.submatrix r c).det ≠ 0) :
    Fintype.card κ ≤ A.rank := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨e.toEmbedding.trans r, e.toEmbedding.trans c, ?_⟩
  have hsub : A.submatrix (e.toEmbedding.trans r) (e.toEmbedding.trans c) =
      (A.submatrix r c).submatrix e e := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]
  exact hdet

private lemma exists_eval_ne_zero_of_infinite {K : Type*} [Field K] [Infinite K]
    {p : Polynomial K} (hp : p ≠ 0) :
    ∃ t : K, p.eval t ≠ 0 := by
  by_contra! hall
  exact hp (Polynomial.funext fun t ↦ by simp [hall t])

private lemma det_fromBlocks_poly_minor {K : Type*} [Field K] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) Unit K)
    (C : Matrix Unit (Fin r) K) (δ : K) :
    let U : Matrix (Fin r) (Fin r) (Polynomial K) :=
      1 + (Polynomial.X : Polynomial K) • A.map Polynomial.C
    let B_P : Matrix (Fin r) Unit (Polynomial K) := B.map Polynomial.C
    let C_P : Matrix Unit (Fin r) (Polynomial K) := C.map Polynomial.C
    let D_P : Matrix Unit Unit (Polynomial K) := Matrix.of fun _ _ ↦ Polynomial.C δ
    (Matrix.fromBlocks U ((Polynomial.X : Polynomial K) • B_P)
        ((Polynomial.X : Polynomial K) • C_P) ((Polynomial.X : Polynomial K) • D_P)).det =
        Polynomial.X * U.det * Polynomial.C δ -
          Polynomial.X ^ 2 * ((C_P * U.adjugate * B_P) () ()) ∧
      Polynomial.eval 0 U.det = 1 ∧
      Polynomial.eval 0 ((C_P * U.adjugate * B_P) () ()) = (C * B) () () := by
  intro U B_P C_P D_P
  let ev0 : Polynomial K →+* K := Polynomial.evalRingHom 0
  have hevU : ev0.mapMatrix U = 1 := by
    ext a b
    by_cases hab : a = b <;> simp [U, ev0, Matrix.one_apply, hab]
  have hdetU0 : Polynomial.eval 0 U.det = 1 := by
    change ev0 U.det = 1
    rw [RingHom.map_det, hevU, Matrix.det_one]
  have hU_ne : U.det ≠ 0 := by
    intro h0
    have : Polynomial.eval 0 U.det = 0 := by simp [h0]
    exact one_ne_zero (hdetU0.symm.trans this)
  let M_poly := Matrix.fromBlocks U ((Polynomial.X : Polynomial K) • B_P)
    ((Polynomial.X : Polynomial K) • C_P) ((Polynomial.X : Polynomial K) • D_P)
  let L : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (Polynomial K) :=
    Matrix.fromBlocks 1 0 (-((Polynomial.X : Polynomial K) • (C_P * U.adjugate))) (U.det • 1)
  have hL_det : L.det = U.det := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_unique]
    simp
  let rhs : Polynomial K :=
    Polynomial.X * U.det * Polynomial.C δ - Polynomial.X ^ 2 * ((C_P * U.adjugate * B_P) () ())
  have hLM : L * M_poly =
      Matrix.fromBlocks U ((Polynomial.X : Polynomial K) • B_P) 0 (Matrix.of fun _ _ ↦ rhs) := by
    dsimp [L, M_poly]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · have hadj : (C_P * U.adjugate) * U = U.det • C_P := by
        rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
      ext ⟨⟩ k
      simp [Matrix.neg_mul, Matrix.smul_mul, hadj]
    · ext ⟨⟩ ⟨⟩
      simp only [D_P, rhs, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.one_mul,
        Matrix.of_apply, smul_eq_mul, Matrix.mul_assoc]
      ring_nf
  have hdet_eq : M_poly.det = rhs := by
    have hmul : U.det * M_poly.det = U.det * rhs := by
      calc U.det * M_poly.det = L.det * M_poly.det := by rw [hL_det]
        _ = (L * M_poly).det := (Matrix.det_mul L M_poly).symm
        _ = U.det * rhs := by
          rw [hLM, Matrix.det_fromBlocks_zero₂₁,
            Matrix.det_unique (Matrix.of fun _ _ : Unit ↦ rhs)]
          rfl
    exact mul_left_cancel₀ hU_ne hmul
  have hev_quad : Polynomial.eval 0 ((C_P * U.adjugate * B_P) () ()) = (C * B) () () := by
    have hmapB : B_P.map ev0 = B := by
      ext k ⟨⟩
      simp [B_P, ev0]
    have hmapC : C_P.map ev0 = C := by
      ext ⟨⟩ k
      simp [C_P, ev0]
    have hmapAdj : U.adjugate.map ev0 = 1 := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, hevU, Matrix.adjugate_one]
    have hentry : ev0 ((C_P * U.adjugate * B_P) () ()) =
        ((C_P.map ev0 * U.adjugate.map ev0 * B_P.map ev0) () ()) := by
      simp [Matrix.mul_apply, map_sum, map_mul]
    change ev0 ((C_P * U.adjugate * B_P) () ()) = (C * B) () ()
    rw [hentry, hmapC, hmapAdj, hmapB, Matrix.mul_one]
  exact ⟨hdet_eq, hdetU0, hev_quad⟩

private lemma trace_submatrix_equiv {n m R : Type*} [Fintype n] [Fintype m] [AddCommMonoid R]
    (e : n ≃ m) (M : Matrix m m R) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ M i i

private lemma rank_unit_mul_unit {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {P Q : Matrix n n K} (hP : IsUnit P) (hQ : IsUnit Q) (M : Matrix n n K) :
    (P * M * Q).rank = M.rank := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Q (P * M) hQdet,
    Matrix.rank_mul_eq_right_of_isUnit_det P M hPdet]

private lemma trace_basis_mul {K α β : Type*} [Semiring K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β K) (p : α) (q : β) :
    ((Matrix.of fun b a ↦ if b = q ∧ a = p then (1 : K) else 0) * M).trace = M p q := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro a _ hap
      simp [hap]
    · exact fun h ↦ absurd (Finset.mem_univ p) h
  · intro b _ hbq
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hbq]
  · exact fun h ↦ absurd (Finset.mem_univ q) h

private lemma trace_mul_basis {K α β : Type*} [Semiring K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β K) (p : α) (q : β) :
    (M * (Matrix.of fun b a ↦ if b = q ∧ a = p then (1 : K) else 0)).trace = M p q := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hbq
      simp [hbq]
    · exact fun h ↦ absurd (Finset.mem_univ q) h
  · intro a _ hap
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hap]
  · exact fun h ↦ absurd (Finset.mem_univ p) h

/-! ### 3. BCCGU Matrix Algebra Product Theorem -/

private theorem finrank_vanishing_triple_pi_matrix_le_of_infinite
    {K : Type*} [Field K] [Infinite K] {m : ℕ} (d : Fin m → ℕ)
    (V₁ V₂ V₃ : Submodule K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K))
    (hvan : ∀ x ∈ V₁, ∀ y ∈ V₂, ∀ z ∈ V₃,
      (∑ i : Fin m, (x i * y i * z i).trace) = 0) :
    Module.finrank K V₁ + Module.finrank K V₂ + Module.finrank K V₃ ≤
      2 * ∑ i : Fin m, (d i) ^ 2 := by
  classical
  have hrank_le : ∀ (X : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin m),
      (X i).rank ≤ d i := fun X i ↦ by
    simpa using Matrix.rank_le_card_height (X i)
  let S : Finset ℕ := (Finset.range (1 + ∑ i : Fin m, d i)).filter
    fun R ↦ ∃ X ∈ V₁, (∑ i : Fin m, (X i).rank) = R
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by omega), 0, V₁.zero_mem, ?_⟩
    simp
  let Rmax : ℕ := S.max' ⟨0, h0S⟩
  have hRmax_mem : Rmax ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  obtain ⟨X₀, hX₀_mem, hX₀_rank⟩ := (Finset.mem_filter.mp hRmax_mem).2
  have hmax_rank : ∀ X ∈ V₁, (∑ i : Fin m, (X i).rank) ≤ ∑ i : Fin m, (X₀ i).rank := by
    intro X hX
    rw [hX₀_rank]
    refine Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, X, hX, rfl⟩)
    have hsum_le : (∑ i : Fin m, (X i).rank) ≤ ∑ i : Fin m, d i :=
      Finset.sum_le_sum fun i _ ↦ hrank_le X i
    omega
  let r : Fin m → ℕ := fun i ↦ (X₀ i).rank
  let s : Fin m → ℕ := fun i ↦ Fintype.card (Fin (d i)) - r i
  have hrs : ∀ i : Fin m, r i + s i = d i := fun i ↦ by
    have hle := hrank_le X₀ i
    dsimp [r, s]
    rw [Fintype.card_fin]
    omega
  have hs_eq : ∀ i : Fin m, s i = d i - r i := fun i ↦ by
    dsimp [s]
    rw [Fintype.card_fin]
  have hcardN : ∀ i : Fin m, Fintype.card (Fin (r i) ⊕ Fin (s i)) = d i := fun i ↦ by
    simp [hrs i]
  have hnf : ∀ i : Fin m, ∃ (P₀ Q₀ : Matrix (Fin (d i)) (Fin (d i)) K)
      (e : Fin (d i) ≃ Fin (r i) ⊕ Fin (s i)),
      IsUnit P₀ ∧ IsUnit Q₀ ∧
      P₀ * X₀ i * Q₀ =
        (Matrix.fromBlocks (1 : Matrix (Fin (r i)) (Fin (r i)) K) 0 0 0).submatrix e e := by
    intro i
    obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form (X₀ i)
    exact ⟨V, U, e, hV, hU, h⟩
  choose P₀ Q₀ e hP₀ hQ₀ hPXQ using hnf
  let R_alg : ∀ i : Fin m,
      Matrix (Fin (d i)) (Fin (d i)) K ≃ₐ[K]
        Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K :=
    fun i ↦ Matrix.reindexAlgEquiv K K (e i)
  have hR_apply : ∀ (i : Fin m) (M : Matrix (Fin (d i)) (Fin (d i)) K),
      R_alg i M = M.submatrix (e i).symm (e i).symm := fun _ _ ↦ rfl
  let uP : ∀ i : Fin m, (Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K)ˣ :=
    fun i ↦ ((hP₀ i).map (R_alg i)).unit
  let uQ : ∀ i : Fin m, (Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K)ˣ :=
    fun i ↦ ((hQ₀ i).map (R_alg i)).unit
  let P_mat : ∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K :=
    fun i ↦ (uP i).val
  let P_inv : ∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K :=
    fun i ↦ (uP i).inv
  let Q_mat : ∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K :=
    fun i ↦ (uQ i).val
  let Q_inv : ∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K :=
    fun i ↦ (uQ i).inv
  have hP_mul : ∀ i, P_mat i * P_inv i = 1 := fun i ↦ (uP i).val_inv
  have hP_inv_mul : ∀ i, P_inv i * P_mat i = 1 := fun i ↦ (uP i).inv_val
  have hQ_mul : ∀ i, Q_mat i * Q_inv i = 1 := fun i ↦ (uQ i).val_inv
  have hQ_inv_mul : ∀ i, Q_inv i * Q_mat i = 1 := fun i ↦ (uQ i).inv_val
  let φ₁ : (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) ≃ₗ[K]
      (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) :=
    { toFun := fun x i ↦ P_mat i * R_alg i (x i) * Q_mat i
      invFun := fun y i ↦ (R_alg i).symm (P_inv i * y i * Q_inv i)
      map_add' := fun x₁ x₂ ↦ by
        funext i
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by
        funext i
        simp
      left_inv := fun x ↦ by
        funext i
        dsimp only
        have hmul : P_inv i * (P_mat i * R_alg i (x i) * Q_mat i) * Q_inv i = R_alg i (x i) := by
          calc P_inv i * (P_mat i * R_alg i (x i) * Q_mat i) * Q_inv i
              = (P_inv i * P_mat i) * R_alg i (x i) * (Q_mat i * Q_inv i) := by
                simp only [Matrix.mul_assoc]
            _ = R_alg i (x i) := by rw [hP_inv_mul i, hQ_mul i, Matrix.one_mul, Matrix.mul_one]
        rw [hmul, AlgEquiv.symm_apply_apply]
      right_inv := fun y ↦ by
        funext i
        dsimp only
        rw [AlgEquiv.apply_symm_apply]
        calc P_mat i * (P_inv i * y i * Q_inv i) * Q_mat i
            = (P_mat i * P_inv i) * y i * (Q_inv i * Q_mat i) := by simp only [Matrix.mul_assoc]
          _ = y i := by rw [hP_mul i, hQ_inv_mul i, Matrix.one_mul, Matrix.mul_one] }
  let φ₂ : (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) ≃ₗ[K]
      (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) :=
    { toFun := fun y i ↦ Q_inv i * R_alg i (y i)
      invFun := fun w i ↦ (R_alg i).symm (Q_mat i * w i)
      map_add' := fun y₁ y₂ ↦ by
        funext i
        simp [Matrix.mul_add]
      map_smul' := fun c y ↦ by
        funext i
        simp
      left_inv := fun y ↦ by
        funext i
        dsimp only
        rw [← Matrix.mul_assoc, hQ_mul i, Matrix.one_mul, AlgEquiv.symm_apply_apply]
      right_inv := fun w ↦ by
        funext i
        dsimp only
        rw [AlgEquiv.apply_symm_apply, ← Matrix.mul_assoc, hQ_inv_mul i, Matrix.one_mul] }
  let φ₃ : (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) ≃ₗ[K]
      (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) :=
    { toFun := fun z i ↦ R_alg i (z i) * P_inv i
      invFun := fun w i ↦ (R_alg i).symm (w i * P_mat i)
      map_add' := fun z₁ z₂ ↦ by
        funext i
        simp [Matrix.add_mul]
      map_smul' := fun c z ↦ by
        funext i
        simp
      left_inv := fun z ↦ by
        funext i
        dsimp only
        rw [Matrix.mul_assoc, hP_inv_mul i, Matrix.mul_one, AlgEquiv.symm_apply_apply]
      right_inv := fun w ↦ by
        funext i
        dsimp only
        rw [AlgEquiv.apply_symm_apply, Matrix.mul_assoc, hP_mul i, Matrix.mul_one] }
  let E₀ : ∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K :=
    fun i ↦ Matrix.fromBlocks (1 : Matrix (Fin (r i)) (Fin (r i)) K) 0 0 0
  have hφ₁_X₀ : φ₁ X₀ = E₀ := by
    funext i
    have h1 : P_mat i * R_alg i (X₀ i) * Q_mat i = R_alg i (P₀ i * X₀ i * Q₀ i) := by
      simp [P_mat, Q_mat, uP, uQ, map_mul, Matrix.mul_assoc]
    have h2 : R_alg i (P₀ i * X₀ i * Q₀ i) = E₀ i := by
      rw [hPXQ i, hR_apply]
      ext u v
      simp [E₀]
    exact h1.trans h2
  have hφ₁_rank : ∀ (x : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin m),
      (φ₁ x i).rank = (x i).rank := fun x i ↦ by
    dsimp [φ₁, P_mat, Q_mat]
    rw [rank_unit_mul_unit (uP i).isUnit (uQ i).isUnit, hR_apply, Matrix.rank_submatrix]
  have hφ_trace : ∀ (x y z : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) (i : Fin m),
      (φ₁ x i * φ₂ y i * φ₃ z i).trace = (x i * y i * z i).trace := fun x y z i ↦ by
    have hprod : φ₁ x i * φ₂ y i * φ₃ z i =
        P_mat i * R_alg i (x i * y i * z i) * P_inv i := by
      dsimp [φ₁, φ₂, φ₃]
      calc (P_mat i * R_alg i (x i) * Q_mat i) * (Q_inv i * R_alg i (y i)) *
            (R_alg i (z i) * P_inv i)
          = P_mat i * (R_alg i (x i) * ((Q_mat i * Q_inv i) * R_alg i (y i)) * R_alg i (z i)) *
              P_inv i := by simp only [Matrix.mul_assoc]
        _ = P_mat i * R_alg i (x i * y i * z i) * P_inv i := by
            rw [hQ_mul i, Matrix.one_mul]
            simp [map_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP_inv_mul i, Matrix.one_mul,
      hR_apply, trace_submatrix_equiv]
  let W₁ := V₁.map φ₁.toLinearMap
  let W₂ := V₂.map φ₂.toLinearMap
  let W₃ := V₃.map φ₃.toLinearMap
  have hE₀_mem : E₀ ∈ W₁ := hφ₁_X₀ ▸ Submodule.mem_map_of_mem hX₀_mem
  have hW₁_rank : ∀ X ∈ W₁, (∑ i : Fin m, (X i).rank) ≤ ∑ i : Fin m, r i := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [LinearEquiv.coe_coe]
    simp_rw [hφ₁_rank]
    exact hmax_rank x hx
  have hW_van : ∀ X ∈ W₁, ∀ Y ∈ W₂, ∀ Z ∈ W₃,
      (∑ i : Fin m, (X i * Y i * Z i).trace) = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    dsimp only [LinearEquiv.coe_coe]
    simp_rw [hφ_trace]
    exact hvan x hx y hy z hz
  -- Step A: Minor expansion on W₁ proves toBlocks₂₂ = 0 and toBlocks₂₁ * toBlocks₁₂ = 0.
  have hW₁_blocks : ∀ X ∈ W₁, ∀ i : Fin m,
      (X i).toBlocks₂₂ = 0 ∧ (X i).toBlocks₂₁ * (X i).toBlocks₁₂ = 0 := by
    intro X hX i
    let U_poly : ∀ j : Fin m, Matrix (Fin (r j)) (Fin (r j)) (Polynomial K) :=
      fun j ↦ 1 + (Polynomial.X : Polynomial K) • ((X j).toBlocks₁₁).map Polynomial.C
    have hU_ne : ∀ j : Fin m, (U_poly j).det ≠ 0 := by
      intro j h0
      let ev0 : Polynomial K →+* K := Polynomial.evalRingHom 0
      have hev1 : ev0.mapMatrix (U_poly j) = 1 := by
        ext a b
        by_cases hab : a = b <;> simp [U_poly, ev0, Matrix.one_apply, hab]
      have h1 : ev0 (U_poly j).det = 1 := by
        rw [RingHom.map_det, hev1, Matrix.det_one]
      have h0' : ev0 (U_poly j).det = 0 := by simp [h0]
      exact one_ne_zero (h1.symm.trans h0')
    have hprodU_ne : (∏ j : Fin m, (U_poly j).det) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hU_ne j
    have hminor_zero : ∀ (p q : Fin (s i)),
        let B_iq : Matrix (Fin (r i)) Unit K := Matrix.of fun k _ ↦ (X i).toBlocks₁₂ k q
        let C_ip : Matrix Unit (Fin (r i)) K := Matrix.of fun _ k ↦ (X i).toBlocks₂₁ p k
        let δ : K := (X i).toBlocks₂₂ p q
        let B_P := B_iq.map Polynomial.C
        let C_P := C_ip.map Polynomial.C
        let D_P : Matrix Unit Unit (Polynomial K) := Matrix.of fun _ _ ↦ Polynomial.C δ
        (Matrix.fromBlocks (U_poly i) ((Polynomial.X : Polynomial K) • B_P)
          ((Polynomial.X : Polynomial K) • C_P) ((Polynomial.X : Polynomial K) • D_P)).det = 0 := by
      intro p q B_iq C_ip δ B_P C_P D_P
      let M_poly := Matrix.fromBlocks (U_poly i) ((Polynomial.X : Polynomial K) • B_P)
        ((Polynomial.X : Polynomial K) • C_P) ((Polynomial.X : Polynomial K) • D_P)
      by_contra hM_ne
      have htot_ne : M_poly.det * (∏ j : Fin m, (U_poly j).det) ≠ 0 :=
        mul_ne_zero hM_ne hprodU_ne
      obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_infinite htot_ne
      rw [Polynomial.eval_mul, Polynomial.eval_prod] at ht
      have hMt : M_poly.det.eval t ≠ 0 := left_ne_zero_of_mul ht
      have hUt : ∀ j : Fin m, ((U_poly j).det).eval t ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ j)
      let Xt := E₀ + t • X
      have hXt_mem : Xt ∈ W₁ := W₁.add_mem hE₀_mem (W₁.smul_mem t hX)
      have hrank_j : ∀ j : Fin m, r j ≤ (Xt j).rank := by
        intro j
        let emb_j : Fin (r j) ↪ Fin (r j) ⊕ Fin (s j) := ⟨Sum.inl, Sum.inl_injective⟩
        refine (Fintype.card_fin (r j)).symm.trans_le
          (card_le_rank_of_det_submatrix_ne_zero (Xt j) emb_j emb_j ?_)
        let ev_t : Polynomial K →+* K := Polynomial.evalRingHom t
        have hsub_j : (Xt j).submatrix emb_j emb_j = ev_t.mapMatrix (U_poly j) := by
          ext a b
          by_cases hab : a = b <;>
            · simp [Xt, E₀, emb_j, U_poly, ev_t, hab, Matrix.toBlocks₁₁]
              ring
        rw [hsub_j, ← RingHom.map_det]
        exact hUt j
      have hrank_i : r i + 1 ≤ (Xt i).rank := by
        let rowEmb : Fin (r i) ⊕ Unit ↪ Fin (r i) ⊕ Fin (s i) :=
          ⟨Sum.map (fun x ↦ x) (fun _ ↦ p), Sum.map_injective.mpr ⟨Function.injective_id,
            fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
        let colEmb : Fin (r i) ⊕ Unit ↪ Fin (r i) ⊕ Fin (s i) :=
          ⟨Sum.map (fun x ↦ x) (fun _ ↦ q), Sum.map_injective.mpr ⟨Function.injective_id,
            fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
        have hcard_i : Fintype.card (Fin (r i) ⊕ Unit) = r i + 1 := by simp
        refine hcard_i ▸ card_le_rank_of_det_submatrix_ne_zero (Xt i) rowEmb colEmb ?_
        let ev_t : Polynomial K →+* K := Polynomial.evalRingHom t
        have hsub_i : (Xt i).submatrix rowEmb colEmb = ev_t.mapMatrix M_poly := by
          ext (a | ⟨⟩) (b | ⟨⟩)
          · by_cases hab : a = b <;>
              · simp [Xt, E₀, rowEmb, colEmb, M_poly, U_poly, ev_t, hab, Matrix.toBlocks₁₁]
                ring
          · simp [Xt, E₀, rowEmb, colEmb, M_poly, B_P, B_iq, ev_t, Matrix.toBlocks₁₂]
            ring
          · simp [Xt, E₀, rowEmb, colEmb, M_poly, C_P, C_ip, ev_t, Matrix.toBlocks₂₁]
            ring
          · simp [Xt, E₀, rowEmb, colEmb, M_poly, D_P, δ, ev_t, Matrix.toBlocks₂₂]
            ring
        rw [hsub_i, ← RingHom.map_det]
        exact hMt
      have hsum_gt : (∑ j : Fin m, r j) < ∑ j : Fin m, (Xt j).rank := by
        have hsplit1 := Finset.add_sum_erase Finset.univ (fun j ↦ r j) (Finset.mem_univ i)
        have hsplit2 := Finset.add_sum_erase Finset.univ (fun j ↦ (Xt j).rank) (Finset.mem_univ i)
        have hrest : ∑ j ∈ Finset.univ.erase i, r j ≤
            ∑ j ∈ Finset.univ.erase i, (Xt j).rank :=
          Finset.sum_le_sum fun j _ ↦ hrank_j j
        omega
      exact absurd (hW₁_rank Xt hXt_mem) (not_le_of_gt hsum_gt)
    have h22 : (X i).toBlocks₂₂ = 0 := by
      ext p q
      let B_iq : Matrix (Fin (r i)) Unit K := Matrix.of fun k _ ↦ (X i).toBlocks₁₂ k q
      let C_ip : Matrix Unit (Fin (r i)) K := Matrix.of fun _ k ↦ (X i).toBlocks₂₁ p k
      let δ : K := (X i).toBlocks₂₂ p q
      obtain ⟨hdet_eq, hU0, _⟩ := det_fromBlocks_poly_minor (X i).toBlocks₁₁ B_iq C_ip δ
      have h0 := hminor_zero p q
      dsimp only [U_poly] at h0
      rw [hdet_eq] at h0
      let Q₁ : Polynomial K := (U_poly i).det * Polynomial.C δ -
        Polynomial.X * (((C_ip.map Polynomial.C) * (U_poly i).adjugate *
          (B_iq.map Polynomial.C)) () ())
      have hfac : Polynomial.X * Q₁ = 0 := by
        simpa [Q₁, U_poly, mul_sub, mul_assoc, sq] using h0
      have hQ₁0 : Q₁ = 0 := (mul_eq_zero.mp hfac).resolve_left Polynomial.X_ne_zero
      have hevQ₁ : Q₁.eval 0 = 0 := by simp [hQ₁0]
      have hevQ₁_eq : Q₁.eval 0 = δ := by
        dsimp only [Q₁, U_poly]
        simp [hU0]
      exact hevQ₁_eq.symm.trans hevQ₁
    refine ⟨h22, ?_⟩
    ext p q
    rw [Matrix.zero_apply]
    let B_iq : Matrix (Fin (r i)) Unit K := Matrix.of fun k _ ↦ (X i).toBlocks₁₂ k q
    let C_ip : Matrix Unit (Fin (r i)) K := Matrix.of fun _ k ↦ (X i).toBlocks₂₁ p k
    obtain ⟨hdet_eq, _, hev_quad⟩ := det_fromBlocks_poly_minor (X i).toBlocks₁₁ B_iq C_ip 0
    have h0 := hminor_zero p q
    dsimp only [U_poly] at h0
    have hδ0 : (X i).toBlocks₂₂ p q = 0 := by simp [h22]
    rw [hδ0, hdet_eq] at h0
    simp only [Polynomial.C_0, mul_zero, zero_sub, neg_eq_zero] at h0
    have hX2_ne : (Polynomial.X : Polynomial K) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    have hQ₂0 := (mul_eq_zero.mp h0).resolve_left hX2_ne
    have hev0 : Polynomial.eval 0
        (((C_ip.map Polynomial.C) * (U_poly i).adjugate * (B_iq.map Polynomial.C)) () ()) = 0 := by
      simpa [U_poly] using congrArg (Polynomial.eval 0) hQ₂0
    have hCB : (C_ip * B_iq) () () = ((X i).toBlocks₂₁ * (X i).toBlocks₁₂) p q := by
      simp [C_ip, B_iq, Matrix.mul_apply]
    exact hCB.symm.trans (hev_quad.symm.trans hev0)
  -- Step B: Bound finrank K W₁ ≤ ∑ i, r i * d i via the nondegenerate off-diagonal pairing.
  let π_off : (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) →ₗ[K]
      (∀ i : Fin m, Matrix (Fin (r i)) (Fin (s i)) K) ×
        (∀ i : Fin m, Matrix (Fin (s i)) (Fin (r i)) K) :=
    { toFun := fun X ↦ (fun i ↦ (X i).toBlocks₁₂, fun i ↦ (X i).toBlocks₂₁)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f_off := π_off.domRestrict W₁
  let Ψ_off : ((∀ i : Fin m, Matrix (Fin (r i)) (Fin (s i)) K) ×
      (∀ i : Fin m, Matrix (Fin (s i)) (Fin (r i)) K)) →ₗ[K]
      ((∀ i : Fin m, Matrix (Fin (r i)) (Fin (s i)) K) ×
        (∀ i : Fin m, Matrix (Fin (s i)) (Fin (r i)) K)) →ₗ[K] K :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ i : Fin m, ((u.2 i * v.1 i).trace + (v.2 i * u.1 i).trace)
          map_add' := fun v₁ v₂ ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
              Matrix.trace_add]
            abel
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [mul_add] }
      map_add' := fun u₁ u₂ ↦ by
        refine LinearMap.ext fun v ↦ ?_
        change (∑ i : Fin m, (((u₁ + u₂).2 i * v.1 i).trace + (v.2 i * (u₁ + u₂).1 i).trace)) =
          (∑ i : Fin m, ((u₁.2 i * v.1 i).trace + (v.2 i * u₁.1 i).trace)) +
            (∑ i : Fin m, ((u₂.2 i * v.1 i).trace + (v.2 i * u₂.1 i).trace))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add,
          Matrix.trace_add]
        abel
      map_smul' := fun c u ↦ by
        refine LinearMap.ext fun v ↦ ?_
        change (∑ i : Fin m, (((c • u).2 i * v.1 i).trace + (v.2 i * (c • u).1 i).trace)) =
          c * ∑ i : Fin m, ((u.2 i * v.1 i).trace + (v.2 i * u.1 i).trace)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_add] }
  have hΨ_ker : LinearMap.ker Ψ_off = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    ext i p q
    · let E_qp : ∀ j : Fin m, Matrix (Fin (s j)) (Fin (r j)) K :=
        Pi.single i (Matrix.of fun a b ↦ if a = q ∧ b = p then (1 : K) else 0)
      have hv := LinearMap.congr_fun hu (0, E_qp)
      change (∑ x : Fin m,
        ((u.2 x * (0 : Matrix (Fin (r x)) (Fin (s x)) K)).trace + (E_qp x * u.1 x).trace)) = 0 at hv
      rw [Finset.sum_eq_single i] at hv
      · simpa [E_qp, trace_basis_mul] using hv
      · intro j _ hji
        simp [E_qp, Pi.single_eq_of_ne hji]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · let E_qp : ∀ j : Fin m, Matrix (Fin (r j)) (Fin (s j)) K :=
        Pi.single i (Matrix.of fun a b ↦ if a = q ∧ b = p then (1 : K) else 0)
      have hv := LinearMap.congr_fun hu (E_qp, 0)
      change (∑ x : Fin m,
        ((u.2 x * E_qp x).trace + ((0 : Matrix (Fin (s x)) (Fin (r x)) K) * u.1 x).trace)) = 0 at hv
      rw [Finset.sum_eq_single i] at hv
      · simpa [E_qp, trace_mul_basis] using hv
      · intro j _ hji
        simp [E_qp, Pi.single_eq_of_ne hji]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hOff_iso : ∀ x ∈ LinearMap.range f_off, ∀ y ∈ LinearMap.range f_off, Ψ_off x y = 0 := by
    rintro _ ⟨⟨X, hX⟩, rfl⟩ _ ⟨⟨X', hX'⟩, rfl⟩
    have hX0 := fun i ↦ (hW₁_blocks X hX i).2
    have hX'0 := fun i ↦ (hW₁_blocks X' hX' i).2
    have hsum0 := fun i ↦ (hW₁_blocks (X + X') (W₁.add_mem hX hX') i).2
    change (∑ i : Fin m, (((X i).toBlocks₂₁ * (X' i).toBlocks₁₂).trace +
      ((X' i).toBlocks₂₁ * (X i).toBlocks₁₂).trace)) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hexp : ((X + X') i).toBlocks₂₁ * ((X + X') i).toBlocks₁₂ =
        (X i).toBlocks₂₁ * (X i).toBlocks₁₂ +
        ((X i).toBlocks₂₁ * (X' i).toBlocks₁₂ + (X' i).toBlocks₂₁ * (X i).toBlocks₁₂) +
        (X' i).toBlocks₂₁ * (X' i).toBlocks₁₂ := by
      change ((X i).toBlocks₂₁ + (X' i).toBlocks₂₁) * ((X i).toBlocks₁₂ + (X' i).toBlocks₁₂) = _
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    have hmid :
        (X i).toBlocks₂₁ * (X' i).toBlocks₁₂ + (X' i).toBlocks₂₁ * (X i).toBlocks₁₂ = 0 := by
      have h := hsum0 i
      rw [hexp, hX0 i, hX'0 i, zero_add, add_zero] at h
      exact h
    simpa [Matrix.trace_add] using congrArg Matrix.trace hmid
  have hdim_Off : Module.finrank K
      ((∀ i : Fin m, Matrix (Fin (r i)) (Fin (s i)) K) ×
        (∀ i : Fin m, Matrix (Fin (s i)) (Fin (r i)) K)) = 2 * ∑ i : Fin m, r i * s i := by
    have h1 : Module.finrank K (∀ i : Fin m, Matrix (Fin (r i)) (Fin (s i)) K) =
        ∑ i : Fin m, r i * s i := by
      simp [Module.finrank_pi_fintype, Module.finrank_matrix]
    have h2 : Module.finrank K (∀ i : Fin m, Matrix (Fin (s i)) (Fin (r i)) K) =
        ∑ i : Fin m, r i * s i := by
      simp [Module.finrank_pi_fintype, Module.finrank_matrix, mul_comm]
    rw [Module.finrank_prod, h1, h2, two_mul]
  have hUoff_le : Module.finrank K (LinearMap.range f_off) ≤ ∑ i : Fin m, r i * s i := by
    have h2 := finrank_add_finrank_le_of_ker_eq_bot Ψ_off hΨ_ker rfl
      (LinearMap.range f_off) (LinearMap.range f_off) hOff_iso
    omega
  let π₁₁ : LinearMap.ker f_off →ₗ[K] ∀ i : Fin m, Matrix (Fin (r i)) (Fin (r i)) K :=
    { toFun := fun X i ↦ (X.1.1 i).toBlocks₁₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ₁₁_inj : Function.Injective π₁₁ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro X hX11
    rw [LinearMap.mem_ker] at hX11
    have hXoff : f_off X.1 = 0 := X.2
    have h12 : ∀ i, (X.1.1 i).toBlocks₁₂ = 0 := fun i ↦ congrFun (congrArg Prod.fst hXoff) i
    have h21 : ∀ i, (X.1.1 i).toBlocks₂₁ = 0 := fun i ↦ congrFun (congrArg Prod.snd hXoff) i
    have h22 : ∀ i, (X.1.1 i).toBlocks₂₂ = 0 := fun i ↦ (hW₁_blocks X.1.1 X.1.2 i).1
    have h11 : ∀ i, (X.1.1 i).toBlocks₁₁ = 0 := fun i ↦ congrFun hX11 i
    rw [Submodule.mem_bot]
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    have hfb := (Matrix.fromBlocks_toBlocks (X.1.1 i)).symm
    rw [h11 i, h12 i, h21 i, h22 i] at hfb
    simpa using hfb
  have hker_off_le : Module.finrank K (LinearMap.ker f_off) ≤ ∑ i : Fin m, (r i) ^ 2 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hπ₁₁_inj
    have hdim11 : Module.finrank K (∀ i : Fin m, Matrix (Fin (r i)) (Fin (r i)) K) =
        ∑ i : Fin m, (r i) ^ 2 := by
      simp [Module.finrank_pi_fintype, Module.finrank_matrix, sq]
    omega
  have hW₁_le : Module.finrank K W₁ ≤ ∑ i : Fin m, r i * d i := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f_off
    have hsum_eq : (∑ i : Fin m, r i * s i) + (∑ i : Fin m, (r i) ^ 2) =
        ∑ i : Fin m, r i * d i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc r i * s i + (r i) ^ 2 = r i * (r i + s i) := by ring
        _ = r i * d i := by rw [hrs i]
    omega
  -- Step C: Bound finrank K W₂ + finrank K W₃ via orthogonality against E₀ ∈ W₁.
  let π_top : (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) →ₗ[K]
      (∀ i : Fin m, Matrix (Fin (r i)) (Fin (r i) ⊕ Fin (s i)) K) :=
    { toFun := fun Y i p q ↦ Y i (Sum.inl p) q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π_left : (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) →ₗ[K]
      (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i)) K) :=
    { toFun := fun Z i q p ↦ Z i q (Sum.inl p)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_top_surj : Function.Surjective π_top := fun M ↦
    ⟨fun i a q ↦ Sum.casesOn a (fun p ↦ M i p q) (fun _ ↦ 0), rfl⟩
  have hπ_left_surj : Function.Surjective π_left := fun M ↦
    ⟨fun i q a ↦ Sum.casesOn a (fun p ↦ M i q p) (fun _ ↦ 0), rfl⟩
  have hdimB : Module.finrank K
      (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) =
      ∑ i : Fin m, (d i) ^ 2 := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix, hcardN, sq]
  have hdimTop : Module.finrank K (∀ i : Fin m, Matrix (Fin (r i)) (Fin (r i) ⊕ Fin (s i)) K) =
      ∑ i : Fin m, r i * d i := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix, hcardN]
  have hdimLeft : Module.finrank K (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i)) K) =
      ∑ i : Fin m, r i * d i := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix, hcardN, mul_comm]
  have hker_top : Module.finrank K (∀ i : Fin m, Matrix (Fin (r i)) (Fin (r i) ⊕ Fin (s i)) K) +
      Module.finrank K (LinearMap.ker π_top) =
      Module.finrank K (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π_top
    rwa [LinearMap.range_eq_top.mpr hπ_top_surj, finrank_top] at hrn
  have hker_left : Module.finrank K (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i)) K) +
      Module.finrank K (LinearMap.ker π_left) =
      Module.finrank K (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i) ⊕ Fin (s i)) K) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π_left
    rwa [LinearMap.range_eq_top.mpr hπ_left_surj, finrank_top] at hrn
  let f₂ := π_top.domRestrict W₂
  let f₃ := π_left.domRestrict W₃
  have hker_f₂ : Module.finrank K (LinearMap.ker f₂) ≤ Module.finrank K (LinearMap.ker π_top) := by
    let inc₂ : LinearMap.ker f₂ →ₗ[K] LinearMap.ker π_top :=
      { toFun := fun y ↦ ⟨y.1.1, y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := inc₂) fun a b hab ↦ ?_
    have hab' : a.1.1 = b.1.1 := congrArg (fun x : LinearMap.ker π_top ↦ x.1) hab
    exact Subtype.ext (Subtype.ext hab')
  have hker_f₃ : Module.finrank K (LinearMap.ker f₃) ≤ Module.finrank K (LinearMap.ker π_left) := by
    let inc₃ : LinearMap.ker f₃ →ₗ[K] LinearMap.ker π_left :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := inc₃) fun a b hab ↦ ?_
    have hab' : a.1.1 = b.1.1 := congrArg (fun x : LinearMap.ker π_left ↦ x.1) hab
    exact Subtype.ext (Subtype.ext hab')
  let Ψ_tl : (∀ i : Fin m, Matrix (Fin (r i)) (Fin (r i) ⊕ Fin (s i)) K) →ₗ[K]
      (∀ i : Fin m, Matrix (Fin (r i) ⊕ Fin (s i)) (Fin (r i)) K) →ₗ[K] K :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ i : Fin m, (u i * v i).trace
          map_add' := fun v₁ v₂ ↦ by simp [Matrix.mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
      map_add' := fun u₁ u₂ ↦ by
        refine LinearMap.ext fun v ↦ ?_
        change (∑ i : Fin m, ((u₁ + u₂) i * v i).trace) =
          (∑ i : Fin m, (u₁ i * v i).trace) + (∑ i : Fin m, (u₂ i * v i).trace)
        simp [Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        refine LinearMap.ext fun v ↦ ?_
        change (∑ i : Fin m, ((c • u) i * v i).trace) = c * ∑ i : Fin m, (u i * v i).trace
        simp [Finset.mul_sum] }
  have hΨ_tl_ker : LinearMap.ker Ψ_tl = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    ext i p q
    let E_qp : ∀ j : Fin m, Matrix (Fin (r j) ⊕ Fin (s j)) (Fin (r j)) K :=
      Pi.single i (Matrix.of fun a b ↦ if a = q ∧ b = p then (1 : K) else 0)
    have hv := LinearMap.congr_fun hu E_qp
    change (∑ x : Fin m, (u x * E_qp x).trace) = 0 at hv
    rw [Finset.sum_eq_single i] at hv
    · simpa [E_qp, trace_mul_basis] using hv
    · intro j _ hji
      simp [E_qp, Pi.single_eq_of_ne hji]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hΨ_tl_orth : ∀ u ∈ LinearMap.range f₂, ∀ v ∈ LinearMap.range f₃, Ψ_tl u v = 0 := by
    rintro _ ⟨⟨Y, hY⟩, rfl⟩ _ ⟨⟨Z, hZ⟩, rfl⟩
    have hE := hW_van E₀ hE₀_mem Y hY Z hZ
    have hterm : ∀ i : Fin m, ((f₂ ⟨Y, hY⟩) i * (f₃ ⟨Z, hZ⟩) i).trace =
        (E₀ i * Y i * Z i).trace := by
      intro i
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Fintype.sum_sum_type]
      have hzr : ∀ b : Fin (s i), (E₀ i * Y i * Z i) (Sum.inr b) (Sum.inr b) = 0 := by
        intro b
        simp [E₀, Matrix.mul_apply]
      rw [Finset.sum_eq_zero fun b _ ↦ hzr b, add_zero]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hE_inl : ∀ q : Fin (r i) ⊕ Fin (s i),
          (E₀ i * Y i) (Sum.inl p) q = Y i (Sum.inl p) q := by
        intro q
        simp [E₀, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      change (∑ q : Fin (r i) ⊕ Fin (s i), Y i (Sum.inl p) q * Z i q (Sum.inl p)) =
        ∑ q : Fin (r i) ⊕ Fin (s i), (E₀ i * Y i) (Sum.inl p) q * Z i q (Sum.inl p)
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hE_inl q]
    simpa [Ψ_tl, hterm] using hE
  have hrange23 : Module.finrank K (LinearMap.range f₂) + Module.finrank K (LinearMap.range f₃) ≤
      ∑ i : Fin m, r i * d i :=
    (finrank_add_finrank_le_of_ker_eq_bot Ψ_tl hΨ_tl_ker (hdimTop.trans hdimLeft.symm)
      (LinearMap.range f₂) (LinearMap.range f₃) hΨ_tl_orth).trans_eq hdimTop
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker f₂
  have hrn₃ := LinearMap.finrank_range_add_finrank_ker f₃
  have hrd_le : ∑ i : Fin m, r i * d i ≤ ∑ i : Fin m, (d i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact Nat.mul_le_mul_right (d i) (hrank_le X₀ i)
  have heq₁ : Module.finrank K W₁ = Module.finrank K V₁ :=
    Submodule.equivMapOfInjective _ φ₁.injective V₁ |>.symm.finrank_eq
  have heq₂ : Module.finrank K W₂ = Module.finrank K V₂ :=
    Submodule.equivMapOfInjective _ φ₂.injective V₂ |>.symm.finrank_eq
  have heq₃ : Module.finrank K W₃ = Module.finrank K V₃ :=
    Submodule.equivMapOfInjective _ φ₃.injective V₃ |>.symm.finrank_eq
  omega

private theorem algSliceRank_pi_matrix_fin_of_infinite {K : Type*} [Field K] [Infinite K]
    {m : ℕ} (d : Fin m → ℕ) :
    algSliceRank K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) = ∑ i : Fin m, (d i) ^ 2 := by
  have hdimA : Module.finrank K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) =
      ∑ i : Fin m, (d i) ^ 2 := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix, sq]
  refine le_antisymm (algSliceRank_le_finrank.trans_eq hdimA) ?_
  let trMap : (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) →ₗ[K]
      Module.Dual K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) :=
    { toFun := fun z ↦
        { toFun := fun w ↦ ∑ i : Fin m, (w i * z i).trace
          map_add' := fun w₁ w₂ ↦ by simp [Matrix.add_mul, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by simp [Finset.mul_sum] }
      map_add' := fun z₁ z₂ ↦ by
        refine LinearMap.ext fun w ↦ ?_
        change (∑ i : Fin m, (w i * (z₁ + z₂) i).trace) =
          (∑ i : Fin m, (w i * z₁ i).trace) + (∑ i : Fin m, (w i * z₂ i).trace)
        simp [Matrix.mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        refine LinearMap.ext fun w ↦ ?_
        change (∑ i : Fin m, (w i * (c • z) i).trace) = c * ∑ i : Fin m, (w i * z i).trace
        simp [Finset.mul_sum] }
  have htr_inj : Function.Injective trMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    ext i p q
    let E_qp : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (d j)) K :=
      Pi.single i (Matrix.of fun a b ↦ if a = q ∧ b = p then (1 : K) else 0)
    have hw := LinearMap.congr_fun hz E_qp
    change (∑ x : Fin m, (E_qp x * z x).trace) = 0 at hw
    rw [Finset.sum_eq_single i] at hw
    · simpa [E_qp, trace_basis_mul] using hw
    · intro j _ hji
      simp [E_qp, Pi.single_eq_of_ne hji]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  let eTrace : (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) ≃ₗ[K]
      Module.Dual K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) :=
    LinearEquiv.ofInjectiveOfFinrankEq trMap htr_inj
      (finrank_dual_eq K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)).symm
  let T := (mulTrilinearForm K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)).compl₁₂₃
    LinearMap.id LinearMap.id eTrace.toLinearMap
  have hT_eq : algSliceRank K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) =
      T.trilinearSliceRank := by
    rw [algSliceRank_def]
    exact (LinearMap.trilinearSliceRank_equiv_eq
      (mulTrilinearForm K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K))
      (LinearEquiv.refl K _) (LinearEquiv.refl K _) eTrace).symm
  rw [hT_eq, LinearMap.le_trilinearSliceRank_iff]
  intro s hs hbad
  rcases (LinearMap.hasTrilinearSliceRankLe_def T s).mp hbad with
    ⟨V₁, V₂, V₃, hvan, _, _, _, hsum⟩
  have hvan_iff := (LinearMap.isVanishingTriple_iff T V₁ V₂ V₃).mp hvan
  have hvan' : ∀ x ∈ V₁, ∀ y ∈ V₂, ∀ z ∈ V₃,
      (∑ i : Fin m, (x i * y i * z i).trace) = 0 := fun x hx y hy z hz ↦ by
    simpa [T, eTrace, trMap] using hvan_iff x hx y hy z hz
  have hv_le := finrank_vanishing_triple_pi_matrix_le_of_infinite d V₁ V₂ V₃ hvan'
  have hq₁ := Submodule.finrank_quotient_add_finrank V₁
  have hq₂ := Submodule.finrank_quotient_add_finrank V₂
  have hq₃ := Submodule.finrank_quotient_add_finrank V₃
  rw [hdimA] at hq₁ hq₂ hq₃
  omega

private noncomputable def matrixBaseChangeAlgEquiv (K L : Type*) [Field K] [Field L]
    [Algebra K L] (n : ℕ) :
    (L ⊗[K] Matrix (Fin n) (Fin n) K) ≃ₐ[L] Matrix (Fin n) (Fin n) L :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) K L).symm.toRingEquiv) fun l ↦ by
    change (matrixEquivTensor (Fin n) K L).symm (l ⊗ₜ[K] 1) = algebraMap L _ l
    rw [matrixEquivTensor_apply_symm, Matrix.map_one (algebraMap K L) (map_zero _) (map_one _)]
    simp [Algebra.algebraMap_eq_smul_one]

private noncomputable def piMatrixBaseChangeAlgEquiv (K L : Type*) [Field K] [Field L]
    [Algebra K L] {m : ℕ} (d : Fin m → ℕ) :
    (L ⊗[K] (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)) ≃ₐ[L]
      ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) L :=
  (Algebra.TensorProduct.piRight K L L fun i ↦ Matrix (Fin (d i)) (Fin (d i)) K).trans
    (AlgEquiv.piCongrRight fun i ↦ matrixBaseChangeAlgEquiv K L (d i))

end MatrixAlgebraHelpers

section MatrixAlgebraSliceRank

/-- **Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans Matrix Algebra Slice Rank Formula**:
over any field `K` (of arbitrary characteristic, finite or infinite) and finite index type `ι`,
the algebra slice rank of `∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) K` equals
`∑ i : ι, (d i) ^ 2`. -/
theorem algSliceRank_pi_matrix (K : Type*) [Field K] {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    algSliceRank K (∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) K) = ∑ i : ι, (d i) ^ 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d' : Fin (Fintype.card ι) → ℕ := fun j ↦ d (e.symm j)
  let eAlg : (∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) K) ≃ₐ[K]
      (∀ j : Fin (Fintype.card ι), Matrix (Fin (d' j)) (Fin (d' j)) K) :=
    AlgEquiv.piCongrLeft' K (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) K) e
  rw [eAlg.algSliceRank_eq]
  have hsum : (∑ j : Fin (Fintype.card ι), (d' j) ^ 2) = ∑ i : ι, (d i) ^ 2 :=
    Equiv.sum_comp e.symm fun i ↦ (d i) ^ 2
  rw [← hsum]
  have hdim : Module.finrank K
      (∀ j : Fin (Fintype.card ι), Matrix (Fin (d' j)) (Fin (d' j)) K) =
      ∑ j : Fin (Fintype.card ι), (d' j) ^ 2 := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix, sq]
  refine le_antisymm (algSliceRank_le_finrank.trans_eq hdim) ?_
  let L := AlgebraicClosure K
  have hL : algSliceRank L (∀ j : Fin (Fintype.card ι), Matrix (Fin (d' j)) (Fin (d' j)) L) =
      ∑ j : Fin (Fintype.card ι), (d' j) ^ 2 :=
    algSliceRank_pi_matrix_fin_of_infinite d'
  rw [← hL, ← (piMatrixBaseChangeAlgEquiv K L d').algSliceRank_eq]
  exact algSliceRank_baseChange_le

/-- Over any field `K`, a single matrix algebra `Matrix (Fin n) (Fin n) K` has algebra slice rank
`n ^ 2`. -/
theorem algSliceRank_matrix (K : Type*) [Field K] (n : ℕ) :
    algSliceRank K (Matrix (Fin n) (Fin n) K) = n ^ 2 := by
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] (Unit → Matrix (Fin n) (Fin n) K) :=
    { toFun := fun M _ ↦ M
      invFun := fun f ↦ f ()
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext ⟨⟩ a b; rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  simpa using e.algSliceRank_eq.trans (algSliceRank_pi_matrix K (fun _ : Unit ↦ n))

/-- Over any field `K` and finite family of finite-dimensional `K`-vector spaces `V i`, the
direct-product endomorphism algebra `∀ i : ι, Module.End K (V i)` has algebra slice rank
`∑ i : ι, (Module.finrank K (V i)) ^ 2`. -/
theorem algSliceRank_pi_end (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.Finite K (V i)] :
    algSliceRank K (∀ i : ι, Module.End K (V i)) =
      ∑ i : ι, (Module.finrank K (V i)) ^ 2 := by
  let e : (∀ i : ι, Module.End K (V i)) ≃ₐ[K]
      ∀ i : ι, Matrix (Fin (Module.finrank K (V i))) (Fin (Module.finrank K (V i))) K :=
    AlgEquiv.piCongrRight fun i ↦ LinearMap.toMatrixAlgEquiv (Module.finBasis K (V i))
  exact e.algSliceRank_eq.trans (algSliceRank_pi_matrix K fun i ↦ Module.finrank K (V i))

end MatrixAlgebraSliceRank

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete direct-product witness: `M₁(ℚ) × M₂(ℚ)` has algebra slice rank `1² + 2² = 5`. -/
theorem algSliceRank_pi_matrix_rat_one_two :
    algSliceRank ℚ (∀ i : Fin 2, Matrix (Fin (![1, 2] i)) (Fin (![1, 2] i)) ℚ) = 5 := by
  rw [algSliceRank_pi_matrix]
  decide

/-- Over any prime field `ZMod p`, `Matrix (Fin n) (Fin n) (ZMod p)` has algebra slice rank
`n ^ 2`. -/
theorem algSliceRank_matrix_zmod (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    algSliceRank (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) = n ^ 2 :=
  algSliceRank_matrix (ZMod p) n

/-- Unconditional characteristic-2 finite-field witness: `M₂(𝔽₂)` has `(2 : K) = 0` and
algebra slice rank `4`. -/
theorem exists_char_two_algSliceRank_matrix_finTwo :
    ∃ (K : Type) (hK : Field K),
      (2 : K) = 0 ∧
        @algSliceRank K (Matrix (Fin 2) (Fin 2) K) hK inferInstance inferInstance = 4 := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  let hF : Field (ZMod 2) := @ZMod.instField 2 h2
  refine ⟨ZMod 2, hF, rfl, ?_⟩
  simpa using @algSliceRank_matrix (ZMod 2) hF 2

/-- Strict-inequality witness separating `algSliceRank` from `Module.finrank`: the 3-dimensional
commutative local `ℚ`-algebra `TrivSqZeroExt ℚ (Fin 2 → ℚ)` has `finrank = 3` and
`algSliceRank = 2`. -/
theorem algSliceRank_trivSqZeroExt_rat_finTwo :
    Module.finrank ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ)) = 3 ∧
      algSliceRank ℚ (TrivSqZeroExt ℚ (Fin 2 → ℚ)) = 2 := by
  obtain ⟨hdim, hsr⟩ := algSliceRank_trivSqZeroExt_pi ℚ (Fin 2)
  refine ⟨?_, hsr⟩
  simpa using hdim

end Witnesses

end Algebra
