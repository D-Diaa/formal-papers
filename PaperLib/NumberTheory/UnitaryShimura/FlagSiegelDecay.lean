module

public import PaperLib.NumberTheory.UnitaryShimura.ThetaBochnerIntegrability
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rapid Decay of Unitary Cusp Forms Along Isotropic Flags on Siegel Chambers
Rapid polynomial decay for smooth cusp forms of moderate growth on Siegel reduction chambers
attached to proper chains of nonzero totally isotropic subspaces of nondegenerate Hermitian spaces,
and Siegel-domain Bochner integrability of global unitary theta lifts (Borel and Jacquet 1979,
Section 4, and Rallis 1984, Sections I--II).
-/
@[expose] public section
namespace UnitaryShimura.FlagSiegelDecay
open Matrix Submodule Module Complex MeasureTheory

/-! ### Part 1. Nondegenerate Hermitian Forms, Orthogonal Complements, and Isotropic Flags -/

/-- Nondegenerate Hermitian signature matrix (`Jᴴ = J` and `IsUnit J.det`). -/
def IsHermitianSignatureMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  J.IsHermitian ∧ IsUnit J.det
/-- Multiplication on `ℂ^n` by a Hermitian signature matrix is bijective. -/
lemma isHermitianSignatureMatrix_mulVec_bijective {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsHermitianSignatureMatrix J) : Function.Bijective J.mulVec :=
  ⟨Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).mpr hJ.2), fun y ↦
    ⟨J⁻¹ *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ.2, Matrix.one_mulVec]⟩⟩
/-- Hermitian sesquilinear pairing `⟨u, v⟩_J = u* J v` on `ℂ^n` (`def:hermitian_inner`). -/
def hermitianInner {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℂ :=
  dotProduct (star u) (J *ᵥ v)
/-- Left zero-annihilation of `hermitianInner` (`lem:hermitian_inner_sesquilinear`). -/
@[scoped simp] lemma hermitianInner_zero_left {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) : hermitianInner J 0 v = 0 := by simp [hermitianInner]
/-- Right zero-annihilation of `hermitianInner` (`lem:hermitian_inner_sesquilinear`). -/
@[scoped simp] lemma hermitianInner_zero_right {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) : hermitianInner J u 0 = 0 := by simp [hermitianInner]
/-- Sesquilinearity of `hermitianInner` (`lem:hermitian_inner_sesquilinear`). -/
lemma hermitianInner_sesquilinear {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (u₁ u₂ v₁ v₂ : Fin n → ℂ) :
    hermitianInner J (u₁ + u₂) v₁ = hermitianInner J u₁ v₁ + hermitianInner J u₂ v₁ ∧
      hermitianInner J u₁ (v₁ + v₂) = hermitianInner J u₁ v₁ + hermitianInner J u₁ v₂ ∧
      hermitianInner J (c • u₁) v₁ = star c * hermitianInner J u₁ v₁ ∧
      hermitianInner J u₁ (c • v₁) = c * hermitianInner J u₁ v₁ :=
  ⟨by simp [hermitianInner, add_dotProduct],
    by simp [hermitianInner, Matrix.mulVec_add, dotProduct_add],
    by simp [hermitianInner, star_smul, smul_dotProduct, smul_eq_mul],
    by simp [hermitianInner, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]⟩
/-- Conjugate-symmetry and diagonal reality (`lem:hermitian_inner_conj_symm`). -/
lemma hermitianInner_conj_symm {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsHermitianSignatureMatrix J) (u v : Fin n → ℂ) :
    star (hermitianInner J u v) = hermitianInner J v u ∧ (hermitianInner J u u).im = 0 := by
  have hsymm : ∀ x y : Fin n → ℂ, star (hermitianInner J x y) = hermitianInner J y x := fun x y ↦ by
    unfold hermitianInner
    rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hJ.1.eq, Matrix.dotProduct_mulVec]
  have him := congrArg Complex.im (hsymm u u)
  simp only [Complex.star_def, Complex.conj_im] at him
  exact ⟨hsymm u v, by linarith⟩
private lemma eq_zero_of_star_dotProduct_self {n : ℕ} {w : Fin n → ℂ}
    (hw : dotProduct (star w) w = 0) : w = 0 := by
  have hre := congrArg Complex.re hw
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.zero_re, Complex.re_sum] at hre
  have hsum : ∑ i : Fin n, Complex.normSq (w i) = 0 := hre ▸
    (Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]).symm
  ext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i))
/-- Nondegeneracy of `hermitianInner`: `∀ u, ⟨u, v⟩_J = 0` implies `v = 0`. -/
theorem eq_zero_of_forall_hermitianInner_eq_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsHermitianSignatureMatrix J) {v : Fin n → ℂ}
    (hv : ∀ u : Fin n → ℂ, hermitianInner J u v = 0) : v = 0 :=
  (isHermitianSignatureMatrix_mulVec_bijective hJ).1
    ((eq_zero_of_star_dotProduct_self (hv (J *ᵥ v))).trans (Matrix.mulVec_zero J).symm)
/-- Unitary preservation predicate `gᴴ * J * g = J` (`def:preserves_hermitian_form`). -/
def PreservesHermitianForm {n : ℕ} (J g : Matrix (Fin n) (Fin n) ℂ) : Prop := gᴴ * J * g = J
/-- Multiplicative closure and isometric action of `PreservesHermitianForm`. -/
lemma preservesHermitianForm_mul_and_isometry {n : ℕ} {J g₁ g₂ : Matrix (Fin n) (Fin n) ℂ}
    (hg₁ : PreservesHermitianForm J g₁) (hg₂ : PreservesHermitianForm J g₂) (u v : Fin n → ℂ) :
    PreservesHermitianForm J (g₁ * g₂) ∧
      hermitianInner J (g₁ *ᵥ u) (g₁ *ᵥ v) = hermitianInner J u v := by
  refine ⟨?_, ?_⟩
  · unfold PreservesHermitianForm at *
    calc
      (g₁ * g₂)ᴴ * J * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * J * g₁) * g₂ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = J := by rw [hg₁, hg₂]
  · unfold hermitianInner
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hg₁]
/-- Hermitian orthogonal complement `W^⊥ = {v ∈ ℂ^n | ∀ u ∈ W, ⟨u, v⟩_J = 0}`. -/
def isotropicOrtho {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ u ∈ W, hermitianInner J u v = 0}
  zero_mem' := fun _ _ ↦ by simp [hermitianInner]
  add_mem' := fun {v₁ v₂} hv₁ hv₂ u hu ↦ by
    rw [(hermitianInner_sesquilinear J 1 u u v₁ v₂).2.1, hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' := fun c {v} hv u hu ↦ by
    rw [(hermitianInner_sesquilinear J c u u v v).2.2.2, hv u hu, mul_zero]
/-- Inclusion reversal for `isotropicOrtho` (`lem:isotropic_ortho_antitone`). -/
lemma isotropicOrtho_antitone {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂) :
    isotropicOrtho J W₂ ≤ isotropicOrtho J W₁ :=
  fun _ hv u hu ↦ hv u (hW hu)
private def conjSubspace {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {w | star w ∈ W}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by simpa [star_add] using W.add_mem ha hb
  smul_mem' := fun c {a} ha ↦ by
    change star (c • a) ∈ W
    rw [star_smul]
    exact W.smul_mem (star c) ha
private lemma finrank_conjSubspace_eq {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) :
    finrank ℂ (conjSubspace W) = finrank ℂ W := by
  let eR : W ≃ₗ[ℝ] conjSubspace W :=
    { toFun := fun x ↦ ⟨star x.1, by
        change star (star x.1) ∈ W
        rw [star_star]
        exact x.2⟩
      invFun := fun y ↦ ⟨star y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (star_star x.1)
      right_inv := fun y ↦ Subtype.ext (star_star y.1)
      map_add' := fun x y ↦ Subtype.ext (star_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (funext fun i ↦ by simp [Complex.real_smul]) }
  have hR : finrank ℝ W = finrank ℝ (conjSubspace W) := LinearEquiv.finrank_eq eR
  have h1 := Module.finrank_mul_finrank ℝ ℂ W
  have h2 := Module.finrank_mul_finrank ℝ ℂ (conjSubspace W)
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h2.trans (hR.symm.trans h1.symm))
private def piDualEquiv (n : ℕ) : ((Fin n → ℂ) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun F i := F (Pi.single i 1)
  invFun y :=
    { toFun := fun x ↦ dotProduct x y
      map_add' := fun x₁ x₂ ↦ add_dotProduct x₁ x₂ y
      map_smul' := fun c x ↦ by simp [smul_dotProduct, smul_eq_mul] }
  left_inv F := LinearMap.ext fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℂ) :=
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum]
    simp [dotProduct, map_smul, smul_eq_mul]
  right_inv y := funext fun i ↦ by simp [dotProduct, Pi.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma finrank_dual_subspace_eq {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    finrank ℂ (U →ₗ[ℂ] ℂ) = finrank ℂ U := by
  have hinj_sub : ∀ S : Submodule ℂ (Fin n → ℂ), finrank ℂ S ≤ finrank ℂ (S →ₗ[ℂ] ℂ) := fun S ↦ by
    let ι : conjSubspace S →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
      { toFun := fun w ↦
          { toFun := fun s ↦ dotProduct w.1 s.1
            map_add' := fun s₁ s₂ ↦ dotProduct_add w.1 s₁.1 s₂.1
            map_smul' := fun c s ↦ by simp [dotProduct_smul, smul_eq_mul] }
        map_add' := fun w₁ w₂ ↦ LinearMap.ext fun s ↦ add_dotProduct w₁.1 w₂.1 s.1
        map_smul' := fun c w ↦ LinearMap.ext fun s ↦ by simp [smul_dotProduct, smul_eq_mul] }
    have hinj : Function.Injective ι := fun w₁ w₂ hw ↦ by
      have hdiff : ι (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
      have heval := LinearMap.congr_fun hdiff ⟨star (w₁ - w₂).1, (w₁ - w₂).2⟩
      change dotProduct (w₁ - w₂).1 (star (w₁ - w₂).1) = 0 at heval
      rw [dotProduct_comm] at heval
      exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_star_dotProduct_self heval))
    rw [← finrank_conjSubspace_eq S]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  obtain ⟨Q, hUQ⟩ := Submodule.exists_isCompl U
  let eProd := Submodule.prodEquivOfIsCompl U Q hUQ
  have hsum_sub : finrank ℂ U + finrank ℂ Q = n := by
    have heq := LinearEquiv.finrank_eq eProd
    rwa [Module.finrank_prod, Module.finrank_fin_fun ℂ] at heq
  let eSplit : ((Fin n → ℂ) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] ((U →ₗ[ℂ] ℂ) × (Q →ₗ[ℂ] ℂ)) :=
    { toFun := fun F ↦ ((F.comp eProd.toLinearMap).comp (LinearMap.inl ℂ U Q),
        (F.comp eProd.toLinearMap).comp (LinearMap.inr ℂ U Q))
      invFun := fun fg ↦ (fg.1.coprod fg.2).comp eProd.symm.toLinearMap
      left_inv := fun F ↦ LinearMap.ext fun x ↦ by
        change (F.comp eProd.toLinearMap) ((eProd.symm x).1, 0) +
          (F.comp eProd.toLinearMap) (0, (eProd.symm x).2) = F x
        rw [← map_add]
        simp
      right_inv := fun _ ↦ Prod.ext (LinearMap.ext fun _ ↦ by simp)
        (LinearMap.ext fun _ ↦ by simp)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsum_dual : finrank ℂ (U →ₗ[ℂ] ℂ) + finrank ℂ (Q →ₗ[ℂ] ℂ) = n := by
    have h1 := LinearEquiv.finrank_eq eSplit.symm
    have h2 := LinearEquiv.finrank_eq (piDualEquiv n)
    rw [Module.finrank_prod] at h1
    rw [Module.finrank_fin_fun ℂ] at h2
    exact h1.trans h2
  have hleU := hinj_sub U
  have hleQ := hinj_sub Q
  omega
/-- Exact rank-nullity theorem `dim_ℂ W + dim_ℂ W^⊥ = n` for Hermitian orthogonal complements. -/
theorem finrank_add_finrank_isotropicOrtho {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsHermitianSignatureMatrix J) (W : Submodule ℂ (Fin n → ℂ)) :
    finrank ℂ W + finrank ℂ (isotropicOrtho J W) = n := by
  let U := conjSubspace W
  let Φ : (Fin n → ℂ) →ₗ[ℂ] (U →ₗ[ℂ] ℂ) :=
    { toFun := fun v ↦
        { toFun := fun u ↦ dotProduct u.1 (J *ᵥ v)
          map_add' := fun u₁ u₂ ↦ add_dotProduct u₁.1 u₂.1 (J *ᵥ v)
          map_smul' := fun c u ↦ by simp [smul_dotProduct, smul_eq_mul] }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun u ↦ by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c v ↦
        LinearMap.ext fun u ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] }
  have hker : LinearMap.ker Φ = isotropicOrtho J W := by
    ext v
    change Φ v = 0 ↔ ∀ u ∈ W, hermitianInner J u v = 0
    rw [LinearMap.ext_iff]
    refine ⟨fun hv u hu ↦ hv ⟨star u, ?_⟩, fun hv u ↦ ?_⟩
    · change star (star u) ∈ W
      rwa [star_star]
    · change dotProduct u.1 (J *ᵥ v) = 0
      simpa [hermitianInner, star_star] using hv (star u.1) u.2
  have hsurj : Function.Surjective Φ := fun f ↦ by
    obtain ⟨Q, hUQ⟩ := Submodule.exists_isCompl U
    let F : (Fin n → ℂ) →ₗ[ℂ] ℂ := f.comp (U.projectionOnto Q hUQ)
    obtain ⟨v, hv⟩ := (isHermitianSignatureMatrix_mulVec_bijective hJ).2 (piDualEquiv n F)
    refine ⟨v, LinearMap.ext fun u ↦ ?_⟩
    have hinv : (piDualEquiv n).symm (piDualEquiv n F) u.1 = F u.1 := by simp
    change dotProduct u.1 (J *ᵥ v) = f u
    rw [hv, show dotProduct u.1 (piDualEquiv n F) = F u.1 from hinv]
    simp [F, Submodule.projectionOnto_apply_left hUQ u]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fin_fun ℂ,
    finrank_dual_subspace_eq U, finrank_conjSubspace_eq W] at hrn
/-- Nonzero totally isotropic subspace (`W ≠ ⊥` and `⟨u, v⟩_J = 0` on `W`), following Rallis. -/
def IsTotallyIsotropicSubspace {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) : Prop :=
  W ≠ ⊥ ∧ ∀ u ∈ W, ∀ v ∈ W, hermitianInner J u v = 0
/-- Dimension positivity and self-orthogonality `W ≤ W^⊥`. -/
lemma isTotallyIsotropicSubspace_pos_and_le_ortho {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    {W : Submodule ℂ (Fin n → ℂ)} (hW : IsTotallyIsotropicSubspace J W) :
    0 < finrank ℂ W ∧ W ≤ isotropicOrtho J W :=
  ⟨Nat.pos_of_ne_zero (fun h0 ↦ hW.1 (Submodule.finrank_eq_zero.mp h0)),
    fun _ hv u hu ↦ hW.2 u hu _ hv⟩
/-- Witt isotropic dimension bound `2 * dim_ℂ W ≤ n`. -/
theorem two_mul_finrank_le_of_isTotallyIsotropic {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsHermitianSignatureMatrix J) {W : Submodule ℂ (Fin n → ℂ)}
    (hW : IsTotallyIsotropicSubspace J W) : 2 * finrank ℂ W ≤ n := by
  have hle := Submodule.finrank_mono (isTotallyIsotropicSubspace_pos_and_le_ortho hW).2
  have hsum := finrank_add_finrank_isotropicOrtho hJ W
  omega
/-- Anisotropic obstruction on `J = 1` (`prop:not_totally_isotropic_one`). -/
theorem not_isTotallyIsotropic_one {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) :
    IsHermitianSignatureMatrix (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      ¬ IsTotallyIsotropicSubspace (1 : Matrix (Fin n) (Fin n) ℂ) W := by
  refine ⟨⟨Matrix.isHermitian_one, by simp⟩, fun hW ↦ ?_⟩
  obtain ⟨u, huW, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  exact hune (eq_zero_of_star_dotProduct_self (by simpa [hermitianInner] using hW.2 u huW u huW))
/-- Proper chain `W_0 < W_1 < ⋯ < W_{r-1}` of nonzero totally isotropic subspaces. -/
def IsotropicFlag {n r : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (W : Fin r → Submodule ℂ (Fin n → ℂ)) : Prop :=
  (∀ i : Fin r, IsTotallyIsotropicSubspace J (W i)) ∧ StrictMono W
/-- Strict dimension monotonicity and `i + 1 ≤ dim_ℂ W_i` along `IsotropicFlag`. -/
lemma isotropicFlag_finrank_strictMono_and_lower {n r : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    {W : Fin r → Submodule ℂ (Fin n → ℂ)} (hW : IsotropicFlag J W) :
    StrictMono (fun i : Fin r ↦ finrank ℂ (W i)) ∧
      ∀ i : Fin r, (i : ℕ) + 1 ≤ finrank ℂ (W i) := by
  have hmono : StrictMono (fun i : Fin r ↦ finrank ℂ (W i)) :=
    fun _ _ hij ↦ Submodule.finrank_lt_finrank_of_lt (hW.2 hij)
  refine ⟨hmono, fun ⟨k, hk⟩ ↦ ?_⟩
  induction k with
  | zero =>
    have hpos := (isTotallyIsotropicSubspace_pos_and_le_ortho (hW.1 ⟨0, hk⟩)).1
    change 0 + 1 ≤ finrank ℂ (W ⟨0, hk⟩)
    omega
  | succ m ihm =>
    have hm : m < r := Nat.lt_of_succ_lt hk
    have hprev : m + 1 ≤ finrank ℂ (W ⟨m, hm⟩) := ihm hm
    have hlt : finrank ℂ (W ⟨m, hm⟩) < finrank ℂ (W ⟨m + 1, hk⟩) :=
      hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    change (m + 1) + 1 ≤ finrank ℂ (W ⟨m + 1, hk⟩)
    omega
/-- Sharp Witt flag-length bound `2 * r ≤ n`, `r ≤ n`, and cross-step orthogonality. -/
theorem isotropicFlag_length_and_orthogonality {n r : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsHermitianSignatureMatrix J) {W : Fin r → Submodule ℂ (Fin n → ℂ)}
    (hW : IsotropicFlag J W) :
    2 * r ≤ n ∧ r ≤ n ∧
      ∀ (i j : Fin r) {u v : Fin n → ℂ}, u ∈ W i → v ∈ W j → hermitianInner J u v = 0 := by
  have h2r : 2 * r ≤ n := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · omega
    · have hlt : r - 1 < r := Nat.sub_lt hr Nat.one_pos
      have hstep := (isotropicFlag_finrank_strictMono_and_lower hW).2 ⟨r - 1, hlt⟩
      change (r - 1) + 1 ≤ finrank ℂ (W ⟨r - 1, hlt⟩) at hstep
      have hwitt := two_mul_finrank_le_of_isTotallyIsotropic hJ (hW.1 ⟨r - 1, hlt⟩)
      omega
  refine ⟨h2r, by omega, fun i j {u v} hu hv ↦ ?_⟩
  exact (hW.1 (max i j)).2 u (hW.2.monotone (le_max_left i j) hu) v
    (hW.2.monotone (le_max_right i j) hv)
/-- Split rank-`2m` antidiagonal hyperbolic Hermitian matrix (`def:split_hyperbolic_matrix`). -/
def splitHyperbolicMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0
/-- Involutivity and nondegeneracy of `splitHyperbolicMatrix m`. -/
theorem isHermitianSignatureMatrix_splitHyperbolic (m : ℕ) :
    splitHyperbolicMatrix m * splitHyperbolicMatrix m = 1 ∧
      IsHermitianSignatureMatrix (splitHyperbolicMatrix m) := by
  have hmul : splitHyperbolicMatrix m * splitHyperbolicMatrix m = 1 := by
    ext i k
    simp only [splitHyperbolicMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.rev i)]
    · simp [Fin.rev_rev, eq_comm]
    · intro j _ hj
      simp [hj]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  refine ⟨hmul, ?_, ?_⟩
  · ext i j
    simp only [splitHyperbolicMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : i = Fin.rev j
    · subst h
      simp [Fin.rev_rev]
    · have h' : j ≠ Fin.rev i := fun hj ↦ h (by rw [hj, Fin.rev_rev])
      simp [h, h']
  · exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
/-- Standard `k`-dimensional coordinate subspace `{u ∈ ℂ^(2m) | ∀ i ≥ k, u i = 0}`. -/
def standardIsotropicSubspace (m k : ℕ) : Submodule ℂ (Fin (2 * m) → ℂ) where
  carrier := {u | ∀ i : Fin (2 * m), k ≤ (i : ℕ) → u i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {u v} hu hv i hi ↦ by simp [hu i hi, hv i hi]
  smul_mem' := fun c {u} hu i hi ↦ by simp [hu i hi]
/-- Dimension `k` and total isotropy (`1 ≤ k ≤ m`) of `standardIsotropicSubspace m k`. -/
theorem standardIsotropicSubspace_properties {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    finrank ℂ (standardIsotropicSubspace m k) = k ∧
      IsTotallyIsotropicSubspace (splitHyperbolicMatrix m) (standardIsotropicSubspace m k) := by
  have hk2m : k ≤ 2 * m := by omega
  have hfr : finrank ℂ (standardIsotropicSubspace m k) = k := by
    let e : (Fin k → ℂ) ≃ₗ[ℂ] standardIsotropicSubspace m k :=
      { toFun := fun x ↦ ⟨fun i ↦ if hi : (i : ℕ) < k then x ⟨i, hi⟩ else 0,
          fun i hi ↦ by simp [Nat.not_lt.mpr hi]⟩
        invFun := fun u j ↦ u.1 ⟨j, Nat.lt_of_lt_of_le j.isLt hk2m⟩
        left_inv := fun x ↦ funext fun j ↦ by simp [j.isLt]
        right_inv := fun u ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hi : (i : ℕ) < k
          · simp [hi]
          · simp [hi, u.2 i (Nat.le_of_not_lt hi)]
        map_add' := fun x y ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hi : (i : ℕ) < k
          · simp [hi]
          · simp [hi]
        map_smul' := fun c x ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hi : (i : ℕ) < k
          · simp [hi]
          · simp [hi] }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun ℂ]
  have hne_bot : standardIsotropicSubspace m k ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfr
    omega
  refine ⟨hfr, hne_bot, fun u hu v hv ↦ ?_⟩
  unfold hermitianInner
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmul : (splitHyperbolicMatrix m *ᵥ v) i = v (Fin.rev i) := by
    simp only [splitHyperbolicMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.rev i)]
    · simp
    · exact fun j _ hj ↦ by simp [hj]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  change star (u i) * (splitHyperbolicMatrix m *ᵥ v) i = 0
  rw [hmul]
  by_cases hi : (i : ℕ) < k
  · have hrev : k ≤ (Fin.rev i : ℕ) := by
      rw [Fin.val_rev]
      omega
    rw [hv (Fin.rev i) hrev, mul_zero]
  · rw [hu i (Nat.le_of_not_lt hi), star_zero, zero_mul]
/-- Standard maximal proper isotropic flag of length `m` in `(ℂ^(2m), splitHyperbolicMatrix m)`. -/
def standardMaximalIsotropicFlag (m : ℕ) : Fin m → Submodule ℂ (Fin (2 * m) → ℂ) :=
  fun i ↦ standardIsotropicSubspace m ((i : ℕ) + 1)
/-- `standardMaximalIsotropicFlag m` is a proper isotropic flag attaining Witt length `m`. -/
theorem isotropicFlag_standardMaximalIsotropicFlag (m : ℕ) :
    IsotropicFlag (splitHyperbolicMatrix m) (standardMaximalIsotropicFlag m) := by
  refine ⟨fun i ↦ (standardIsotropicSubspace_properties (Nat.le_add_left 1 i) (by omega)).2, ?_⟩
  intro i j hij
  refine lt_of_le_of_ne (fun u hu idx hidx ↦ hu idx (by omega)) fun heq ↦ ?_
  have hfi := (standardIsotropicSubspace_properties (m := m) (k := (i : ℕ) + 1)
    (Nat.le_add_left 1 i) (by omega)).1
  have hfj := (standardIsotropicSubspace_properties (m := m) (k := (j : ℕ) + 1)
    (Nat.le_add_left 1 j) (by omega)).1
  have heqf := congrArg (fun S : Submodule ℂ (Fin (2 * m) → ℂ) ↦ finrank ℂ S) heq
  change finrank ℂ (standardIsotropicSubspace m ((i : ℕ) + 1)) =
    finrank ℂ (standardIsotropicSubspace m ((j : ℕ) + 1)) at heqf
  rw [hfi, hfj] at heqf
  have hij_val : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  omega
/-- Ground producer 1: rank-1 isotropic line in `U(1, 1)` (`def:split_rank_two_isotropic_line`). -/
def splitRankTwoIsotropicLine : Submodule ℂ (Fin 2 → ℂ) := standardIsotropicSubspace 1 1
/-- Verification of the rank-1 isotropic line in split `U(1, 1)`. -/
theorem splitRankTwo_isotropicLine_properties :
    IsHermitianSignatureMatrix (splitHyperbolicMatrix 1) ∧
      IsTotallyIsotropicSubspace (splitHyperbolicMatrix 1) splitRankTwoIsotropicLine ∧
      finrank ℂ splitRankTwoIsotropicLine = 1 := by
  have hp := standardIsotropicSubspace_properties (m := 1) (k := 1) le_rfl le_rfl
  exact ⟨(isHermitianSignatureMatrix_splitHyperbolic 1).2, hp.2, hp.1⟩
/-- Ground producer 2: 2-step proper isotropic flag in split `U(2, 2)`. -/
def splitRankFourTwoStepFlag : Fin 2 → Submodule ℂ (Fin 4 → ℂ) := standardMaximalIsotropicFlag 2
/-- Verification of the 2-step proper isotropic flag in split `U(2, 2)`. -/
theorem splitRankFour_twoStepFlag_properties :
    IsHermitianSignatureMatrix (splitHyperbolicMatrix 2) ∧
      IsotropicFlag (splitHyperbolicMatrix 2) splitRankFourTwoStepFlag ∧
      finrank ℂ (splitRankFourTwoStepFlag 0) = 1 ∧
      finrank ℂ (splitRankFourTwoStepFlag 1) = 2 :=
  ⟨(isHermitianSignatureMatrix_splitHyperbolic 2).2,
    isotropicFlag_standardMaximalIsotropicFlag 2,
    (standardIsotropicSubspace_properties (m := 2) (k := 1) le_rfl (by decide)).1,
    (standardIsotropicSubspace_properties (m := 2) (k := 2) (by decide) le_rfl).1⟩

/-! ### Part 2. Siegel Reduction Chambers, Root Telescoping, and Parabolic Unipotent Scaling -/

/-- Positivity predicate `∀ i, 0 < a_i` on Levi coordinates (`def:positive_levi_torus`). -/
def IsPositiveLeviTorus {r : ℕ} (a : Fin r → ℝ) : Prop := ∀ i : Fin r, 0 < a i
/-- Adjacent Levi simple-root ratio `a_i / a_{i+1}` (`def:simple_root_ratio`). -/
noncomputable def simpleRootRatio {r : ℕ} (a : Fin r → ℝ) (i : ℕ) (hi : i + 1 < r) : ℝ :=
  a ⟨i, Nat.lt_of_succ_lt hi⟩ / a ⟨i + 1, hi⟩
/-- Boundary Siegel root weight `a_{r-1}` (`def:boundary_root_weight`). -/
def boundaryRootWeight {r : ℕ} (hr : 0 < r) (a : Fin r → ℝ) : ℝ :=
  a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
/-- Unified `k`-th simple parabolic root character `α_k(a)` (`def:parabolic_simple_root`). -/
noncomputable def parabolicSimpleRoot {r : ℕ} (a : Fin r → ℝ) (k : Fin r) : ℝ :=
  if hk : (k : ℕ) + 1 < r then a k / a ⟨(k : ℕ) + 1, hk⟩ else a k
/-- Standard Siegel reduction chamber `InSiegelChamber t₀ a`. -/
def InSiegelChamber {r : ℕ} (t₀ : ℝ) (a : Fin r → ℝ) : Prop := 0 < t₀ ∧
    (∀ (i : ℕ) (hi : i + 1 < r), t₀ ≤ simpleRootRatio a i hi) ∧
    (∀ hr : 0 < r, t₀ ≤ boundaryRootWeight hr a)
/-- Positivity and exponential lower bound `t₀^(r - i) ≤ a_i` on `InSiegelChamber t₀ a`. -/
lemma inSiegelChamber_coord_pos_and_pow {r : ℕ} {t₀ : ℝ} {a : Fin r → ℝ}
    (ha : InSiegelChamber t₀ a) :
    IsPositiveLeviTorus a ∧ ∀ i : Fin r, t₀ ^ (r - (i : ℕ)) ≤ a i := by
  have hboth : ∀ i : Fin r, 0 < a i ∧ t₀ ^ (r - (i : ℕ)) ≤ a i := fun i ↦ by
    have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
    suffices hrec : ∀ d : ℕ, ∀ j : Fin r, r - 1 - (j : ℕ) = d →
        0 < a j ∧ t₀ ^ (r - (j : ℕ)) ≤ a j from hrec (r - 1 - (i : ℕ)) i rfl
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj_val : (j : ℕ) = r - 1 := by omega
      have hj_eq : j = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := Fin.ext hj_val
      rw [hj_eq]
      have hbound : t₀ ≤ a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := ha.2.2 hr
      have hexp : r - (r - 1) = 1 := by omega
      change 0 < a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ∧
        t₀ ^ (r - (r - 1)) ≤ a ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      rw [hexp, pow_one]
      exact ⟨lt_of_lt_of_le ha.1 hbound, hbound⟩
    | succ d ih =>
      intro j hj
      have hjlt : (j : ℕ) + 1 < r := by omega
      have hd_next : r - 1 - ((j : ℕ) + 1) = d := by omega
      obtain ⟨hpos_next, hpow_next⟩ := ih ⟨(j : ℕ) + 1, hjlt⟩ hd_next
      have hmul : t₀ * a ⟨(j : ℕ) + 1, hjlt⟩ ≤ a j := (le_div_iff₀ hpos_next).mp (ha.2.1 j hjlt)
      have hexp : r - (j : ℕ) = (r - ((j : ℕ) + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      exact ⟨lt_of_lt_of_le (mul_pos ha.1 hpos_next) hmul,
        le_trans (mul_le_mul_of_nonneg_left hpow_next (le_of_lt ha.1)) hmul⟩
  exact ⟨fun i ↦ (hboth i).1, fun i ↦ (hboth i).2⟩
/-- Equivalence between `InSiegelChamber t₀ a` and `t₀ ≤ parabolicSimpleRoot a k`. -/
lemma inSiegelChamber_iff_parabolicSimpleRoot {r : ℕ} (t₀ : ℝ) (a : Fin r → ℝ) :
    InSiegelChamber t₀ a ↔ 0 < t₀ ∧ ∀ k : Fin r, t₀ ≤ parabolicSimpleRoot a k := by
  refine ⟨fun ha ↦ ⟨ha.1, fun k ↦ ?_⟩, fun ⟨ht₀, hall⟩ ↦ ⟨ht₀, fun i hi ↦ ?_, fun hr ↦ ?_⟩⟩
  · unfold parabolicSimpleRoot
    split_ifs with hk
    · exact ha.2.1 k hk
    · have hr : 0 < r := Nat.zero_lt_of_lt k.isLt
      have hk_val : (k : ℕ) = r - 1 := by omega
      have hk_eq : k = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := Fin.ext hk_val
      rw [hk_eq]
      exact ha.2.2 hr
  · simpa [parabolicSimpleRoot, hi, simpleRootRatio] using hall ⟨i, Nat.lt_of_succ_lt hi⟩
  · have hnot : ¬ (r - 1) + 1 < r := by omega
    simpa [parabolicSimpleRoot, hnot, boundaryRootWeight] using
      hall ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
private lemma prod_parabolicSimpleRoot_step :
    ∀ (m : ℕ) (a : Fin (m + 1) → ℝ), IsPositiveLeviTorus a →
      (∏ k : Fin (m + 1), parabolicSimpleRoot a k) = a 0
  | 0, a, _ => by
    rw [Fin.prod_univ_one]
    simp [parabolicSimpleRoot]
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ]
    let a' : Fin (m + 1) → ℝ := fun k ↦ a k.succ
    have h0 : parabolicSimpleRoot a 0 = a 0 / a' 0 := by
      unfold parabolicSimpleRoot
      have h1 : ((0 : Fin (m + 1 + 1)) : ℕ) + 1 < m + 1 + 1 := by simp
      simp only [h1, ↓reduceDIte, a']
      rfl
    have hsucc : (fun k : Fin (m + 1) ↦ parabolicSimpleRoot a k.succ) =
        parabolicSimpleRoot a' := funext fun k ↦ by
      unfold parabolicSimpleRoot a'
      simp only [Fin.val_succ]
      by_cases hk : (k : ℕ) + 1 < m + 1
      · have hk' : (k : ℕ) + 1 + 1 < m + 1 + 1 := Nat.succ_lt_succ hk
        simp only [hk, hk', ↓reduceDIte]
        rfl
      · have hk' : ¬ (k : ℕ) + 1 + 1 < m + 1 + 1 := fun h ↦ hk (Nat.lt_of_succ_lt_succ h)
        simp [hk, hk']
    rw [h0, hsucc, prod_parabolicSimpleRoot_step m a' (fun k ↦ ha k.succ)]
    exact div_mul_cancel₀ (a 0) (ha (Fin.succ 0)).ne'
/-- Telescoping product `∏_{k < r} α_k(a) = a_0` (`lem:prod_parabolic_simple_root_eq_top`). -/
lemma prod_parabolicSimpleRoot_eq_top {r : ℕ} [NeZero r] {a : Fin r → ℝ}
    (ha : IsPositiveLeviTorus a) :
    (∏ k : Fin r, parabolicSimpleRoot a k) = a 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (NeZero.pos r)
  exact prod_parabolicSimpleRoot_step m a ha
/-- Transitive root-ratio telescoping `a_j * t₀^(j - i) ≤ a_i` (`i ≤ j`) on `InSiegelChamber`. -/
theorem siegel_coord_ratio_ge {r : ℕ} {t₀ : ℝ} {a : Fin r → ℝ}
    (ha : InSiegelChamber t₀ a) {i j : Fin r} (hij : i ≤ j) :
    a j * t₀ ^ ((j : ℕ) - (i : ℕ)) ≤ a i := by
  have hpos := (inSiegelChamber_coord_pos_and_pow ha).1
  suffices hstep : ∀ d : ℕ, ∀ p q : Fin r, (p : ℕ) + d = (q : ℕ) → a q * t₀ ^ d ≤ a p from
    hstep ((j : ℕ) - (i : ℕ)) i j (Nat.add_sub_of_le (Fin.le_def.mp hij))
  intro d
  induction d with
  | zero =>
    intro p q hpq
    have heq : p = q := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    intro p q hpq
    have hp1 : (p : ℕ) + 1 < r := by omega
    have hd' : ((p : ℕ) + 1) + d = (q : ℕ) := by omega
    have hih := ih ⟨(p : ℕ) + 1, hp1⟩ q hd'
    have hmul : t₀ * a ⟨(p : ℕ) + 1, hp1⟩ ≤ a p :=
      (le_div_iff₀ (hpos ⟨(p : ℕ) + 1, hp1⟩)).mp (ha.2.1 p hp1)
    calc
      a q * t₀ ^ (d + 1) = t₀ * (a q * t₀ ^ d) := by ring
      _ ≤ t₀ * a ⟨(p : ℕ) + 1, hp1⟩ := mul_le_mul_of_nonneg_left hih (le_of_lt ha.1)
      _ ≤ a p := hmul
/-- Chamber height `maxCoord a = max_{i : Fin r} a_i` (`def:max_coord`). -/
noncomputable def maxCoord {r : ℕ} [NeZero r] (a : Fin r → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty a
/-- Attainment, coordinate dominance, and positivity of `maxCoord a` on `InSiegelChamber`. -/
lemma maxCoord_properties {r : ℕ} [NeZero r] {t₀ : ℝ} {a : Fin r → ℝ}
    (ha : InSiegelChamber t₀ a) :
    (∀ i : Fin r, a i ≤ maxCoord a) ∧ (∃ i : Fin r, a i = maxCoord a) ∧
      t₀ ≤ maxCoord a ∧ 0 < maxCoord a := by
  have hle : ∀ i : Fin r, a i ≤ maxCoord a := fun i ↦ Finset.le_sup' a (Finset.mem_univ i)
  obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  have hr : 0 < r := NeZero.pos r
  have ht0_le : t₀ ≤ maxCoord a := le_trans (ha.2.2 hr) (hle ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
  exact ⟨hle, ⟨idx, hidx.symm⟩, ht0_le, lt_of_lt_of_le ha.1 ht0_le⟩
/-- Top-coordinate dominance on Siegel chambers (`maxCoord a` vs `a 0`). -/
theorem flag_root_gap_lower_bound {r : ℕ} [NeZero r] {t₀ : ℝ} {a : Fin r → ℝ}
    (ha : InSiegelChamber t₀ a) :
    maxCoord a * (min t₀ 1) ^ (r - 1) ≤ a 0 ∧
      (min t₀ 1) ^ r * (1 + maxCoord a) ≤ 2 * a 0 := by
  have hr : 0 < r := NeZero.pos r
  let c := min t₀ 1
  have hc_pos : 0 < c := lt_min ha.1 zero_lt_one
  have hc_le_one : c ≤ 1 := min_le_right t₀ 1
  obtain ⟨_, ⟨j, hj⟩, ht0_max, hmax_pos⟩ := maxCoord_properties ha
  have hgap : maxCoord a * c ^ (r - 1) ≤ a 0 := by
    rw [← hj]
    have hpos_j : 0 < a j := (inSiegelChamber_coord_pos_and_pow ha).1 j
    have hpow : c ^ (r - 1) ≤ t₀ ^ (j : ℕ) :=
      le_trans (pow_le_pow_of_le_one (le_of_lt hc_pos) hc_le_one (by omega))
        (pow_le_pow_left₀ (le_of_lt hc_pos) (min_le_left t₀ 1) (j : ℕ))
    have htele := siegel_coord_ratio_ge ha (Fin.zero_le j)
    rw [Fin.val_zero, Nat.sub_zero] at htele
    exact le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hpos_j)) htele
  refine ⟨hgap, ?_⟩
  have hc_le_max : c ≤ maxCoord a := le_trans (min_le_left t₀ 1) ht0_max
  have hstep1 : c * (1 + maxCoord a) ≤ 2 * maxCoord a := by
    have hcm := mul_le_mul_of_nonneg_right hc_le_one (le_of_lt hmax_pos)
    linarith
  have hcr : c ^ r = c ^ (r - 1) * c := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    exact pow_succ c (r - 1)
  have hc_pow : c ^ r * (1 + maxCoord a) = c ^ (r - 1) * (c * (1 + maxCoord a)) := by
    rw [hcr]
    ring
  have hbound := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg (le_of_lt hc_pos) (r - 1))
  linarith [hc_pow, hbound]
/-- Hermitian center root character `β_0(a) = (a_0)^2` (`def:hermitian_center_root`). -/
def hermitianCenterRoot {r : ℕ} [NeZero r] (a : Fin r → ℝ) : ℝ := (a 0) ^ 2
/-- Partial flag step weight `∑_{i ≤ k} a_i` (`def:flag_step_weight`). -/
def flagStepWeight {r : ℕ} (a : Fin r → ℝ) (k : Fin r) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≤ k), a i
/-- Quadratic and linear height dominance for `hermitianCenterRoot` and `flagStepWeight`. -/
lemma root_weights_dominate_height {r : ℕ} [NeZero r] {t₀ : ℝ} {a : Fin r → ℝ}
    (ha : InSiegelChamber t₀ a) (k : Fin r) :
    (min t₀ 1) ^ (2 * r) * (1 + maxCoord a) ^ 2 ≤ 4 * hermitianCenterRoot a ∧
      0 < hermitianCenterRoot a ∧
      maxCoord a * (min t₀ 1) ^ (r - 1) ≤ flagStepWeight a k := by
  have hpos := (inSiegelChamber_coord_pos_and_pow ha).1
  obtain ⟨hgap, hlin⟩ := flag_root_gap_lower_bound ha
  have hc_nn : 0 ≤ (min t₀ 1) ^ r * (1 + maxCoord a) := by
    have hc : 0 < min t₀ 1 := lt_min ha.1 zero_lt_one
    have hm : 0 < maxCoord a := (maxCoord_properties ha).2.2.2
    positivity
  have hsq := pow_le_pow_left₀ hc_nn hlin 2
  have ha0_le : a 0 ≤ flagStepWeight a k :=
    Finset.single_le_sum (fun i _ ↦ le_of_lt (hpos i)) (by simp)
  refine ⟨?_, pow_pos (hpos 0) 2, le_trans hgap ha0_le⟩
  unfold hermitianCenterRoot
  have hexp : (min t₀ 1) ^ (2 * r) * (1 + maxCoord a) ^ 2 =
      ((min t₀ 1) ^ r * (1 + maxCoord a)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm r 2]
  linarith [hexp, hsq]
/-- Borel–Jacquet parabolic simple-root jump lemma (Borel and Jacquet (1979), Lemma 4.4). -/
theorem exists_parabolic_root_dominating_max {r : ℕ} [NeZero r] {t₀ : ℝ} {a : Fin r → ℝ}
    (ha : InSiegelChamber t₀ a) :
    ∃ k : Fin r, maxCoord a * (min t₀ 1) ^ (r - 1) ≤ (parabolicSimpleRoot a k) ^ r := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (parabolicSimpleRoot a)
  refine ⟨k, ?_⟩
  have hall := (inSiegelChamber_iff_parabolicSimpleRoot t₀ a).mp ha
  have hfin : ∀ s : Finset (Fin r),
      (∏ i ∈ s, parabolicSimpleRoot a i) ≤ (parabolicSimpleRoot a k) ^ s.card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
      have hjk : parabolicSimpleRoot a j ≤ parabolicSimpleRoot a k := by
        rw [← hk]
        exact Finset.le_sup' (parabolicSimpleRoot a) (Finset.mem_univ j)
      exact mul_le_mul hjk ih
        (Finset.prod_nonneg fun i _ ↦ le_of_lt (lt_of_lt_of_le hall.1 (hall.2 i)))
        (le_of_lt (lt_of_lt_of_le hall.1 (hall.2 k)))
  have hprod_le : (∏ i : Fin r, parabolicSimpleRoot a i) ≤ (parabolicSimpleRoot a k) ^ r := by
    simpa [Finset.card_univ, Fintype.card_fin] using hfin Finset.univ
  rw [prod_parabolicSimpleRoot_eq_top (inSiegelChamber_coord_pos_and_pow ha).1] at hprod_le
  exact le_trans (flag_root_gap_lower_bound ha).1 hprod_le
/-- Diagonal complex matrix `diag(a_0, …, a_{n-1})` (`def:diag_torus_matrix`). -/
def diagTorusMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (a i : ℂ)
/-- Inverse diagonal complex matrix `diag(a_0⁻¹, …, a_{n-1}⁻¹)` (`def:diag_torus_inv_matrix`). -/
noncomputable def diagTorusInvMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ ((a i : ℂ))⁻¹
/-- Elementary root unipotent matrix `I + u E_{i,j}` on `ℂ^n` (`def:root_unipotent_matrix`). -/
def rootUnipotentMatrix {n : ℕ} (i j : Fin n) (u : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + u • Matrix.single i j (1 : ℂ)
/-- Identity evaluation `rootUnipotentMatrix i j 0 = 1` (`thm:diag_torus_conj_root_unipotent`). -/
@[scoped simp] lemma rootUnipotentMatrix_zero {n : ℕ} (i j : Fin n) :
    rootUnipotentMatrix i j 0 = 1 := by simp [rootUnipotentMatrix]
private lemma single_mul_single_eq {n : ℕ} (a b c d : Fin n) (x y : ℂ) :
    Matrix.single a b x * Matrix.single c d y =
      if b = c then Matrix.single a d (x * y) else 0 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hbc : b = c
    · subst hbc
      by_cases hpq : a = p ∧ d = q
      · simp [hpq]
      · simp only [↓reduceIte]
        by_cases hap : a = p
        · have hdq : d ≠ q := fun h ↦ hpq ⟨hap, h⟩
          simp [hap, hdq]
        · simp [hap]
    · simp [hbc, Ne.symm hbc]
  · exact fun r _ hrb ↦ by simp [Ne.symm hrb]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
private lemma smul_single_one_eq {n : ℕ} (a b : Fin n) (c : ℂ) :
    c • Matrix.single a b (1 : ℂ) = Matrix.single a b c :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.single_apply]
/-- Unipotent group law (`i ≠ j`) and parabolic torus conjugation scaling of `I + u E_{i,j}`. -/
theorem diagTorus_conj_rootUnipotent {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, a k ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (u v : ℂ) :
    rootUnipotentMatrix i j u * rootUnipotentMatrix i j v = rootUnipotentMatrix i j (u + v) ∧
      diagTorusMatrix a * rootUnipotentMatrix i j u * diagTorusInvMatrix a =
        rootUnipotentMatrix i j (((a i / a j : ℝ) : ℂ) * u) := by
  refine ⟨?_, ?_⟩
  · unfold rootUnipotentMatrix
    rw [smul_single_one_eq, smul_single_one_eq, smul_single_one_eq]
    calc
      (1 + Matrix.single i j u) * (1 + Matrix.single i j v)
        = 1 + Matrix.single i j u + Matrix.single i j v +
            Matrix.single i j u * Matrix.single i j v := by
          simp [Matrix.mul_add, Matrix.add_mul, add_assoc]
      _ = 1 + Matrix.single i j (u + v) := by
        have hzero : Matrix.single i j u * Matrix.single i j v = 0 := by
          rw [single_mul_single_eq]
          simp [hij.symm]
        rw [hzero, add_zero, add_assoc]
        congr 1
        ext p q
        simp [Matrix.single_apply, ite_add_ite]
  · have hinv : diagTorusMatrix a * diagTorusInvMatrix a = 1 := by
      ext p q
      simp only [diagTorusMatrix, diagTorusInvMatrix, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hpq
      · subst hpq
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ha p))
      · rfl
    unfold rootUnipotentMatrix
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hinv]
    congr 1
    ext p q
    simp only [diagTorusMatrix, diagTorusInvMatrix, Matrix.mul_smul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Complex.ofReal_div]
    by_cases hpq : i = p ∧ j = q
    · rcases hpq with ⟨rfl, rfl⟩
      simp [div_eq_mul_inv]
      ring
    · simp [hpq]
/-- Siegel Levi torus profile `(a_0, …, a_{m-1}, a_{m-1}⁻¹, …, a_0⁻¹)`. -/
noncomputable def siegelLeviProfile {m : ℕ} (a : Fin m → ℝ) (i : Fin (2 * m)) : ℝ :=
  if hi : (i : ℕ) < m then a ⟨i, hi⟩ else (a ⟨2 * m - 1 - (i : ℕ), by omega⟩)⁻¹
/-- Split unitary Siegel Levi torus matrix in `GL_{2m}(ℂ)` (`def:siegel_levi_matrix`). -/
noncomputable def siegelLeviMatrix {m : ℕ} (a : Fin m → ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  diagTorusMatrix (siegelLeviProfile a)
/-- Hermitian center transvection `I + (i u) E_{0, 2m-1}` in `U(m, m)`. -/
def hermitianTransvection {m : ℕ} [NeZero m] (u : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  have hm : 0 < 2 * m := Nat.mul_pos (Nat.succ_pos 1) (NeZero.pos m)
  rootUnipotentMatrix ⟨0, hm⟩ (Fin.rev ⟨0, hm⟩) (Complex.I * (u : ℂ))
private lemma single_conjTranspose_eq {n : ℕ} (a b : Fin n) (c : ℂ) :
    (Matrix.single a b c)ᴴ = Matrix.single b a (star c) := by
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases hpq : a = q ∧ b = p
  · rcases hpq with ⟨rfl, rfl⟩
    simp
  · simp [hpq, show ¬ (b = p ∧ a = q) from fun ⟨h1, h2⟩ ↦ hpq ⟨h2, h1⟩]
private lemma single_mul_splitHyperbolic {m : ℕ} (a b : Fin (2 * m)) (c : ℂ) :
    Matrix.single a b c * splitHyperbolicMatrix m = Matrix.single a (Fin.rev b) c := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.single_apply, splitHyperbolicMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hap : a = p
    · subst hap
      by_cases hbq : Fin.rev b = q
      · simp [hbq]
      · simp [hbq, mt eq_comm.mp hbq]
    · simp [hap]
  · exact fun r _ hrb ↦ by simp [Ne.symm hrb]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
private lemma splitHyperbolic_mul_single {m : ℕ} (a b : Fin (2 * m)) (c : ℂ) :
    splitHyperbolicMatrix m * Matrix.single a b c = Matrix.single (Fin.rev a) b c := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.single_apply, splitHyperbolicMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · have hiff : (a = Fin.rev p) ↔ (Fin.rev a = p) :=
      ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
    by_cases hap : Fin.rev a = p
    · simp [hiff.mpr hap]
    · simp [hap, mt hiff.mp hap]
  · exact fun r _ hra ↦ by simp [Ne.symm hra]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
private lemma siegelLeviProfile_rev {m : ℕ} (a : Fin m → ℝ) (i : Fin (2 * m)) :
    siegelLeviProfile a (Fin.rev i) = (siegelLeviProfile a i)⁻¹ := by
  unfold siegelLeviProfile
  by_cases hi : (i : ℕ) < m
  · have hnot : ¬ (Fin.rev i : ℕ) < m := by
      rw [Fin.val_rev]
      omega
    simp only [hi, hnot, ↓reduceDIte]
    refine congrArg (fun k : Fin m ↦ (a k)⁻¹) (Fin.ext ?_)
    change 2 * m - 1 - (Fin.rev i : ℕ) = (i : ℕ)
    rw [Fin.val_rev]
    omega
  · have hlt : (Fin.rev i : ℕ) < m := by
      rw [Fin.val_rev]
      omega
    simp only [hi, hlt, ↓reduceDIte, inv_inv]
    refine congrArg a (Fin.ext ?_)
    change (Fin.rev i : ℕ) = 2 * m - 1 - (i : ℕ)
    rw [Fin.val_rev]
    omega
/-- Unitary preservation and `(a_0)^2` conjugation scaling in `U(m, m)`. -/
theorem splitUnitary_levi_and_transvection_scaling {m : ℕ} [NeZero m] {a : Fin m → ℝ}
    (ha : ∀ k : Fin m, a k ≠ 0) (u : ℝ) :
    PreservesHermitianForm (splitHyperbolicMatrix m) (siegelLeviMatrix a) ∧
      PreservesHermitianForm (splitHyperbolicMatrix m) (hermitianTransvection (m := m) u) ∧
      siegelLeviMatrix a * hermitianTransvection (m := m) u *
          diagTorusInvMatrix (siegelLeviProfile a) =
        hermitianTransvection (m := m) (hermitianCenterRoot a * u) := by
  have hm0 : 0 < m := NeZero.pos m
  have hm : 0 < 2 * m := Nat.mul_pos (Nat.succ_pos 1) hm0
  let i₀ : Fin (2 * m) := ⟨0, hm⟩
  let i₁ : Fin (2 * m) := Fin.rev i₀
  have hi01 : i₀ ≠ i₁ := fun heq ↦ by
    have hv := congrArg Fin.val heq
    simp only [i₀, i₁, Fin.val_rev] at hv
    change 0 = 2 * m - (0 + 1) at hv
    omega
  have hprof : ∀ k : Fin (2 * m), siegelLeviProfile a k ≠ 0 := fun k ↦ by
    unfold siegelLeviProfile
    split_ifs with hk
    · exact ha ⟨k, hk⟩
    · exact inv_ne_zero (ha _)
  refine ⟨?_, ?_, ?_⟩
  · unfold PreservesHermitianForm siegelLeviMatrix diagTorusMatrix
    have hd_conj : (Matrix.diagonal fun j : Fin (2 * m) ↦ (siegelLeviProfile a j : ℂ))ᴴ =
        Matrix.diagonal fun j : Fin (2 * m) ↦ (siegelLeviProfile a j : ℂ) := by
      ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hpq : q = p
      · subst hpq
        simp
      · simp [hpq, Ne.symm hpq]
    rw [hd_conj]
    ext i k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, splitHyperbolicMatrix, Matrix.of_apply]
    by_cases hik : k = Fin.rev i
    · subst hik
      simp only [↓reduceIte, mul_one]
      exact_mod_cast (siegelLeviProfile_rev a i ▸ mul_inv_cancel₀ (hprof i))
    · simp [hik]
  · unfold PreservesHermitianForm hermitianTransvection rootUnipotentMatrix
    change (1 + (Complex.I * (u : ℂ)) • Matrix.single i₀ i₁ (1 : ℂ))ᴴ * splitHyperbolicMatrix m *
      (1 + (Complex.I * (u : ℂ)) • Matrix.single i₀ i₁ (1 : ℂ)) = splitHyperbolicMatrix m
    rw [smul_single_one_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      single_conjTranspose_eq, show star (Complex.I * (u : ℂ)) = -(Complex.I * (u : ℂ)) by simp]
    calc
      (1 + Matrix.single i₁ i₀ (-(Complex.I * (u : ℂ)))) * splitHyperbolicMatrix m *
          (1 + Matrix.single i₀ i₁ (Complex.I * (u : ℂ)))
        = (splitHyperbolicMatrix m + Matrix.single i₁ i₁ (-(Complex.I * (u : ℂ)))) *
            (1 + Matrix.single i₀ i₁ (Complex.I * (u : ℂ))) := by
          rw [Matrix.add_mul, Matrix.one_mul, single_mul_splitHyperbolic]
      _ = splitHyperbolicMatrix m + Matrix.single i₁ i₁ (Complex.I * (u : ℂ)) +
            Matrix.single i₁ i₁ (-(Complex.I * (u : ℂ))) +
            Matrix.single i₁ i₁ (-(Complex.I * (u : ℂ))) *
              Matrix.single i₀ i₁ (Complex.I * (u : ℂ)) := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, splitHyperbolic_mul_single]
          change splitHyperbolicMatrix m + Matrix.single i₁ i₁ (-(Complex.I * (u : ℂ))) +
            (Matrix.single i₁ i₁ (Complex.I * (u : ℂ)) +
              Matrix.single i₁ i₁ (-(Complex.I * (u : ℂ))) *
                Matrix.single i₀ i₁ (Complex.I * (u : ℂ))) = _
          abel
      _ = splitHyperbolicMatrix m := by
        have hprod0 : Matrix.single i₁ i₁ (-(Complex.I * (u : ℂ))) *
            Matrix.single i₀ i₁ (Complex.I * (u : ℂ)) = 0 := by
          rw [single_mul_single_eq]
          simp [hi01.symm]
        have hcancel : Matrix.single i₁ i₁ (Complex.I * (u : ℂ)) +
            Matrix.single i₁ i₁ (-(Complex.I * (u : ℂ))) = 0 := by
          ext p q
          simp only [Matrix.add_apply, Matrix.single_apply, Matrix.zero_apply]
          by_cases hc : i₁ = p ∧ i₁ = q
          · rcases hc with ⟨rfl, rfl⟩
            simp
          · simp [hc]
        rw [hprod0, add_zero, add_assoc, hcancel, add_zero]
  · unfold siegelLeviMatrix hermitianTransvection
    rw [(diagTorus_conj_rootUnipotent hprof hi01 (Complex.I * (u : ℂ)) 0).2]
    congr 1
    have hp0 : siegelLeviProfile a i₀ = a 0 := by simp [siegelLeviProfile, i₀, hm0]
    have hp1 : siegelLeviProfile a i₁ = (a 0)⁻¹ := by rw [siegelLeviProfile_rev, hp0]
    change (((siegelLeviProfile a i₀ / siegelLeviProfile a i₁ : ℝ) : ℂ) * (Complex.I * (u : ℂ))) =
      Complex.I * ((hermitianCenterRoot a * u : ℝ) : ℂ)
    rw [hp0, hp1, div_inv_eq_mul, ← pow_two]
    unfold hermitianCenterRoot
    push_cast
    ring
/-- Ground producer 1 for `InSiegelChamber`: rank-2 chamber point `(2, 1)`. -/
def standardRankTwoChamberPoint : Fin 2 → ℝ := ![2, 1]
/-- Ground producer 2 for `InSiegelChamber`: rank-3 chamber point `(8, 4, 2)`. -/
def standardRankThreeChamberPoint : Fin 3 → ℝ := ![8, 4, 2]
/-- Closed higher-rank ground verification of `InSiegelChamber` and `PreservesHermitianForm`. -/
theorem inSiegelChamber_standardChamberPoints :
    InSiegelChamber 1 standardRankTwoChamberPoint ∧
      InSiegelChamber 2 standardRankThreeChamberPoint ∧
      PreservesHermitianForm (splitHyperbolicMatrix 2)
        (siegelLeviMatrix standardRankTwoChamberPoint) ∧
      PreservesHermitianForm (splitHyperbolicMatrix 2) (hermitianTransvection (m := 2) 1) := by
  have h2 : InSiegelChamber 1 standardRankTwoChamberPoint := by
    rw [inSiegelChamber_iff_parabolicSimpleRoot]
    refine ⟨zero_lt_one, fun k ↦ ?_⟩
    fin_cases k
    · norm_num [parabolicSimpleRoot, standardRankTwoChamberPoint]
    · norm_num [parabolicSimpleRoot, standardRankTwoChamberPoint]
  have h3 : InSiegelChamber 2 standardRankThreeChamberPoint := by
    rw [inSiegelChamber_iff_parabolicSimpleRoot]
    refine ⟨two_pos, fun k ↦ ?_⟩
    fin_cases k
    · norm_num [parabolicSimpleRoot, standardRankThreeChamberPoint]
    · norm_num [parabolicSimpleRoot, standardRankThreeChamberPoint]
    · norm_num [parabolicSimpleRoot, standardRankThreeChamberPoint]
  have hne : ∀ k : Fin 2, standardRankTwoChamberPoint k ≠ 0 :=
    fun k ↦ ((inSiegelChamber_coord_pos_and_pow h2).1 k).ne'
  have hu := splitUnitary_levi_and_transvection_scaling hne 1
  exact ⟨h2, h3, hu.1, hu.2.1⟩

/-! ### Part 3. Iterated Zero-Constant-Term FTC and Borel–Jacquet Rapid Polynomial Decay -/

/-- One-step zero-mean periodic bound `‖g u‖ ≤ B` from `‖deriv g‖ ≤ B` on `[0, 1]`. -/
theorem norm_le_of_periodic_zero_mean_deriv_bound {g : ℝ → ℂ} {B : ℝ}
    (hg_diff : Differentiable ℝ g) (hg_per : Function.Periodic g 1)
    (hg_mean : ∫ v in (0 : ℝ)..1, g v = 0)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv g s‖ ≤ B) (u : ℝ) :
    ‖g u‖ ≤ B := by
  let x := Int.fract u
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, le_of_lt (Int.fract_lt_one u)⟩
  have hgu : g u = g x := by
    have hp := hg_per.int_mul ⌊u⌋ x
    rwa [mul_one, Int.fract_add_floor] at hp
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hsub_le : ∀ v ∈ Set.Icc (0 : ℝ) 1, ‖g x - g v‖ ≤ B := fun v hv ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ hg_diff.differentiableAt) hB (convex_Icc 0 1) hv hx_mem
    have hdist : ‖x - v‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨by linarith [hx_mem.2, hv.1], by linarith [hv.2, hx_mem.1]⟩
    exact le_trans hmvt (by nlinarith)
  have hint_eq : ∫ v in (0 : ℝ)..1, (g x - g v) = g x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hg_diff.continuous.intervalIntegrable 0 1), intervalIntegral.integral_const, hg_mean,
      sub_zero, sub_zero, one_smul]
  rw [hgu, ← hint_eq]
  have hbound_ioc : ∀ v ∈ Set.uIoc (0 : ℝ) 1, ‖g x - g v‖ ≤ B := fun v hv ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hv
    exact hsub_le v (Set.Ioc_subset_Icc_self hv)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound_ioc
/-- `1`-periodicity of all iterated derivatives `iteratedDeriv j g`. -/
lemma periodic_iteratedDeriv_of_periodic {g : ℝ → ℂ} (hg_per : Function.Periodic g 1) (j : ℕ) :
    Function.Periodic (iteratedDeriv j g) 1 := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hg_per
  | succ m ihm =>
    rw [iteratedDeriv_succ]
    intro x
    have hfun : (fun y : ℝ ↦ iteratedDeriv m g (y + 1)) = iteratedDeriv m g := funext ihm
    rw [← deriv_comp_add_const (iteratedDeriv m g) 1 x, hfun]
/-- Vanishing mean `∫ u in 0..1, iteratedDeriv j g u = 0` for `j ≥ 1` on smooth `1`-periodic `g`. -/
lemma integral_iteratedDeriv_eq_zero_of_periodic {g : ℝ → ℂ}
    (hg_smooth : ContDiff ℝ ⊤ g) (hg_per : Function.Periodic g 1) {j : ℕ} (hj : 1 ≤ j) :
    ∫ u in (0 : ℝ)..1, iteratedDeriv j g u = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [iteratedDeriv_succ]
  have hm_diff : Differentiable ℝ (iteratedDeriv m g) :=
    hg_smooth.differentiable_iteratedDeriv m (by simp)
  have hm1_cont : Continuous (deriv (iteratedDeriv m g)) := by
    rw [← iteratedDeriv_succ]
    exact hg_smooth.continuous_iteratedDeriv (m + 1) le_top
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hm_diff.differentiableAt.hasDerivAt) (hm1_cont.intervalIntegrable 0 1)]
  have hper_m := periodic_iteratedDeriv_of_periodic hg_per m 0
  rw [zero_add] at hper_m
  rw [hper_m, sub_self]
/-- `k`-fold iterated zero-constant-term bound (`k ≥ 1`) for smooth `1`-periodic functions. -/
theorem norm_le_of_periodic_zero_mean_iteratedDeriv_bound {g : ℝ → ℂ} {B : ℝ}
    (hg_smooth : ContDiff ℝ ⊤ g) (hg_per : Function.Periodic g 1)
    (hg_mean : ∫ v in (0 : ℝ)..1, g v = 0) {k : ℕ} (hk : 1 ≤ k)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv k g s‖ ≤ B) (u : ℝ) :
    ‖g u‖ ≤ B := by
  revert hB u
  refine Nat.le_induction ?_ ?_ k hk
  · intro hB1 u
    have hg_diff : Differentiable ℝ g := by
      simpa [iteratedDeriv_zero] using hg_smooth.differentiable_iteratedDeriv 0 (by simp)
    exact norm_le_of_periodic_zero_mean_deriv_bound hg_diff hg_per hg_mean
      (fun s hs ↦ by simpa [iteratedDeriv_one] using hB1 s hs) u
  · intro m hm ihm hB_succ u
    have hall_m : ∀ s : ℝ, ‖iteratedDeriv m g s‖ ≤ B :=
      norm_le_of_periodic_zero_mean_deriv_bound
        (hg_smooth.differentiable_iteratedDeriv m (by simp))
        (periodic_iteratedDeriv_of_periodic hg_per m)
        (integral_iteratedDeriv_eq_zero_of_periodic hg_smooth hg_per hm)
        (fun s hs ↦ by simpa [iteratedDeriv_succ] using hB_succ s hs)
    exact ihm (fun s _ ↦ hall_m s) u
/-- Compact-supremum `sSup` form of the `k`-fold zero-constant-term inequality on `[0, 1]`. -/
theorem norm_le_sSup_iteratedDeriv_of_periodic_zero_mean {g : ℝ → ℂ}
    (hg_smooth : ContDiff ℝ ⊤ g) (hg_per : Function.Periodic g 1)
    (hg_mean : ∫ v in (0 : ℝ)..1, g v = 0) {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    ‖g u‖ ≤ sSup ((fun s : ℝ ↦ ‖iteratedDeriv k g s‖) '' Set.Icc (0 : ℝ) 1) := by
  have hbdd : BddAbove ((fun s : ℝ ↦ ‖iteratedDeriv k g s‖) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image (hg_smooth.continuous_iteratedDeriv k le_top).norm.continuousOn
  exact norm_le_of_periodic_zero_mean_iteratedDeriv_bound hg_smooth hg_per hg_mean hk
    (fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩) u
/-- Right-invariant unipotent Lie derivative `(R(X)^k φ)(a, u)` (`def:unipotent_lie_deriv`). -/
noncomputable def unipotentLieDeriv {r : ℕ} (β : (Fin r → ℝ) → ℝ) (k : ℕ)
    (φ : (Fin r → ℝ) → ℝ → ℂ) (a : Fin r → ℝ) (u : ℝ) : ℂ :=
  iteratedDeriv k (fun v : ℝ ↦ φ a (u + β a * v)) 0
/-- Order-zero identity `R(X)^0 φ(a, u) = φ(a, u)`. -/
@[scoped simp] lemma unipotentLieDeriv_zero {r : ℕ} (β : (Fin r → ℝ) → ℝ)
    (φ : (Fin r → ℝ) → ℝ → ℂ) (a : Fin r → ℝ) (u : ℝ) :
    unipotentLieDeriv β 0 φ a u = φ a u := by simp [unipotentLieDeriv]
/-- Adjoint scaling law `R(X)^k φ(a, u) = β(a)^k ∂_u^k φ(a, u)`. -/
lemma unipotentLieDeriv_eq_pow_mul_iteratedDeriv {r : ℕ} (β : (Fin r → ℝ) → ℝ) (k : ℕ)
    {φ : (Fin r → ℝ) → ℝ → ℂ} {a : Fin r → ℝ} (hφ : ContDiff ℝ ⊤ (φ a)) (u : ℝ) :
    unipotentLieDeriv β k φ a u = ((β a : ℂ) ^ k) * iteratedDeriv k (φ a) u := by
  suffices hgen : ∀ m : ℕ, ∀ v : ℝ, iteratedDeriv m (fun t : ℝ ↦ φ a (u + β a * t)) v =
      ((β a : ℂ) ^ m) * iteratedDeriv m (φ a) (u + β a * v) by
    simpa [unipotentLieDeriv] using hgen k 0
  intro m
  induction m with
  | zero => exact fun v ↦ by simp [iteratedDeriv_zero]
  | succ m ihm =>
    intro v
    rw [iteratedDeriv_succ, funext ihm]
    have hm_diff := hφ.differentiable_iteratedDeriv m (by simp)
    have hinner : HasDerivAt (fun t : ℝ ↦ u + β a * t) (β a) v := by
      simpa using ((hasDerivAt_id v).const_mul (β a)).const_add u
    have hcomp := (hm_diff.differentiableAt.hasDerivAt.scomp v hinner).const_mul ((β a : ℂ) ^ m)
    rw [Complex.real_smul] at hcomp
    change HasDerivAt (fun x : ℝ ↦ ((β a : ℂ) ^ m) * iteratedDeriv m (φ a) (u + β a * x))
      (((β a : ℂ) ^ m) * ((β a : ℂ) * deriv (iteratedDeriv m (φ a)) (u + β a * v))) v at hcomp
    rw [hcomp.deriv, ← iteratedDeriv_succ, pow_succ]
    ring
/-- Uniform smooth moderate growth along a unipotent fiber on `InSiegelChamber t₀`. -/
def IsSmoothModerateGrowthOnFlag {r : ℕ} [NeZero r] (t₀ : ℝ) (β : (Fin r → ℝ) → ℝ)
    (φ : (Fin r → ℝ) → ℝ → ℂ) : Prop :=
  (∀ a : Fin r → ℝ, ContDiff ℝ ⊤ (φ a)) ∧ (∀ a : Fin r → ℝ, Function.Periodic (φ a) 1) ∧
    ∃ N₀ : ℕ, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin r → ℝ, InSiegelChamber t₀ a → ∀ u : ℝ,
      ‖unipotentLieDeriv β k φ a u‖ ≤ C * (1 + maxCoord a) ^ N₀
/-- Cuspidal vanishing-constant-term condition `∫ u in 0..1, φ(a, u) = 0` on `InSiegelChamber`. -/
def HasVanishingFlagConstantTerm {r : ℕ} (t₀ : ℝ) (φ : (Fin r → ℝ) → ℝ → ℂ) : Prop :=
  ∀ a : Fin r → ℝ, InSiegelChamber t₀ a → ∫ u in (0 : ℝ)..1, φ a u = 0
/-- Rapid polynomial decay of every degree `M : ℕ` on `InSiegelChamber t₀`. -/
def HasRapidFlagSiegelDecay {r : ℕ} [NeZero r] (t₀ : ℝ) (φ : (Fin r → ℝ) → ℝ → ℂ) : Prop :=
  ∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ a : Fin r → ℝ, InSiegelChamber t₀ a → ∀ u : ℝ,
    ‖φ a u‖ * (1 + maxCoord a) ^ M ≤ D ∧ ‖φ a u‖ ≤ D * (maxCoord a) ^ (-(M : ℤ))
/-- General root-dominance rapid decay theorem (`thm:rapid_polynomial_decay_of_root_dominance`). -/
theorem rapid_polynomial_decay_of_root_dominance {r : ℕ} [NeZero r] {t₀ c₀ : ℝ}
    {β : (Fin r → ℝ) → ℝ} {φ : (Fin r → ℝ) → ℝ → ℂ} (hc₀ : 0 < c₀)
    (hdom : ∀ a : Fin r → ℝ, InSiegelChamber t₀ a → c₀ * (1 + maxCoord a) ≤ β a)
    (hmod : IsSmoothModerateGrowthOnFlag t₀ β φ)
    (hcusp : HasVanishingFlagConstantTerm t₀ φ) :
    HasRapidFlagSiegelDecay t₀ φ := by
  obtain ⟨hφ_smooth, hφ_per, N₀, hgrowth⟩ := hmod
  intro M
  let k : ℕ := N₀ + M + 1
  obtain ⟨C, hC_nonneg, hC_bound⟩ := hgrowth k
  let D : ℝ := (C + 1) / c₀ ^ k
  have hc₀_pow : 0 < c₀ ^ k := pow_pos hc₀ k
  refine ⟨D, div_pos (by linarith) hc₀_pow, fun a ha u ↦ ?_⟩
  have hmax_pos : 0 < maxCoord a := (maxCoord_properties ha).2.2.2
  have hβ_ge : c₀ * (1 + maxCoord a) ≤ β a := hdom a ha
  have hβ_pos : 0 < β a := lt_of_lt_of_le (mul_pos hc₀ (by linarith)) hβ_ge
  have hderiv_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv k (φ a) s‖ ≤ C * (1 + maxCoord a) ^ N₀ / (β a) ^ k := fun s _ ↦ by
    have hlie := hC_bound a ha s
    rw [unipotentLieDeriv_eq_pow_mul_iteratedDeriv β k (hφ_smooth a) s, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hβ_pos)] at hlie
    exact (le_div_iff₀' (pow_pos hβ_pos k)).mpr hlie
  have hφ_le : ‖φ a u‖ ≤ C * (1 + maxCoord a) ^ N₀ / (β a) ^ k :=
    norm_le_of_periodic_zero_mean_iteratedDeriv_bound
      (hφ_smooth a) (hφ_per a) (hcusp a ha) (by omega) hderiv_bound u
  have hβ_pow : c₀ ^ k * (1 + maxCoord a) ^ (N₀ + M) ≤ (β a) ^ k := by
    have hpow_mono : (1 + maxCoord a) ^ (N₀ + M) ≤ (1 + maxCoord a) ^ k :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc
      c₀ ^ k * (1 + maxCoord a) ^ (N₀ + M)
        ≤ c₀ ^ k * (1 + maxCoord a) ^ k := mul_le_mul_of_nonneg_left hpow_mono (le_of_lt hc₀_pow)
      _ = (c₀ * (1 + maxCoord a)) ^ k := (mul_pow c₀ (1 + maxCoord a) k).symm
      _ ≤ (β a) ^ k := pow_le_pow_left₀ (by positivity) hβ_ge k
  have hmain : ‖φ a u‖ * (1 + maxCoord a) ^ M ≤ D := by
    have hstep1 : ‖φ a u‖ * (1 + maxCoord a) ^ M ≤
        C * ((1 + maxCoord a) ^ (N₀ + M) / (β a) ^ k) := by
      calc
        ‖φ a u‖ * (1 + maxCoord a) ^ M
          ≤ (C * (1 + maxCoord a) ^ N₀ / (β a) ^ k) * (1 + maxCoord a) ^ M :=
            mul_le_mul_of_nonneg_right hφ_le (by positivity)
        _ = C * ((1 + maxCoord a) ^ (N₀ + M) / (β a) ^ k) := by
          rw [pow_add]
          ring
    have hratio : (1 + maxCoord a) ^ (N₀ + M) / (β a) ^ k ≤ 1 / c₀ ^ k := by
      rw [div_le_div_iff₀ (pow_pos hβ_pos k) hc₀_pow, one_mul]
      simpa [mul_comm] using hβ_pow
    have hC1 : C * (1 / c₀ ^ k) ≤ (C + 1) / c₀ ^ k := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hc₀_pow)
    exact le_trans hstep1 (le_trans (mul_le_mul_of_nonneg_left hratio hC_nonneg) hC1)
  refine ⟨hmain, ?_⟩
  have hprod : ‖φ a u‖ * (maxCoord a) ^ M ≤ D :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_of_lt hmax_pos) (by linarith) M) (norm_nonneg _)) hmain
  rw [zpow_neg (maxCoord a) (M : ℤ), zpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hmax_pos M)).mpr hprod
/-- Headline Borel–Jacquet cusp-form rapid polynomial decay theorem on Siegel chambers. -/
theorem rapid_polynomial_decay_on_siegel_chamber {r : ℕ} [NeZero r] {t₀ : ℝ}
    (ht₀ : 0 < t₀) {φ : (Fin r → ℝ) → ℝ → ℂ}
    (hmod : IsSmoothModerateGrowthOnFlag t₀ hermitianCenterRoot φ)
    (hcusp : HasVanishingFlagConstantTerm t₀ φ) :
    HasRapidFlagSiegelDecay t₀ φ := by
  let c₀ : ℝ := (min t₀ 1) ^ (2 * r) / 4
  have hc₀_pos : 0 < c₀ := div_pos (pow_pos (lt_min ht₀ zero_lt_one) (2 * r)) (by norm_num)
  refine rapid_polynomial_decay_of_root_dominance hc₀_pos (fun a ha ↦ ?_) hmod hcusp
  have hsq := (root_weights_dominate_height ha 0).1
  have hmax_pos : 0 < maxCoord a := (maxCoord_properties ha).2.2.2
  have h1le_sq : 1 + maxCoord a ≤ (1 + maxCoord a) ^ 2 := by nlinarith
  have hmul : (min t₀ 1) ^ (2 * r) * (1 + maxCoord a) ≤ 4 * hermitianCenterRoot a :=
    le_trans (mul_le_mul_of_nonneg_left h1le_sq (by positivity)) hsq
  dsimp only [c₀]
  linarith
/-- Full proper isotropic flag Witt dimension and rapid polynomial cusp-decay synthesis. -/
theorem rapid_decay_along_proper_isotropic_flag {n r : ℕ} [NeZero r]
    {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsHermitianSignatureMatrix J)
    {W : Fin r → Submodule ℂ (Fin n → ℂ)} (hW : IsotropicFlag J W)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {φ : (Fin r → ℝ) → ℝ → ℂ}
    (hmod : IsSmoothModerateGrowthOnFlag t₀ hermitianCenterRoot φ)
    (hcusp : HasVanishingFlagConstantTerm t₀ φ) :
    2 * r ≤ n ∧
      (∀ step : Fin r, (step : ℕ) + 1 ≤ finrank ℂ (W step) ∧
        2 * finrank ℂ (W step) ≤ n) ∧
      HasRapidFlagSiegelDecay t₀ φ :=
  ⟨(isotropicFlag_length_and_orthogonality hJ hW).1,
    fun step ↦ ⟨(isotropicFlag_finrank_strictMono_and_lower hW).2 step,
      two_mul_finrank_le_of_isTotallyIsotropic hJ (hW.1 step)⟩,
    rapid_polynomial_decay_on_siegel_chamber ht₀ hmod hcusp⟩

/-! ### Part 4. Concrete Ground Witnesses and Sharpness Counterexamples -/

/-- Explicit `m`-th Fourier–Gaussian cusp-form profile `exp(2π i m u) * exp(-(a_0)^2)`. -/
noncomputable def fourierGaussianCuspForm {r : ℕ} [NeZero r] (m : ℤ)
    (a : Fin r → ℝ) (u : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (u : ℂ)) *
    (Real.exp (-(a 0) ^ 2) : ℂ)
private lemma hasDerivAt_fourierGaussianCuspForm {r : ℕ} [NeZero r] (m : ℤ)
    (a : Fin r → ℝ) (u : ℝ) :
    HasDerivAt (fourierGaussianCuspForm m a)
      ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * fourierGaussianCuspForm m a u) u := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hu : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun x : ℝ ↦ ω * (x : ℂ)) ω u := by
    have h := hu.const_mul ω
    rwa [mul_one] at h
  have hmul : HasDerivAt (fourierGaussianCuspForm m a)
      ((Complex.exp (ω * (u : ℂ)) * ω) * (Real.exp (-(a 0) ^ 2) : ℂ)) u :=
    hlin.cexp.mul_const ((Real.exp (-(a 0) ^ 2) : ℂ))
  have heq : (Complex.exp (ω * (u : ℂ)) * ω) * (Real.exp (-(a 0) ^ 2) : ℂ) =
      ω * fourierGaussianCuspForm m a u := by
    unfold fourierGaussianCuspForm
    dsimp only [ω]
    ring
  rwa [heq] at hmul
private lemma iteratedDeriv_fourierGaussianCuspForm {r : ℕ} [NeZero r] (m : ℤ)
    (a : Fin r → ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fourierGaussianCuspForm m a) u =
      (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ k * fourierGaussianCuspForm m a u := by
  induction k generalizing u with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd := (hasDerivAt_fourierGaussianCuspForm m a u).const_mul
      ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ k)
    rw [hd.deriv, pow_succ]
    ring
private lemma pow_mul_exp_neg_le_factorial {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-x) ≤ (k.factorial : ℝ) := by
  have hterm : x ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
    (le_trans hterm (Real.sum_le_exp_of_nonneg hx (k + 1)))
  calc
    x ^ k * Real.exp (-x)
      ≤ (Real.exp x * (k.factorial : ℝ)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos (-x)))
    _ = (k.factorial : ℝ) * (Real.exp x * Real.exp (-x)) := by ring
    _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
/-- Moderate growth (`N₀ = 0`) and cuspidality (`m ≠ 0`) of `fourierGaussianCuspForm`. -/
theorem fourierGaussianCuspForm_admissible {r : ℕ} [NeZero r] (t₀ : ℝ) {m : ℤ} (hm : m ≠ 0) :
    IsSmoothModerateGrowthOnFlag t₀ hermitianCenterRoot (fourierGaussianCuspForm (r := r) m) ∧
      HasVanishingFlagConstantTerm t₀ (fourierGaussianCuspForm (r := r) m) := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hsmooth : ∀ a : Fin r → ℝ, ContDiff ℝ ⊤ (fourierGaussianCuspForm m a) := fun _ ↦
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul contDiff_const
  have hper : ∀ a : Fin r → ℝ, Function.Periodic (fourierGaussianCuspForm m a) 1 := fun a u ↦ by
    unfold fourierGaussianCuspForm
    have hexp_add : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (((u + 1 : ℝ) : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (u : ℂ) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, mul_one]
  refine ⟨⟨hsmooth, hper, 0, fun k ↦ ?_⟩, fun a _ ↦ ?_⟩
  · refine ⟨‖ω‖ ^ k * (k.factorial : ℝ), by positivity, fun a _ u ↦ ?_⟩
    rw [unipotentLieDeriv_eq_pow_mul_iteratedDeriv hermitianCenterRoot k (hsmooth a) u,
      iteratedDeriv_fourierGaussianCuspForm]
    have hnorm_base : ‖fourierGaussianCuspForm m a u‖ = Real.exp (-(a 0) ^ 2) := by
      unfold fourierGaussianCuspForm
      have hphase : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (u : ℂ) =
          (((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ)) * Complex.I := by
        push_cast
        ring
      rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    have hc_nonneg : 0 ≤ hermitianCenterRoot a := sq_nonneg (a 0)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_nonneg, hnorm_base, pow_zero, mul_one]
    have hfac := pow_mul_exp_neg_le_factorial hc_nonneg k
    unfold hermitianCenterRoot at *
    have hcomm : ((a 0) ^ 2) ^ k * (‖ω‖ ^ k * Real.exp (-(a 0) ^ 2)) =
        ‖ω‖ ^ k * (((a 0) ^ 2) ^ k * Real.exp (-(a 0) ^ 2)) := by ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_left hfac (by positivity)
  · have hω_ne : ω ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun u ↦ (1 / ω) * fourierGaussianCuspForm m a u
    have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (fourierGaussianCuspForm m a u) u :=
      fun u _ ↦ by
        have hd := (hasDerivAt_fourierGaussianCuspForm m a u).const_mul (1 / ω)
        have hcancel : (1 / ω) * (ω * fourierGaussianCuspForm m a u) =
            fourierGaussianCuspForm m a u := by field_simp [hω_ne]
        rwa [hcancel] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hsmooth a).continuous.intervalIntegrable 0 1)]
    have hp := hper a 0
    rw [zero_add] at hp
    simp [F, hp]
/-- Ground witness 1: `m = 1` cusp form on `U(1, 1)` (`def:fourier_mode_one_cusp_form`). -/
noncomputable def fourierModeOneCuspForm : (Fin 1 → ℝ) → ℝ → ℂ := fourierGaussianCuspForm 1
/-- Ground witness 2: `m = 2` cusp form on `U(2, 2)` (`def:fourier_mode_two_cusp_form`). -/
noncomputable def fourierModeTwoCuspForm : (Fin 2 → ℝ) → ℝ → ℂ := fourierGaussianCuspForm 2
/-- Nonvanishing, distinctness, and rapid polynomial decay of the concrete cusp-form witnesses. -/
theorem concrete_cusp_witnesses_nonvanishing_and_rapid_decay :
    fourierModeOneCuspForm (fun _ ↦ 1) 0 ≠ 0 ∧
      HasRapidFlagSiegelDecay 1 fourierModeOneCuspForm ∧
      fourierModeTwoCuspForm (fun _ ↦ 1) 0 ≠ 0 ∧
      fourierGaussianCuspForm (r := 2) 1 ≠ fourierModeTwoCuspForm ∧
      HasRapidFlagSiegelDecay 1 fourierModeTwoCuspForm := by
  have h1 := fourierGaussianCuspForm_admissible (r := 1) 1 one_ne_zero
  have h2 := fourierGaussianCuspForm_admissible (r := 2) 1 two_ne_zero
  have hflag := rapid_decay_along_proper_isotropic_flag
    (isHermitianSignatureMatrix_splitHyperbolic 2).2
    (isotropicFlag_standardMaximalIsotropicFlag 2) zero_lt_one h2.1 h2.2
  refine ⟨by simp [fourierModeOneCuspForm, fourierGaussianCuspForm],
    rapid_polynomial_decay_on_siegel_chamber zero_lt_one h1.1 h1.2,
    by simp [fourierModeTwoCuspForm, fourierGaussianCuspForm], fun heq ↦ ?_, hflag.2.2⟩
  have heval := congrFun (congrFun heq (fun _ ↦ 1)) (1 / 2 : ℝ)
  unfold fourierModeTwoCuspForm fourierGaussianCuspForm at heval
  have hexp1 : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ)) * (((1 / 2 : ℝ) : ℂ)) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  have hexp2 : (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ)) * (((1 / 2 : ℝ) : ℂ)) =
      ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp1, Complex.exp_pi_mul_I, hexp2, Complex.exp_int_mul_two_pi_mul_I 1] at heval
  have hneg1 : (-1 : ℂ) = 1 :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') heval
  norm_num at hneg1
/-- Eisenstein-type constant-mode slow-growth function `E(a, u) = (1 + a_0)^2`. -/
def eisensteinConstantMode {r : ℕ} [NeZero r] (a : Fin r → ℝ) (_u : ℝ) : ℂ :=
  (((1 + a 0 : ℝ) : ℂ)) ^ 2
private lemma iteratedDeriv_succ_const (m : ℕ) (c : ℂ) (x : ℝ) :
    iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) x = 0 := by
  induction m generalizing x with
  | zero => simp [iteratedDeriv_one]
  | succ m ih => rw [iteratedDeriv_succ, funext ih, deriv_const]
/-- Sharpness counterexample 1: `eisensteinConstantMode` has moderate growth without rapid decay. -/
theorem not_rapid_decay_without_vanishing_constant_term {r : ℕ} [NeZero r] {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    IsSmoothModerateGrowthOnFlag t₀ hermitianCenterRoot (eisensteinConstantMode (r := r)) ∧
      ¬ HasVanishingFlagConstantTerm t₀ (eisensteinConstantMode (r := r)) ∧
      ¬ HasRapidFlagSiegelDecay t₀ (eisensteinConstantMode (r := r)) := by
  let scaleA : ℝ → Fin r → ℝ := fun S i ↦ S * (max t₀ 1) ^ (r - 1 - (i : ℕ))
  have hscale_chamber : ∀ S : ℝ, max t₀ 1 ≤ S → InSiegelChamber t₀ (scaleA S) := fun S hS ↦ by
    have hS_pos : 0 < S := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right t₀ 1)) hS
    refine ⟨ht₀, fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · unfold simpleRootRatio scaleA
      change t₀ ≤ S * (max t₀ 1) ^ (r - 1 - i) / (S * (max t₀ 1) ^ (r - 1 - (i + 1)))
      rw [show r - 1 - i = (r - 1 - (i + 1)) + 1 by omega, pow_succ]
      have hden_ne : S * (max t₀ 1) ^ (r - 1 - (i + 1)) ≠ 0 := by positivity
      have hdiv : S * ((max t₀ 1) ^ (r - 1 - (i + 1)) * max t₀ 1) /
          (S * (max t₀ 1) ^ (r - 1 - (i + 1))) = max t₀ 1 := by field_simp [hden_ne]
      rw [hdiv]
      exact le_max_left t₀ 1
    · unfold boundaryRootWeight scaleA
      change t₀ ≤ S * (max t₀ 1) ^ (r - 1 - (r - 1))
      rw [Nat.sub_self, pow_zero, mul_one]
      exact le_trans (le_max_left t₀ 1) hS
  refine ⟨⟨fun _ ↦ contDiff_const, fun _ _ ↦ rfl, 2, fun k ↦ ?_⟩, fun hcusp ↦ ?_, fun hrapid ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1, zero_le_one, fun a ha _ ↦ ?_⟩
      simp only [unipotentLieDeriv, iteratedDeriv_zero, eisensteinConstantMode, one_mul]
      have ha0_pos : 0 < a 0 := (inSiegelChamber_coord_pos_and_pow ha).1 0
      have ha0_le : a 0 ≤ maxCoord a := (maxCoord_properties ha).1 0
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · refine ⟨0, le_rfl, fun a _ _ ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      change ‖iteratedDeriv (m + 1) (fun _ : ℝ ↦ (((1 + a 0 : ℝ) : ℂ)) ^ 2) 0‖ ≤ _
      rw [iteratedDeriv_succ_const, norm_zero, zero_mul]
  · have ha₀ : InSiegelChamber t₀ (scaleA (max t₀ 1)) := hscale_chamber (max t₀ 1) le_rfl
    have hint := hcusp (scaleA (max t₀ 1)) ha₀
    unfold eisensteinConstantMode at hint
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint
    have ha0_pos : 0 < scaleA (max t₀ 1) 0 := (inSiegelChamber_coord_pos_and_pow ha₀).1 0
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (by linarith)) hint
  · obtain ⟨D, hD_pos, hD⟩ := hrapid 1
    let S := max (max t₀ 1) (D + 1)
    have haS : InSiegelChamber t₀ (scaleA S) := hscale_chamber S (le_max_left _ _)
    have hbound := (hD (scaleA S) haS 0).1
    have hS_ge_D : D + 1 ≤ S := le_max_right _ _
    have haS0_ge : S ≤ scaleA S 0 := by
      dsimp only [scaleA]
      have hpow_ge1 : 1 ≤ (max t₀ 1) ^ (r - 1 - ((0 : Fin r) : ℕ)) :=
        one_le_pow₀ (le_max_right t₀ 1)
      nlinarith
    have hmax_pos : 0 < maxCoord (scaleA S) := (maxCoord_properties haS).2.2.2
    have hnorm : ‖eisensteinConstantMode (scaleA S) 0‖ = (1 + scaleA S 0) ^ 2 := by
      unfold eisensteinConstantMode
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm, pow_one] at hbound
    nlinarith
/-- Explicit degenerating positive 2-torus sequence `a^{(m)} = (1, m + 2)`. -/
def degeneratingTorusSeq (m : ℕ) : Fin 2 → ℝ := ![1, (m : ℝ) + 2]
/-- Sharpness counterexample 2: `degeneratingTorusSeq` leaves chambers and breaks root bounds. -/
theorem not_uniform_root_bound_outside_siegel_chamber :
    (∀ m : ℕ, IsPositiveLeviTorus (degeneratingTorusSeq m) ∧
        1 ≤ boundaryRootWeight (by decide) (degeneratingTorusSeq m)) ∧
      (∀ t₀ : ℝ, 0 < t₀ → ∃ m : ℕ, ¬ InSiegelChamber t₀ (degeneratingTorusSeq m)) ∧
      (∀ c : ℝ, 0 < c → ∃ m : ℕ,
        ¬ c * maxCoord (degeneratingTorusSeq m) ≤ degeneratingTorusSeq m 0) := by
  have hmax_ge : ∀ m : ℕ, (m : ℝ) + 2 ≤ maxCoord (degeneratingTorusSeq m) :=
    fun m ↦ Finset.le_sup' (degeneratingTorusSeq m) (Finset.mem_univ (1 : Fin 2))
  refine ⟨fun m ↦ ⟨fun i ↦ ?_,
      show (1 : ℝ) ≤ (m : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) m]⟩,
    fun t₀ ht₀ ↦ ?_, fun c hc ↦ ?_⟩
  · fin_cases i
    · exact zero_lt_one
    · change (0 : ℝ) < (m : ℝ) + 2
      positivity
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / t₀)
    refine ⟨m, fun hch ↦ ?_⟩
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mp (hch.2.1 0 (by decide))
    have h0 : degeneratingTorusSeq m ⟨0, by decide⟩ = 1 := rfl
    linarith [(div_lt_iff₀' ht₀).mp hm]
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
    refine ⟨m, fun hle ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hmax_ge m) (le_of_lt hc)
    have h0 : degeneratingTorusSeq m 0 = 1 := rfl
    linarith [(div_lt_iff₀' hc).mp hm]

/-! ### Part 5. Siegel-Domain Bochner Integrability of Global Unitary Theta Lifts -/

/-- Borel measurability of `{a | InSiegelChamber t₀ a}`. -/
lemma measurableSet_inSiegelChamber (r : ℕ) (t₀ : ℝ) :
    MeasurableSet {a : Fin r → ℝ | InSiegelChamber t₀ a} := by
  have heq : {a : Fin r → ℝ | InSiegelChamber t₀ a} =
      {a | 0 < t₀} ∩ ⋂ k : Fin r, {a | t₀ ≤ parabolicSimpleRoot a k} := by
    ext a
    simp [inSiegelChamber_iff_parabolicSimpleRoot]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.iInter fun k ↦ ?_)
  have hm : Measurable (fun a : Fin r → ℝ ↦ parabolicSimpleRoot a k) := by
    unfold parabolicSimpleRoot
    split_ifs with hk
    · exact (measurable_pi_apply k).div (measurable_pi_apply (⟨(k : ℕ) + 1, hk⟩ : Fin r))
    · exact measurable_pi_apply k
  exact measurableSet_le measurable_const hm
/-- Siegel reduction profile extending `(k, a) ↦ φ a (κ k)` by zero outside the chamber. -/
noncomputable def chamberSiegelProfile {K : Type*} {r : ℕ} (t₀ : ℝ) (κ : K → ℝ)
    (φ : (Fin r → ℝ) → ℝ → ℂ) (k : K) (a : Fin r → ℝ) : ℂ :=
  Set.indicator {b : Fin r → ℝ | InSiegelChamber t₀ b} (fun b ↦ φ b (κ k)) a
/-- Synthesis of proper isotropic flag cusp decay and Siegel-domain theta-lift integrability. -/
theorem flag_cusp_decay_theta_bochner_integrable {K H : Type*} [MeasurableSpace K]
    (μK : Measure K) [IsFiniteMeasure μK] {n r : ℕ} [NeZero r]
    {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsHermitianSignatureMatrix J)
    {W : Fin r → Submodule ℂ (Fin n → ℂ)} (hW : IsotropicFlag J W)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ρ : Fin r → ℤ) (κ : K → ℝ)
    {φ : (Fin r → ℝ) → ℝ → ℂ} (hmod : IsSmoothModerateGrowthOnFlag t₀ hermitianCenterRoot φ)
    (hcusp : HasVanishingFlagConstantTerm t₀ φ)
    (hφ_meas : AEStronglyMeasurable (fun p : K × (Fin r → ℝ) ↦ φ p.2 (κ p.1))
      (ThetaBochner.siegelMeasure μK r t₁))
    {hNorm : H → ℝ} {C_Θ : ℝ} {B : ℕ} {α : Fin r → ℕ} {Θ : K → (Fin r → ℝ) → H → ℂ}
    (hΘ : ThetaBochner.IsThetaModerateGrowth t₁ hNorm C_Θ B α μK Θ) :
    2 * r ≤ n ∧
      ThetaBochner.IsSiegelRapidDecay t₁ μK (chamberSiegelProfile t₀ κ φ) ∧
      (∀ h : H, Integrable (fun p : K × (Fin r → ℝ) ↦
        chamberSiegelProfile t₀ κ φ p.1 p.2 * star (Θ p.1 p.2 h) *
          (ThetaBochner.haarModulus ρ p.2 : ℂ)) (ThetaBochner.siegelMeasure μK r t₁)) ∧
      ∃ C_lift : ℝ, 0 ≤ C_lift ∧ ∀ h : H,
        ‖ThetaBochner.thetaLiftSiegel μK t₁ ρ (chamberSiegelProfile t₀ κ φ) Θ h‖ ≤
          C_lift * (1 + hNorm h) ^ B := by
  obtain ⟨h2r, _, hrapid⟩ := rapid_decay_along_proper_isotropic_flag hJ hW ht₀ hmod hcusp
  have hind_meas : AEStronglyMeasurable
      (fun p : K × (Fin r → ℝ) ↦ chamberSiegelProfile t₀ κ φ p.1 p.2)
      (ThetaBochner.siegelMeasure μK r t₁) :=
    (hφ_meas.indicator ((measurableSet_inSiegelChamber r t₀).preimage measurable_snd)).congr
      (Filter.Eventually.of_forall fun p ↦ by
        by_cases hp : InSiegelChamber t₀ p.2
        · simp [chamberSiegelProfile, hp]
        · simp [chamberSiegelProfile, hp])
  have hsieg : ThetaBochner.IsSiegelRapidDecay t₁ μK (chamberSiegelProfile t₀ κ φ) := by
    refine ⟨hind_meas, fun M ↦ ?_⟩
    obtain ⟨D, hD_pos, hD⟩ := hrapid (r * M)
    refine ⟨D, hD_pos.le, fun k a ha ↦ ?_⟩
    by_cases hch : InSiegelChamber t₀ a
    · rw [chamberSiegelProfile, Set.indicator_of_mem hch]
      have hmax_pos : 0 < maxCoord a := (maxCoord_properties hch).2.2.2
      have hprod_ge : ((maxCoord a) ^ (-(M : ℤ))) ^ r ≤ ∏ i : Fin r, (a i) ^ (-(M : ℤ)) := by
        calc
          ((maxCoord a) ^ (-(M : ℤ))) ^ r = ∏ _ : Fin r, (maxCoord a) ^ (-(M : ℤ)) := by simp
          _ ≤ ∏ i : Fin r, (a i) ^ (-(M : ℤ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ zpow_nonneg hmax_pos.le _) fun i _ ↦ ?_
            have hai_pos : 0 < a i := (inSiegelChamber_coord_pos_and_pow hch).1 i
            have hai_le : a i ≤ maxCoord a := (maxCoord_properties hch).1 i
            rw [zpow_neg (maxCoord a) (M : ℤ), zpow_natCast, zpow_neg (a i) (M : ℤ), zpow_natCast]
            exact inv_anti₀ (pow_pos hai_pos M) (pow_le_pow_left₀ hai_pos.le hai_le M)
      have hexp : ((maxCoord a) ^ (-(M : ℤ))) ^ r = (maxCoord a) ^ (-((r * M : ℕ) : ℤ)) := by
        rw [zpow_neg (maxCoord a) (M : ℤ), zpow_natCast, inv_pow, ← pow_mul, mul_comm M r,
          zpow_neg (maxCoord a) ((r * M : ℕ) : ℤ), zpow_natCast]
      rw [hexp] at hprod_ge
      exact le_trans (hD a hch (κ k)).2 (mul_le_mul_of_nonneg_left hprod_ge hD_pos.le)
    · rw [chamberSiegelProfile, Set.indicator_of_notMem hch, norm_zero]
      exact mul_nonneg hD_pos.le (Finset.prod_nonneg fun i _ ↦
        zpow_nonneg (lt_of_lt_of_le ht₁ ((ThetaBochner.mem_siegelCone).mp ha i)).le _)
  exact ⟨h2r, hsieg,
    fun h ↦ ThetaBochner.integrable_cuspForm_mul_thetaKernel_siegel μK ht₁ ρ hsieg hΘ h,
    ThetaBochner.exists_poly_bound_thetaLiftSiegel μK ht₁ ρ hsieg hΘ⟩
/-- Concrete `U(2, 2)` ground synthesis of isotropic flag cusp decay and theta integrability. -/
theorem rankFour_flagCuspForm_thetaLift_integrable :
    chamberSiegelProfile 1 (fun _ : UnitAddCircle ↦ 0) fourierModeTwoCuspForm 0
        standardRankTwoChamberPoint ≠ 0 ∧
      ThetaBochner.IsSiegelRapidDecay 1 (volume : Measure UnitAddCircle)
        (chamberSiegelProfile 1 (fun _ : UnitAddCircle ↦ 0) fourierModeTwoCuspForm) ∧
      (∀ h : ℂ, Integrable (fun p : UnitAddCircle × (Fin 2 → ℝ) ↦
        chamberSiegelProfile 1 (fun _ : UnitAddCircle ↦ 0) fourierModeTwoCuspForm p.1 p.2 *
          star (ThetaBochner.rankTwoModulatedThetaKernel p.1 p.2 h) *
          (ThetaBochner.haarModulus 0 p.2 : ℂ))
        (ThetaBochner.siegelMeasure (volume : Measure UnitAddCircle) 2 1)) ∧
      ∃ C_lift : ℝ, 0 ≤ C_lift ∧ ∀ h : ℂ,
        ‖ThetaBochner.thetaLiftSiegel (volume : Measure UnitAddCircle) 1 0
          (chamberSiegelProfile 1 (fun _ : UnitAddCircle ↦ 0) fourierModeTwoCuspForm)
          ThetaBochner.rankTwoModulatedThetaKernel h‖ ≤ C_lift * (1 + ‖h‖) ^ 2 := by
  have hch2 := inSiegelChamber_standardChamberPoints.1
  have hne : chamberSiegelProfile 1 (fun _ : UnitAddCircle ↦ 0) fourierModeTwoCuspForm 0
      standardRankTwoChamberPoint ≠ 0 := by
    rw [chamberSiegelProfile, Set.indicator_of_mem hch2]
    simp [fourierModeTwoCuspForm, fourierGaussianCuspForm]
  have hadm := fourierGaussianCuspForm_admissible (r := 2) 1 two_ne_zero
  have hmeas : AEStronglyMeasurable
      (fun p : UnitAddCircle × (Fin 2 → ℝ) ↦ fourierModeTwoCuspForm p.2 0)
      (ThetaBochner.siegelMeasure (volume : Measure UnitAddCircle) 2 1) := by
    refine (?_ : Continuous _).aestronglyMeasurable
    have heq : (fun p : UnitAddCircle × (Fin 2 → ℝ) ↦ fourierModeTwoCuspForm p.2 0) =
        fun p ↦ (Real.exp (-(p.2 0) ^ 2) : ℂ) :=
      funext fun p ↦ by simp [fourierModeTwoCuspForm, fourierGaussianCuspForm]
    rw [heq]
    fun_prop
  have hmain := flag_cusp_decay_theta_bochner_integrable (volume : Measure UnitAddCircle)
    (isHermitianSignatureMatrix_splitHyperbolic 2).2
    (isotropicFlag_standardMaximalIsotropicFlag 2) zero_lt_one zero_lt_one 0
    (fun _ : UnitAddCircle ↦ 0) hadm.1 hadm.2 hmeas
    ThetaBochner.isThetaModerateGrowth_rankTwoModulatedThetaKernel
  exact ⟨hne, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end UnitaryShimura.FlagSiegelDecay

end
