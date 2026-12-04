module

public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Geometry.Hodge.Structure
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Geometry.Hodge.Decomposition

/-!
# Cyclic Orthogonal Representations, Induced Hermitian Signatures, and Equivariant Period Domains
Under standard Lean axioms, infrastructure for cyclic orthogonal automorphisms on pure Hodge
structures, induced
Hermitian forms and signatures, equivariant period domains, and Local Torelli criteria:
1. **Induced Hermitian forms**: `hermitianOfBilin`, `hermitianRealDiag`, and nondegeneracy.
2. **Cyclic representations**: `cyclicWeightSpace`, `cyclicWeightProj`, internal direct sum,
   conjugation, orthogonality, and the `d = 2` vs. `3 ≤ d` isotropy dichotomy.
3. **Hermitian signature theorem**: `realHodgeOneOne`, negative definiteness, and `(2, h^{1,1}_1)` /
   `(1, h^{1,1}_1)` splittings (`cyclicWeightSpace_one_splitting_of_two` / `_of_three_le`).
4. **Period domains & Local Torelli**: `cyclicPeriodDomain`, `quadricTangentHyperplane`, tangent
   dimensions, and Local Torelli diffeomorphism criteria (`witnessOrderTwo_signature`,
   `witnessOrderThree_signature`).

## Main declarations
- `TauCeti.Hodge.hermitianOfBilin`, `TauCeti.Hodge.hermitianRealDiag`,
  `TauCeti.Hodge.nondegenerate_hermitianOfBilin_iff`.
- `TauCeti.Hodge.cyclicWeightSpace`, `TauCeti.Hodge.cyclicWeightProj`,
  `TauCeti.Hodge.isInternal_cyclicWeightSpace`, `TauCeti.Hodge.conj_mem_cyclicWeightSpace`,
  `TauCeti.Hodge.bilinForm_eq_zero_on_cyclicWeightSpace_one_of_three_le`,
  `TauCeti.Hodge.nondegenerate_bilinForm_restrict_cyclicWeightSpace_one_of_two`.
- `TauCeti.Hodge.realHodgeOneOne`, `TauCeti.Hodge.negDef_realHodgeOneOne_of_sigPos_eq_one`,
  `TauCeti.Hodge.cyclicWeightSpace_one_splitting_of_two`,
  `TauCeti.Hodge.cyclicWeightSpace_one_splitting_of_three_le`.
- `TauCeti.Hodge.cyclicPeriodDomain`, `TauCeti.Hodge.quadricTangentHyperplane`,
  `TauCeti.Hodge.finrank_hom_span_quotient_of_three_le`,
  `TauCeti.Hodge.finrank_hom_span_quadricTangentHyperplane_quotient_of_two`,
  `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv_of_finrank_eq`,
  `TauCeti.isLocalDiffeomorphAt_of_comm_square`,
  `TauCeti.Hodge.witnessOrderTwo_signature`, `TauCeti.Hodge.witnessOrderThree_signature`. -/

public section

open scoped DirectSum LinearAlgebra.Projectivization

namespace TauCeti.Hodge

/-! ### 1. Induced Hermitian form and real diagonal pairing -/

section HermitianOfBilin

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Sesquilinear form on `W` induced by `B` and conjugation `ω`: `(α, β) ↦ B α (ω β)`. -/
@[expose] def hermitianOfBilin (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W) :
    W →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ where
  toFun x := (B x).comp ω.toEquiv.toLinearMap
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp

/-- Definitional unfolding of `hermitianOfBilin`. -/
theorem hermitianOfBilin_def (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W) :
    hermitianOfBilin ω B =
      { toFun := fun x ↦ (B x).comp ω.toEquiv.toLinearMap
        map_add' := fun _ _ ↦ by ext z; simp
        map_smul' := fun _ _ ↦ by ext z; simp } := rfl

/-- Evaluation of `hermitianOfBilin ω B` at `(α, β)` equals `B α (ω.toEquiv β)`. -/
@[simp, grind =] theorem hermitianOfBilin_apply (ω : Conjugation W)
    (B : LinearMap.BilinForm ℂ W) (α β : W) : hermitianOfBilin ω B α β = B α (ω.toEquiv β) := rfl

/-- When `B` is symmetric and real, `hermitianOfBilin ω B` is conjugate-symmetric. -/
theorem hermitianOfBilin_conj_symm {ω : Conjugation W} {B : LinearMap.BilinForm ℂ W}
    (hBsymm : B.IsSymm) (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    (α β : W) : hermitianOfBilin ω B α β = starRingEnd ℂ (hermitianOfBilin ω B β α) := by
  rw [hermitianOfBilin_apply, hermitianOfBilin_apply, hBsymm.eq α (ω.toEquiv β)]
  conv_lhs => rw [← ω.apply_apply α]
  exact hBreal β (ω.toEquiv α)

/-- Diagonal values of `hermitianOfBilin ω B` are real when `B` is symmetric and real. -/
theorem hermitianOfBilin_self_im {ω : Conjugation W} {B : LinearMap.BilinForm ℂ W}
    (hBsymm : B.IsSymm) (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    (α : W) : (hermitianOfBilin ω B α α).im = 0 :=
  Complex.conj_eq_iff_im.mp (hermitianOfBilin_conj_symm hBsymm hBreal α α).symm

/-- `hermitianOfBilin ω B` is nondegenerate if and only if `B` is nondegenerate. -/
theorem nondegenerate_hermitianOfBilin_iff (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W) :
    (hermitianOfBilin ω B).Nondegenerate ↔ B.Nondegenerate := by
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x hx ↦ hL x fun y ↦ hx (ω.toEquiv y), fun y hy ↦ ?_⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun x hx ↦ hL x fun z ↦ by simpa using hx (ω.toEquiv z), fun y hy ↦ ?_⟩⟩
  · simpa only [ω.apply_apply, map_zero] using congrArg ω.toEquiv
      (hR (ω.toEquiv y) fun x ↦ by rw [hermitianOfBilin_apply, ω.apply_apply]; exact hy x)
  · simpa only [ω.apply_apply, map_zero] using congrArg ω.toEquiv
      (hR (ω.toEquiv y) fun x ↦ by simpa using hy x)

/-- The real diagonal pairing `α ↦ Re B(α, ω α)`. -/
@[expose] def hermitianRealDiag (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W) (α : W) : ℝ :=
  (B α (ω.toEquiv α)).re

/-- Definitional unfolding of `hermitianRealDiag`. -/
theorem hermitianRealDiag_def (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W) (α : W) :
    hermitianRealDiag ω B α = (B α (ω.toEquiv α)).re := rfl

/-- `hermitianRealDiag` at `0` vanishes. -/
@[simp] theorem hermitianRealDiag_zero (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W) :
    hermitianRealDiag ω B 0 = 0 := by simp [hermitianRealDiag_def]

/-- Scaling by `c : ℂ` scales `hermitianRealDiag ω B` by `‖c‖ ^ 2`. -/
@[simp] theorem hermitianRealDiag_smul (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W)
    (c : ℂ) (α : W) : hermitianRealDiag ω B (c • α) = ‖c‖ ^ 2 * hermitianRealDiag ω B α := by
  simp only [hermitianRealDiag_def, map_smul, ω.toEquiv.map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul]
  rw [mul_left_comm, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- Conjugating preserves `hermitianRealDiag ω B` whenever `B` is real. -/
@[simp] theorem hermitianRealDiag_conj {ω : Conjugation W} {B : LinearMap.BilinForm ℂ W}
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y)) (α : W) :
    hermitianRealDiag ω B (ω.toEquiv α) = hermitianRealDiag ω B α := by
  have h := hBreal α (ω.toEquiv α)
  rw [ω.apply_apply] at h
  rw [hermitianRealDiag_def, hermitianRealDiag_def, ω.apply_apply, h, Complex.conj_re]

/-- Negating preserves `hermitianRealDiag ω B`. -/
@[simp] theorem hermitianRealDiag_neg (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W) (α : W) :
    hermitianRealDiag ω B (-α) = hermitianRealDiag ω B α := by
  simp [hermitianRealDiag_def]

/-- `hermitianRealDiag ω B` is additive on `hermitianOfBilin ω B`-orthogonal sums. -/
theorem hermitianRealDiag_add_of_hermitian_eq_zero {ω : Conjugation W}
    {B : LinearMap.BilinForm ℂ W} (hBsymm : B.IsSymm)
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    {α β : W} (h_orth : hermitianOfBilin ω B α β = 0) :
    hermitianRealDiag ω B (α + β) = hermitianRealDiag ω B α + hermitianRealDiag ω B β := by
  have hβα : B β (ω.toEquiv α) = 0 :=
    (hermitianOfBilin_conj_symm hBsymm hBreal β α).trans (by rw [h_orth, map_zero])
  simp only [hermitianRealDiag_def, map_add, LinearMap.add_apply,
    show B α (ω.toEquiv β) = 0 from h_orth, hβα, add_zero, zero_add, Complex.add_re]
end HermitianOfBilin

/-! ### 2. Cyclic orthogonal representations and Fourier weight-space decomposition -/

section CyclicWeightSpaces

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The `ξ ^ k`-eigenspace of `g : W ≃ₗ[ℂ] W`. -/
@[expose] def cyclicWeightSpace (g : W ≃ₗ[ℂ] W) (ξ : ℂ) (k : ℕ) : Submodule ℂ W :=
  Module.End.eigenspace g.toLinearMap (ξ ^ k)

/-- Definitional unfolding of `cyclicWeightSpace`. -/
theorem cyclicWeightSpace_def (g : W ≃ₗ[ℂ] W) (ξ : ℂ) (k : ℕ) :
    cyclicWeightSpace g ξ k = Module.End.eigenspace g.toLinearMap (ξ ^ k) := rfl

/-- Membership in `cyclicWeightSpace g ξ k` means `g x = (ξ ^ k) • x`. -/
@[simp, grind =] theorem mem_cyclicWeightSpace_iff (g : W ≃ₗ[ℂ] W) (ξ : ℂ) (k : ℕ) (x : W) :
    x ∈ cyclicWeightSpace g ξ k ↔ g x = (ξ ^ k) • x := Module.End.mem_eigenspace_iff
private lemma pow_mod_of_pow_eq_one {α : Type*} [Monoid α] {x : α} {d : ℕ}
    (hx : x ^ d = 1) (m : ℕ) : x ^ (m % d) = x ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hx, one_pow, one_mul]
private lemma linearMap_pow_succ_apply (g : W ≃ₗ[ℂ] W) (j : ℕ) (x : W) :
    g ((g.toLinearMap ^ j) x) = (g.toLinearMap ^ (j + 1)) x := by
  rw [pow_succ', Module.End.mul_eq_comp]; rfl
private lemma pow_fin_val_add_one {α : Type*} [Monoid α] {x : α} {d : ℕ} [NeZero d]
    (hx : x ^ d = 1) (j : Fin d) : x ^ ((j + 1 : Fin d) : ℕ) = x ^ ((j : ℕ) + 1) := by
  simp only [Fin.val_add, Fin.val_one']
  rw [pow_mod_of_pow_eq_one hx, pow_add, pow_mod_of_pow_eq_one hx, ← pow_add]
private lemma linearMap_pow_eq_pow (g : W ≃ₗ[ℂ] W) (m : ℕ) (y : W) :
    (g.toLinearMap ^ m) y = (g ^ m) y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, pow_succ']; rfl
private lemma linearMap_pow_apply_of_mem_cyclicWeightSpace {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {k : ℕ}
    {x : W} (hx : x ∈ cyclicWeightSpace g ξ k) (j : ℕ) :
    (g.toLinearMap ^ j) x = (ξ ^ k) ^ j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih,
        LinearEquiv.coe_toLinearMap, map_smul, (mem_cyclicWeightSpace_iff g ξ k x).mp hx, smul_smul,
        ← pow_succ]
private lemma geom_sum_fin_eq_zero {μ : ℂ} {d : ℕ} (hμd : μ ^ d = 1) (hμ1 : μ ≠ 1) :
    ∑ j : Fin d, μ ^ (j : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul, hμd, sub_self])).resolve_right (sub_ne_zero.mpr hμ1)
private lemma starRingEnd_pow_primitiveRoot {ξ : ℂ} {d : ℕ} (hd : 0 < d)
    (hξ : IsPrimitiveRoot ξ d) (k : ℕ) : starRingEnd ℂ (ξ ^ k) = ξ ^ (d - k % d) := by
  have hconj : starRingEnd ℂ ξ = ξ⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hξ.norm'_eq_one hd.ne']; simp)
  rw [map_pow, hconj, inv_pow, ← pow_mod_of_pow_eq_one hξ.pow_eq_one k]
  exact (eq_inv_of_mul_eq_one_left (by
    rw [← pow_add, Nat.sub_add_cancel (Nat.mod_lt k hd).le, hξ.pow_eq_one])).symm

/-- Weight spaces depend on `k` only modulo `d` whenever `ξ ^ d = 1`. -/
theorem cyclicWeightSpace_mod (g : W ≃ₗ[ℂ] W) {ξ : ℂ} {d : ℕ} (hξ : ξ ^ d = 1) (k : ℕ) :
    cyclicWeightSpace g ξ (k % d) = cyclicWeightSpace g ξ k := by
  simp only [cyclicWeightSpace_def, pow_mod_of_pow_eq_one hξ k]

/-- The Fourier projector onto `cyclicWeightSpace g ξ k`. -/
@[expose] noncomputable def cyclicWeightProj (g : W ≃ₗ[ℂ] W) (ξ : ℂ) (d k : ℕ) : W →ₗ[ℂ] W :=
  ((d : ℂ)⁻¹) • ∑ j : Fin d, ((ξ ^ k)⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ))

/-- Definitional unfolding of `cyclicWeightProj`. -/
theorem cyclicWeightProj_def (g : W ≃ₗ[ℂ] W) (ξ : ℂ) (d k : ℕ) : cyclicWeightProj g ξ d k =
    ((d : ℂ)⁻¹) • ∑ j : Fin d, ((ξ ^ k)⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ)) := rfl

/-- Pointwise evaluation formula for `cyclicWeightProj`. -/
theorem cyclicWeightProj_apply (g : W ≃ₗ[ℂ] W) (ξ : ℂ) (d k : ℕ) (x : W) :
    cyclicWeightProj g ξ d k x =
      ((d : ℂ)⁻¹) • ∑ j : Fin d, ((ξ ^ k)⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ)) x := by
  simp [cyclicWeightProj_def, LinearMap.sum_apply]

/-- The image of `cyclicWeightProj g ξ d k` lies in `cyclicWeightSpace g ξ k`. -/
theorem cyclicWeightProj_mem_cyclicWeightSpace {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hg : g ^ d = 1) (hξ : ξ ^ d = 1) (k : ℕ) (x : W) :
    cyclicWeightProj g ξ d k x ∈ cyclicWeightSpace g ξ k := by
  have : NeZero d := ⟨hd.ne'⟩
  have hξ0 : ξ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hd.ne'] at hξ)
  have hgd : g.toLinearMap ^ d = 1 := by ext y; rw [linearMap_pow_eq_pow, hg]; rfl
  have hinvd : ((ξ ^ k)⁻¹) ^ d = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hξ, one_pow, inv_one]
  have hterm : ∀ j : Fin d, g (((ξ ^ k)⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ)) x) =
      (ξ ^ k) • (((ξ ^ k)⁻¹ ^ ((j + 1 : Fin d) : ℕ)) •
        (g.toLinearMap ^ ((j + 1 : Fin d) : ℕ)) x) := fun j ↦ by
    rw [map_smul, linearMap_pow_succ_apply, smul_smul, pow_fin_val_add_one hgd j]
    congr 1; rw [pow_fin_val_add_one hinvd j, pow_succ', ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k hξ0), one_mul]
  rw [mem_cyclicWeightSpace_iff, cyclicWeightProj_apply, map_smul, map_sum,
    show ∑ j : Fin d, g (((ξ ^ k)⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ)) x) =
      (ξ ^ k) • ∑ j : Fin d, ((ξ ^ k)⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ)) x from by
      rw [Finset.smul_sum]; exact (Finset.sum_congr rfl fun j _ ↦ hterm j).trans (Equiv.sum_comp
        (Equiv.addRight (1 : Fin d)) fun m : Fin d ↦ (ξ ^ k) •
          (((ξ ^ k)⁻¹ ^ (m : ℕ)) • (g.toLinearMap ^ (m : ℕ)) x)), smul_comm]

/-- `cyclicWeightProj g ξ d k` fixes every vector in `cyclicWeightSpace g ξ k`. -/
theorem cyclicWeightProj_apply_of_mem {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ} (hd : 0 < d)
    (hξ : ξ ^ d = 1) {k : ℕ} {x : W} (hx : x ∈ cyclicWeightSpace g ξ k) :
    cyclicWeightProj g ξ d k x = x := by
  have hξ0 : ξ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hd.ne'] at hξ)
  rw [cyclicWeightProj_apply,
    show ∑ j : Fin d, ((ξ ^ k)⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ)) x =
        ∑ _ : Fin d, x from Finset.sum_congr rfl fun j _ ↦ by
      rw [linearMap_pow_apply_of_mem_cyclicWeightSpace hx, smul_smul, ← mul_pow,
        inv_mul_cancel₀ (pow_ne_zero k hξ0), one_pow, one_smul],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr hd.ne'), one_smul]

/-- `cyclicWeightProj g ξ d k` is idempotent. -/
theorem cyclicWeightProj_idem {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ} (hd : 0 < d)
    (hg : g ^ d = 1) (hξ : ξ ^ d = 1) (k : ℕ) (x : W) :
    cyclicWeightProj g ξ d k (cyclicWeightProj g ξ d k x) = cyclicWeightProj g ξ d k x :=
  cyclicWeightProj_apply_of_mem hd hξ (cyclicWeightProj_mem_cyclicWeightSpace hd hg hξ k x)

/-- `cyclicWeightProj g ξ d k` annihilates `cyclicWeightSpace g ξ l` for `k ≠ l`. -/
theorem cyclicWeightProj_apply_eq_zero_of_mem_of_ne {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hξ : IsPrimitiveRoot ξ d) {k l : Fin d} (hkl : k ≠ l)
    {x : W} (hx : x ∈ cyclicWeightSpace g ξ l) : cyclicWeightProj g ξ d (k : ℕ) x = 0 := by
  rw [cyclicWeightProj_apply]; let μ : ℂ := (ξ ^ (k : ℕ))⁻¹ * ξ ^ (l : ℕ)
  have hμd : μ ^ d = 1 := by
    dsimp only [μ]; rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (k : ℕ) d,
      mul_comm (l : ℕ) d, pow_mul, pow_mul, hξ.pow_eq_one, one_pow, inv_one, one_mul, one_pow]
  have hμ1 : μ ≠ 1 := fun h1 ↦ hkl (Fin.ext (hξ.pow_inj k.2 l.2 (show ξ ^ (l : ℕ) = ξ ^ (k : ℕ) by
    simpa [μ, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (k : ℕ) (hξ.ne_zero hd.ne'))] using
      congrArg (fun z ↦ ξ ^ (k : ℕ) * z) h1).symm))
  rw [show ∑ j : Fin d, ((ξ ^ (k : ℕ))⁻¹ ^ (j : ℕ)) • (g.toLinearMap ^ (j : ℕ)) x =
      (∑ j : Fin d, μ ^ (j : ℕ)) • x from by
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearMap_pow_apply_of_mem_cyclicWeightSpace hx, smul_smul, ← mul_pow],
    geom_sum_fin_eq_zero hμd hμ1, zero_smul, smul_zero]

/-- Distinct Fourier projectors compose to `0`. -/
theorem cyclicWeightProj_comp_of_ne {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hg : g ^ d = 1) (hξ : IsPrimitiveRoot ξ d) {k l : Fin d} (hkl : k ≠ l) :
    (cyclicWeightProj g ξ d k).comp (cyclicWeightProj g ξ d l) = 0 :=
  LinearMap.ext fun x ↦ cyclicWeightProj_apply_eq_zero_of_mem_of_ne hd hξ hkl
    (cyclicWeightProj_mem_cyclicWeightSpace hd hg hξ.pow_eq_one l x)

/-- The Fourier projectors `cyclicWeightProj g ξ d k` over `k : Fin d` sum to `id`. -/
theorem sum_cyclicWeightProj_eq_id (g : W ≃ₗ[ℂ] W) {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hξ : IsPrimitiveRoot ξ d) :
    ∑ k : Fin d, cyclicWeightProj g ξ d k = LinearMap.id := by
  ext x; rw [LinearMap.sum_apply, LinearMap.id_apply]
  have hswap : ∑ k : Fin d, cyclicWeightProj g ξ d k x =
      ((d : ℂ)⁻¹) • ∑ j : Fin d, (∑ k : Fin d, (ξ⁻¹ ^ (j : ℕ)) ^ (k : ℕ)) •
        (g.toLinearMap ^ (j : ℕ)) x := by
    simp_rw [cyclicWeightProj_apply, ← Finset.smul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      congr 1; rw [inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hzero : ∑ j : Fin d, (∑ k : Fin d, (ξ⁻¹ ^ (j : ℕ)) ^ (k : ℕ)) •
      (g.toLinearMap ^ (j : ℕ)) x = (d : ℂ) • x := by
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [Nat.cast_smul_eq_nsmul]
    · intro j _ hj0
      rw [geom_sum_fin_eq_zero
        (by rw [← pow_mul, mul_comm, pow_mul, inv_pow, hξ.pow_eq_one, inv_one, one_pow])
        fun h1 ↦ (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)).ne'
          (hξ.pow_inj j.2 hd (by rw [inv_pow, inv_eq_one] at h1; simpa using h1)), zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hswap, hzero, smul_smul, inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr hd.ne'), one_smul]

/-- **Fourier weight-space decomposition**: `cyclicWeightSpace g ξ k` form an internal
direct sum. -/
theorem isInternal_cyclicWeightSpace {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hg : g ^ d = 1) (hξ : IsPrimitiveRoot ξ d) :
    DirectSum.IsInternal (fun k : Fin d ↦ cyclicWeightSpace g ξ k) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i ↦ ?_) (eq_top_iff.mpr ?_)
  · rw [Submodule.disjoint_def]; intro x hxi hxs
    have hker : (⨆ j, ⨆ (_ : j ≠ i), cyclicWeightSpace g ξ j) ≤
        LinearMap.ker (cyclicWeightProj g ξ d i) :=
      iSup_le fun j ↦ iSup_le fun hji _ hy ↦
        cyclicWeightProj_apply_eq_zero_of_mem_of_ne hd hξ hji.symm hy
    simpa [cyclicWeightProj_apply_of_mem hd hξ.pow_eq_one hxi] using LinearMap.mem_ker.mp (hker hxs)
  · intro x _
    rw [show x = ∑ k : Fin d, cyclicWeightProj g ξ d k x by
      simpa [LinearMap.sum_apply] using
        (LinearMap.congr_fun (sum_cyclicWeightProj_eq_id g hd hξ) x).symm]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.mem_iSup_of_mem k (cyclicWeightProj_mem_cyclicWeightSpace hd hg hξ.pow_eq_one k x)

/-- Conjugation sends `cyclicWeightSpace g ξ k` into `cyclicWeightSpace g ξ (d - k % d)`. -/
theorem conj_mem_cyclicWeightSpace {ω : Conjugation W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hξ : IsPrimitiveRoot ξ d) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x)) (k : ℕ)
    {x : W} (hx : x ∈ cyclicWeightSpace g ξ k) :
    ω.toEquiv x ∈ cyclicWeightSpace g ξ (d - k % d) := by
  rw [mem_cyclicWeightSpace_iff] at hx ⊢
  rw [hωg, hx, ω.toEquiv.map_smulₛₗ, starRingEnd_pow_primitiveRoot hd hξ k]

/-- Conjugation maps `cyclicWeightSpace g ξ k` onto `cyclicWeightSpace g ξ (d - k % d)`. -/
theorem map_conj_cyclicWeightSpace {ω : Conjugation W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hξ : IsPrimitiveRoot ξ d) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x)) (k : ℕ) :
    (cyclicWeightSpace g ξ k).map ω.toEquiv.toLinearMap = cyclicWeightSpace g ξ (d - k % d) := by
  refine le_antisymm (fun _ ⟨x, hx, h⟩ ↦ h ▸ conj_mem_cyclicWeightSpace hd hξ hωg k hx)
    fun y hy ↦ ⟨ω.toEquiv y, ?_, ω.apply_apply y⟩
  have hy' := conj_mem_cyclicWeightSpace hd hξ hωg (d - k % d) hy
  rw [← cyclicWeightSpace_mod g hξ.pow_eq_one k]
  rcases eq_or_ne (k % d) 0 with hk0 | hk0
  · simpa [hk0, cyclicWeightSpace_mod g hξ.pow_eq_one, hξ.pow_eq_one] using hy'
  · have hsub : d - (d - k % d) % d = k % d := by
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hd (Nat.pos_of_ne_zero hk0))]
      exact Nat.sub_sub_self (Nat.mod_lt k hd).le
    simpa [hsub] using hy'

/-- For `2 ≤ d`, conjugation sends `cyclicWeightSpace g ξ 1` into `cyclicWeightSpace g ξ (d - 1)`.
-/
theorem conj_mem_cyclicWeightSpace_one {ω : Conjugation W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 2 ≤ d) (hξ : IsPrimitiveRoot ξ d) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x)) {x : W}
    (hx : x ∈ cyclicWeightSpace g ξ 1) : ω.toEquiv x ∈ cyclicWeightSpace g ξ (d - 1) := by
  simpa only [Nat.mod_eq_of_lt (by omega : 1 < d)] using
    conj_mem_cyclicWeightSpace (by omega) hξ hωg 1 hx

/-- For `d = 2`, conjugation stabilizes `cyclicWeightSpace g ξ 1`. -/
theorem map_conj_cyclicWeightSpace_one_of_two {ω : Conjugation W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ 2) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x)) :
    (cyclicWeightSpace g ξ 1).map ω.toEquiv.toLinearMap = cyclicWeightSpace g ξ 1 := by
  simpa using map_conj_cyclicWeightSpace (by omega) hξ hωg 1

/-- For `3 ≤ d`, `cyclicWeightSpace g ξ 1` and `cyclicWeightSpace g ξ (d - 1)` are disjoint. -/
theorem disjoint_cyclicWeightSpace_one_sub_one_of_three_le {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 3 ≤ d) (hξ : IsPrimitiveRoot ξ d) :
    Disjoint (cyclicWeightSpace g ξ 1) (cyclicWeightSpace g ξ (d - 1)) := by
  rw [Submodule.disjoint_def]; intro x hx1 hxd; rw [mem_cyclicWeightSpace_iff] at hx1 hxd
  exact (smul_eq_zero.mp (show (ξ ^ 1 - ξ ^ (d - 1)) • x = 0 by
    rw [sub_smul, ← hx1, ← hxd, sub_self])).resolve_left (sub_ne_zero.mpr fun h ↦ by
      have := hξ.pow_inj (by omega : 1 < d) (by omega : d - 1 < d) h; omega)

/-- Distinct weight spaces are `hermitianOfBilin ω B`-orthogonal. -/
theorem hermitianOfBilin_eq_zero_of_mem_cyclicWeightSpace_ne {ω : Conjugation W}
    {B : LinearMap.BilinForm ℂ W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hξ : IsPrimitiveRoot ξ d) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    (hBorth : ∀ x y, B (g x) (g y) = B x y) {k l : Fin d} (hkl : k ≠ l) {x y : W}
    (hx : x ∈ cyclicWeightSpace g ξ k) (hy : y ∈ cyclicWeightSpace g ξ l) :
    hermitianOfBilin ω B x y = 0 := by
  rw [hermitianOfBilin_apply]
  have hy' : g (ω.toEquiv y) = (ξ ^ (l : ℕ))⁻¹ • ω.toEquiv y := by
    rw [hωg, (mem_cyclicWeightSpace_iff g ξ l y).mp hy, ω.toEquiv.map_smulₛₗ,
      starRingEnd_pow_primitiveRoot hd hξ l, Nat.mod_eq_of_lt l.2]
    congr 1; exact eq_inv_of_mul_eq_one_left
      (by rw [← pow_add, Nat.sub_add_cancel l.2.le, hξ.pow_eq_one])
  have heq : B x (ω.toEquiv y) = (ξ ^ (k : ℕ) * (ξ ^ (l : ℕ))⁻¹) * B x (ω.toEquiv y) := by
    conv_lhs =>
      rw [← hBorth x (ω.toEquiv y), (mem_cyclicWeightSpace_iff g ξ k x).mp hx, hy']
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hfac : ξ ^ (k : ℕ) * (ξ ^ (l : ℕ))⁻¹ ≠ 1 := fun h1 ↦ hkl (Fin.ext (hξ.pow_inj k.2 l.2 (by
    simpa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (l : ℕ) (hξ.ne_zero hd.ne'))] using
      congrArg (fun z ↦ z * ξ ^ (l : ℕ)) h1)))
  exact (mul_eq_zero.mp (show (1 - ξ ^ (k : ℕ) * (ξ ^ (l : ℕ))⁻¹) * B x (ω.toEquiv y) = 0 by
    rw [sub_mul, one_mul, ← heq, sub_self])).resolve_left (sub_ne_zero.mpr hfac.symm)

/-- `hermitianOfBilin ω B` restricts nondegenerately to every `cyclicWeightSpace g ξ k`. -/
theorem nondegenerate_hermitianOfBilin_domRestrict_cyclicWeightSpace {ω : Conjugation W}
    {B : LinearMap.BilinForm ℂ W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 0 < d) (hg : g ^ d = 1) (hξ : IsPrimitiveRoot ξ d)
    (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    (hBorth : ∀ x y, B (g x) (g y) = B x y) (hBnd : B.Nondegenerate) (k : Fin d) :
    ((hermitianOfBilin ω B).domRestrict₁₂
      (cyclicWeightSpace g ξ k) (cyclicWeightSpace g ξ k)).Nondegenerate := by
  have hHnd := (nondegenerate_hermitianOfBilin_iff ω B).mpr hBnd
  have hz_sum : ∀ z : W, z = ∑ l : Fin d, cyclicWeightProj g ξ d l z := fun z ↦ by
    simpa [LinearMap.sum_apply] using
      (LinearMap.congr_fun (sum_cyclicWeightProj_eq_id g hd hξ) z).symm
  refine ⟨fun ⟨x, hx⟩ h ↦ Subtype.ext (hHnd.1 x fun z ↦ ?_),
    fun ⟨y, hy⟩ h ↦ Subtype.ext (hHnd.2 y fun z ↦ ?_)⟩
  · rw [hz_sum z, map_sum]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases eq_or_ne k l with rfl | hkl
    · exact h ⟨_, cyclicWeightProj_mem_cyclicWeightSpace hd hg hξ.pow_eq_one k z⟩
    · exact hermitianOfBilin_eq_zero_of_mem_cyclicWeightSpace_ne hd hξ hωg hBorth hkl hx
        (cyclicWeightProj_mem_cyclicWeightSpace hd hg hξ.pow_eq_one l z)
  · rw [hz_sum z, map_sum, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases eq_or_ne l k with rfl | hlk
    · exact h ⟨_, cyclicWeightProj_mem_cyclicWeightSpace hd hg hξ.pow_eq_one l z⟩
    · exact hermitianOfBilin_eq_zero_of_mem_cyclicWeightSpace_ne hd hξ hωg hBorth hlk
        (cyclicWeightProj_mem_cyclicWeightSpace hd hg hξ.pow_eq_one l z) hy

/-- For `3 ≤ d`, `cyclicWeightSpace g ξ 1` is totally `B`-isotropic. -/
theorem bilinForm_eq_zero_on_cyclicWeightSpace_one_of_three_le {B : LinearMap.BilinForm ℂ W}
    {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ} (hd : 3 ≤ d) (hξ : IsPrimitiveRoot ξ d)
    (hBorth : ∀ x y, B (g x) (g y) = B x y)
    {α β : W} (hα : α ∈ cyclicWeightSpace g ξ 1) (hβ : β ∈ cyclicWeightSpace g ξ 1) :
    B α β = 0 := by
  have heq : B α β = (ξ ^ 2) * B α β := by
    conv_lhs =>
      rw [← hBorth α β, (mem_cyclicWeightSpace_iff g ξ 1 α).mp hα,
        (mem_cyclicWeightSpace_iff g ξ 1 β).mp hβ]
      simp [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  exact (mul_eq_zero.mp (show (1 - ξ ^ 2) * B α β = 0 by
    rw [sub_mul, one_mul, ← heq, sub_self])).resolve_left (sub_ne_zero.mpr fun h1 ↦ by
      have := hξ.pow_inj (by omega : 2 < d) (by omega : 0 < d) (by simpa using h1.symm); omega)

/-- For `d = 2`, `B.restrict (cyclicWeightSpace g ξ 1)` is nondegenerate. -/
theorem nondegenerate_bilinForm_restrict_cyclicWeightSpace_one_of_two {ω : Conjugation W}
    {B : LinearMap.BilinForm ℂ W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ}
    (hg : g ^ 2 = 1) (hξ : IsPrimitiveRoot ξ 2) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    (hBorth : ∀ x y, B (g x) (g y) = B x y) (hBnd : B.Nondegenerate) :
    (B.restrict (cyclicWeightSpace g ξ 1)).Nondegenerate := by
  have hH := nondegenerate_hermitianOfBilin_domRestrict_cyclicWeightSpace
    (by omega : 0 < 2) hg hξ hωg hBorth hBnd 1
  have hstab : ∀ {y : W}, y ∈ cyclicWeightSpace g ξ 1 → ω.toEquiv y ∈ cyclicWeightSpace g ξ 1 :=
    fun hy ↦ (map_conj_cyclicWeightSpace_one_of_two hξ hωg) ▸ Submodule.mem_map_of_mem hy
  refine ⟨fun x hx ↦ hH.1 x fun y ↦ ?_, fun y hy ↦ ?_⟩
  · change B x.1 (ω.toEquiv y.1) = 0
    simpa [LinearMap.BilinForm.restrict_apply] using hx ⟨ω.toEquiv y.1, hstab y.2⟩
  · have hωy : (⟨ω.toEquiv y.1, hstab y.2⟩ : cyclicWeightSpace g ξ 1) = 0 :=
      hH.2 ⟨ω.toEquiv y.1, hstab y.2⟩ fun x ↦ by
        change B x.1 (ω.toEquiv (ω.toEquiv y.1)) = 0
        rw [ω.apply_apply]; simpa [LinearMap.BilinForm.restrict_apply] using hy x
    ext; simpa only [ω.apply_apply, map_zero, Submodule.coe_zero] using
      congrArg ω.toEquiv (congrArg Subtype.val hωy)
end CyclicWeightSpaces

/-! ### 3. Hermitian signature theorem on weight-1 space of a weight-2 Hodge structure -/

section WeightTwoSignature

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The real `(1, 1)`-subspace `{u ∈ hs.piece 1 | ω.toEquiv u = u}`. -/
@[expose] noncomputable def realHodgeOneOne {ω : Conjugation W} (hs : HodgeStructureOn W ω 2) :
    Submodule ℝ W := (hs.piece 1).restrictScalars ℝ ⊓ TauCeti.realPoints ω.toEquiv.toLinearMap

/-- Definitional unfolding of `realHodgeOneOne`. -/
theorem realHodgeOneOne_def {ω : Conjugation W} (hs : HodgeStructureOn W ω 2) : realHodgeOneOne hs =
    (hs.piece 1).restrictScalars ℝ ⊓ TauCeti.realPoints ω.toEquiv.toLinearMap := rfl

/-- Membership characterization for `realHodgeOneOne`. -/
@[simp, grind =] theorem mem_realHodgeOneOne_iff {ω : Conjugation W}
    (hs : HodgeStructureOn W ω 2) (u : W) :
    u ∈ realHodgeOneOne hs ↔ u ∈ hs.piece 1 ∧ ω.toEquiv u = u := by simp [realHodgeOneOne_def]

/-- The real bilinear form `(u, v) ↦ (B u v).re` on `realHodgeOneOne hs`. -/
@[expose] noncomputable def realHodgeOneOneForm {ω : Conjugation W} (hs : HodgeStructureOn W ω 2)
    (B : LinearMap.BilinForm ℂ W) : LinearMap.BilinForm ℝ (realHodgeOneOne hs) where
  toFun u :=
    { toFun := fun v ↦ (B u.1 v.1).re
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r v ↦ by simp [← Complex.coe_smul] }
  map_add' _ _ := by ext v; simp
  map_smul' r u := by ext v; simp [← Complex.coe_smul]

/-- Evaluation of `realHodgeOneOneForm hs B`. -/
@[simp, grind =] theorem realHodgeOneOneForm_apply {ω : Conjugation W}
    (hs : HodgeStructureOn W ω 2) (B : LinearMap.BilinForm ℂ W) (u v : realHodgeOneOne hs) :
    realHodgeOneOneForm hs B u v = (B u.1 v.1).re := rfl

/-- Symmetry of `realHodgeOneOneForm hs B` when `B` is symmetric. -/
theorem isSymm_realHodgeOneOneForm {ω : Conjugation W} (hs : HodgeStructureOn W ω 2)
    {B : LinearMap.BilinForm ℂ W} (hBsymm : B.IsSymm) : (realHodgeOneOneForm hs B).IsSymm where
  eq u v := by simp [hBsymm.eq u.1 v.1]
private lemma bilin_eq_re_of_mem_realPoints {ω : Conjugation W} {B : LinearMap.BilinForm ℂ W}
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    {u v : W} (hu : ω.toEquiv u = u) (hv : ω.toEquiv v = v) : B u v = ((B u v).re : ℂ) :=
  Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp (by rw [← hBreal u v, hu, hv])])
private lemma conjRealPart_mem_piece_one {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    {z : W} (hz : z ∈ hs.piece 1) : TauCeti.conjRealPart ω.toEquiv.toLinearMap z ∈ hs.piece 1 :=
  (TauCeti.conjRealPart_def z).symm ▸ Submodule.smul_mem _ _
    (Submodule.add_mem _ hz (by simpa using hs.conj_mem_piece hz))
private lemma conjImaginaryPart_mem_piece_one {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    {z : W} (hz : z ∈ hs.piece 1) :
    TauCeti.conjImaginaryPart ω.toEquiv.toLinearMap z ∈ hs.piece 1 :=
  (TauCeti.conjImaginaryPart_def z).symm ▸ Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.sub_mem _ (by simpa using hs.conj_mem_piece hz) hz))
private lemma effective_weight_two_sum {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    (heff : hs.IsEffective) (z : W) : z = hs.proj 2 z + hs.proj 1 z + hs.proj 0 z := by
  have hS : ∀ p ∉ ({0, 1, 2} : Finset ℤ), hs.proj p z = 0 := fun p hp ↦ by
    by_contra hp0
    have hpIcc := (hs.isEffective_iff_piece_ne_bot.mp heff) p fun hbot ↦ hp0
      (by have := hs.proj_mem p z; rwa [hbot, Submodule.mem_bot] at this)
    rw [Set.mem_Icc] at hpIcc; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    omega
  have hsum := hs.sum_proj_eq z hS
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  calc z = hs.proj 0 z + (hs.proj 1 z + hs.proj 2 z) := hsum.symm
    _ = hs.proj 2 z + hs.proj 1 z + hs.proj 0 z := by abel

/-- Nondegeneracy of `realHodgeOneOneForm hs B`. -/
theorem nondegenerate_realHodgeOneOneForm {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    (heff : hs.IsEffective) {B : LinearMap.BilinForm ℂ W} (hBsymm : B.IsSymm)
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    (hBnd : B.Nondegenerate)
    (hB12 : ∀ x ∈ hs.piece 2 ⊔ hs.piece 0, ∀ y ∈ hs.piece 1, B x y = 0) :
    (realHodgeOneOneForm hs B).Nondegenerate := by
  refine (isSymm_realHodgeOneOneForm hs hBsymm).isRefl.nondegenerate_iff_separatingLeft.mpr
    fun ⟨u, hu⟩ hu_orth ↦ Subtype.ext (hBnd.1 u fun z ↦ ?_)
  obtain ⟨hu1, huω⟩ := (mem_realHodgeOneOne_iff hs u).mp hu
  have hBv : ∀ {v : W}, v ∈ hs.piece 1 → ω.toEquiv v = v → B u v = 0 := fun {v} hv1 hvω ↦ by
    rw [bilin_eq_re_of_mem_realPoints hBreal huω hvω]
    simpa using hu_orth ⟨v, (mem_realHodgeOneOne_iff hs v).mpr ⟨hv1, hvω⟩⟩
  let z1 := hs.proj 1 z; have hz1 : z1 ∈ hs.piece 1 := hs.proj_mem 1 z
  have hz1_eq : B u z1 = 0 := by
    rw [← TauCeti.conjRealPart_add_I_smul_conjImaginaryPart z1, map_add, map_smul,
      hBv (conjRealPart_mem_piece_one hz1)
        (TauCeti.mem_realPoints.mp (TauCeti.conjRealPart_mem ω.involutive z1)),
      hBv (conjImaginaryPart_mem_piece_one hz1)
        (TauCeti.mem_realPoints.mp (TauCeti.conjImaginaryPart_mem ω.involutive z1)),
      smul_zero, add_zero]
  rw [effective_weight_two_sum heff z, map_add, map_add,
    (hBsymm.eq _ _).trans (hB12 _ (Submodule.mem_sup_left (hs.proj_mem 2 z)) u hu1),
    hz1_eq, (hBsymm.eq _ _).trans (hB12 _ (Submodule.mem_sup_right (hs.proj_mem 0 z)) u hu1),
    zero_add, add_zero]

/-- **Standalone signature-to-negativity lemma**: if `realHodgeOneOneForm hs B` is nondegenerate on
finite-dimensional `W` and has `sigPos = 1`, and `κ ∈ realHodgeOneOne hs` satisfies
`0 < (B κ.1 κ.1).re`, then `B` is negative definite on `κ^⊥` in `realHodgeOneOne hs`. -/
theorem negDef_realHodgeOneOne_of_sigPos_eq_one [FiniteDimensional ℂ W]
    {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    {B : LinearMap.BilinForm ℂ W} (hBsymm : B.IsSymm)
    (hnd : (realHodgeOneOneForm hs B).Nondegenerate)
    (hsig : _root_.sigPos (realHodgeOneOneForm hs B).toQuadraticMap = 1)
    {κ : realHodgeOneOne hs} (hκ : 0 < (B κ.1 κ.1).re)
    {u : realHodgeOneOne hs} (huκ : B u.1 κ.1 = 0) (hu0 : u ≠ 0) : (B u.1 u.1).re < 0 := by
  have : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W
  let Bℝ := realHodgeOneOneForm hs B
  have hBℝ_symm : Bℝ.IsSymm := isSymm_realHodgeOneOneForm hs hBsymm
  have hle_zero : ∀ v : realHodgeOneOne hs, Bℝ v κ = 0 → Bℝ v v ≤ 0 := fun v hvκ ↦ by
    by_contra! hpos
    have hortho : Bℝ.iIsOrtho ![κ, v] := LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Bℝ, hBℝ_symm.eq v κ]
    have hcard := Bℝ.card_le_sigPos_toQuadraticMap_of_iIsOrtho hortho fun i ↦ by
      fin_cases i <;> first | exact hκ | exact hpos
    rw [Fintype.card_fin, hsig] at hcard; omega
  have huκ' : Bℝ u κ = 0 := by simp [Bℝ, huκ]
  refine lt_of_le_of_ne (hle_zero u huκ') fun heq0 ↦ hu0 (hnd.1 u fun v ↦ ?_)
  let Kperp : Submodule ℝ (realHodgeOneOne hs) := Bℝ.orthogonal (ℝ ∙ κ)
  have h_orth_Kperp : ∀ w ∈ Kperp, Bℝ u w = 0 := fun w hw ↦ by
    have hwκ : Bℝ w κ = 0 := (hBℝ_symm.eq w κ).trans (hw κ (Submodule.mem_span_singleton_self κ))
    have hquad : ∀ t : ℝ, 2 * t * Bℝ u w + t ^ 2 * Bℝ w w ≤ 0 := fun t ↦ by
      have h0 := hle_zero (u + t • w) (by simp [huκ', hwκ])
      have hexp : Bℝ (u + t • w) (u + t • w) = Bℝ u u + 2 * t * Bℝ u w + t ^ 2 * Bℝ w w := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hBℝ_symm.eq w u]; ring
      rwa [hexp, show Bℝ u u = 0 from heq0, zero_add] at h0
    rcases eq_or_lt_of_le (hle_zero w hwκ) with h0 | hneg
    · have := hquad (Bℝ u w); rw [h0, mul_zero, add_zero] at this; nlinarith [sq_nonneg (Bℝ u w)]
    · have h0 := hquad (-(Bℝ u w) / Bℝ w w)
      rw [show 2 * (-(Bℝ u w) / Bℝ w w) * Bℝ u w + (-(Bℝ u w) / Bℝ w w) ^ 2 * Bℝ w w =
        -(Bℝ u w) ^ 2 / Bℝ w w by field_simp [hneg.ne]; ring] at h0
      have hmul := mul_le_mul_of_nonpos_right h0 hneg.le
      rw [zero_mul, div_mul_cancel₀ _ hneg.ne] at hmul; nlinarith [sq_nonneg (Bℝ u w)]
  have hcompl := LinearMap.BilinForm.isCompl_span_singleton_orthogonal (B := Bℝ)
    (by simpa [Bℝ] using hκ.ne')
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (by rw [hcompl.sup_eq_top]; trivial :
    v ∈ (ℝ ∙ κ) ⊔ Kperp)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [map_add, map_smul, smul_eq_mul, huκ', h_orth_Kperp b hb, mul_zero, add_zero]

section DecompositionAndSignature

variable {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
variable {B : LinearMap.BilinForm ℂ W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ}
private lemma disjoint_sup_piece_inf_of_ne {S : Submodule ℂ W} {p q r : ℤ}
    (hp : p ≠ r) (hq : q ≠ r) : ((hs.piece p ⊓ S) ⊔ (hs.piece q ⊓ S)) ⊓ (hs.piece r ⊓ S) = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hx, hxr⟩; obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [Submodule.mem_bot, ← hs.proj_apply_of_mem hxr.1, map_add, hs.proj_apply_eq_zero_of_mem_of_ne
    ha.1 hp, hs.proj_apply_eq_zero_of_mem_of_ne hb.1 hq, add_zero]
private lemma disjoint_piece_inf_of_ne {S : Submodule ℂ W} {p q : ℤ} (hpq : p ≠ q) :
    (hs.piece p ⊓ S) ⊓ (hs.piece q ⊓ S) = ⊥ :=
  le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans
    (hs.piece_iSupIndep.pairwiseDisjoint hpq).le_bot)
private lemma piece_zero_eq_span {σ : W} (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ}) :
    hs.piece 0 = Submodule.span ℂ {ω.toEquiv σ} := by
  rw [show (0 : ℤ) = 2 - 2 from rfl, ← hs.conj_piece 2, hpiece2, Submodule.map_span,
    Set.image_singleton]; rfl

/-- Splitting of `cyclicWeightSpace g ξ 1` along an effective `g`-stable weight-`2` Hodge
structure. -/
theorem cyclicWeightSpace_one_eq_sup_piece (heff : hs.IsEffective)
    (hg_hs : ∀ p, (hs.piece p).map g.toLinearMap = hs.piece p) :
    cyclicWeightSpace g ξ 1 =
      (hs.piece 2 ⊓ cyclicWeightSpace g ξ 1) ⊔ (hs.piece 1 ⊓ cyclicWeightSpace g ξ 1) ⊔
        (hs.piece 0 ⊓ cyclicWeightSpace g ξ 1) := by
  have hcomm : ∀ p x, g (hs.proj p x) = hs.proj p (g x) := fun p x ↦ by
    have hcomp : hs.proj p ∘ₗ g.toLinearMap = g.toLinearMap ∘ₗ hs.proj p := by
      refine hs.addHom_ext_of_piece fun q y hy ↦ ?_
      have hgy : g y ∈ hs.piece q := (hg_hs q) ▸ Submodule.mem_map_of_mem hy
      change hs.proj p (g y) = g (hs.proj p y)
      rcases eq_or_ne q p with rfl | hqp
      · rw [hs.proj_apply_of_mem hy, hs.proj_apply_of_mem hgy]
      · rw [hs.proj_apply_eq_zero_of_mem_of_ne hy hqp,
          hs.proj_apply_eq_zero_of_mem_of_ne hgy hqp, map_zero]
    exact (LinearMap.congr_fun hcomp x).symm
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (sup_le inf_le_right inf_le_right) inf_le_right)
  have hpm : ∀ p, hs.proj p x ∈ hs.piece p ⊓ cyclicWeightSpace g ξ 1 := fun p ↦ ⟨hs.proj_mem p x,
    (mem_cyclicWeightSpace_iff g ξ 1 _).mpr
      (by rw [hcomm, (mem_cyclicWeightSpace_iff g ξ 1 x).mp hx, map_smul])⟩
  rw [effective_weight_two_sum heff x]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left
    (Submodule.mem_sup_left (hpm 2))) (Submodule.mem_sup_left (Submodule.mem_sup_right (hpm 1))))
    (Submodule.mem_sup_right (hpm 0))

/-- Pairwise `hermitianOfBilin ω B`-orthogonality between `hs.piece 2 ⊔ hs.piece 0` and
`hs.piece 1`. -/
theorem hermitianOfBilin_eq_zero_piece_two_one
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y)) (hBsymm : B.IsSymm)
    (hB12 : ∀ x ∈ hs.piece 2 ⊔ hs.piece 0, ∀ y ∈ hs.piece 1, B x y = 0)
    {x y : W} (hx : x ∈ hs.piece 2 ⊔ hs.piece 0) (hy : y ∈ hs.piece 1) :
    hermitianOfBilin ω B x y = 0 ∧ hermitianOfBilin ω B y x = 0 := by
  have h1 : hermitianOfBilin ω B x y = 0 :=
    hB12 x hx (ω.toEquiv y) (by simpa using hs.conj_mem_piece hy)
  exact ⟨h1, by rw [hermitianOfBilin_conj_symm hBsymm hBreal, h1, map_zero]⟩

/-- `hermitianOfBilin ω B` vanishes between `hs.piece 2` and `hs.piece 0` when
`hs.piece 2 = ℂ ∙ σ` and `B σ σ = 0`. -/
theorem hermitianOfBilin_eq_zero_piece_two_zero
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y)) (hBsymm : B.IsSymm)
    {σ : W} (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ}) (hBσ : B σ σ = 0)
    {x y : W} (hx : x ∈ hs.piece 2) (hy : y ∈ hs.piece 0) :
    hermitianOfBilin ω B x y = 0 ∧ hermitianOfBilin ω B y x = 0 := by
  have hy2 : ω.toEquiv y ∈ hs.piece 2 := by simpa using hs.conj_mem_piece hy
  rw [hpiece2] at hx hy2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy2
  have h1 : hermitianOfBilin ω B (a • σ) y = 0 := by simp [hermitianOfBilin_apply, ← hb, hBσ]
  exact ⟨h1, by rw [hermitianOfBilin_conj_symm hBsymm hBreal, h1, map_zero]⟩

/-- When `hs.piece 2 = ℂ ∙ σ` and `σ ∈ cyclicWeightSpace g ξ 1`,
`hs.piece 2 ⊓ cyclicWeightSpace g ξ 1 = ℂ ∙ σ`. -/
theorem piece_two_inf_cyclicWeightSpace_eq_span {σ : W}
    (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ}) (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) :
    hs.piece 2 ⊓ cyclicWeightSpace g ξ 1 = Submodule.span ℂ {σ} := by
  rw [hpiece2, inf_eq_left, Submodule.span_singleton_le_iff_mem]; exact hσ1

/-- Positivity of `hermitianRealDiag ω B` on nonzero elements of `ℂ ∙ σ`. -/
theorem hermitianRealDiag_pos_of_mem_span_singleton {σ : W}
    (hpos : 0 < hermitianRealDiag ω B σ) {v : W} (hv : v ∈ Submodule.span ℂ {σ}) (hv0 : v ≠ 0) :
    0 < hermitianRealDiag ω B v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv; rw [hermitianRealDiag_smul]
  exact mul_pos (pow_pos (norm_pos_iff.mpr fun h ↦ hv0 (by simp [h])) 2) hpos

/-- Strict negativity of `hermitianRealDiag ω B` on
`(hs.piece 1 ⊓ cyclicWeightSpace g ξ 1) \ {0}`. -/
theorem hermitianRealDiag_neg_of_mem_piece_one_inf_cyclicWeightSpace
    {d : ℕ} (hd : 2 ≤ d) (hξ : IsPrimitiveRoot ξ d) (hBsymm : B.IsSymm)
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    (hBorth : ∀ x y, B (g x) (g y) = B x y)
    {κ : W} (hκ_real : ω.toEquiv κ = κ) (hκ_inv : g κ = κ)
    (hneg : ∀ u ∈ hs.piece 1, ω.toEquiv u = u → B u κ = 0 → u ≠ 0 → (B u u).re < 0)
    {v : W} (hv : v ∈ hs.piece 1 ⊓ cyclicWeightSpace g ξ 1) (hv0 : v ≠ 0) :
    hermitianRealDiag ω B v < 0 := by
  have hvκ : B v κ = 0 := by
    have heq : B v κ = ξ * B v κ := by
      conv_lhs => rw [← hBorth v κ, (mem_cyclicWeightSpace_iff g ξ 1 v).mp hv.2, hκ_inv]; simp
    exact (mul_eq_zero.mp (show (1 - ξ) * B v κ = 0 by
      rw [sub_mul, one_mul, ← heq, sub_self])).resolve_left (sub_ne_zero.mpr fun h1 ↦ by
        have := hξ.pow_inj (by omega : 1 < d) (by omega : 0 < d) (by simp [h1.symm]); omega)
  have hωvκ : B (ω.toEquiv v) κ = 0 := by
    have := hBreal v κ; rwa [hκ_real, hvκ, map_zero] at this
  let u1 := TauCeti.conjRealPart ω.toEquiv.toLinearMap v
  let u2 := TauCeti.conjImaginaryPart ω.toEquiv.toLinearMap v
  have hu1_real : ω.toEquiv u1 = u1 :=
    TauCeti.mem_realPoints.mp (TauCeti.conjRealPart_mem ω.involutive v)
  have hu2_real : ω.toEquiv u2 = u2 :=
    TauCeti.mem_realPoints.mp (TauCeti.conjImaginaryPart_mem ω.involutive v)
  have hv_eq : v = u1 + Complex.I • u2 :=
    (TauCeti.conjRealPart_add_I_smul_conjImaginaryPart v).symm
  have hωv_eq : ω.toEquiv v = u1 - Complex.I • u2 := by
    conv_lhs => rw [hv_eq]
    rw [map_add, ω.toEquiv.map_smulₛₗ, Complex.conj_I, hu1_real, hu2_real, neg_smul, sub_eq_add_neg]
  rw [hermitianRealDiag_def, hωv_eq, hv_eq,
    show B (u1 + Complex.I • u2) (u1 - Complex.I • u2) = B u1 u1 + B u2 u2 by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hBsymm.eq u2 u1]; ring_nf; rw [Complex.I_sq]; ring, Complex.add_re]
  have h1κ : B u1 κ = 0 := by simp [u1, TauCeti.conjRealPart_def, ← Complex.coe_smul, hvκ, hωvκ]
  have h2κ : B u2 κ = 0 := by
    simp [u2, TauCeti.conjImaginaryPart_def, ← Complex.coe_smul, hvκ, hωvκ]
  by_cases h1 : u1 = 0
  · simpa [h1] using hneg u2 (conjImaginaryPart_mem_piece_one hv.1) hu2_real h2κ
      (fun h2 ↦ hv0 (by rw [hv_eq, h1, h2]; simp))
  · exact add_lt_of_lt_of_nonpos (hneg u1 (conjRealPart_mem_piece_one hv.1) hu1_real h1κ h1)
      (by by_cases h2 : u2 = 0; · simp [h2]
          · exact (hneg u2 (conjImaginaryPart_mem_piece_one hv.1) hu2_real h2κ h2).le)

/-- Signature-index variant of `hermitianRealDiag_neg_of_mem_piece_one_inf_cyclicWeightSpace`
assuming `_root_.sigPos (realHodgeOneOneForm hs B).toQuadraticMap = 1` and `0 < (B κ κ).re`. -/
theorem hermitianRealDiag_neg_of_mem_piece_one_inf_cyclicWeightSpace_of_sigPos_eq_one
    [FiniteDimensional ℂ W] {d : ℕ} (hd : 2 ≤ d) (heff : hs.IsEffective)
    (hξ : IsPrimitiveRoot ξ d) (hBsymm : B.IsSymm)
    (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    (hBnd : B.Nondegenerate) (hBorth : ∀ x y, B (g x) (g y) = B x y)
    (hB12 : ∀ x ∈ hs.piece 2 ⊔ hs.piece 0, ∀ y ∈ hs.piece 1, B x y = 0)
    (hsig : _root_.sigPos (realHodgeOneOneForm hs B).toQuadraticMap = 1)
    {κ : W} (hκ1 : κ ∈ hs.piece 1) (hκ_real : ω.toEquiv κ = κ) (hκ_inv : g κ = κ)
    (hκ_pos : 0 < (B κ κ).re)
    {v : W} (hv : v ∈ hs.piece 1 ⊓ cyclicWeightSpace g ξ 1) (hv0 : v ≠ 0) :
    hermitianRealDiag ω B v < 0 :=
  hermitianRealDiag_neg_of_mem_piece_one_inf_cyclicWeightSpace hd hξ hBsymm hBreal hBorth
    hκ_real hκ_inv (fun u hu1 huω huκ hu0 ↦ negDef_realHodgeOneOne_of_sigPos_eq_one hBsymm
      (nondegenerate_realHodgeOneOneForm heff hBsymm hBreal hBnd hB12) hsig
      (κ := ⟨κ, (mem_realHodgeOneOne_iff hs κ).mpr ⟨hκ1, hκ_real⟩⟩) hκ_pos
      (u := ⟨u, (mem_realHodgeOneOne_iff hs u).mpr ⟨hu1, huω⟩⟩) huκ
      (fun h ↦ hu0 (congrArg Subtype.val h))) hv hv0

/-- For `d = 2`, `hs.piece 0 ⊓ cyclicWeightSpace g ξ 1 = Submodule.span ℂ {ω.toEquiv σ}`. -/
theorem piece_zero_inf_cyclicWeightSpace_eq_span_of_two
    (hξ : IsPrimitiveRoot ξ 2) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    {σ : W} (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ})
    (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) :
    hs.piece 0 ⊓ cyclicWeightSpace g ξ 1 = Submodule.span ℂ {ω.toEquiv σ} := by
  rw [piece_zero_eq_span hpiece2, inf_eq_left, Submodule.span_singleton_le_iff_mem]
  simpa using conj_mem_cyclicWeightSpace_one (by omega : 2 ≤ 2) hξ hωg hσ1

/-- **Hermitian signature theorem for `d = 2`** on `W₁ = cyclicWeightSpace g ξ 1`. -/
theorem cyclicWeightSpace_one_splitting_of_two [FiniteDimensional ℂ W]
    (heff : hs.IsEffective) (hg_hs : ∀ p, (hs.piece p).map g.toLinearMap = hs.piece p)
    (hξ : IsPrimitiveRoot ξ 2) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    (hBsymm : B.IsSymm) (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    (hBorth : ∀ x y, B (g x) (g y) = B x y)
    (hB12 : ∀ x ∈ hs.piece 2 ⊔ hs.piece 0, ∀ y ∈ hs.piece 1, B x y = 0)
    {σ : W} (hσ0 : σ ≠ 0) (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ})
    (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) (hBσ : B σ σ = 0) (hpos : 0 < hermitianRealDiag ω B σ)
    {κ : W} (hκ_real : ω.toEquiv κ = κ) (hκ_inv : g κ = κ)
    (hneg : ∀ u ∈ hs.piece 1, ω.toEquiv u = u → B u κ = 0 → u ≠ 0 → (B u u).re < 0) :
    let W₁ := cyclicWeightSpace g ξ 1
    let P := (hs.piece 2 ⊓ W₁) ⊔ (hs.piece 0 ⊓ W₁)
    let N := hs.piece 1 ⊓ W₁
    P ⊔ N = W₁ ∧ P ⊓ N = ⊥ ∧ (∀ u ∈ P, ∀ v ∈ N, hermitianOfBilin ω B u v = 0) ∧
      (∀ u ∈ P, u ≠ 0 → 0 < hermitianRealDiag ω B u) ∧
      (∀ v ∈ N, v ≠ 0 → hermitianRealDiag ω B v < 0) ∧
      Module.finrank ℂ ↥P = 2 ∧ Module.finrank ℂ ↥N = Module.finrank ℂ ↥(hs.piece 1 ⊓ W₁) := by
  intro W₁ P N
  have hp2 := piece_two_inf_cyclicWeightSpace_eq_span hpiece2 hσ1
  have hp0 := piece_zero_inf_cyclicWeightSpace_eq_span_of_two hξ hωg hpiece2 hσ1
  refine ⟨?_, disjoint_sup_piece_inf_of_ne (by decide) (by decide), fun u hu v hv ↦ ?_,
    fun u hu hu0 ↦ ?_, fun v hv hv0 ↦ hermitianRealDiag_neg_of_mem_piece_one_inf_cyclicWeightSpace
      (by omega : 2 ≤ 2) hξ hBsymm hBreal hBorth hκ_real hκ_inv hneg hv hv0, ?_, rfl⟩
  · dsimp only [P, N, W₁]
    rw [sup_assoc, sup_comm (hs.piece 0 ⊓ cyclicWeightSpace g ξ 1), ← sup_assoc]
    exact (cyclicWeightSpace_one_eq_sup_piece (g := g) (ξ := ξ) heff hg_hs).symm
  · obtain ⟨u2, hu2, u0, hu0, rfl⟩ := Submodule.mem_sup.mp hu
    exact (hermitianOfBilin_eq_zero_piece_two_one hBreal hBsymm hB12 (Submodule.add_mem _
      (Submodule.mem_sup_left hu2.1) (Submodule.mem_sup_right hu0.1)) hv.1).1
  · obtain ⟨u2, hu2, u0, hu0', rfl⟩ := Submodule.mem_sup.mp hu
    rw [hermitianRealDiag_add_of_hermitian_eq_zero hBsymm hBreal
      (hermitianOfBilin_eq_zero_piece_two_zero hBreal hBsymm hpiece2 hBσ hu2.1 hu0'.1).1]
    have hpos0 : 0 < hermitianRealDiag ω B (ω.toEquiv σ) := by rwa [hermitianRealDiag_conj hBreal]
    by_cases h2 : u2 = 0
    · rw [h2, hermitianRealDiag_zero, zero_add]
      exact hermitianRealDiag_pos_of_mem_span_singleton hpos0 (hp0 ▸ hu0')
        fun h ↦ hu0 (by simp [h2, h])
    · have h2pos := hermitianRealDiag_pos_of_mem_span_singleton hpos (hp2 ▸ hu2) h2
      by_cases h0 : u0 = 0
      · rw [h0, hermitianRealDiag_zero, add_zero]; exact h2pos
      · exact add_pos h2pos (hermitianRealDiag_pos_of_mem_span_singleton hpos0 (hp0 ▸ hu0') h0)
  · have hadd := Submodule.finrank_sup_add_finrank_inf_eq (hs.piece 2 ⊓ W₁) (hs.piece 0 ⊓ W₁)
    rw [disjoint_piece_inf_of_ne (by decide : (2 : ℤ) ≠ 0), finrank_bot, add_zero] at hadd
    rw [show Module.finrank ℂ ↥P = Module.finrank ℂ ↥(hs.piece 2 ⊓ W₁ ⊔ hs.piece 0 ⊓ W₁) from rfl,
      hadd, hp2, hp0, finrank_span_singleton hσ0,
      finrank_span_singleton fun h ↦ hσ0 (by simpa using congrArg ω.toEquiv h)]

/-- For `3 ≤ d`, `hs.piece 0 ⊓ cyclicWeightSpace g ξ 1 = ⊥`. -/
theorem piece_zero_inf_cyclicWeightSpace_eq_bot_of_three_le
    {d : ℕ} (hd : 3 ≤ d) (hξ : IsPrimitiveRoot ξ d)
    (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    {σ : W} (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ}) (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) :
    hs.piece 0 ⊓ cyclicWeightSpace g ξ 1 = ⊥ :=
  le_bot_iff.mp ((inf_le_inf_right _ (by
    rw [piece_zero_eq_span hpiece2, Submodule.span_singleton_le_iff_mem]
    exact conj_mem_cyclicWeightSpace_one (by omega) hξ hωg hσ1)).trans
    (disjoint_cyclicWeightSpace_one_sub_one_of_three_le hd hξ).symm.le_bot)

/-- **Hermitian signature theorem for `3 ≤ d`** on `W₁ = cyclicWeightSpace g ξ 1`. -/
theorem cyclicWeightSpace_one_splitting_of_three_le
    {d : ℕ} (hd : 3 ≤ d) (heff : hs.IsEffective)
    (hg_hs : ∀ p, (hs.piece p).map g.toLinearMap = hs.piece p)
    (hξ : IsPrimitiveRoot ξ d) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    (hBsymm : B.IsSymm) (hBreal : ∀ x y, B (ω.toEquiv x) (ω.toEquiv y) = starRingEnd ℂ (B x y))
    (hBorth : ∀ x y, B (g x) (g y) = B x y)
    (hB12 : ∀ x ∈ hs.piece 2 ⊔ hs.piece 0, ∀ y ∈ hs.piece 1, B x y = 0)
    {σ : W} (hσ0 : σ ≠ 0) (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ})
    (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) (hpos : 0 < hermitianRealDiag ω B σ)
    {κ : W} (hκ_real : ω.toEquiv κ = κ) (hκ_inv : g κ = κ)
    (hneg : ∀ u ∈ hs.piece 1, ω.toEquiv u = u → B u κ = 0 → u ≠ 0 → (B u u).re < 0) :
    let W₁ := cyclicWeightSpace g ξ 1
    let P := hs.piece 2 ⊓ W₁
    let N := hs.piece 1 ⊓ W₁
    P ⊔ N = W₁ ∧ P ⊓ N = ⊥ ∧ (∀ u ∈ P, ∀ v ∈ N, hermitianOfBilin ω B u v = 0) ∧
      (∀ u ∈ P, u ≠ 0 → 0 < hermitianRealDiag ω B u) ∧
      (∀ v ∈ N, v ≠ 0 → hermitianRealDiag ω B v < 0) ∧
      Module.finrank ℂ ↥P = 1 ∧ Module.finrank ℂ ↥N = Module.finrank ℂ ↥(hs.piece 1 ⊓ W₁) := by
  intro W₁ P N
  refine ⟨?_, disjoint_piece_inf_of_ne (by decide), fun u hu v hv ↦
      (hermitianOfBilin_eq_zero_piece_two_one hBreal hBsymm hB12 (Submodule.mem_sup_left hu.1)
        hv.1).1,
    fun u hu hu0 ↦ hermitianRealDiag_pos_of_mem_span_singleton hpos
      (piece_two_inf_cyclicWeightSpace_eq_span hpiece2 hσ1 ▸ hu) hu0,
    fun v hv hv0 ↦ hermitianRealDiag_neg_of_mem_piece_one_inf_cyclicWeightSpace (by omega) hξ
      hBsymm hBreal hBorth hκ_real hκ_inv hneg hv hv0, ?_, rfl⟩
  · dsimp only [P, N, W₁]
    conv_rhs => rw [cyclicWeightSpace_one_eq_sup_piece (g := g) (ξ := ξ) heff hg_hs]
    rw [piece_zero_inf_cyclicWeightSpace_eq_bot_of_three_le hd hξ hωg hpiece2 hσ1, sup_bot_eq]
  · dsimp only [P, W₁]
    exact (LinearEquiv.finrank_eq
      (LinearEquiv.ofEq _ _ (piece_two_inf_cyclicWeightSpace_eq_span hpiece2 hσ1))).trans
      (finrank_span_singleton hσ0)
end DecompositionAndSignature
end WeightTwoSignature

/-! ### 4. Equivariant period domain, tangent space dimension, and Local Torelli criteria -/

section PeriodDomainAndTangent

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The equivariant period domain in `ℙ ℂ W₁`. -/
@[expose] def cyclicPeriodDomain (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W)
    (W₁ : Submodule ℂ W) : Set (ℙ ℂ W₁) :=
  {p | p ∈ Projectivization.projectiveQuadric (B.restrict W₁).toQuadraticMap ∧
    ∀ v ∈ p.submodule, v ≠ 0 → 0 < hermitianRealDiag ω B v.1}

/-- Definitional unfolding of `cyclicPeriodDomain`. -/
theorem cyclicPeriodDomain_def (ω : Conjugation W) (B : LinearMap.BilinForm ℂ W)
    (W₁ : Submodule ℂ W) : cyclicPeriodDomain ω B W₁ =
      {p | p ∈ Projectivization.projectiveQuadric (B.restrict W₁).toQuadraticMap ∧
        ∀ v ∈ p.submodule, v ≠ 0 → 0 < hermitianRealDiag ω B v.1} := rfl

/-- Membership characterization for `cyclicPeriodDomain`. -/
@[grind =] theorem mem_cyclicPeriodDomain_iff {ω : Conjugation W} {B : LinearMap.BilinForm ℂ W}
    {W₁ : Submodule ℂ W} {p : ℙ ℂ W₁} : p ∈ cyclicPeriodDomain ω B W₁ ↔
      p ∈ Projectivization.projectiveQuadric (B.restrict W₁).toQuadraticMap ∧
        ∀ v ∈ p.submodule, v ≠ 0 → 0 < hermitianRealDiag ω B v.1 := Iff.rfl

/-- Homogeneous-representative criterion for membership in `cyclicPeriodDomain`. -/
theorem mk_mem_cyclicPeriodDomain_iff {ω : Conjugation W} {B : LinearMap.BilinForm ℂ W}
    {W₁ : Submodule ℂ W} {v : W₁} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ cyclicPeriodDomain ω B W₁ ↔
      B v.1 v.1 = 0 ∧ 0 < hermitianRealDiag ω B v.1 := by
  rw [mem_cyclicPeriodDomain_iff, Projectivization.mk_mem_projectiveQuadric_iff]
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.restrict_apply,
    Projectivization.submodule_mk, Submodule.mem_span_singleton, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine and_congr Iff.rfl ⟨fun h ↦ by simpa using h 1 (by simpa using hv), fun h c hcv ↦ ?_⟩
  rw [Submodule.coe_smul, hermitianRealDiag_smul]
  exact mul_pos (pow_pos (norm_pos_iff.mpr fun hc ↦ hcv (by simp [hc])) 2) h

/-- A nonzero `B`-isotropic `σ ∈ W₁` with `0 < hermitianRealDiag ω B σ` gives a point of
`cyclicPeriodDomain ω B W₁`. -/
theorem sigma_mem_cyclicPeriodDomain {ω : Conjugation W} {B : LinearMap.BilinForm ℂ W}
    {W₁ : Submodule ℂ W} {σ : W} (hσ1 : σ ∈ W₁) (hσ0 : σ ≠ 0) (hBσ : B σ σ = 0)
    (hpos : 0 < hermitianRealDiag ω B σ) : Projectivization.mk ℂ (⟨σ, hσ1⟩ : W₁)
      (Subtype.coe_ne_coe.mp hσ0) ∈ cyclicPeriodDomain ω B W₁ :=
  (mk_mem_cyclicPeriodDomain_iff _).mpr ⟨hBσ, hpos⟩

/-- For `3 ≤ d`, `cyclicPeriodDomain` reduces to the open positive cone. -/
theorem cyclicPeriodDomain_eq_positiveCone_of_three_le {ω : Conjugation W}
    {B : LinearMap.BilinForm ℂ W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ}
    (hd : 3 ≤ d) (hξ : IsPrimitiveRoot ξ d) (hBorth : ∀ x y, B (g x) (g y) = B x y) :
    cyclicPeriodDomain ω B (cyclicWeightSpace g ξ 1) =
      {p : ℙ ℂ (cyclicWeightSpace g ξ 1) |
        ∀ v ∈ p.submodule, v ≠ 0 → 0 < hermitianRealDiag ω B v.1} := by
  ext p; rw [mem_cyclicPeriodDomain_iff]; refine and_iff_right_of_imp fun _ ↦ ?_
  rw [Projectivization.mem_projectiveQuadric_iff]
  exact fun v _ ↦ bilinForm_eq_zero_on_cyclicWeightSpace_one_of_three_le hd hξ hBorth v.2 v.2

/-- Tangent hyperplane `{x : W₁ | B x.1 σ = 0}` to the projective quadric at `[σ]`. -/
@[expose] def quadricTangentHyperplane (B : LinearMap.BilinForm ℂ W) (W₁ : Submodule ℂ W)
    (σ : W) : Submodule ℂ W₁ := LinearMap.ker ((B.flip σ).comp W₁.subtype)

/-- Definitional unfolding of `quadricTangentHyperplane`. -/
theorem quadricTangentHyperplane_def (B : LinearMap.BilinForm ℂ W) (W₁ : Submodule ℂ W) (σ : W) :
    quadricTangentHyperplane B W₁ σ = LinearMap.ker ((B.flip σ).comp W₁.subtype) := rfl

/-- Membership in `quadricTangentHyperplane B W₁ σ` means `B x.1 σ = 0`. -/
@[simp, grind =] theorem mem_quadricTangentHyperplane_iff {B : LinearMap.BilinForm ℂ W}
    {W₁ : Submodule ℂ W} {σ : W} {x : W₁} :
    x ∈ quadricTangentHyperplane B W₁ σ ↔ B x.1 σ = 0 := by simp [quadricTangentHyperplane_def]
private lemma finrank_quotient_span_of_comap_sup
    {W₁ P N : Submodule ℂ W} {V : Submodule ℂ W₁}
    (hV : V = (P ⊔ N).comap W₁.subtype) (hP_le : P ≤ W₁) (hN_le : N ≤ W₁) (hdisj : P ⊓ N = ⊥)
    {σ : W} (hσ1 : σ ∈ W₁) (hσV : (⟨σ, hσ1⟩ : W₁) ∈ V) (hP : P = Submodule.span ℂ {σ}) :
    Module.finrank ℂ (↥V ⧸ Submodule.span ℂ ({(⟨⟨σ, hσ1⟩, hσV⟩ : V)} : Set V)) =
      Module.finrank ℂ ↥N := by
  let LV : Submodule ℂ V := Submodule.span ℂ ({(⟨⟨σ, hσ1⟩, hσV⟩ : V)} : Set V)
  let N₁ : Submodule ℂ V := (N.comap W₁.subtype).comap V.subtype
  have hmemV : ∀ {x : W} (hx : x ∈ P ⊔ N), (⟨x, sup_le hP_le hN_le hx⟩ : W₁) ∈ V :=
    fun hx ↦ hV.symm ▸ hx
  have hcompl : IsCompl LV N₁ := ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨⟨x, _⟩, _⟩ ⟨hxL, hxN⟩ ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxL
    exact Subtype.ext (Subtype.ext ((Submodule.mem_bot ℂ).mp (hdisj ▸
      ⟨hP.symm ▸ Submodule.mem_span_singleton.mpr ⟨c, congrArg (fun z : V ↦ z.1.1) hc⟩, hxN⟩)))),
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨⟨x, _⟩, hxV⟩ _ ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (show x ∈ P ⊔ N by rwa [hV] at hxV)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hP ▸ ha)
      exact Submodule.mem_sup.mpr ⟨⟨⟨c • σ, hP_le ha⟩, hmemV (Submodule.mem_sup_left ha)⟩,
        Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext (Subtype.ext rfl)⟩,
        ⟨⟨b, hN_le hb⟩, hmemV (Submodule.mem_sup_right hb)⟩, hb, Subtype.ext (Subtype.ext hab)⟩)⟩
  let eV : ↥N₁ ≃ₗ[ℂ] ↥N :=
    { toFun := fun x ↦ ⟨x.1.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨⟨y.1, hN_le y.2⟩, hmemV (Submodule.mem_sup_right y.2)⟩, y.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (LV.quotientEquivOfIsCompl N₁ hcompl).finrank_eq.trans eV.finrank_eq

/-- For `3 ≤ d`, `finrank ℂ (Hom(ℂσ, W₁ / ℂσ)) = finrank ℂ (hs.piece 1 ⊓ W₁)`. -/
theorem finrank_hom_span_quotient_of_three_le
    {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    {g : W ≃ₗ[ℂ] W} {ξ : ℂ} {d : ℕ} (hd : 3 ≤ d) (heff : hs.IsEffective)
    (hg_hs : ∀ p, (hs.piece p).map g.toLinearMap = hs.piece p)
    (hξ : IsPrimitiveRoot ξ d) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    {σ : W} (hσ0 : σ ≠ 0) (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ})
    (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) :
    let W₁ := cyclicWeightSpace g ξ 1
    let L := Submodule.span ℂ ({(⟨σ, hσ1⟩ : W₁)} : Set W₁)
    Module.finrank ℂ (↥L →ₗ[ℂ] (↥W₁ ⧸ L)) = Module.finrank ℂ ↥(hs.piece 1 ⊓ W₁) := by
  intro W₁ L
  have hsup : (hs.piece 2 ⊓ W₁) ⊔ (hs.piece 1 ⊓ W₁) = W₁ := by
    change (hs.piece 2 ⊓ cyclicWeightSpace g ξ 1) ⊔ (hs.piece 1 ⊓ cyclicWeightSpace g ξ 1) =
        cyclicWeightSpace g ξ 1
    conv_rhs => rw [cyclicWeightSpace_one_eq_sup_piece (g := g) (ξ := ξ) heff hg_hs]
    rw [piece_zero_inf_cyclicWeightSpace_eq_bot_of_three_le hd hξ hωg hpiece2 hσ1, sup_bot_eq]
  let Ltop : Submodule ℂ (⊤ : Submodule ℂ W₁) :=
    Submodule.span ℂ ({(⟨⟨σ, hσ1⟩, trivial⟩ : (⊤ : Submodule ℂ W₁))} : Set _)
  have hq : Module.finrank ℂ (↥W₁ ⧸ L) = Module.finrank ℂ (↥(⊤ : Submodule ℂ W₁) ⧸ Ltop) :=
    (Submodule.Quotient.equiv Ltop L Submodule.topEquiv (by
      rw [Submodule.map_span, Set.image_singleton]; rfl)).finrank_eq.symm
  rw [Module.finrank_linearMap, finrank_span_singleton (Subtype.coe_ne_coe.mp hσ0), one_mul, hq]
  exact finrank_quotient_span_of_comap_sup (by rw [hsup, Submodule.comap_subtype_self])
    inf_le_right inf_le_right (disjoint_piece_inf_of_ne (by decide)) hσ1 trivial
    (piece_two_inf_cyclicWeightSpace_eq_span hpiece2 hσ1)

/-- For `d = 2`, `quadricTangentHyperplane B W₁ σ` equals
`((hs.piece 2 ⊓ W₁) ⊔ (hs.piece 1 ⊓ W₁)).comap W₁.subtype`. -/
theorem quadricTangentHyperplane_eq_comap_of_two
    {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    {B : LinearMap.BilinForm ℂ W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ}
    (heff : hs.IsEffective) (hg_hs : ∀ p, (hs.piece p).map g.toLinearMap = hs.piece p)
    (hξ : IsPrimitiveRoot ξ 2) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    (hBsymm : B.IsSymm) (hB12 : ∀ x ∈ hs.piece 2 ⊔ hs.piece 0, ∀ y ∈ hs.piece 1, B x y = 0)
    {σ : W} (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ})
    (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) (hBσ : B σ σ = 0) (hpos : 0 < hermitianRealDiag ω B σ) :
    let W₁ := cyclicWeightSpace g ξ 1
    quadricTangentHyperplane B W₁ σ =
      ((hs.piece 2 ⊓ W₁) ⊔ (hs.piece 1 ⊓ W₁)).comap W₁.subtype := by
  intro W₁
  have hp0 := piece_zero_inf_cyclicWeightSpace_eq_span_of_two hξ hωg hpiece2 hσ1
  have hdiag_ne : B (ω.toEquiv σ) σ ≠ 0 := fun h0 ↦ hpos.ne' (by
    rw [hBsymm.eq] at h0; simpa [hermitianRealDiag_def] using congrArg Complex.re h0)
  ext x; rw [mem_quadricTangentHyperplane_iff, Submodule.mem_comap, Submodule.coe_subtype]
  obtain ⟨u, hu, u0, hu0, hxu⟩ := Submodule.mem_sup.mp (show x.1 ∈ _ by
    rw [← cyclicWeightSpace_one_eq_sup_piece heff hg_hs]; exact x.2)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hp0 ▸ hu0)
  have hu_orth : B u σ = 0 := by
    obtain ⟨u2, hu2, u1, hu1, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
      ((piece_two_inf_cyclicWeightSpace_eq_span hpiece2 hσ1) ▸ hu2)
    have h1 : B u1 σ = 0 := (hBsymm.eq _ _).trans (hB12 σ
      (Submodule.mem_sup_left (hpiece2 ▸ Submodule.mem_span_singleton_self σ)) u1 hu1.1)
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hBσ, h1, smul_zero, add_zero]
  refine ⟨fun hB ↦ ?_, fun hx21 ↦ ?_⟩
  · have hBc : c * B (ω.toEquiv σ) σ = 0 := by
      rwa [← hxu, map_add, LinearMap.add_apply, hu_orth, zero_add, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at hB
    rw [← hxu, (mul_eq_zero.mp hBc).resolve_right hdiag_ne, zero_smul, add_zero]; exact hu
  · have hc0 : c • ω.toEquiv σ = 0 := (Submodule.mem_bot ℂ).mp (disjoint_sup_piece_inf_of_ne
      (hs := hs) (S := W₁) (by decide : (2 : ℤ) ≠ 0) (by decide : (1 : ℤ) ≠ 0) ▸ ⟨by
        simpa [show x.1 - u = c • ω.toEquiv σ by rw [← hxu]; abel] using
          Submodule.sub_mem _ hx21 hu,
        hp0 ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩)
    rw [← hxu, hc0, add_zero]; exact hu_orth

/-- For `d = 2`, `finrank ℂ (Hom(ℂσ, V / ℂσ)) = finrank ℂ (hs.piece 1 ⊓ W₁)`. -/
theorem finrank_hom_span_quadricTangentHyperplane_quotient_of_two
    {ω : Conjugation W} {hs : HodgeStructureOn W ω 2}
    {B : LinearMap.BilinForm ℂ W} {g : W ≃ₗ[ℂ] W} {ξ : ℂ}
    (heff : hs.IsEffective) (hg_hs : ∀ p, (hs.piece p).map g.toLinearMap = hs.piece p)
    (hξ : IsPrimitiveRoot ξ 2) (hωg : ∀ x, g (ω.toEquiv x) = ω.toEquiv (g x))
    (hBsymm : B.IsSymm) (hB12 : ∀ x ∈ hs.piece 2 ⊔ hs.piece 0, ∀ y ∈ hs.piece 1, B x y = 0)
    {σ : W} (hσ0 : σ ≠ 0) (hpiece2 : hs.piece 2 = Submodule.span ℂ {σ})
    (hσ1 : σ ∈ cyclicWeightSpace g ξ 1) (hBσ : B σ σ = 0) (hpos : 0 < hermitianRealDiag ω B σ) :
    let W₁ := cyclicWeightSpace g ξ 1
    let V := quadricTangentHyperplane B W₁ σ
    let hσV : (⟨σ, hσ1⟩ : W₁) ∈ V := (mem_quadricTangentHyperplane_iff.mpr hBσ)
    let L := Submodule.span ℂ ({(⟨σ, hσ1⟩ : W₁)} : Set W₁)
    let LV := Submodule.span ℂ ({(⟨⟨σ, hσ1⟩, hσV⟩ : V)} : Set V)
    Module.finrank ℂ (↥L →ₗ[ℂ] (↥V ⧸ LV)) = Module.finrank ℂ ↥(hs.piece 1 ⊓ W₁) := by
  intro W₁ V hσV L LV
  rw [Module.finrank_linearMap, finrank_span_singleton (Subtype.coe_ne_coe.mp hσ0), one_mul]
  exact finrank_quotient_span_of_comap_sup
    (quadricTangentHyperplane_eq_comap_of_two heff hg_hs hξ hωg hBsymm hB12 hpiece2 hσ1 hBσ hpos)
    inf_le_right inf_le_right (disjoint_piece_inf_of_ne (by decide)) hσ1 hσV
    (piece_two_inf_cyclicWeightSpace_eq_span hpiece2 hσ1)
end PeriodDomainAndTangent
end TauCeti.Hodge

namespace TauCeti

section LocalTorelli

open scoped Manifold Topology ContDiff

/-- Complex inverse function theorem for equal-dimensional complex manifolds. -/
theorem isLocalDiffeomorphAt_of_injective_mfderiv_of_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
    {f : M → N} {s : Set M} {x : M}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f s) (hs : IsOpen s) (hx : x ∈ s)
    (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    (hinj : Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x)) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf hs hx
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℂ, E))) (by simp) hinj hdim

/-- **2-out-of-3 local biholomorphism criterion** on a commuting square `P₂ ∘ φ = ψ ∘ P₁` near `x`.
-/
theorem isLocalDiffeomorphAt_of_comm_square
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners 𝕜 E₂ H₂}
    {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
    {K₁ : Type*} [TopologicalSpace K₁] {J₁ : ModelWithCorners 𝕜 G₁ K₁}
    {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    {K₂ : Type*} [TopologicalSpace K₂] {J₂ : ModelWithCorners 𝕜 G₂ K₂}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
    {D₁ : Type*} [TopologicalSpace D₁] [ChartedSpace K₁ D₁]
    {D₂ : Type*} [TopologicalSpace D₂] [ChartedSpace K₂ D₂]
    {n : WithTop ℕ∞} {φ : M → N} {P₁ : M → D₁} {P₂ : N → D₂} {ψ : D₁ → D₂} {x : M}
    (hcomm : ∀ᶠ z in 𝓝 x, P₂ (φ z) = ψ (P₁ z)) (hφ : ContinuousAt φ x)
    (hP₁ : IsLocalDiffeomorphAt I₁ J₁ n P₁ x) (hψ : IsLocalDiffeomorphAt J₁ J₂ n ψ (P₁ x))
    (hP₂ : IsLocalDiffeomorphAt I₂ J₂ n P₂ (φ x)) : IsLocalDiffeomorphAt I₁ I₂ n φ x := by
  have hψP₁ : IsLocalDiffeomorphAt I₁ J₂ n (ψ ∘ P₁) x := hP₁.comp (hg := hψ)
  have hinv_at : IsLocalDiffeomorphAt J₂ I₁ n hψP₁.localInverse (P₂ (φ x)) :=
    hcomm.self_of_nhds.symm ▸ hψP₁.localInverse_isLocalDiffeomorphAt
  obtain ⟨t, ht_sub, ht_open, hxt⟩ := mem_nhds_iff.mp hcomm
  let eId := (OpenPartialHomeomorph.refl M).restrOpen (t ∩ hψP₁.localInverse.target)
    (ht_open.inter hψP₁.localInverse.open_target)
  let IdΦ : PartialDiffeomorph I₁ I₁ M M n :=
    { toPartialEquiv := eId.toPartialEquiv, open_source := eId.open_source
      open_target := eId.open_target
      contMDiffOn_toFun := contMDiffOn_id.congr fun y _ ↦ by simp [eId]
      contMDiffOn_invFun := contMDiffOn_id.congr fun y _ ↦ by simp [eId] }
  have hleft : IsLocalDiffeomorphAt I₁ I₁ n ((hψP₁.localInverse ∘ P₂) ∘ φ) x :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := IdΦ)
      ⟨trivial, hxt, hψP₁.localInverse_mem_target⟩ fun z hz ↦ by
        have hz' : z ∈ t ∧ z ∈ hψP₁.localInverse.target := by simpa [IdΦ, eId] using hz
        change hψP₁.localInverse (P₂ (φ z)) = eId z
        rw [ht_sub hz'.1]; exact (hψP₁.localInverse_left_inv hz'.2).trans (by simp [eId])
  exact hleft.of_comp_left (hP₂.comp (hg := hinv_at)) hφ
end LocalTorelli
end TauCeti

/-! ### 5. Concrete `[Nontrivial]` witnesses on `Fin 6 → ℂ` -/

namespace TauCeti.Hodge

section Witnesses

/-- Standard coordinatewise complex conjugation on `Fin 6 → ℂ`. -/
def witnessConjugationFinSix : Conjugation (Fin 6 → ℂ) where
  toEquiv :=
    { toFun := fun v i ↦ starRingEnd ℂ (v i), invFun := fun v i ↦ starRingEnd ℂ (v i)
      map_add' := fun _ _ ↦ by ext i; simp, map_smul' := fun _ _ ↦ by ext i; simp
      left_inv := fun _ ↦ by ext i; simp, right_inv := fun _ ↦ by ext i; simp }
  involutive v := by ext i; simp

@[simp] private theorem witnessConjugationFinSix_apply (v : Fin 6 → ℂ) (i : Fin 6) :
    witnessConjugationFinSix.toEquiv v i = starRingEnd ℂ (v i) := rfl

/-- Symmetric real nondegenerate bilinear form on `Fin 6 → ℂ` with diagonal
`(1, 1, -1, -1, 1, -1)`. -/
def witnessBilinFinSix : LinearMap.BilinForm ℂ (Fin 6 → ℂ) where
  toFun u :=
    { toFun := fun v ↦ u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3 + u 4 * v 4 - u 5 * v 5
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by dsimp; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by dsimp; ring

@[simp] private theorem witnessBilinFinSix_apply (u v : Fin 6 → ℂ) : witnessBilinFinSix u v =
    u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3 + u 4 * v 4 - u 5 * v 5 := rfl
private theorem witnessBilinFinSix_isSymm : witnessBilinFinSix.IsSymm :=
  ⟨fun _ _ ↦ by simp only [witnessBilinFinSix_apply]; ring⟩
private theorem witnessBilinFinSix_real (x y : Fin 6 → ℂ) :
    witnessBilinFinSix (witnessConjugationFinSix.toEquiv x)
      (witnessConjugationFinSix.toEquiv y) = starRingEnd ℂ (witnessBilinFinSix x y) := by
  simp only [witnessBilinFinSix_apply, witnessConjugationFinSix_apply, map_add, map_sub, map_mul]
private theorem witnessBilinFinSix_nondegenerate : witnessBilinFinSix.Nondegenerate :=
  witnessBilinFinSix_isSymm.isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ by
    ext i; have hi := hx (Pi.single i 1); fin_cases i <;> simpa [Pi.single_apply] using hi

/-- Witness `(2, 0)`-class `σ = (1, -i, 0, 0, 0, 0)` on `Fin 6 → ℂ`. -/
noncomputable def witnessSigma : Fin 6 → ℂ := ![1, -Complex.I, 0, 0, 0, 0]

/-- Nonvanishing of `witnessSigma`. -/
theorem witnessSigma_ne_zero : witnessSigma ≠ 0 :=
  fun h ↦ (by norm_num : (1 : ℂ) ≠ 0) (by simpa [witnessSigma] using congrFun h (0 : Fin 6))
private noncomputable def witnessKappa : Fin 6 → ℂ := ![0, 0, 0, 0, 1, 0]
private noncomputable def witnessFunc (s : ℂ) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 0 + s * v 1
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
private lemma isCompl_ker_span_of_eval_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] ℂ) (v : V) (hfv : f v ≠ 0) : IsCompl (LinearMap.ker f) (Submodule.span ℂ {v}) :=
  ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx2
    have h0 : f (c • v) = 0 := hx1; rw [map_smul, smul_eq_mul] at h0
    simp [(mul_eq_zero.mp h0).resolve_right hfv]),
   codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr ⟨x - (f x / f v) • v,
    by rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv, sub_self],
    (f x / f v) • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
    sub_add_cancel _ _⟩)⟩

/-- Effective weight-`2` Hodge structure on `Fin 6 → ℂ` with `H^{2,0} = ℂ ∙ (1, -i, 0, 0, 0, 0)`. -/
noncomputable def witnessHodgeFinSix :
    HodgeStructureOn (Fin 6 → ℂ) witnessConjugationFinSix 2 where
  F p := if p ≤ 0 then ⊤ else if p = 1 then LinearMap.ker (witnessFunc (-Complex.I))
    else if p = 2 then Submodule.span ℂ {witnessSigma} else ⊥
  F_antitone p q hpq := by
    dsimp only; split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega | (
      intro _ hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [LinearMap.mem_ker]; simp [witnessFunc, witnessSigma]; linear_combination c * Complex.I_sq)
  F_top := ⟨0, by simp⟩
  opposed p := by
    have hconj2 : (Submodule.span ℂ {witnessSigma}).map
        witnessConjugationFinSix.toEquiv.toLinearMap =
        Submodule.span ℂ {![1, Complex.I, 0, 0, 0, 0]} := by
      rw [Submodule.map_span, Set.image_singleton]; congr 2
      ext i; fin_cases i <;> simp [witnessSigma]
    have hconj1 : (LinearMap.ker (witnessFunc (-Complex.I))).map
        witnessConjugationFinSix.toEquiv.toLinearMap = LinearMap.ker (witnessFunc Complex.I) := by
      ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, witnessFunc, LinearMap.coe_mk,
        AddHom.coe_mk, LinearEquiv.coe_toLinearMap]
      refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by
        simpa [map_add, map_mul, Complex.conj_I] using congrArg (starRingEnd ℂ) hu,
        fun hv ↦ ⟨witnessConjugationFinSix.toEquiv v,
          by simpa [map_add, map_mul, Complex.conj_I] using congrArg (starRingEnd ℂ) hv,
          witnessConjugationFinSix.apply_apply v⟩⟩
    split_ifs <;> first | omega | (rw [Submodule.map_bot]; exact isCompl_top_bot) |
      (rw [Submodule.map_top,
        LinearMap.range_eq_top.mpr witnessConjugationFinSix.toEquiv.surjective]
       exact isCompl_bot_top) |
      (rw [hconj2]; exact isCompl_ker_span_of_eval_ne_zero (witnessFunc (-Complex.I))
        ![1, Complex.I, 0, 0, 0, 0] (by simp [witnessFunc])) |
      (rw [hconj1]; exact (isCompl_ker_span_of_eval_ne_zero (witnessFunc Complex.I) witnessSigma
        (by simp [witnessFunc, witnessSigma])).symm)
private lemma witnessHodgeFinSix_isEffective : witnessHodgeFinSix.IsEffective := by
  rw [HodgeStructureOn.isEffective_iff]; simp [witnessHodgeFinSix]
private lemma witnessHodgeFinSix_piece_two :
    witnessHodgeFinSix.piece 2 = Submodule.span ℂ {witnessSigma} := by
  ext v; simp [HodgeStructureOn.mem_piece_iff, HodgeStructureOn.mem_conjF_iff, witnessHodgeFinSix]
private lemma witnessHodgeFinSix_mem_piece_one_iff (v : Fin 6 → ℂ) :
    v ∈ witnessHodgeFinSix.piece 1 ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [HodgeStructureOn.mem_piece_iff, HodgeStructureOn.mem_conjF_iff]
  simp only [witnessHodgeFinSix, show ¬(1 : ℤ) ≤ 0 by omega, ↓reduceIte,
    show (2 - (1 : ℤ)) = 1 by omega, LinearMap.mem_ker, witnessFunc, LinearMap.coe_mk,
    AddHom.coe_mk, witnessConjugationFinSix_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  have h2' : v 0 + Complex.I * v 1 = 0 := by
    simpa [map_add, map_mul, Complex.conj_I] using congrArg (starRingEnd ℂ) h2
  exact ⟨(mul_eq_zero.mp (by linear_combination h1 + h2' : 2 * v 0 = 0)).resolve_left (by norm_num),
    (mul_eq_zero.mp (by linear_combination h2' - h1 : 2 * Complex.I * v 1 = 0)).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)⟩
private lemma witnessHodgeFinSix_piece_zero :
    witnessHodgeFinSix.piece 0 = Submodule.span ℂ {witnessConjugationFinSix.toEquiv witnessSigma} :=
  piece_zero_eq_span witnessHodgeFinSix_piece_two
private lemma witnessHodgeFinSix_ortho_piece :
    ∀ x ∈ witnessHodgeFinSix.piece 2 ⊔ witnessHodgeFinSix.piece 0,
      ∀ y ∈ witnessHodgeFinSix.piece 1, witnessBilinFinSix x y = 0 := by
  intro x hx y hy; obtain ⟨h0, h1⟩ := (witnessHodgeFinSix_mem_piece_one_iff y).mp hy
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (witnessHodgeFinSix_piece_two ▸ hu)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (witnessHodgeFinSix_piece_zero ▸ hv)
  rw [show witnessConjugationFinSix.toEquiv witnessSigma = ![1, Complex.I, 0, 0, 0, 0] from by
    ext i; fin_cases i <;> simp [witnessSigma]]
  simp [witnessBilinFinSix_apply, witnessSigma, h0, h1]
private lemma witnessSigma_props : witnessSigma ≠ 0 ∧
    witnessBilinFinSix witnessSigma witnessSigma = 0 ∧
    0 < hermitianRealDiag witnessConjugationFinSix witnessBilinFinSix witnessSigma :=
  ⟨witnessSigma_ne_zero, by simp [witnessBilinFinSix_apply, witnessSigma],
    by simp [hermitianRealDiag_def, witnessBilinFinSix_apply, witnessSigma, Complex.conj_I]⟩
private lemma witnessKappa_props : witnessKappa ∈ witnessHodgeFinSix.piece 1 ∧
    witnessConjugationFinSix.toEquiv witnessKappa = witnessKappa ∧
    ∀ u ∈ witnessHodgeFinSix.piece 1, witnessConjugationFinSix.toEquiv u = u →
      witnessBilinFinSix u witnessKappa = 0 → u ≠ 0 → (witnessBilinFinSix u u).re < 0 := by
  refine ⟨(witnessHodgeFinSix_mem_piece_one_iff witnessKappa).mpr (by simp [witnessKappa]),
    by ext i; fin_cases i <;> simp [witnessKappa], fun u hu hu_real huκ hu0 ↦ ?_⟩
  obtain ⟨hu0', hu1'⟩ := (witnessHodgeFinSix_mem_piece_one_iff u).mp hu
  have hu4 : u 4 = 0 := by simpa [witnessBilinFinSix_apply, witnessKappa] using huκ
  have him : ∀ i : Fin 6, (u i).im = 0 := fun i ↦ Complex.conj_eq_iff_im.mp (congrFun hu_real i)
  have hre_sq : ∀ i : Fin 6, (u i * u i).re = (u i).re ^ 2 := fun i ↦ by
    simp [Complex.mul_re, him i, sq]
  simp only [witnessBilinFinSix_apply, hu0', hu1', hu4, zero_mul, add_zero, Complex.sub_re,
    Complex.zero_re, hre_sq]
  have hne : (u 2).re ≠ 0 ∨ (u 3).re ≠ 0 ∨ (u 5).re ≠ 0 := by
    by_contra! h; apply hu0; ext i; fin_cases i <;> simp [hu0', hu1', hu4, Complex.ext_iff, him, h]
  have hpos : 0 < (u 2).re ^ 2 + (u 3).re ^ 2 + (u 5).re ^ 2 := by
    rcases hne with h | h | h <;> positivity
  linarith
private lemma witness_map_piece_eq {e : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ)}
    (h2 : ∃ c : ℂ, e witnessSigma = c • witnessSigma)
    (h0 : ∃ c : ℂ, e (witnessConjugationFinSix.toEquiv witnessSigma) =
      c • witnessConjugationFinSix.toEquiv witnessSigma)
    (h1 : ∀ x : Fin 6 → ℂ, x 0 = 0 → x 1 = 0 → e x 0 = 0 ∧ e x 1 = 0)
    (p : ℤ) : (witnessHodgeFinSix.piece p).map e.toLinearMap = witnessHodgeFinSix.piece p := by
  have hspan : ∀ {v : Fin 6 → ℂ}, (∃ c : ℂ, e v = c • v) →
      (Submodule.span ℂ {v}).map e.toLinearMap ≤ Submodule.span ℂ {v} := fun {v} ⟨c, hc⟩ ↦ by
    rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
    exact (LinearEquiv.coe_toLinearMap e ▸ hc) ▸
      Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  refine Submodule.eq_of_le_of_finrank_eq ?_
    ((witnessHodgeFinSix.piece p).equivMapOfInjective e.toLinearMap e.injective).finrank_eq.symm
  rcases eq_or_ne p 2 with rfl | hp2; · exact witnessHodgeFinSix_piece_two.symm ▸ hspan h2
  rcases eq_or_ne p 1 with rfl | hp1
  · rintro _ ⟨x, hx, rfl⟩
    exact (witnessHodgeFinSix_mem_piece_one_iff _).mpr
      (h1 x ((witnessHodgeFinSix_mem_piece_one_iff x).mp hx).1
        ((witnessHodgeFinSix_mem_piece_one_iff x).mp hx).2)
  rcases eq_or_ne p 0 with rfl | hp0; · exact witnessHodgeFinSix_piece_zero.symm ▸ hspan h0
  have hbot : witnessHodgeFinSix.piece p = ⊥ := by
    by_contra hne
    have := (witnessHodgeFinSix.isEffective_iff_piece_ne_bot.mp witnessHodgeFinSix_isEffective)
      p hne; rw [Set.mem_Icc] at this; omega
  rw [hbot, Submodule.map_bot]

/-- Involution on `Fin 6 → ℂ` acting by `-1` on coordinates `0..3` and `+1` on `4, 5`. -/
def witnessOrderTwoEquiv : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun v := ![-v 0, -v 1, -v 2, -v 3, v 4, v 5]
  invFun v := ![-v 0, -v 1, -v 2, -v 3, v 4, v 5]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp

/-- Explicit `d = 2` cyclic Hodge-structure witness on `Fin 6 → ℂ` with signature `(2, 2)` and
tangent dimension `2`. -/
theorem witnessOrderTwo_signature :
    let W₁ := cyclicWeightSpace witnessOrderTwoEquiv (-1) 1
    let P := (witnessHodgeFinSix.piece 2 ⊓ W₁) ⊔ (witnessHodgeFinSix.piece 0 ⊓ W₁)
    let N := witnessHodgeFinSix.piece 1 ⊓ W₁
    let hσ1 : witnessSigma ∈ W₁ := (mem_cyclicWeightSpace_iff _ _ _ _).mpr
      (by ext i; fin_cases i <;> simp [witnessOrderTwoEquiv, witnessSigma])
    let V := quadricTangentHyperplane witnessBilinFinSix W₁ witnessSigma
    let hσV : (⟨witnessSigma, hσ1⟩ : W₁) ∈ V :=
      mem_quadricTangentHyperplane_iff.mpr (by simp [witnessBilinFinSix_apply, witnessSigma])
    let L := Submodule.span ℂ ({(⟨witnessSigma, hσ1⟩ : W₁)} : Set W₁)
    let LV := Submodule.span ℂ ({(⟨⟨witnessSigma, hσ1⟩, hσV⟩ : V)} : Set V)
    (witnessBilinFinSix.restrict W₁).Nondegenerate ∧
      Module.finrank ℂ ↥P = 2 ∧ Module.finrank ℂ ↥N = 2 ∧
      (∀ u ∈ P, u ≠ 0 → 0 < hermitianRealDiag witnessConjugationFinSix witnessBilinFinSix u) ∧
      (∀ v ∈ N, v ≠ 0 → hermitianRealDiag witnessConjugationFinSix witnessBilinFinSix v < 0) ∧
      Projectivization.mk ℂ (⟨witnessSigma, hσ1⟩ : W₁)
        (Subtype.coe_ne_coe.mp witnessSigma_ne_zero) ∈
        cyclicPeriodDomain witnessConjugationFinSix witnessBilinFinSix W₁ ∧
      Module.finrank ℂ (↥L →ₗ[ℂ] (↥V ⧸ LV)) = 2 := by
  intro W₁ P N hσ1 V hσV L LV
  have hξ : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 two_ne_zero.symm
  have hωg : ∀ x, witnessOrderTwoEquiv (witnessConjugationFinSix.toEquiv x) =
      witnessConjugationFinSix.toEquiv (witnessOrderTwoEquiv x) :=
    fun x ↦ by ext i; fin_cases i <;> simp [witnessOrderTwoEquiv]
  have hBorth : ∀ x y, witnessBilinFinSix (witnessOrderTwoEquiv x) (witnessOrderTwoEquiv y) =
      witnessBilinFinSix x y := fun x y ↦ by simp [witnessBilinFinSix_apply, witnessOrderTwoEquiv]
  have hg_hs := witness_map_piece_eq (e := witnessOrderTwoEquiv)
    ⟨-1, by ext i; fin_cases i <;> simp [witnessOrderTwoEquiv, witnessSigma]⟩
    ⟨-1, by ext i; fin_cases i <;> simp [witnessOrderTwoEquiv, witnessSigma]⟩
    (fun x h0 h1 ↦ ⟨by simp [witnessOrderTwoEquiv, h0], by simp [witnessOrderTwoEquiv, h1]⟩)
  have hsplit := cyclicWeightSpace_one_splitting_of_two witnessHodgeFinSix_isEffective hg_hs hξ hωg
    witnessBilinFinSix_isSymm witnessBilinFinSix_real hBorth witnessHodgeFinSix_ortho_piece
    witnessSigma_props.1 witnessHodgeFinSix_piece_two hσ1 witnessSigma_props.2.1
    witnessSigma_props.2.2 witnessKappa_props.2.1
    (by ext i; fin_cases i <;> simp [witnessOrderTwoEquiv, witnessKappa]) witnessKappa_props.2.2
  have hfinN : Module.finrank ℂ ↥N = 2 := by
    let eN : ↥N ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun v ↦ ![v.1 2, v.1 3]
        invFun := fun w ↦ ⟨![0, 0, w 0, w 1, 0, 0],
          (witnessHodgeFinSix_mem_piece_one_iff _).mpr ⟨rfl, rfl⟩,
          (mem_cyclicWeightSpace_iff _ _ _ _).mpr
            (by ext i; fin_cases i <;> simp [witnessOrderTwoEquiv])⟩
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun w ↦ by ext i; fin_cases i <;> rfl
        left_inv := fun v ↦ Subtype.ext (by
          obtain ⟨hv0, hv1'⟩ := (witnessHodgeFinSix_mem_piece_one_iff v.1).mp v.2.1
          have hgv' := (mem_cyclicWeightSpace_iff _ _ _ _).mp v.2.2
          have hneg : ∀ z : ℂ, z = -z → z = 0 := fun z h ↦
            (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left (by norm_num)
          have h4 := hneg (v.1 4) (by simpa [witnessOrderTwoEquiv] using congrFun hgv' 4)
          have h5 := hneg (v.1 5) (by simpa [witnessOrderTwoEquiv] using congrFun hgv' 5)
          ext i; fin_cases i <;> simp [hv0, hv1', h4, h5]) }
    rw [eN.finrank_eq, Module.finrank_fin_fun]
  exact ⟨nondegenerate_bilinForm_restrict_cyclicWeightSpace_one_of_two
      (by ext v i; fin_cases i <;> simp [pow_two, witnessOrderTwoEquiv]) hξ hωg hBorth
      witnessBilinFinSix_nondegenerate, hsplit.2.2.2.2.2.1, hfinN, hsplit.2.2.2.1,
    hsplit.2.2.2.2.1, sigma_mem_cyclicPeriodDomain hσ1 witnessSigma_props.1 witnessSigma_props.2.1
      witnessSigma_props.2.2,
    (finrank_hom_span_quadricTangentHyperplane_quotient_of_two witnessHodgeFinSix_isEffective hg_hs
      hξ hωg witnessBilinFinSix_isSymm witnessHodgeFinSix_ortho_piece witnessSigma_props.1
      witnessHodgeFinSix_piece_two hσ1 witnessSigma_props.2.1 witnessSigma_props.2.2).trans hfinN⟩

/-- Primitive cube root of unity `exp(2πi / 3)` used in the order-`3` witness. -/
noncomputable def witnessZeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
private lemma witnessZeta_prim : IsPrimitiveRoot witnessZeta 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)
private lemma witnessZeta_eq :
    witnessZeta = (witnessZeta.re : ℂ) + Complex.I * (witnessZeta.im : ℂ) := by
  simpa [mul_comm] using (Complex.re_add_im witnessZeta).symm
private lemma witnessZeta_norm : (witnessZeta.re : ℂ) ^ 2 + (witnessZeta.im : ℂ) ^ 2 = 1 := by
  have hns : Complex.normSq witnessZeta = 1 := by
    rw [Complex.normSq_eq_norm_sq, witnessZeta_prim.norm'_eq_one (by norm_num), one_pow]
  exact_mod_cast (by simpa [Complex.normSq_apply, sq] using hns :
    witnessZeta.re ^ 2 + witnessZeta.im ^ 2 = 1)
private lemma witnessZeta_im_ne : witnessZeta.im ≠ 0 := fun him ↦ by
  have hz : witnessZeta = (witnessZeta.re : ℂ) := Complex.ext rfl (by simp [him])
  have h3 : witnessZeta.re ^ 3 = 1 := by exact_mod_cast hz ▸ witnessZeta_prim.pow_eq_one
  have h1 : witnessZeta.re = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    (witnessZeta.re - 1) * (witnessZeta.re ^ 2 + witnessZeta.re + 1) = 0)).resolve_right
    (by nlinarith : 0 < witnessZeta.re ^ 2 + witnessZeta.re + 1).ne')
  exact witnessZeta_prim.ne_one (by norm_num) (by rw [hz, h1]; simp)
private noncomputable def witnessOrderThreeMap : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun u := ![(witnessZeta.re : ℂ) * u 0 - (witnessZeta.im : ℂ) * u 1,
    (witnessZeta.im : ℂ) * u 0 + (witnessZeta.re : ℂ) * u 1,
    (witnessZeta.re : ℂ) * u 2 - (witnessZeta.im : ℂ) * u 3,
    (witnessZeta.im : ℂ) * u 2 + (witnessZeta.re : ℂ) * u 3, u 4, u 5]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
private lemma witnessOrderThreeMap_cube (v : Fin 6 → ℂ) :
    witnessOrderThreeMap (witnessOrderThreeMap (witnessOrderThreeMap v)) = v := by
  have h3 : ((witnessZeta.re : ℂ) + Complex.I * (witnessZeta.im : ℂ)) ^ 3 = 1 :=
    witnessZeta_eq ▸ witnessZeta_prim.pow_eq_one
  have hr := congrArg Complex.re h3; have hi := congrArg Complex.im h3
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im] at hr hi
  let c0 := witnessZeta.re; let s0 := witnessZeta.im
  have hc3 : (c0 : ℂ) ^ 3 - 3 * (c0 : ℂ) * (s0 : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith : c0 ^ 3 - 3 * c0 * s0 ^ 2 = 1)
  have hs3 : 3 * (c0 : ℂ) ^ 2 * (s0 : ℂ) - (s0 : ℂ) ^ 3 = 0 := by
    exact_mod_cast (by linarith : 3 * c0 ^ 2 * s0 - s0 ^ 3 = 0)
  let c := (c0 : ℂ); let s := (s0 : ℂ)
  have rot1 : ∀ x y : ℂ, c * (c * (c * x - s * y) - s * (s * x + c * y)) -
      s * (s * (c * x - s * y) + c * (s * x + c * y)) = x := fun x y ↦ by
    linear_combination x * hc3 - y * hs3
  have rot2 : ∀ x y : ℂ, s * (c * (c * x - s * y) - s * (s * x + c * y)) +
      c * (s * (c * x - s * y) + c * (s * x + c * y)) = y := fun x y ↦ by
    linear_combination x * hs3 + y * hc3
  ext i; fin_cases i
  · exact rot1 (v 0) (v 1)
  · exact rot2 (v 0) (v 1)
  · exact rot1 (v 2) (v 3)
  · exact rot2 (v 2) (v 3)
  · rfl
  · rfl
/-- Order-`3` orthogonal automorphism on `Fin 6 → ℂ`. -/
noncomputable def witnessOrderThreeEquiv : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) :=
  LinearEquiv.ofLinearMap witnessOrderThreeMap (witnessOrderThreeMap.comp witnessOrderThreeMap)
    (LinearMap.ext witnessOrderThreeMap_cube) (LinearMap.ext witnessOrderThreeMap_cube)
@[simp] private theorem witnessOrderThreeEquiv_apply (u : Fin 6 → ℂ) :
    witnessOrderThreeEquiv u = witnessOrderThreeMap u := rfl
private lemma witnessOrderThreeEquiv_eig_block {x y : ℂ} (hxy : y = -Complex.I * x) :
    (witnessZeta.re : ℂ) * x - (witnessZeta.im : ℂ) * y = witnessZeta * x ∧
    (witnessZeta.im : ℂ) * x + (witnessZeta.re : ℂ) * y = witnessZeta * y :=
  ⟨by (conv_rhs => rw [witnessZeta_eq]); rw [hxy]; ring,
    by (conv_rhs => rw [witnessZeta_eq]); rw [hxy]; ring_nf; rw [Complex.I_sq]; ring⟩
/-- `witnessSigma` lies in the `witnessZeta`-eigenspace of `witnessOrderThreeEquiv`. -/
theorem witnessOrderThree_sigma_mem :
    witnessSigma ∈ cyclicWeightSpace witnessOrderThreeEquiv witnessZeta 1 := by
  rw [mem_cyclicWeightSpace_iff]
  have hb := witnessOrderThreeEquiv_eig_block (x := (1 : ℂ)) (y := -Complex.I * 1) rfl
  ext i; fin_cases i <;> simp [witnessSigma, witnessOrderThreeMap]; linear_combination hb.2
/-- Explicit `d = 3` cyclic Hodge-structure witness on `Fin 6 → ℂ` with signature `(1, 1)`,
totally isotropic `W₁`, and tangent dimension `1`. -/
theorem witnessOrderThree_signature :
    let W₁ := cyclicWeightSpace witnessOrderThreeEquiv witnessZeta 1
    let P := witnessHodgeFinSix.piece 2 ⊓ W₁
    let N := witnessHodgeFinSix.piece 1 ⊓ W₁
    let L := Submodule.span ℂ ({(⟨witnessSigma, witnessOrderThree_sigma_mem⟩ : W₁)} : Set W₁)
    (∀ α ∈ W₁, ∀ β ∈ W₁, witnessBilinFinSix α β = 0) ∧
      Module.finrank ℂ ↥P = 1 ∧ Module.finrank ℂ ↥N = 1 ∧
      (∀ u ∈ P, u ≠ 0 → 0 < hermitianRealDiag witnessConjugationFinSix witnessBilinFinSix u) ∧
      (∀ v ∈ N, v ≠ 0 → hermitianRealDiag witnessConjugationFinSix witnessBilinFinSix v < 0) ∧
      Projectivization.mk ℂ (⟨witnessSigma, witnessOrderThree_sigma_mem⟩ : W₁)
        (Subtype.coe_ne_coe.mp witnessSigma_ne_zero) ∈
        cyclicPeriodDomain witnessConjugationFinSix witnessBilinFinSix W₁ ∧
      Module.finrank ℂ (↥L →ₗ[ℂ] (↥W₁ ⧸ L)) = 1 := by
  intro W₁ P N L
  have hωg : ∀ x, witnessOrderThreeEquiv (witnessConjugationFinSix.toEquiv x) =
      witnessConjugationFinSix.toEquiv (witnessOrderThreeEquiv x) :=
    fun x ↦ by ext i; fin_cases i <;> simp [witnessOrderThreeMap]
  have hBorth : ∀ x y, witnessBilinFinSix (witnessOrderThreeEquiv x) (witnessOrderThreeEquiv y) =
      witnessBilinFinSix x y := fun x y ↦ by
    simp only [witnessBilinFinSix_apply, witnessOrderThreeEquiv_apply, witnessOrderThreeMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3) * witnessZeta_norm
  have hσ1 := witnessOrderThree_sigma_mem
  have hg_hs := witness_map_piece_eq (e := witnessOrderThreeEquiv)
    ⟨witnessZeta, by simpa [pow_one] using (mem_cyclicWeightSpace_iff _ _ _ _).mp hσ1⟩
    ⟨witnessZeta ^ 2, (mem_cyclicWeightSpace_iff _ _ _ _).mp
      (conj_mem_cyclicWeightSpace_one (by omega : 2 ≤ 3) witnessZeta_prim hωg hσ1)⟩
    (fun x h0 h1 ↦ by simp [witnessOrderThreeMap, h0, h1])
  have hsplit := cyclicWeightSpace_one_splitting_of_three_le (by omega : 3 ≤ 3)
    witnessHodgeFinSix_isEffective hg_hs witnessZeta_prim hωg witnessBilinFinSix_isSymm
    witnessBilinFinSix_real hBorth witnessHodgeFinSix_ortho_piece witnessSigma_props.1
    witnessHodgeFinSix_piece_two hσ1 witnessSigma_props.2.2 witnessKappa_props.2.1
    (by ext i; fin_cases i <;> simp [witnessKappa, witnessOrderThreeMap]) witnessKappa_props.2.2
  have hfinN : Module.finrank ℂ ↥N = 1 := by
    let eN : ↥N ≃ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ v.1 2
        invFun := fun c ↦ ⟨![0, 0, c, -Complex.I * c, 0, 0],
          (witnessHodgeFinSix_mem_piece_one_iff _).mpr ⟨rfl, rfl⟩,
          (mem_cyclicWeightSpace_iff _ _ _ _).mpr (by
            have hb := witnessOrderThreeEquiv_eig_block (x := c) (y := -Complex.I * c) rfl
            ext i; fin_cases i <;> simp [witnessOrderThreeMap]
            · linear_combination hb.1
            · linear_combination hb.2)⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
        left_inv := fun v ↦ Subtype.ext (by
          obtain ⟨hv0, hv1⟩ := (witnessHodgeFinSix_mem_piece_one_iff v.1).mp v.2.1
          have hvg : witnessOrderThreeEquiv v.1 = witnessZeta • v.1 := by
            simpa [pow_one] using (mem_cyclicWeightSpace_iff _ _ _ _).mp v.2.2
          have h23 : v.1 3 = -Complex.I * v.1 2 := by
            have hrow : ((witnessZeta.re : ℂ) + Complex.I * (witnessZeta.im : ℂ)) * v.1 2 =
                (witnessZeta.re : ℂ) * v.1 2 - (witnessZeta.im : ℂ) * v.1 3 := by
              rw [← witnessZeta_eq]; exact (congrFun hvg 2).symm
            linear_combination (mul_eq_zero.mp (show (witnessZeta.im : ℂ) *
              (v.1 3 + Complex.I * v.1 2) = 0 by linear_combination hrow)).resolve_left
              (Complex.ofReal_ne_zero.mpr witnessZeta_im_ne)
          have hfix : ∀ z : ℂ, z = witnessZeta * z → z = 0 := fun z hz ↦
            (mul_eq_zero.mp (by linear_combination hz : (1 - witnessZeta) * z = 0)).resolve_left
              (sub_ne_zero.mpr (witnessZeta_prim.ne_one (by norm_num)).symm)
          have h4 := hfix (v.1 4) (congrFun hvg 4); have h5 := hfix (v.1 5) (congrFun hvg 5)
          ext i; fin_cases i <;> simp [hv0, hv1, h23, h4, h5]) }
    rw [eN.finrank_eq, Module.finrank_self]
  exact ⟨fun _ hα _ hβ ↦ bilinForm_eq_zero_on_cyclicWeightSpace_one_of_three_le (by omega : 3 ≤ 3)
    witnessZeta_prim hBorth hα hβ, hsplit.2.2.2.2.2.1, hfinN, hsplit.2.2.2.1,
    hsplit.2.2.2.2.1, sigma_mem_cyclicPeriodDomain hσ1 witnessSigma_props.1 witnessSigma_props.2.1
      witnessSigma_props.2.2,
    (finrank_hom_span_quotient_of_three_le (by omega : 3 ≤ 3) witnessHodgeFinSix_isEffective
      hg_hs witnessZeta_prim hωg witnessSigma_props.1 witnessHodgeFinSix_piece_two hσ1).trans
      hfinN⟩
end Witnesses
end TauCeti.Hodge
