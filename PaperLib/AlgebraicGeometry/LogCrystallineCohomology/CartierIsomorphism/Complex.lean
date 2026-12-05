module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.Basic
public import Mathlib.RingTheory.Kaehler.Polynomial

import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Coordinate Logarithmic de Rham Complex and Kähler Differential Comparison

Weight-graded coordinate logarithmic de Rham complex on `k[ℕ^r]`, its cup product on cohomology,
classical polynomial Kähler differential comparison, and weight-zero projection infrastructure:

1. **Coordinate logarithmic de Rham complex**: `logDeRhamDiff k r` on `AddMonoidAlgebra k (Fin r →
   ℕ) ⊗[k] ExteriorAlgebra k (Fin r → k)` preserves `logWeightSubmodule k r m`, squares to zero,
   obeys the odd graded Leibniz rule with respect to `logExteriorParityInvolution`, and induces
   `logDeRhamDegreeDiff`, `logDeRhamWedge`, `logDeRhamCohomology`, and `logDeRhamCupProduct`.
2. **Comparison with classical polynomial Kähler differentials**: along `mvPolyAlgEquiv`, the
   injective embedding `polyDiffToLogDeRham` sending `dx_i ↦ x_i ⊗ₜ e_i` intertwines
   `KaehlerDifferential.D` with `logDeRhamDiff`.
3. **Weight-zero projection and active indices**: `logWeightZeroProj` and `logFirstActiveIndex`
   provide the shared weight-decomposition primitives used for characteristic-zero contraction and
   Kato's logarithmic Cartier isomorphism.

## Main declarations

- `AddMonoidAlgebra.logWeightVector`, `AddMonoidAlgebra.logExteriorParityInvolution`,
  `AddMonoidAlgebra.logWeightSubmodule`, `AddMonoidAlgebra.logDeRhamDiff`,
  `AddMonoidAlgebra.logDeRhamDegreeDiff`, `AddMonoidAlgebra.logDeRhamWedge`,
  `AddMonoidAlgebra.logDeRhamExactSubmodule`, `AddMonoidAlgebra.logDeRhamCohomologySubmodule`,
  `AddMonoidAlgebra.logDeRhamCohomology`, `AddMonoidAlgebra.logDeRhamCohomologyMk`,
  `AddMonoidAlgebra.logDeRhamCupProduct`
- `AddMonoidAlgebra.mvPolyAlgEquiv`, `AddMonoidAlgebra.polyDiffToLogDeRham`,
  `AddMonoidAlgebra.polyDiffToLogDeRham_injective`,
  `AddMonoidAlgebra.polyDiffToLogDeRham_D_eq_logDeRhamDiff`,
  `AddMonoidAlgebra.logDeRhamDiff_single_tmul_one_eq_sum`
- `AddMonoidAlgebra.logWeightZeroProj`, `AddMonoidAlgebra.logFirstActiveIndex`,
  `AddMonoidAlgebra.logFirstActiveIndex_ne_zero`,
  `AddMonoidAlgebra.eq_zero_of_lt_logFirstActiveIndex`
-/
public section

open Module TauCeti.ExteriorAlgebra
open scoped TensorProduct
section PrivateHelpers
section ExtBaseChange
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
private lemma baseChange_subtype_mem (q : ℕ) (z : A ⊗[R] ⋀[R]^q M) :
    LinearMap.baseChange A (⋀[R]^q M).subtype z ∈ (⋀[R]^q M).baseChange A := by
  rw [← coe_extBaseChangeEquiv]; exact (extBaseChangeEquiv q z).2

private noncomputable def liftExtWedge (q₁ q₂ : ℕ) :
    (A ⊗[R] ⋀[R]^q₁ M) →ₗ[R] (A ⊗[R] ⋀[R]^q₂ M) →ₗ[R] (A ⊗[R] ⋀[R]^(q₁ + q₂) M) :=
  TensorProduct.curry <| (extBaseChangeEquiv (q₁ + q₂)).symm.toLinearMap ∘ₗ
    (TensorProduct.lift (LinearMap.mul R (A ⊗[R] ExteriorAlgebra R M)) ∘ₗ
      TensorProduct.map ((LinearMap.baseChange A (⋀[R]^q₁ M).subtype).restrictScalars R)
        ((LinearMap.baseChange A (⋀[R]^q₂ M).subtype).restrictScalars R)).codRestrict
      (((⋀[R]^(q₁ + q₂) M).baseChange A).restrictScalars R) fun z ↦
        TensorProduct.inductionOn z (fun u v ↦ by
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.coe_restrictScalars,
            ← coe_extBaseChangeEquiv, TensorProduct.lift.tmul, LinearMap.mul_apply']
          exact SetLike.mul_mem_graded (A := fun i ↦ (⋀[R]^i M).baseChange A)
            (extBaseChangeEquiv q₁ u).2 (extBaseChangeEquiv q₂ v).2)
          fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy

private lemma baseChange_subtype_liftExtWedge (q₁ q₂ : ℕ)
    (u : A ⊗[R] ⋀[R]^q₁ M) (v : A ⊗[R] ⋀[R]^q₂ M) :
    LinearMap.baseChange A (⋀[R]^(q₁ + q₂) M).subtype (liftExtWedge q₁ q₂ u v) =
      LinearMap.baseChange A (⋀[R]^q₁ M).subtype u *
        LinearMap.baseChange A (⋀[R]^q₂ M).subtype v := by
  rw [← coe_extBaseChangeEquiv]
  exact congrArg Subtype.val ((extBaseChangeEquiv (q₁ + q₂)).apply_symm_apply _)
end ExtBaseChange
private noncomputable def cohomQuotEquiv {k C : Type*} [CommRing k] [AddCommGroup C] [Module k C]
    (Z B : Submodule k C) : (Z ⧸ B.comap Z.subtype) ≃ₗ[k] ↥(Z.map B.mkQ) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (B.comap Z.subtype)
      ((B.mkQ ∘ₗ Z.subtype).codRestrict (Z.map B.mkQ) fun z ↦ ⟨z.1, z.2, rfl⟩)
      fun _ hz ↦ Subtype.ext ((Submodule.Quotient.mk_eq_zero B).mpr hz))
    ⟨fun x y hxy ↦ by
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ y
      have h1 : B.mkQ z.1 = B.mkQ u.1 := congrArg Subtype.val hxy
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1 ⊢
      exact h1,
     fun c ↦ by obtain ⟨z, hz, h⟩ := c.2; exact ⟨(B.comap Z.subtype).mkQ ⟨z, hz⟩, Subtype.ext h⟩⟩

private lemma cohomQuotEquiv_symm_apply {k C : Type*} [CommRing k] [AddCommGroup C] [Module k C]
    (Z B : Submodule k C) (z : C) (hz : z ∈ Z) :
    (cohomQuotEquiv Z B).symm ⟨B.mkQ z, z, hz, rfl⟩ = (B.comap Z.subtype).mkQ ⟨z, hz⟩ :=
  (cohomQuotEquiv Z B).injective <| by rw [LinearEquiv.apply_symm_apply]; rfl
section CohomBilin
variable {k C₁ C₂ C₃ : Type*} [CommRing k] [AddCommGroup C₁] [Module k C₁]
  [AddCommGroup C₂] [Module k C₂] [AddCommGroup C₃] [Module k C₃]
  {Z₁ B₁ : Submodule k C₁} {Z₂ B₂ : Submodule k C₂} {Z₃ B₃ : Submodule k C₃}
  (w : C₁ →ₗ[k] C₂ →ₗ[k] C₃) (hZ : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₂, w z₁ z₂ ∈ Z₃)
  (hB₁ : ∀ b₁ ∈ B₁, ∀ z₂ ∈ Z₂, w b₁ z₂ ∈ B₃) (hB₂ : ∀ z₁ ∈ Z₁, ∀ b₂ ∈ B₂, w z₁ b₂ ∈ B₃)
private noncomputable def descendCohomBilinear :
    ↥(Z₁.map B₁.mkQ) →ₗ[k] ↥(Z₂.map B₂.mkQ) →ₗ[k] ↥(Z₃.map B₃.mkQ) :=
  let wZ : Z₁ →ₗ[k] (Z₂ ⧸ B₂.comap Z₂.subtype) →ₗ[k] (Z₃ ⧸ B₃.comap Z₃.subtype) :=
    { toFun := fun z₁ ↦ Submodule.mapQ (B₂.comap Z₂.subtype) (B₃.comap Z₃.subtype)
        ((w z₁.1 ∘ₗ Z₂.subtype).codRestrict Z₃ fun z₂ ↦ hZ z₁.1 z₁.2 z₂.1 z₂.2)
        fun _ hb₂ ↦ hB₂ z₁.1 z₁.2 _ hb₂
      map_add' := fun z z' ↦ LinearMap.ext fun q₂ ↦ by
        obtain ⟨z₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        change (B₃.comap Z₃.subtype).mkQ ⟨w (z.1 + z'.1) z₂.1, _⟩ =
          (B₃.comap Z₃.subtype).mkQ ⟨w z.1 z₂.1, _⟩ + (B₃.comap Z₃.subtype).mkQ ⟨w z'.1 z₂.1, _⟩
        rw [← map_add]; refine congrArg _ (Subtype.ext ?_)
        change w (z.1 + z'.1) z₂.1 = w z.1 z₂.1 + w z'.1 z₂.1; rw [map_add, LinearMap.add_apply]
      map_smul' := fun r z ↦ LinearMap.ext fun q₂ ↦ by
        obtain ⟨z₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        change (B₃.comap Z₃.subtype).mkQ ⟨w (r • z.1) z₂.1, _⟩ =
          r • (B₃.comap Z₃.subtype).mkQ ⟨w z.1 z₂.1, _⟩
        rw [← map_smul]; refine congrArg _ (Subtype.ext ?_)
        change w (r • z.1) z₂.1 = r • w z.1 z₂.1; rw [map_smul, LinearMap.smul_apply] }
  let qbilin := Submodule.liftQ (B₁.comap Z₁.subtype) wZ fun b₁ hb₁ ↦ LinearMap.ext fun q₂ ↦ by
    obtain ⟨z₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
    change (B₃.comap Z₃.subtype).mkQ ⟨w b₁.1 z₂.1, _⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hB₁ b₁.1 hb₁ z₂.1 z₂.2
  { toFun := fun c₁ ↦ (cohomQuotEquiv Z₃ B₃).toLinearMap ∘ₗ
      qbilin ((cohomQuotEquiv Z₁ B₁).symm c₁) ∘ₗ (cohomQuotEquiv Z₂ B₂).symm.toLinearMap
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }

private lemma descendCohomBilinear_apply (z₁ : C₁) (hz₁ : z₁ ∈ Z₁) (z₂ : C₂) (hz₂ : z₂ ∈ Z₂) :
    descendCohomBilinear w hZ hB₁ hB₂ ⟨B₁.mkQ z₁, z₁, hz₁, rfl⟩ ⟨B₂.mkQ z₂, z₂, hz₂, rfl⟩ =
      ⟨B₃.mkQ (w z₁ z₂), w z₁ z₂, hZ z₁ hz₁ z₂ hz₂, rfl⟩ := by
  dsimp only [descendCohomBilinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [cohomQuotEquiv_symm_apply Z₁ B₁ z₁ hz₁, cohomQuotEquiv_symm_apply Z₂ B₂ z₂ hz₂]; rfl
end CohomBilin
end PrivateHelpers

namespace AddMonoidAlgebra
local notation "Alog[" k ", " r "]" => AddMonoidAlgebra k (Fin r → ℕ)
local notation "Ωlog[" k ", " r "]" =>
  AddMonoidAlgebra k (Fin r → ℕ) ⊗[k] ExteriorAlgebra k (Fin r → k)
local notation "Ωlog[" k ", " r "; " q "]" =>
  AddMonoidAlgebra k (Fin r → ℕ) ⊗[k] ⋀[k]^q (Fin r → k)

/-! ### Coordinate Logarithmic de Rham Complex -/

section LogDeRham
variable {k : Type*} [CommRing k] {r : ℕ}
private lemma smul_tmul_single_eq (m : Fin r → ℕ) (c a : k) (η : ExteriorAlgebra k (Fin r → k)) :
    c • (single m a ⊗ₜ[k] η) = single m (c * a) ⊗ₜ[k] η := by
  rw [TensorProduct.smul_tmul', smul_single, smul_eq_mul]

private lemma single_tmul_smul_eq (m : Fin r → ℕ) (a c : k) (η : ExteriorAlgebra k (Fin r → k)) :
    single m a ⊗ₜ[k] (c • η) = single m (c * a) ⊗ₜ[k] η := by
  rw [TensorProduct.tmul_smul, smul_tmul_single_eq]

private lemma lift_constr_single_tmul {N : Type*} [AddCommGroup N] [Module k N]
    (F : (Fin r → ℕ) → ExteriorAlgebra k (Fin r → k) →ₗ[k] N)
    (m : Fin r → ℕ) (a : k) (η : ExteriorAlgebra k (Fin r → k)) :
    TensorProduct.lift ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k F) (single m a ⊗ₜ[k] η) =
      a • F m η := by
  have hs : (single m a : Alog[k, r]) = a • AddMonoidAlgebra.basis (Fin r → ℕ) k m := by
    simp [smul_single]
  rw [hs, TensorProduct.smul_tmul, TensorProduct.lift.tmul, Basis.constr_basis, map_smul]

private lemma map_constr_single_tmul {N₁ N₂ : Type*} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (F : (Fin r → ℕ) → N₁) (m : Fin r → ℕ) (a : k) (ω : N₂) :
    TensorProduct.map ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k F) LinearMap.id
        (single m a ⊗ₜ[k] ω) = (a • F m) ⊗ₜ[k] ω := by
  have hs : (single m a : Alog[k, r]) = a • AddMonoidAlgebra.basis (Fin r → ℕ) k m := by
    simp [smul_single]
  rw [hs, TensorProduct.smul_tmul, TensorProduct.map_tmul, Basis.constr_basis,
    LinearMap.id_apply, ← TensorProduct.smul_tmul]

private lemma mem_baseChange_of_single_tmul (s : ℕ) (F : Ωlog[k, r] →ₗ[k] Ωlog[k, r])
    (f : Alog[k, r]) (ω : ExteriorAlgebra k (Fin r → k))
    (hF : ∀ (m : Fin r → ℕ) (a : k),
      F (single m a ⊗ₜ[k] ω) ∈ (⋀[k]^s (Fin r → k)).baseChange Alog[k, r]) :
    F (f ⊗ₜ[k] ω) ∈ (⋀[k]^s (Fin r → k)).baseChange Alog[k, r] := by
  rw [← (AddMonoidAlgebra.basis (Fin r → ℕ) k).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul, map_sum]
  refine sum_mem fun m _ ↦ ?_
  rw [AddMonoidAlgebra.basis_apply, smul_single, smul_eq_mul, mul_one]; exact hF m _

variable (k r) in
/-- Weight vector `v(m) = ∑ i, m_i e_i : Fin r → k` associated to `m : Fin r → ℕ`. -/
def logWeightVector (m : Fin r → ℕ) : Fin r → k := ∑ i : Fin r, (m i : k) • Pi.single i 1

/-- Definitional unfolding of `logWeightVector k r m` as a sum over standard basis vectors. -/
theorem logWeightVector_def (m : Fin r → ℕ) :
    logWeightVector k r m = ∑ i : Fin r, (m i : k) • Pi.single i 1 := by rfl

/-- The `i`-th coordinate of `logWeightVector k r m` is the cast `(m i : k)`. -/
@[simp, grind =] theorem logWeightVector_apply (m : Fin r → ℕ) (i : Fin r) :
    logWeightVector k r m i = (m i : k) := by simp [logWeightVector, Pi.single_apply]

/-- The weight vector of the zero exponent `0 : Fin r → ℕ` vanishes. -/
@[simp, grind =] theorem logWeightVector_zero : logWeightVector k r 0 = 0 := by ext i; simp

/-- `logWeightVector` converts exponent addition into vector addition in `Fin r → k`. -/
theorem logWeightVector_add (m n : Fin r → ℕ) :
    logWeightVector k r (m + n) = logWeightVector k r m + logWeightVector k r n := by
  ext i; simp [Nat.cast_add]

variable (k r) in
/-- Exterior parity involution `id ⊗ involute` on `Ωlog[k, r]`. -/
noncomputable def logExteriorParityInvolution : Ωlog[k, r] ≃ₐ[k] Ωlog[k, r] :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : Alog[k, r] ≃ₐ[k] Alog[k, r])
    (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm k (Fin r → k))))

/-- Definitional unfolding of `logExteriorParityInvolution k r`. -/
theorem logExteriorParityInvolution_def : logExteriorParityInvolution k r =
    Algebra.TensorProduct.congr (AlgEquiv.refl : Alog[k, r] ≃ₐ[k] Alog[k, r])
      (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm k (Fin r → k)))) := by rfl

/-- Action of `logExteriorParityInvolution` on pure tensors `f ⊗ₜ η`. -/
@[simp, grind =] theorem logExteriorParityInvolution_tmul (f : Alog[k, r])
    (η : ExteriorAlgebra k (Fin r → k)) : logExteriorParityInvolution k r (f ⊗ₜ[k] η) =
      f ⊗ₜ[k] CliffordAlgebra.involute (Q := (0 : QuadraticForm k (Fin r → k))) η := by rfl

/-- `logExteriorParityInvolution k r` is its own inverse. -/
@[simp, grind =] theorem logExteriorParityInvolution_symm :
    (logExteriorParityInvolution k r).symm = logExteriorParityInvolution k r := by
  ext z; refine TensorProduct.inductionOn z (fun f η ↦ ?_) fun _ _ hx hy ↦ by
    rw [map_add, map_add, hx, hy]
  apply (logExteriorParityInvolution k r).injective
  rw [AlgEquiv.apply_symm_apply, logExteriorParityInvolution_tmul,
    logExteriorParityInvolution_tmul, CliffordAlgebra.involute_involutive η]

variable (k r) in
/-- Weight-`m` homogeneous `k`-submodule `k · x^m ⊗[k] ⋀^•_k (k^r)`. -/
noncomputable def logWeightSubmodule (m : Fin r → ℕ) : Submodule k Ωlog[k, r] :=
  LinearMap.range ((TensorProduct.mk k Alog[k, r] (ExteriorAlgebra k (Fin r → k))) (single m 1))

/-- Definitional unfolding of `logWeightSubmodule k r m` as the range of `single m 1 ⊗ₜ ·`. -/
theorem logWeightSubmodule_def (m : Fin r → ℕ) : logWeightSubmodule k r m = LinearMap.range
    ((TensorProduct.mk k Alog[k, r] (ExteriorAlgebra k (Fin r → k))) (single m 1)) := by rfl

/-- Membership characterization of the weight-`m` submodule `logWeightSubmodule k r m`. -/
@[grind =] theorem mem_logWeightSubmodule_iff (m : Fin r → ℕ) (z : Ωlog[k, r]) :
    z ∈ logWeightSubmodule k r m ↔
      ∃ η : ExteriorAlgebra k (Fin r → k), single m 1 ⊗ₜ[k] η = z := by rfl

/-- Every pure monomial tensor `single m a ⊗ₜ η` belongs to `logWeightSubmodule k r m`. -/
theorem single_tmul_mem_logWeightSubmodule (m : Fin r → ℕ) (a : k)
    (η : ExteriorAlgebra k (Fin r → k)) : single m a ⊗ₜ[k] η ∈ logWeightSubmodule k r m :=
  ⟨a • η, by rw [TensorProduct.mk_apply, single_tmul_smul_eq, mul_one]⟩

variable (k r) in
/-- Coordinate logarithmic exterior differential `d_log` on `Ω^•_log(k, r)`, sending
`single m a ⊗ₜ η` to `single m a ⊗ₜ (ι (v(m)) * η)`. -/
noncomputable def logDeRhamDiff : Ωlog[k, r] →ₗ[k] Ωlog[k, r] :=
  TensorProduct.lift <| (AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
    TensorProduct.mk k _ _ (single m 1) ∘ₗ
      LinearMap.mul k (ExteriorAlgebra k (Fin r → k)) (ExteriorAlgebra.ι k (logWeightVector k r m))

/-- Definitional unfolding of `logDeRhamDiff k r`. -/
theorem logDeRhamDiff_def : logDeRhamDiff k r =
    TensorProduct.lift ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
      TensorProduct.mk k _ _ (single m 1) ∘ₗ LinearMap.mul k (ExteriorAlgebra k (Fin r → k))
        (ExteriorAlgebra.ι k (logWeightVector k r m))) := by rfl

/-- Action of `logDeRhamDiff` on a pure monomial tensor `single m a ⊗ₜ η`. -/
@[simp, grind =] theorem logDeRhamDiff_single_tmul (m : Fin r → ℕ) (a : k)
    (η : ExteriorAlgebra k (Fin r → k)) : logDeRhamDiff k r (single m a ⊗ₜ[k] η) =
      single m a ⊗ₜ[k] (ExteriorAlgebra.ι k (logWeightVector k r m) * η) := by
  rw [logDeRhamDiff, lift_constr_single_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.mul_apply', smul_tmul_single_eq, mul_one]

/-- `logDeRhamDiff` preserves each monoid weight `m ∈ ℕ^r`. -/
theorem logDeRhamDiff_mem_weight {m : Fin r → ℕ} {z : Ωlog[k, r]}
    (hz : z ∈ logWeightSubmodule k r m) : logDeRhamDiff k r z ∈ logWeightSubmodule k r m := by
  obtain ⟨η, rfl⟩ := (mem_logWeightSubmodule_iff m z).mp hz
  rw [logDeRhamDiff_single_tmul]; exact single_tmul_mem_logWeightSubmodule m 1 _

/-- `logDeRhamDiff` squares to zero (`d_log ∘ d_log = 0`). -/
@[simp, grind =] theorem logDeRhamDiff_logDeRhamDiff (z : Ωlog[k, r]) :
    logDeRhamDiff k r (logDeRhamDiff k r z) = 0 := by
  refine LinearMap.congr_fun (((AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    (Pi.basisFun k (Fin r)).ExteriorAlgebra).ext
    (f₁ := logDeRhamDiff k r ∘ₗ logDeRhamDiff k r) (f₂ := 0) fun ⟨m, S⟩ ↦ ?_) z
  simp [Basis.tensorProduct_apply', logDeRhamDiff_single_tmul, ← mul_assoc]

/-- Odd graded Leibniz rule for `logDeRhamDiff` with respect to `logExteriorParityInvolution`. -/
theorem logDeRhamDiff_mul (α β : Ωlog[k, r]) : logDeRhamDiff k r (α * β) =
    logDeRhamDiff k r α * β + logExteriorParityInvolution k r α * logDeRhamDiff k r β := by
  let b := (AddMonoidAlgebra.basis (Fin r → ℕ) k).tensorProduct
    (Pi.basisFun k (Fin r)).ExteriorAlgebra
  have hl (p q : (Fin r → ℕ) × Finset (Fin r)) : logDeRhamDiff k r (b p * b q) =
      logDeRhamDiff k r (b p) * b q +
        logExteriorParityInvolution k r (b p) * logDeRhamDiff k r (b q) := by
    rcases p with ⟨m, S⟩; rcases q with ⟨n, T⟩
    simp only [b, Basis.tensorProduct_apply', AddMonoidAlgebra.basis_apply,
      Algebra.TensorProduct.tmul_mul_tmul, single_mul_single, one_mul, logDeRhamDiff_single_tmul,
      logExteriorParityInvolution_tmul, logWeightVector_add, map_add, add_mul,
      TensorProduct.tmul_add, ← mul_assoc]
    congr 2; rw [ExteriorAlgebra.ι_mul_eq_involute_mul]
  refine LinearMap.congr_fun (b.ext (f₁ := logDeRhamDiff k r ∘ₗ (LinearMap.mul k _).flip β)
    (f₂ := (LinearMap.mul k _).flip β ∘ₗ logDeRhamDiff k r +
      (LinearMap.mul k _).flip (logDeRhamDiff k r β) ∘ₗ
        (logExteriorParityInvolution k r).toLinearMap) fun p ↦ ?_) α
  refine LinearMap.congr_fun (b.ext (f₁ := logDeRhamDiff k r ∘ₗ LinearMap.mul k _ (b p))
    (f₂ := LinearMap.mul k _ (logDeRhamDiff k r (b p)) +
      LinearMap.mul k _ (logExteriorParityInvolution k r (b p)) ∘ₗ logDeRhamDiff k r)
    fun q ↦ hl p q) β

/-- Graded Leibniz rule for `logDeRhamDiff` when the first factor has exterior degree `q`. -/
theorem logDeRhamDiff_mul_of_mem_exteriorPower {q : ℕ} {α : Ωlog[k, r]}
    (hα : α ∈ (⋀[k]^q (Fin r → k)).baseChange Alog[k, r]) (β : Ωlog[k, r]) :
    logDeRhamDiff k r (α * β) =
      logDeRhamDiff k r α * β + (-1 : k) ^ q • (α * logDeRhamDiff k r β) := by
  rw [logDeRhamDiff_mul, logExteriorParityInvolution, involute_mem_baseChange hα, smul_mul_assoc]

private lemma logDeRhamDiff_mem_baseChange_succ (q : ℕ) (f : Alog[k, r])
    (ω : ExteriorAlgebra k (Fin r → k)) (hω : ω ∈ ⋀[k]^q (Fin r → k)) :
    logDeRhamDiff k r (f ⊗ₜ[k] ω) ∈ (⋀[k]^(q + 1) (Fin r → k)).baseChange Alog[k, r] :=
  mem_baseChange_of_single_tmul (q + 1) (logDeRhamDiff k r) f ω fun m _ ↦ by
    rw [logDeRhamDiff_single_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (ι_mul_mem_exteriorPower _ hω)

variable (k r) in
/-- Degree-`q` coordinate logarithmic differential `Ω^q_log(k, r) →ₗ[k] Ω^{q+1}_log(k, r)`. -/
noncomputable def logDeRhamDegreeDiff (q : ℕ) : Ωlog[k, r; q] →ₗ[k] Ωlog[k, r; q + 1] :=
  liftExtDegree (logDeRhamDiff k r) (logDeRhamDiff_mem_baseChange_succ q)

/-- Embedding `logDeRhamDegreeDiff k r q` into `Ωlog[k, r]` recovers `logDeRhamDiff k r`. -/
@[simp, grind =] theorem baseChange_subtype_logDeRhamDegreeDiff (q : ℕ) (z : Ωlog[k, r; q]) :
    LinearMap.baseChange Alog[k, r] (⋀[k]^(q + 1) (Fin r → k)).subtype
        (logDeRhamDegreeDiff k r q z) =
      logDeRhamDiff k r (LinearMap.baseChange Alog[k, r] (⋀[k]^q (Fin r → k)).subtype z) :=
  baseChange_subtype_liftExtDegree (logDeRhamDiff k r) (logDeRhamDiff_mem_baseChange_succ q) z

/-- Consecutive degree differentials compose to zero: `d_log^{q+1} ∘ d_log^q = 0`. -/
@[simp, grind =] theorem logDeRhamDegreeDiff_comp_self (q : ℕ) :
    logDeRhamDegreeDiff k r (q + 1) ∘ₗ logDeRhamDegreeDiff k r q = 0 := by
  refine LinearMap.ext fun z ↦ TauCeti.exteriorPower.baseChange_subtype_injective _ (q + 2) ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, baseChange_subtype_logDeRhamDegreeDiff,
    baseChange_subtype_logDeRhamDegreeDiff, logDeRhamDiff_logDeRhamDiff]

/-- Weight-`0` elements `single 0 a ⊗ₜ ω` lie in the kernel of `logDeRhamDegreeDiff`. -/
@[simp, grind =] theorem logDeRhamDegreeDiff_single_zero_tmul (q : ℕ) (a : k)
    (ω : ⋀[k]^q (Fin r → k)) : logDeRhamDegreeDiff k r q (single 0 a ⊗ₜ[k] ω) = 0 := by
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ (q + 1)
  rw [map_zero, baseChange_subtype_logDeRhamDegreeDiff]
  change logDeRhamDiff k r (single 0 a ⊗ₜ[k] ω.1) = 0
  rw [logDeRhamDiff_single_tmul, logWeightVector_zero, map_zero, zero_mul, TensorProduct.tmul_zero]

variable (k r) in
/-- Graded wedge product `Ω^{q₁}_log(k, r) →ₗ[k] Ω^{q₂}_log(k, r) →ₗ[k] Ω^{q₁+q₂}_log(k, r)`. -/
noncomputable def logDeRhamWedge (q₁ q₂ : ℕ) :
    Ωlog[k, r; q₁] →ₗ[k] Ωlog[k, r; q₂] →ₗ[k] Ωlog[k, r; q₁ + q₂] := liftExtWedge q₁ q₂

/-- Embedding `logDeRhamWedge` into `Ωlog[k, r]` agrees with multiplication in the exterior
algebra. -/
@[simp, grind =] theorem baseChange_subtype_logDeRhamWedge (q₁ q₂ : ℕ)
    (u : Ωlog[k, r; q₁]) (v : Ωlog[k, r; q₂]) :
    LinearMap.baseChange Alog[k, r] (⋀[k]^(q₁ + q₂) (Fin r → k)).subtype
        (logDeRhamWedge k r q₁ q₂ u v) =
      LinearMap.baseChange Alog[k, r] (⋀[k]^q₁ (Fin r → k)).subtype u *
        LinearMap.baseChange Alog[k, r] (⋀[k]^q₂ (Fin r → k)).subtype v :=
  baseChange_subtype_liftExtWedge (A := Alog[k, r]) q₁ q₂ u v

/-- `logDeRhamWedge` preserves logarithmic de Rham cocycles. -/
theorem logDeRhamWedge_mem_ker (q₁ q₂ : ℕ) {α : Ωlog[k, r; q₁]}
    (hα : α ∈ LinearMap.ker (logDeRhamDegreeDiff k r q₁)) {β : Ωlog[k, r; q₂]}
    (hβ : β ∈ LinearMap.ker (logDeRhamDegreeDiff k r q₂)) :
    logDeRhamWedge k r q₁ q₂ α β ∈ LinearMap.ker (logDeRhamDegreeDiff k r (q₁ + q₂)) := by
  rw [LinearMap.mem_ker] at hα hβ ⊢
  apply TauCeti.exteriorPower.baseChange_subtype_injective _ (q₁ + q₂ + 1)
  have hdα : logDeRhamDiff k r (LinearMap.baseChange _ (⋀[k]^q₁ (Fin r → k)).subtype α) = 0 := by
    rw [← baseChange_subtype_logDeRhamDegreeDiff, hα, map_zero]
  have hdβ : logDeRhamDiff k r (LinearMap.baseChange _ (⋀[k]^q₂ (Fin r → k)).subtype β) = 0 := by
    rw [← baseChange_subtype_logDeRhamDegreeDiff, hβ, map_zero]
  rw [map_zero, baseChange_subtype_logDeRhamDegreeDiff, baseChange_subtype_logDeRhamWedge,
    logDeRhamDiff_mul_of_mem_exteriorPower (baseChange_subtype_mem q₁ α), hdα, hdβ, zero_mul,
    mul_zero, smul_zero, add_zero]

variable (k r) in
/-- Coboundary submodule `B^q_log(k, r)` inside `Ω^q_log(k, r)`. -/
noncomputable def logDeRhamExactSubmodule : ∀ q : ℕ, Submodule k Ωlog[k, r; q]
  | 0 => ⊥
  | q' + 1 => LinearMap.range (logDeRhamDegreeDiff k r q')

/-- The degree-`0` coboundary submodule `B^0_log(k, r)` is `⊥`. -/
@[simp, grind =] theorem logDeRhamExactSubmodule_zero :
    logDeRhamExactSubmodule k r 0 = ⊥ := by rfl

/-- The degree-`(q + 1)` coboundary submodule `B^{q+1}_log(k, r)` is the range of `d_log^q`. -/
@[simp, grind =] theorem logDeRhamExactSubmodule_succ (q : ℕ) :
    logDeRhamExactSubmodule k r (q + 1) = LinearMap.range (logDeRhamDegreeDiff k r q) := by rfl

private lemma exactSub_of_eq {a q : ℕ} (h : a = q + 1) (x : Ωlog[k, r; a]) (u : Ωlog[k, r; q])
    (hu : LinearMap.baseChange Alog[k, r] (⋀[k]^(q + 1) (Fin r → k)).subtype
        (logDeRhamDegreeDiff k r q u) =
      LinearMap.baseChange Alog[k, r] (⋀[k]^a (Fin r → k)).subtype x) :
    x ∈ logDeRhamExactSubmodule k r a := by
  subst h; exact ⟨u, TauCeti.exteriorPower.baseChange_subtype_injective _ (q + 1) hu⟩

private lemma logDeRhamWedge_exact_left :
    ∀ (q₁ q₂ : ℕ) (b₁ : Ωlog[k, r; q₁]), b₁ ∈ logDeRhamExactSubmodule k r q₁ →
      ∀ (z₂ : Ωlog[k, r; q₂]), z₂ ∈ LinearMap.ker (logDeRhamDegreeDiff k r q₂) →
      logDeRhamWedge k r q₁ q₂ b₁ z₂ ∈ logDeRhamExactSubmodule k r (q₁ + q₂)
  | 0, _, _, hb₁, _, _ => by
    rw [logDeRhamExactSubmodule_zero, Submodule.mem_bot] at hb₁
    subst hb₁; rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | m + 1, q₂, _, ⟨u, rfl⟩, z₂, hz₂ => by
    refine exactSub_of_eq (Nat.succ_add m q₂) _ (logDeRhamWedge k r m q₂ u z₂) ?_
    have hdz₂ : logDeRhamDiff k r (LinearMap.baseChange _ (⋀[k]^q₂ (Fin r → k)).subtype z₂) = 0 :=
      by rw [← baseChange_subtype_logDeRhamDegreeDiff, LinearMap.mem_ker.mp hz₂, map_zero]
    rw [baseChange_subtype_logDeRhamDegreeDiff, baseChange_subtype_logDeRhamWedge,
      baseChange_subtype_logDeRhamWedge, baseChange_subtype_logDeRhamDegreeDiff,
      logDeRhamDiff_mul_of_mem_exteriorPower (baseChange_subtype_mem m u), hdz₂, mul_zero,
      smul_zero, add_zero]

private lemma logDeRhamWedge_exact_right (q₁ : ℕ) :
    ∀ (q₂ : ℕ) (z₁ : Ωlog[k, r; q₁]), z₁ ∈ LinearMap.ker (logDeRhamDegreeDiff k r q₁) →
      ∀ (b₂ : Ωlog[k, r; q₂]), b₂ ∈ logDeRhamExactSubmodule k r q₂ →
      logDeRhamWedge k r q₁ q₂ z₁ b₂ ∈ logDeRhamExactSubmodule k r (q₁ + q₂)
  | 0, _, _, _, hb₂ => by
    rw [logDeRhamExactSubmodule_zero, Submodule.mem_bot] at hb₂
    subst hb₂; rw [map_zero]; exact zero_mem _
  | m + 1, z₁, hz₁, _, ⟨v, rfl⟩ => by
    refine exactSub_of_eq (Nat.add_assoc q₁ m 1).symm _
      ((-1 : k) ^ q₁ • logDeRhamWedge k r q₁ m z₁ v) ?_
    have hdz₁ : logDeRhamDiff k r (LinearMap.baseChange _ (⋀[k]^q₁ (Fin r → k)).subtype z₁) = 0 :=
      by rw [← baseChange_subtype_logDeRhamDegreeDiff, LinearMap.mem_ker.mp hz₁, map_zero]
    have hsign : (-1 : k) ^ q₁ * (-1 : k) ^ q₁ = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [map_smul, LinearMap.map_smul_of_tower, baseChange_subtype_logDeRhamDegreeDiff,
      baseChange_subtype_logDeRhamWedge, baseChange_subtype_logDeRhamWedge,
      baseChange_subtype_logDeRhamDegreeDiff,
      logDeRhamDiff_mul_of_mem_exteriorPower (baseChange_subtype_mem q₁ z₁),
      hdz₁, zero_mul, zero_add, smul_smul, hsign, one_smul]

variable (k r) in
/-- Submodule of logarithmic de Rham cohomology classes `Z^q_log / B^q_log`. -/
noncomputable def logDeRhamCohomologySubmodule (q : ℕ) :
    Submodule k (Ωlog[k, r; q] ⧸ logDeRhamExactSubmodule k r q) :=
  (LinearMap.ker (logDeRhamDegreeDiff k r q)).map (logDeRhamExactSubmodule k r q).mkQ

/-- Membership characterization of `logDeRhamCohomologySubmodule k r q` as classes of
`d_log`-cocycles. -/
@[grind =] theorem mem_logDeRhamCohomologySubmodule_iff (q : ℕ)
    (c : Ωlog[k, r; q] ⧸ logDeRhamExactSubmodule k r q) :
    c ∈ logDeRhamCohomologySubmodule k r q ↔
      ∃ z : Ωlog[k, r; q],
        logDeRhamDegreeDiff k r q z = 0 ∧ (logDeRhamExactSubmodule k r q).mkQ z = c := by rfl

variable (k r) in
/-- The `q`-th coordinate logarithmic de Rham cohomology module `H^q(Ω^•_log(k, r), d_log)`. -/
noncomputable abbrev logDeRhamCohomology (q : ℕ) : Type _ := ↥(logDeRhamCohomologySubmodule k r q)

/-- Cohomology class constructor `[z] ∈ H^q(Ω^•_log(k, r), d_log)` of a `d_log`-cocycle `z`. -/
noncomputable def logDeRhamCohomologyMk {q : ℕ} (z : Ωlog[k, r; q])
    (hz : logDeRhamDegreeDiff k r q z = 0) : logDeRhamCohomology k r q :=
  ⟨(logDeRhamExactSubmodule k r q).mkQ z, z, hz, rfl⟩

/-- Coercion of `logDeRhamCohomologyMk z hz` to the quotient `Ωlog[k, r; q] ⧸ B^q_log`. -/
@[simp, grind =] theorem coe_logDeRhamCohomologyMk {q : ℕ} (z : Ωlog[k, r; q])
    (hz : logDeRhamDegreeDiff k r q z = 0) :
    (logDeRhamCohomologyMk z hz : Ωlog[k, r; q] ⧸ logDeRhamExactSubmodule k r q) =
      (logDeRhamExactSubmodule k r q).mkQ z := by rfl

variable (k r) in
/-- Cup product `⌣` on coordinate logarithmic de Rham cohomology induced by `logDeRhamWedge`. -/
noncomputable def logDeRhamCupProduct (q₁ q₂ : ℕ) :
    logDeRhamCohomology k r q₁ →ₗ[k]
      logDeRhamCohomology k r q₂ →ₗ[k] logDeRhamCohomology k r (q₁ + q₂) :=
  descendCohomBilinear (logDeRhamWedge k r q₁ q₂)
    (fun _ hz₁ _ hz₂ ↦ logDeRhamWedge_mem_ker q₁ q₂ hz₁ hz₂)
    (logDeRhamWedge_exact_left q₁ q₂) (logDeRhamWedge_exact_right q₁ q₂)

/-- Evaluation of `logDeRhamCupProduct` on cocycle classes `[z₁]` and `[z₂]`. -/
@[simp, grind =] theorem logDeRhamCupProduct_mk (q₁ q₂ : ℕ)
    (z₁ : Ωlog[k, r; q₁]) (hz₁ : logDeRhamDegreeDiff k r q₁ z₁ = 0)
    (z₂ : Ωlog[k, r; q₂]) (hz₂ : logDeRhamDegreeDiff k r q₂ z₂ = 0) :
    logDeRhamCupProduct k r q₁ q₂ (logDeRhamCohomologyMk z₁ hz₁) (logDeRhamCohomologyMk z₂ hz₂) =
      logDeRhamCohomologyMk (logDeRhamWedge k r q₁ q₂ z₁ z₂)
        (logDeRhamWedge_mem_ker q₁ q₂ hz₁ hz₂) :=
  descendCohomBilinear_apply (logDeRhamWedge k r q₁ q₂)
    (fun _ h₁ _ h₂ ↦ logDeRhamWedge_mem_ker q₁ q₂ h₁ h₂)
    (logDeRhamWedge_exact_left q₁ q₂) (logDeRhamWedge_exact_right q₁ q₂) z₁ hz₁ z₂ hz₂

/-! ### Comparison with Classical Polynomial Kähler Differentials -/

variable (k r) in
/-- Canonical `k`-algebra isomorphism `MvPolynomial (Fin r) k ≃ₐ[k] k[Fin r → ℕ]`. -/
noncomputable def mvPolyAlgEquiv : MvPolynomial (Fin r) k ≃ₐ[k] Alog[k, r] :=
  AddMonoidAlgebra.domCongr k k (Finsupp.linearEquivFunOnFinite ℕ ℕ (Fin r)).toAddEquiv

/-- Action of `mvPolyAlgEquiv` on a polynomial monomial `MvPolynomial.monomial s a`. -/
@[simp, grind =] theorem mvPolyAlgEquiv_monomial (s : Fin r →₀ ℕ) (a : k) :
    mvPolyAlgEquiv k r (MvPolynomial.monomial s a) = single (s : Fin r → ℕ) a :=
  AddMonoidAlgebra.domCongr_single _ _ _

/-- Action of `(mvPolyAlgEquiv k r).symm` on a monoid-algebra generator `single m a`. -/
@[simp, grind =] theorem mvPolyAlgEquiv_symm_single (m : Fin r → ℕ) (a : k) :
    (mvPolyAlgEquiv k r).symm (single m a) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) a := by
  apply (mvPolyAlgEquiv k r).injective; rw [AlgEquiv.apply_symm_apply, mvPolyAlgEquiv_monomial]; rfl

/-- Action of `mvPolyAlgEquiv` on a polynomial indeterminate `MvPolynomial.X i`. -/
@[simp, grind =] theorem mvPolyAlgEquiv_X (i : Fin r) :
    mvPolyAlgEquiv k r (MvPolynomial.X i) = single (Pi.single i 1) 1 := by
  rw [MvPolynomial.X, mvPolyAlgEquiv_monomial]
  congr 1; ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

variable (k r) in
/-- Canonical `k`-linear embedding `Ω¹_{k[x₀, ..., x_{r-1}]/k} →ₗ[k] Ωlog[k, r]` sending
`dx_i ↦ x_i ⊗ₜ e_i`. -/
noncomputable def polyDiffToLogDeRham : Ω[MvPolynomial (Fin r) k⁄k] →ₗ[k] Ωlog[k, r] where
  toFun ω := ∑ i : Fin r,
    (mvPolyAlgEquiv k r ((KaehlerDifferential.mvPolynomialBasis k (Fin r)).repr ω i) *
      single (Pi.single i 1) 1) ⊗ₜ[k] ExteriorAlgebra.ι k (Pi.single i 1)
  map_add' _ _ := by
    simp only [map_add, Finsupp.add_apply, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c ω := by
    have hc : (c • ω : Ω[MvPolynomial (Fin r) k⁄k]) = MvPolynomial.C c • ω :=
      (IsScalarTower.algebraMap_smul (MvPolynomial (Fin r) k) c ω).symm
    have hC : mvPolyAlgEquiv k r (MvPolynomial.C c) = algebraMap k _ c :=
      (mvPolyAlgEquiv k r).commutes c
    rw [RingHom.id_apply, hc, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hC,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
      TensorProduct.smul_tmul']

/-- Explicit coordinate expansion of `polyDiffToLogDeRham k r ω`. -/
theorem polyDiffToLogDeRham_apply (ω : Ω[MvPolynomial (Fin r) k⁄k]) :
    polyDiffToLogDeRham k r ω = ∑ i : Fin r,
      (mvPolyAlgEquiv k r ((KaehlerDifferential.mvPolynomialBasis k (Fin r)).repr ω i) *
        single (Pi.single i 1) 1) ⊗ₜ[k] ExteriorAlgebra.ι k (Pi.single i 1) := by rfl

/-- `polyDiffToLogDeRham` is semilinear with respect to `mvPolyAlgEquiv`. -/
theorem polyDiffToLogDeRham_smul (f : MvPolynomial (Fin r) k) (ω : Ω[MvPolynomial (Fin r) k⁄k]) :
    polyDiffToLogDeRham k r (f • ω) =
      (mvPolyAlgEquiv k r f ⊗ₜ[k] 1) * polyDiffToLogDeRham k r ω := by
  rw [polyDiffToLogDeRham_apply, polyDiffToLogDeRham_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- `polyDiffToLogDeRham` maps the Kähler generator `D(X_i)` to `x_i ⊗ₜ e_i`. -/
@[simp, grind =] theorem polyDiffToLogDeRham_D_X (i : Fin r) :
    polyDiffToLogDeRham k r (KaehlerDifferential.D k (MvPolynomial (Fin r) k) (MvPolynomial.X i)) =
      single (Pi.single i 1) 1 ⊗ₜ[k] ExteriorAlgebra.ι k (Pi.single i 1) := by
  rw [polyDiffToLogDeRham_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne' (a := i) (b := (1 : MvPolynomial (Fin r) k)) hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The logarithmic embedding `dx_i ↦ x_i ⊗ₜ e_i` of polynomial `1`-forms is injective. -/
theorem polyDiffToLogDeRham_injective : Function.Injective (polyDiffToLogDeRham k r) := by
  intro x y hxy; rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy; set z := x - y
  apply (KaehlerDifferential.mvPolynomialBasis k (Fin r)).repr.injective; rw [map_zero]
  refine Finsupp.ext fun i ↦ ?_; rw [Finsupp.coe_zero, Pi.zero_apply]
  let c_i : ExteriorAlgebra k (Fin r → k) →ₗ[k] k :=
    Finsupp.lapply ({i} : Finset (Fin r)) ∘ₗ
      (Pi.basisFun k (Fin r)).ExteriorAlgebra.repr.toLinearMap
  have hci (j : Fin r) : c_i (ExteriorAlgebra.ι k (Pi.single j 1)) = if j = i then 1 else 0 := by
    have hj : (Pi.basisFun k (Fin r)).ExteriorAlgebra {j} =
        ExteriorAlgebra.ι k (Pi.single j 1 : Fin r → k) := by
      rw [(Pi.basisFun k (Fin r)).exteriorAlgebra_eq_prod_map_sort]; simp
    rw [← hj]; simp only [c_i, LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.repr_self,
      Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · rw [ite_eq_right (fun h ↦ hji (Finset.singleton_inj.mp h)), ite_eq_right hji]
  let proj_i := (TensorProduct.rid k Alog[k, r]).toLinearMap ∘ₗ TensorProduct.map LinearMap.id c_i
  have hproj := congrArg proj_i hxy
  rw [map_zero, polyDiffToLogDeRham_apply, map_sum, Finset.sum_eq_single i] at hproj
  · dsimp only [proj_i, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul] at hproj
    rw [hci, ite_eq_left rfl, one_smul] at hproj
    apply (mvPolyAlgEquiv k r).injective; rw [map_zero]
    let bM := AddMonoidAlgebra.basis (Fin r → ℕ) k
    apply bM.repr.injective; rw [map_zero]; ext m
    have hc := congrArg (fun a ↦ bM.repr a (m + Pi.single i 1)) hproj
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    conv_lhs at hc => rw [← bM.linearCombination_repr (mvPolyAlgEquiv k r _)]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, bM,
      AddMonoidAlgebra.basis_apply, single_mul_single, mul_one, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hc
    have hrepr (n : Fin r → ℕ) : (AddMonoidAlgebra.basis (Fin r → ℕ) k).repr
        (single (n + Pi.single i 1) 1) (m + Pi.single i 1) = if n = m then 1 else 0 := by
      rw [← AddMonoidAlgebra.basis_apply, Basis.repr_self, Finsupp.single_apply]
      simp only [add_left_inj]
    simp_rw [hrepr, mul_boole] at hc; rw [Finset.sum_ite_eq'] at hc
    simpa only [Finsupp.coe_zero, Pi.zero_apply] using
      (ite_eq_left_iff.mpr fun hm ↦ (Finsupp.notMem_support_iff.mp hm).symm).symm.trans hc
  · intro j _ hji
    dsimp only [proj_i, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    rw [hci, ite_eq_right hji, zero_smul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Compatibility of `logDeRhamDiff` with the classical polynomial exterior derivative `D`:
`polyDiffToLogDeRham (D f) = d_log (f ⊗ₜ 1)`. -/
theorem polyDiffToLogDeRham_D_eq_logDeRhamDiff (f : MvPolynomial (Fin r) k) :
    polyDiffToLogDeRham k r (KaehlerDifferential.D k (MvPolynomial (Fin r) k) f) =
      logDeRhamDiff k r (mvPolyAlgEquiv k r f ⊗ₜ[k] 1) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have ha : mvPolyAlgEquiv k r (MvPolynomial.C a) = single 0 a := by
      rw [← MvPolynomial.monomial_zero', mvPolyAlgEquiv_monomial, Finsupp.coe_zero]
    have hD0 : KaehlerDifferential.D k (MvPolynomial (Fin r) k) (MvPolynomial.C a) = 0 :=
      (KaehlerDifferential.D k (MvPolynomial (Fin r) k)).map_algebraMap a
    rw [hD0, map_zero, ha, logDeRhamDiff_single_tmul, logWeightVector_zero, map_zero, zero_mul,
      TensorProduct.tmul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, TensorProduct.add_tmul, map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, polyDiffToLogDeRham_smul, polyDiffToLogDeRham_smul,
      polyDiffToLogDeRham_D_X, hp, map_mul, mvPolyAlgEquiv_X]
    have hprod : (mvPolyAlgEquiv k r p * single (Pi.single i 1) 1) ⊗ₜ[k]
        (1 : ExteriorAlgebra k (Fin r → k)) =
        (mvPolyAlgEquiv k r p ⊗ₜ[k] 1) * (single (Pi.single i 1) 1 ⊗ₜ[k] 1) := by simp
    have hdxi : logDeRhamDiff k r (single (Pi.single i 1) 1 ⊗ₜ[k] 1) =
        single (Pi.single i 1) 1 ⊗ₜ[k] ExteriorAlgebra.ι k (Pi.single i 1) := by
      rw [logDeRhamDiff_single_tmul, mul_one]; congr 2; ext j; simp [Pi.single_apply]
    have hcomm :
        (single (Pi.single i 1) 1 ⊗ₜ[k] 1) * logDeRhamDiff k r (mvPolyAlgEquiv k r p ⊗ₜ[k] 1) =
        logDeRhamDiff k r (mvPolyAlgEquiv k r p ⊗ₜ[k] 1) * (single (Pi.single i 1) 1 ⊗ₜ[k] 1) :=
      TensorProduct.inductionOn (logDeRhamDiff k r (mvPolyAlgEquiv k r p ⊗ₜ[k] 1))
        (fun g η ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by rw [mul_add, add_mul, hx, hy]
    rw [hprod, logDeRhamDiff_mul, logExteriorParityInvolution_tmul, map_one, hdxi, hcomm, add_comm]

/-- Classical logarithmic expansion `d_log(x^m ⊗ 1) = ∑ i, m_i x^{m - ε_i} (x_i ⊗ e_i)`. -/
theorem logDeRhamDiff_single_tmul_one_eq_sum (m : Fin r → ℕ) :
    logDeRhamDiff k r (single m 1 ⊗ₜ[k] 1) =
      ∑ i : Fin r, (m i : k) •
        (single (m - (Pi.single i 1 : Fin r → ℕ)) 1 ⊗ₜ[k] (1 : ExteriorAlgebra k (Fin r → k)) *
          (single (Pi.single i 1) 1 ⊗ₜ[k] ExteriorAlgebra.ι k (Pi.single i 1))) := by
  rw [logDeRhamDiff_single_tmul, mul_one, logWeightVector, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmi : m i = 0
  · simp [hmi]
  · have hadd : m - (Pi.single i 1 : Fin r → ℕ) + Pi.single i 1 = m := by
      ext j; by_cases hji : j = i
      · subst hji; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hji]
    rw [map_smul, TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      single_mul_single, one_mul, hadd]

variable (k r) in
/-- Weight-`0` projection `single m a ⊗ₜ η ↦ if m = 0 then single 0 a ⊗ₜ η else 0`. -/
noncomputable def logWeightZeroProj : Ωlog[k, r] →ₗ[k] Ωlog[k, r] :=
  TensorProduct.map ((AddMonoidAlgebra.basis (Fin r → ℕ) k).constr k fun m ↦
    if m = 0 then single 0 1 else 0) LinearMap.id

/-- Action of `logWeightZeroProj` on a pure monomial tensor `single m a ⊗ₜ η`. -/
@[simp, grind =] theorem logWeightZeroProj_single_tmul (m : Fin r → ℕ) (a : k)
    (η : ExteriorAlgebra k (Fin r → k)) :
    logWeightZeroProj k r (single m a ⊗ₜ[k] η) = if m = 0 then single 0 a ⊗ₜ[k] η else 0 := by
  rw [logWeightZeroProj, map_constr_single_tmul]
  split_ifs
  · rw [smul_single, smul_eq_mul, mul_one]
  · simp

private lemma weight_nonempty_of_ne_zero {m : Fin r → ℕ} (hm : m ≠ 0) :
    (Finset.univ.filter fun i : Fin r ↦ m i ≠ 0).Nonempty := by
  rw [Finset.filter_nonempty_iff]; by_contra! hall
  exact hm (funext fun i ↦ hall i (Finset.mem_univ i))

/-- Minimum nonzero coordinate `i₀(m) = min {i : Fin r | m i ≠ 0}` for `m ≠ 0`. -/
def logFirstActiveIndex (m : Fin r → ℕ) (hm : m ≠ 0) : Fin r :=
  (Finset.univ.filter fun i : Fin r ↦ m i ≠ 0).min' (weight_nonempty_of_ne_zero hm)

/-- The coordinate `m (logFirstActiveIndex m hm)` is nonzero. -/
theorem logFirstActiveIndex_ne_zero (m : Fin r → ℕ) (hm : m ≠ 0) :
    m (logFirstActiveIndex m hm) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (weight_nonempty_of_ne_zero hm))).2

/-- Every coordinate strictly preceding `logFirstActiveIndex m hm` vanishes. -/
theorem eq_zero_of_lt_logFirstActiveIndex {m : Fin r → ℕ} (hm : m ≠ 0) {i : Fin r}
    (hi : i < logFirstActiveIndex m hm) : m i = 0 := by
  by_contra hmi
  exact not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩))
end LogDeRham

end AddMonoidAlgebra
end
