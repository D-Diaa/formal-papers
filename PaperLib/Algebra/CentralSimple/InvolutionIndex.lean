module

public import PaperLib.Algebra.CentralSimple.Involution
public import PaperLib.Algebra.CentralSimple.PrimePrimary
public import PaperLib.Algebra.CentralSimple.ReducedTrace
public import PaperLib.FieldTheory.Galois.PSpecialClosure

import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Involution Indexes, Adjoint Diagonal Hermitian Involutions, Twists, and Multiquaternion Algebras

Reusable theory for central simple algebras with involution:
1. `star`-isotropic right ideals, involution index, and `p`-index (`IsStarIsotropicRightIdeal`,
   `involutionIndex`, `involutionPIndex`), bound `2 * reducedDim K Aᵐᵒᵖ I ≤ deg K A`, `p`-closed
   collapse, and `p`-primary divisibility.
2. Adjoint diagonal Hermitian involutions on `Matrix (Fin k) (Fin k) D`
   (`PaperLib.Matrix.hermitianDiagStar`), preservation of orthogonal/symplectic/unitary kinds,
   and the anisotropy bridge.
3. Twisted involutions `τ^(u)(x) = u⁻¹ * star x * u` (`twistedStar`), Petersson's inner-conjugation
   `⋆`-isomorphism (`twistedStarConjStarAlgEquiv`), and skew-unit parity flips.
4. Unconditional Hahn-series multiquaternion division algebras of every `2`-power degree `2 ^ s` in
   characteristic `0` with orthogonal, symplectic (`1 ≤ s`), and unitary involutions.

## Main declarations

* `PaperLib.Algebra.IsStarIsotropicRightIdeal`, `PaperLib.Algebra.involutionIndex`,
  `PaperLib.Algebra.involutionPIndex`,
  `PaperLib.Algebra.two_mul_reducedDim_le_deg_of_isStarIsotropicRightIdeal`,
  `PaperLib.Algebra.involutionPIndex_eq_involutionIndex_of_isPClosed`,
  `PaperLib.Algebra.pow_padicValNat_index_dvd_of_mem_involutionPIndex`
* `PaperLib.Matrix.hermitianDiagStar`, `PaperLib.Matrix.hermitianDiagStarRing`,
  `PaperLib.Algebra.involutionIndex_matrix_hermitianDiag_eq_zero_of_anisotropic`,
  `PaperLib.Algebra.isOrthogonalInvolution_matrix_hermitianDiag_iff`,
  `PaperLib.Algebra.isSymplecticInvolution_matrix_hermitianDiag_iff`
* `PaperLib.Algebra.twistedStar`, `PaperLib.Algebra.twistedStarRing`,
  `PaperLib.Algebra.twistedStarConjStarAlgEquiv`,
  `PaperLib.Algebra.isOrthogonalInvolution_twistedStar_of_skew`,
  `PaperLib.Algebra.isSymplecticInvolution_twistedStar_of_skew`
* `PaperLib.Algebra.exists_divisionRing_deg_two_mul_of_divisionRing`,
  `PaperLib.Algebra.exists_divisionRing_deg_two_pow_orthogonal`,
  `PaperLib.Algebra.exists_divisionRing_deg_two_pow_symplectic`,
  `PaperLib.Algebra.exists_divisionRing_deg_two_pow_unitary`,
  `PaperLib.Algebra.exists_divisionRing_deg_two_pow`
-/

public section

open scoped TensorProduct Matrix _root_.Quaternion

universe u

/-! ### 1. `star`-isotropic right ideals, `involutionIndex`, and `involutionPIndex` -/

namespace PaperLib.Algebra

open TauCeti TauCeti.Algebra

section IsotropicRightIdeals

/-- A right ideal `I : Submodule Aᵐᵒᵖ A` of a ring with involution is **`star`-isotropic** if
`star x * y = 0` for all `x, y ∈ I`. -/
def IsStarIsotropicRightIdeal {A : Type*} [Semiring A] [Star A] (I : Submodule Aᵐᵒᵖ A) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, star x * y = 0

/-- Definitional unfolding of `PaperLib.Algebra.IsStarIsotropicRightIdeal`. -/
theorem isStarIsotropicRightIdeal_def {A : Type*} [Semiring A] [Star A] (I : Submodule Aᵐᵒᵖ A) :
    IsStarIsotropicRightIdeal I = (∀ x ∈ I, ∀ y ∈ I, star x * y = 0) := (rfl)

/-- Elementwise characterization of `PaperLib.Algebra.IsStarIsotropicRightIdeal`. -/
@[grind =]
theorem isStarIsotropicRightIdeal_iff {A : Type*} [Semiring A] [Star A] {I : Submodule Aᵐᵒᵖ A} :
    IsStarIsotropicRightIdeal I ↔ ∀ x ∈ I, ∀ y ∈ I, star x * y = 0 := Iff.rfl

/-- The zero right ideal `⊥` is always `star`-isotropic. -/
theorem isStarIsotropicRightIdeal_bot {A : Type*} [Semiring A] [StarAddMonoid A] :
    IsStarIsotropicRightIdeal (⊥ : Submodule Aᵐᵒᵖ A) := fun _ hx _ _ ↦ by
  rw [(Submodule.mem_bot _).mp hx, star_zero, zero_mul]

/-- Any right ideal contained in a `star`-isotropic right ideal is `star`-isotropic. -/
theorem isStarIsotropicRightIdeal_of_le {A : Type*} [Semiring A] [Star A]
    {I J : Submodule Aᵐᵒᵖ A} (hIJ : I ≤ J) (hJ : IsStarIsotropicRightIdeal J) :
    IsStarIsotropicRightIdeal I := fun x hx y hy ↦ hJ x (hIJ hx) y (hIJ hy)

/-- In a ring with involution and no zero divisors (in particular, in any division ring), the only
`star`-isotropic right ideal is `⊥`. -/
theorem isStarIsotropicRightIdeal_iff_eq_bot {A : Type*} [Semiring A] [NoZeroDivisors A]
    [StarAddMonoid A] {I : Submodule Aᵐᵒᵖ A} :
    IsStarIsotropicRightIdeal I ↔ I = ⊥ :=
  ⟨fun hI ↦ eq_bot_iff.mpr fun x hx ↦
      (Submodule.mem_bot _).mpr ((mul_eq_zero.mp (hI x hx x hx)).elim star_eq_zero.mp id),
    fun h ↦ h ▸ isStarIsotropicRightIdeal_bot⟩

private lemma exists_algebraMap_eq_star (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [StarRing A] (c : K) :
    ∃ c' : K, algebraMap K A c' = star (algebraMap K A c) := by
  have hc : star (algebraMap K A c) ∈ Subalgebra.center K A :=
    Subalgebra.mem_center_iff.mpr fun a ↦ by
      rw [← star_star a, ← star_mul, _root_.Algebra.commutes, star_mul, star_star]
  rwa [Algebra.IsCentral.center_eq_bot, _root_.Algebra.mem_bot] at hc

private noncomputable def centerStarAut (K A : Type*) [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] [Algebra.IsCentral K A] [StarRing A] : K ≃+* K := by
  choose θ hθ using exists_algebraMap_eq_star K A
  have hinj : Function.Injective (algebraMap K A) := RingHom.injective _
  have hinv (c : K) : θ (θ c) = c := hinj <| by rw [hθ, hθ, star_star]
  exact ⟨⟨θ, θ, hinv, hinv⟩,
    fun a b ↦ hinj <| by
      rw [hθ, map_mul, map_mul, star_mul, ← hθ b, ← hθ a, ← map_mul, mul_comm (θ b), map_mul],
    fun a b ↦ hinj <| by rw [hθ, map_add, map_add, star_add, hθ, hθ]⟩

private theorem star_smul_eq_centerStarAut (K A : Type*) [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] [Algebra.IsCentral K A] [StarRing A] (c : K) (a : A) :
    star (c • a) = centerStarAut K A c • star a := by
  have hθ : algebraMap K A (centerStarAut K A c) = star (algebraMap K A c) :=
    Classical.choose_spec (exists_algebraMap_eq_star K A c)
  rw [_root_.Algebra.smul_def, star_mul, ← hθ, ← _root_.Algebra.commutes, _root_.Algebra.smul_def]

private theorem finrank_eq_of_semilinearEquiv.{v} {K₁ K₂ : Type*} {M₁ M₂ : Type v}
    [Field K₁] [Field K₂] {σ : K₁ ≃+* K₂} [AddCommGroup M₁] [Module K₁ M₁]
    [AddCommGroup M₂] [Module K₂ M₂] (f : M₁ ≃+ M₂) (hsmul : ∀ c x, f (c • x) = σ c • f x) :
    Module.finrank K₁ M₁ = Module.finrank K₂ M₂ := by
  let b := Module.Basis.ofVectorSpace K₁ M₁
  have hli : LinearIndependent K₂ (f ∘ b) := linearIndependent_iff'.mpr fun s g hg i hi ↦ by
    have hsum : f (∑ j ∈ s, σ.symm (g j) • b j) = 0 := by
      rw [map_sum]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
      rw [hsmul, σ.apply_symm_apply]; rfl
    exact σ.symm.injective <| (linearIndependent_iff'.mp b.linearIndependent s
      (fun j ↦ σ.symm (g j)) (f.injective (hsum.trans (map_zero f).symm)) i hi).trans
      (map_zero σ.symm).symm
  have hspan : ⊤ ≤ Submodule.span K₂ (Set.range (f ∘ b)) := fun y _ ↦ by
    have hx : ∑ i ∈ (b.repr (f.symm y)).support, b.repr (f.symm y) i • b i = f.symm y := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr (f.symm y)
    have hy : y = ∑ i ∈ (b.repr (f.symm y)).support, σ (b.repr (f.symm y) i) • f (b i) := by
      conv_lhs => rw [← f.apply_symm_apply y, ← hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hsmul _ _
    exact hy ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank, Module.finrank, b.mk_eq_rank''.symm,
    (Module.Basis.mk hli hspan).mk_eq_rank''.symm]

/-- **Characteristic-free dimension bound for `star`-isotropic right ideals**: for any
finite-dimensional central simple `K`-algebra `A` with arbitrary ring involution `[StarRing A]`
(of the first or second kind, in any characteristic), every `star`-isotropic right ideal `I`
satisfies `2 * reducedDim K Aᵐᵒᵖ I ≤ deg K A`. -/
theorem two_mul_reducedDim_le_deg_of_isStarIsotropicRightIdeal (K A : Type*) [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] [StarRing A]
    {I : Submodule Aᵐᵒᵖ A} (hI : IsStarIsotropicRightIdeal I) :
    2 * reducedDim K Aᵐᵒᵖ I ≤ deg K A := by
  let θ : K ≃+* K := centerStarAut K A
  have hθ (c : K) (a : A) : star (c • a) = θ c • star a := star_smul_eq_centerStarAut K A c a
  let L : Submodule K A :=
    { carrier := {y : A | star y ∈ I}
      add_mem' := fun ha hb ↦ by change star (_ + _) ∈ I; rw [star_add]; exact I.add_mem ha hb
      zero_mem' := by change star (0 : A) ∈ I; rw [star_zero]; exact I.zero_mem
      smul_mem' := fun c _ ha ↦ by
        change star (c • _) ∈ I; rw [hθ]; exact (I.restrictScalars K).smul_mem (θ c) ha }
  let eIL : I ≃+ L :=
    ⟨⟨fun x ↦ ⟨star x.1, by change star (star x.1) ∈ I; rw [star_star]; exact x.2⟩,
      fun y ↦ ⟨star y.1, y.2⟩, fun x ↦ Subtype.ext (star_star x.1),
      fun y ↦ Subtype.ext (star_star y.1)⟩, fun x y ↦ Subtype.ext (star_add x.1 y.1)⟩
  have hfinL : Module.finrank K L = Module.finrank K I :=
    (finrank_eq_of_semilinearEquiv (σ := θ) eIL fun c x ↦ Subtype.ext (hθ c x.1)).symm
  let φ : A →ₗ[K] Module.Dual K L :=
    L.subtype.dualMap.comp (reducedTraceDualEquiv K A).toLinearMap
  have hφ_surj : Function.Surjective φ := (LinearMap.dualMap_surjective_iff.mpr
    L.injective_subtype).comp (reducedTraceDualEquiv K A).surjective
  have hI_le_ker : I.restrictScalars K ≤ LinearMap.ker φ := fun a ha ↦ LinearMap.mem_ker.mpr <| by
    ext y; simp only [φ, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype, reducedTraceDualEquiv_apply_apply, LinearMap.zero_apply]
    rw [reducedTrace_mul_comm, ← star_star y.1, hI (star y.1) y.2 a ha, map_zero]
  have hker : Module.finrank K I ≤ Module.finrank K (LinearMap.ker φ) :=
    Submodule.finrank_mono hI_le_ker
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq, hfinL,
    ← deg_sq K A] at hrk
  have h2fin : 2 * Module.finrank K I ≤ deg K A ^ 2 := by omega
  rw [← deg_mul_reducedDim K Aᵐᵒᵖ I, deg_mulOpposite, sq] at h2fin
  exact Nat.le_of_mul_le_mul_left (by linarith) (deg_pos K A)

/-- The **involution index** $\mathrm{ind}(A, \sigma)$ of a central simple `K`-algebra with
involution `[StarRing A]`: the set of reduced dimensions of all `star`-isotropic right ideals of
`A`. -/
def involutionIndex (K A : Type*) [Field K] [Ring A] [Algebra K A] [StarRing A] : Set ℕ :=
  {r | ∃ I : Submodule Aᵐᵒᵖ A, IsStarIsotropicRightIdeal I ∧ reducedDim K Aᵐᵒᵖ I = r}

/-- Definitional unfolding of `PaperLib.Algebra.involutionIndex`. -/
theorem involutionIndex_def (K A : Type*) [Field K] [Ring A] [Algebra K A] [StarRing A] :
    involutionIndex K A =
      {r | ∃ I : Submodule Aᵐᵒᵖ A, IsStarIsotropicRightIdeal I ∧ reducedDim K Aᵐᵒᵖ I = r} := (rfl)

/-- Membership characterization of `PaperLib.Algebra.involutionIndex`. -/
@[grind =]
theorem mem_involutionIndex_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] [StarRing A]
    {r : ℕ} :
    r ∈ involutionIndex K A ↔
      ∃ I : Submodule Aᵐᵒᵖ A, IsStarIsotropicRightIdeal I ∧ reducedDim K Aᵐᵒᵖ I = r := Iff.rfl

/-- `0` always belongs to `involutionIndex K A` (realized by `⊥`). -/
theorem zero_mem_involutionIndex (K A : Type*) [Field K] [Ring A] [Algebra K A] [StarRing A] :
    0 ∈ involutionIndex K A :=
  ⟨⊥, isStarIsotropicRightIdeal_bot, reducedDim_of_subsingleton K Aᵐᵒᵖ _⟩

/-- Every element of `involutionIndex K A` is divisible by the Schur index `index K A`. -/
theorem index_dvd_of_mem_involutionIndex {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] [StarRing A]
    {r : ℕ} (hr : r ∈ involutionIndex K A) : index K A ∣ r := by
  obtain ⟨I, -, rfl⟩ := hr
  rw [← PaperLib.Algebra.index_mulOpposite K A]
  exact index_dvd_reducedDim K Aᵐᵒᵖ I

/-- Every element `r ∈ involutionIndex K A` satisfies `2 * r ≤ deg K A`. -/
theorem two_mul_le_deg_of_mem_involutionIndex {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] [StarRing A]
    {r : ℕ} (hr : r ∈ involutionIndex K A) : 2 * r ≤ deg K A := by
  obtain ⟨I, hI, rfl⟩ := hr; exact two_mul_reducedDim_le_deg_of_isStarIsotropicRightIdeal K A hI

/-- When `A` has no zero divisors (in particular, when `A` is a division ring),
`involutionIndex K A = {0}`. -/
theorem involutionIndex_eq_singleton_zero_of_noZeroDivisors (K A : Type*) [Field K] [Ring A]
    [NoZeroDivisors A] [Algebra K A] [StarRing A] : involutionIndex K A = {0} := by
  ext r; simp only [mem_involutionIndex_iff, isStarIsotropicRightIdeal_iff_eq_bot,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, rfl, hr⟩ ↦ hr ▸ reducedDim_of_subsingleton K Aᵐᵒᵖ _,
    fun h ↦ h ▸ ⟨⊥, rfl, reducedDim_of_subsingleton K Aᵐᵒᵖ _⟩⟩

private theorem involutionIndex_subset_of_starAlgEquiv {K X Y : Type*} [Field K] [Ring X]
    [Algebra K X] [StarRing X] [Ring Y] [Algebra K Y] [StarRing Y] (f : X ≃⋆ₐ[K] Y) :
    involutionIndex K X ⊆ involutionIndex K Y := by
  rintro r ⟨I, hI, rfl⟩
  let J : Submodule Yᵐᵒᵖ Y :=
    { carrier := {y | f.symm y ∈ I}
      add_mem' := fun ha hb ↦ by change f.symm (_ + _) ∈ I; rw [map_add]; exact I.add_mem ha hb
      zero_mem' := by change f.symm 0 ∈ I; rw [map_zero]; exact I.zero_mem
      smul_mem' := fun b _ hy ↦ by
        change f.symm (_ * b.unop) ∈ I; rw [map_mul]
        exact I.smul_mem (MulOpposite.op (f.symm b.unop)) hy }
  refine ⟨J, fun x hx y hy ↦ f.symm.toEquiv.injective ?_, ?_⟩
  · change f.symm (star x * y) = f.symm 0; rw [map_zero, map_mul, map_star]; exact hI _ hx _ hy
  · let φ : I ≃ₗ[K] J :=
      { toFun := fun x ↦ ⟨f x.1, by change f.symm (f x.1) ∈ I; simp [x.2]⟩
        invFun := fun y ↦ ⟨f.symm y.1, y.2⟩, left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply _)
        right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _)
        map_smul' := fun c x ↦ Subtype.ext (f.toAlgEquiv.toLinearEquiv.map_smul c x.1) }
    rw [reducedDim_def, reducedDim_def, deg_mulOpposite, deg_mulOpposite,
      deg_eq_of_algEquiv f.toAlgEquiv, φ.finrank_eq]

/-- `involutionIndex` is invariant under `⋆`-algebra isomorphisms `A ≃⋆ₐ[K] B`. -/
theorem involutionIndex_congr {K A B : Type*} [Field K] [Ring A] [Algebra K A] [StarRing A]
    [Ring B] [Algebra K B] [StarRing B] (e : A ≃⋆ₐ[K] B) :
    involutionIndex K A = involutionIndex K B :=
  Set.Subset.antisymm (involutionIndex_subset_of_starAlgEquiv e)
    (involutionIndex_subset_of_starAlgEquiv e.symm)

end IsotropicRightIdeals

section InvolutionPIndex
attribute [local instance] starRingOfComm
local instance instTrivialStarInvolutionPIndex {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- Scalar extension along any field extension `E / K` enlarges (weakly) the involution index:
`involutionIndex K A ⊆ involutionIndex E (E ⊗[K] A)`. -/
theorem involutionIndex_subset_baseChange (K E A : Type*) [Field K] [Field E] [Algebra K E]
    [Ring A] [Algebra K A] [StarRing A] [StarModule K A] :
    let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
    involutionIndex K A ⊆ involutionIndex E (E ⊗[K] A) := by
  intro hSR r hr; let _ : StarRing (E ⊗[K] A) := hSR; obtain ⟨I, hI, rfl⟩ := hr
  let f : E ⊗[K] I.restrictScalars K →ₗ[E] E ⊗[K] A :=
    LinearMap.baseChange E (I.restrictScalars K).subtype
  have hf_inj : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap _
    (I.restrictScalars K).injective_subtype
  let J : Submodule (E ⊗[K] A)ᵐᵒᵖ (E ⊗[K] A) :=
    { carrier := Set.range f, zero_mem' := ⟨0, map_zero f⟩
      add_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [map_add, hu, hv]⟩
      smul_mem' := fun b _ hx ↦ by
        rcases hx with ⟨u, rfl⟩; change f u * b.unop ∈ Set.range f
        induction b.unop using TensorProduct.inductionOn with
        | tmul e a =>
          induction u using TensorProduct.inductionOn with
          | tmul e' y =>
            exact ⟨(e' * e) ⊗ₜ[K] ⟨y.1 * a, I.smul_mem (MulOpposite.op a) y.2⟩,
              (Algebra.TensorProduct.tmul_mul_tmul e' e y.1 a).symm⟩
          | add _ _ hu₁ hu₂ =>
            rcases hu₁ with ⟨v₁, hv₁⟩; rcases hu₂ with ⟨v₂, hv₂⟩
            exact ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂, map_add, add_mul]⟩
        | add _ _ hb₁ hb₂ =>
          rcases hb₁ with ⟨v₁, hv₁⟩; rcases hb₂ with ⟨v₂, hv₂⟩
          exact ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂, mul_add]⟩ }
  refine ⟨J, fun _ hx _ hy ↦ ?_, ?_⟩
  · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul e₁ a₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul e₂ a₂ =>
        change star (e₁ ⊗ₜ[K] a₁.1) * (e₂ ⊗ₜ[K] a₂.1) = 0
        rw [baseChangeStarRing_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          hI a₁.1 a₁.2 a₂.1 a₂.2, TensorProduct.tmul_zero]
      | add _ _ hv₁ hv₂ => rw [map_add, mul_add, hv₁, hv₂, add_zero]
    | add _ _ hu₁ hu₂ => rw [map_add, star_add, add_mul, hu₁, hu₂, add_zero]
  · let eJ : E ⊗[K] I.restrictScalars K ≃ₗ[E] J :=
      (LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ rfl)
    let eI : I.restrictScalars K ≃ₗ[K] I :=
      ⟨⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun x ↦ ⟨x.1, x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [reducedDim_def, reducedDim_def, deg_mulOpposite, deg_mulOpposite, deg_baseChange,
      ← eJ.finrank_eq, Module.finrank_baseChange, eI.finrank_eq]

/-- The **$p$-index** $\mathrm{ind}_p(A, \sigma)$ of a central simple `K`-algebra with first-kind
involution: the union of $\mathrm{ind}(E \otimes_K A, \sigma_E)$ over all finite field extensions
$E / K$ (in the same universe) of degree not divisible by $p$. -/
def involutionPIndex (p : ℕ) (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A]
    [StarModule K A] : Set ℕ :=
  {r | ∃ (E : Type u) (_ : Field E) (_ : Algebra K E),
    FiniteDimensional K E ∧ ¬ p ∣ Module.finrank K E ∧
    let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
    r ∈ involutionIndex E (E ⊗[K] A)}

/-- Definitional unfolding of `PaperLib.Algebra.involutionPIndex`. -/
theorem involutionPIndex_def (p : ℕ) (K A : Type u) [Field K] [Ring A] [Algebra K A] [StarRing A]
    [StarModule K A] :
    involutionPIndex p K A =
      {r | ∃ (E : Type u) (_ : Field E) (_ : Algebra K E),
        FiniteDimensional K E ∧ ¬ p ∣ Module.finrank K E ∧
        let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
        r ∈ involutionIndex E (E ⊗[K] A)} := (rfl)

/-- Membership characterization of `PaperLib.Algebra.involutionPIndex`. -/
@[grind =]
theorem mem_involutionPIndex_iff {p : ℕ} {K A : Type u} [Field K] [Ring A] [Algebra K A]
    [StarRing A] [StarModule K A] {r : ℕ} :
    r ∈ involutionPIndex p K A ↔
      ∃ (E : Type u) (_ : Field E) (_ : Algebra K E),
        FiniteDimensional K E ∧ ¬ p ∣ Module.finrank K E ∧
        let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
        r ∈ involutionIndex E (E ⊗[K] A) := Iff.rfl

/-- For `p ≠ 1`, `involutionIndex K A ⊆ involutionPIndex p K A`. -/
theorem involutionIndex_subset_involutionPIndex {p : ℕ} (hp : p ≠ 1) (K A : Type u) [Field K]
    [Ring A] [Algebra K A] [StarRing A] [StarModule K A] :
    involutionIndex K A ⊆ involutionPIndex p K A := fun _ hr ↦
  ⟨K, inferInstance, inferInstance, inferInstance,
    by rw [Module.finrank_self]; exact fun h ↦ hp (Nat.dvd_one.mp h),
    involutionIndex_subset_baseChange K K A hr⟩

/-- For `p ≠ 1`, `0` belongs to `involutionPIndex p K A`. -/
theorem zero_mem_involutionPIndex {p : ℕ} (hp : p ≠ 1) (K A : Type u) [Field K] [Ring A]
    [Algebra K A] [StarRing A] [StarModule K A] : 0 ∈ involutionPIndex p K A :=
  involutionIndex_subset_involutionPIndex hp K A (zero_mem_involutionIndex K A)

/-- Over a `p`-closed field `K` (`p` prime), the `p`-index coincides with the involution index:
`involutionPIndex p K A = involutionIndex K A`. -/
theorem involutionPIndex_eq_involutionIndex_of_isPClosed {p : ℕ} (hp : p.Prime)
    {K A : Type u} [Field K] (hK : Field.IsPClosed p K) [Ring A] [Algebra K A]
    [StarRing A] [StarModule K A] : involutionPIndex p K A = involutionIndex K A := by
  refine Set.Subset.antisymm ?_ (involutionIndex_subset_involutionPIndex hp.ne_one K A)
  rintro r ⟨E, _, _, _, hnd, hrE⟩; let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
  obtain ⟨k, hk⟩ := hK.exists_finrank_eq_pow E
  have hk0 : k = 0 := by by_contra hk_ne; exact hnd (hk ▸ dvd_pow_self p hk_ne)
  rw [hk0, pow_zero] at hk
  let eKE : K ≃ₐ[K] E := AlgEquiv.ofBijective (_root_.Algebra.ofId K E)
    (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hk)
  let φ : A ≃+* E ⊗[K] A := ((Algebra.TensorProduct.lid K A).symm.trans
    (Algebra.TensorProduct.congr eKE (AlgEquiv.refl (R := K) (A₁ := A)))).toRingEquiv
  have hφ_apply (a : A) : φ a = (1 : E) ⊗ₜ[K] a := by
    change Algebra.TensorProduct.congr eKE AlgEquiv.refl ((1 : K) ⊗ₜ[K] a) = _; simp
  have hφ_star (a : A) : φ (star a) = star (φ a) := by
    rw [hφ_apply, hφ_apply, baseChangeStarRing_tmul]
  have hφ_smul (c : K) (a : A) : φ (c • a) = eKE c • φ a := by
    rw [hφ_apply, hφ_apply, ← TensorProduct.smul_tmul, _root_.Algebra.smul_def, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
  obtain ⟨J, hJ, rfl⟩ := hrE
  let I : Submodule Aᵐᵒᵖ A :=
    { carrier := {a | φ a ∈ J}
      add_mem' := fun ha hb ↦ by change φ (_ + _) ∈ J; rw [map_add]; exact J.add_mem ha hb
      zero_mem' := by change φ 0 ∈ J; rw [map_zero]; exact J.zero_mem
      smul_mem' := fun b _ ha ↦ by
        change φ (_ * b.unop) ∈ J; rw [map_mul]; exact J.smul_mem (MulOpposite.op (φ b.unop)) ha }
  refine ⟨I, fun x hx y hy ↦ φ.injective ?_, ?_⟩
  · rw [map_zero, map_mul, hφ_star]; exact hJ _ hx _ hy
  · let eIJ : I ≃+ J :=
      ⟨⟨fun x ↦ ⟨φ x.1, x.2⟩, fun y ↦ ⟨φ.symm y.1, by change φ (φ.symm y.1) ∈ J; simp [y.2]⟩,
        fun _ ↦ Subtype.ext (φ.symm_apply_apply _), fun _ ↦ Subtype.ext (φ.apply_symm_apply _)⟩,
        fun _ _ ↦ Subtype.ext (map_add φ _ _)⟩
    rw [reducedDim_def, reducedDim_def, deg_mulOpposite, deg_mulOpposite, deg_baseChange,
      finrank_eq_of_semilinearEquiv (σ := eKE.toRingEquiv) eIJ fun c x ↦
        Subtype.ext (hφ_smul c x.1)]

/-- Every element of `involutionPIndex p K A` is divisible by `p ^ padicValNat p (index K A)`. -/
theorem pow_padicValNat_index_dvd_of_mem_involutionPIndex {p : ℕ} (hp : p.Prime)
    {K A : Type u} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] [StarRing A] [StarModule K A]
    {r : ℕ} (hr : r ∈ involutionPIndex p K A) : p ^ padicValNat p (index K A) ∣ r := by
  have _ : Fact p.Prime := ⟨hp⟩; obtain ⟨E, _, _, _, hnd, hrE⟩ := hr
  let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
  rw [← padicValNat_index_baseChange_of_not_dvd E hnd, Nat.padicValNat_def]
  exact dvd_trans (pow_multiplicity_dvd p _) (index_dvd_of_mem_involutionIndex hrE)

/-- Every element `r ∈ involutionPIndex p K A` satisfies `2 * r ≤ deg K A`. -/
theorem two_mul_le_deg_of_mem_involutionPIndex {p : ℕ} {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [StarRing A] [StarModule K A] {r : ℕ} (hr : r ∈ involutionPIndex p K A) :
    2 * r ≤ deg K A := by
  obtain ⟨E, _, _, -, -, hrE⟩ := hr; let _ : StarRing (E ⊗[K] A) := baseChangeStarRing K E A
  simpa only [deg_baseChange] using two_mul_le_deg_of_mem_involutionIndex hrE

/-- Active `[Nontrivial]` witness: Hamilton's real quaternions `ℍ[ℝ]` have trivial involution index
and `2`-index `{0}`. -/
theorem involutionIndex_and_pIndex_real_quaternion :
    involutionIndex ℝ ℍ[ℝ] = {0} ∧ involutionPIndex 2 ℝ ℍ[ℝ] = {0} := by
  have h1 := involutionIndex_eq_singleton_zero_of_noZeroDivisors ℝ ℍ[ℝ]
  exact ⟨h1, by rw [involutionPIndex_eq_involutionIndex_of_isPClosed Nat.prime_two
    Real.isPClosed_two, h1]⟩

end InvolutionPIndex

/-! ### 2. Adjoint diagonal Hermitian involutions on `Matrix (Fin k) (Fin k) D` -/

/-- If a unit `u : Rˣ` is `star`-symmetric (`star u = u`), then so is `u⁻¹`. -/
theorem star_inv_unit_eq_of_star_eq {R : Type*} [Ring R] [StarRing R] {u : Rˣ}
    (hu : star (u : R) = (u : R)) : star ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) := by
  have h1 : (u : R) * star ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← hu, ← star_mul, Units.inv_mul, star_one]
  rw [← one_mul (star ((u⁻¹ : Rˣ) : R)), ← Units.inv_mul u, mul_assoc, h1, mul_one]

/-- If a unit `u : Rˣ` is `star`-skew-symmetric (`star u = -u`), then so is `u⁻¹`. -/
theorem star_inv_unit_eq_of_star_eq_neg {R : Type*} [Ring R] [StarRing R] {u : Rˣ}
    (hu : star (u : R) = -(u : R)) : star ((u⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := by
  have h1 : (u : R) * star ((u⁻¹ : Rˣ) : R) = -1 := by
    have h2 := congrArg star u.inv_mul; rw [star_mul, star_one, hu, neg_mul] at h2
    exact neg_eq_iff_eq_neg.mp h2
  rw [← one_mul (star ((u⁻¹ : Rˣ) : R)), ← Units.inv_mul u, mul_assoc, h1, mul_neg_one]

end PaperLib.Algebra

namespace PaperLib.Matrix

section HermitianDiagDefs

variable {k : ℕ} {D : Type*} [Ring D] [StarRing D]

/-- The **adjoint involution of a diagonal Hermitian form** $\mathrm{diag}(h_0, \dots, h_{k-1})$
on `Matrix (Fin k) (Fin k) D`: `(hermitianDiagStar h X) i j = (h i)⁻¹ * star (X j i) * h j`. -/
def hermitianDiagStar (h : Fin k → Dˣ) (X : _root_.Matrix (Fin k) (Fin k) D) :
    _root_.Matrix (Fin k) (Fin k) D :=
  _root_.Matrix.of fun i j ↦ ((h i)⁻¹ : Dˣ) * star (X j i) * (h j : D)

/-- Definitional formula for `PaperLib.Matrix.hermitianDiagStar`. -/
theorem hermitianDiagStar_def (h : Fin k → Dˣ) (X : _root_.Matrix (Fin k) (Fin k) D) :
    hermitianDiagStar h X =
      _root_.Matrix.of fun i j ↦ ((h i)⁻¹ : Dˣ) * star (X j i) * (h j : D) := (rfl)

/-- Entrywise evaluation of `PaperLib.Matrix.hermitianDiagStar`. -/
@[simp, grind =]
theorem hermitianDiagStar_apply (h : Fin k → Dˣ) (X : _root_.Matrix (Fin k) (Fin k) D)
    (i j : Fin k) :
    hermitianDiagStar h X i j = ((h i)⁻¹ : Dˣ) * star (X j i) * (h j : D) := (rfl)

/-- Additivity of `PaperLib.Matrix.hermitianDiagStar`. -/
theorem hermitianDiagStar_add (h : Fin k → Dˣ) (X Y : _root_.Matrix (Fin k) (Fin k) D) :
    hermitianDiagStar h (X + Y) = hermitianDiagStar h X + hermitianDiagStar h Y := by
  ext i j; simp [star_add, mul_add, add_mul]

/-- Anti-multiplicativity of `PaperLib.Matrix.hermitianDiagStar`. -/
theorem hermitianDiagStar_mul (h : Fin k → Dˣ) (X Y : _root_.Matrix (Fin k) (Fin k) D) :
    hermitianDiagStar h (X * Y) = hermitianDiagStar h Y * hermitianDiagStar h X := by
  ext i j
  simp only [hermitianDiagStar_apply, _root_.Matrix.mul_apply, star_sum, star_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by simp only [mul_assoc, Units.mul_inv_cancel_left]

/-- Involutivity of `PaperLib.Matrix.hermitianDiagStar` when each `h i` is `star`-symmetric. -/
theorem hermitianDiagStar_hermitianDiagStar (h : Fin k → Dˣ)
    (hh : ∀ i, star (h i : D) = (h i : D)) (X : _root_.Matrix (Fin k) (Fin k) D) :
    hermitianDiagStar h (hermitianDiagStar h X) = X := by
  ext i j
  simp [hermitianDiagStar_apply, star_mul, star_star, hh i,
    PaperLib.Algebra.star_inv_unit_eq_of_star_eq (hh j), mul_assoc]

/-- The `StarRing` structure on `Matrix (Fin k) (Fin k) D` induced by a `star`-symmetric diagonal
Hermitian form `h : Fin k → Dˣ`. -/
@[instance_reducible]
def hermitianDiagStarRing (h : Fin k → Dˣ) (hh : ∀ i, star (h i : D) = (h i : D)) :
    StarRing (_root_.Matrix (Fin k) (Fin k) D) where
  star := hermitianDiagStar h
  star_involutive := hermitianDiagStar_hermitianDiagStar h hh
  star_mul := hermitianDiagStar_mul h
  star_add := hermitianDiagStar_add h

/-- Evaluation formula for `PaperLib.Matrix.hermitianDiagStarRing`. -/
theorem hermitianDiagStarRing_star (h : Fin k → Dˣ) (hh : ∀ i, star (h i : D) = (h i : D))
    (X : _root_.Matrix (Fin k) (Fin k) D) :
    @Star.star _ (hermitianDiagStarRing h hh).toStar X = hermitianDiagStar h X := (rfl)

end HermitianDiagDefs
section HermitianDiagKinds
attribute [local instance 2000] StarRing.toStarAddMonoid StarAddMonoid.toInvolutiveStar
  InvolutiveStar.toStar
attribute [local instance] starRingOfComm
local instance instTrivialStarHermitianDiagKinds {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- `PaperLib.Matrix.hermitianDiagStarRing` preserves first-kind `K`-linearity (`StarModule K`). -/
theorem hermitianDiagStarModule {K D : Type*} [CommSemiring K] [Ring D] [Algebra K D]
    [StarRing D] [StarModule K D] {k : ℕ} (h : Fin k → Dˣ)
    (hh : ∀ i, star (h i : D) = (h i : D)) :
    let _ : StarRing (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarRing h hh
    StarModule K (_root_.Matrix (Fin k) (Fin k) D) := by
  intro _; refine ⟨fun c X ↦ ?_⟩; ext i j
  change ((h i)⁻¹ : Dˣ) * star (c • X j i) * (h j : D) =
    c • (((h i)⁻¹ : Dˣ) * star (X j i) * (h j : D))
  rw [star_smul, star_trivial c, mul_smul_comm, smul_mul_assoc]

/-- `PaperLib.Matrix.hermitianDiagStarRing` preserves second-kind `L / K`-unitarity
(`PaperLib.Algebra.IsUnitaryInvolution`). -/
theorem hermitianDiagIsUnitaryInvolution {K L D : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] (ι : L ≃ₐ[K] L) [Ring D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]
    [StarRing D] [PaperLib.Algebra.IsUnitaryInvolution K L ι D] {k : ℕ} (h : Fin k → Dˣ)
    (hh : ∀ i, star (h i : D) = (h i : D)) :
    let _ : StarRing (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarRing h hh
    PaperLib.Algebra.IsUnitaryInvolution K L ι (_root_.Matrix (Fin k) (Fin k) D) := by
  intro _; refine PaperLib.Algebra.IsUnitaryInvolution.of_star_smul K L ι _ fun l X ↦ ?_; ext i j
  change ((h i)⁻¹ : Dˣ) * star (l • X j i) * (h j : D) =
    ι l • (((h i)⁻¹ : Dˣ) * star (X j i) * (h j : D))
  rw [PaperLib.Algebra.IsUnitaryInvolution.star_smul_apply (K := K) (ι := ι),
    mul_smul_comm, smul_mul_assoc]
end HermitianDiagKinds
end PaperLib.Matrix

namespace PaperLib.Algebra

open TauCeti TauCeti.Algebra

section HermitianDiagBridge
open PaperLib.Matrix (hermitianDiagStar hermitianDiagStarRing hermitianDiagStarRing_star
  hermitianDiagStar_apply hermitianDiagStarModule)
attribute [local instance 2000] StarRing.toStarAddMonoid StarAddMonoid.toInvolutiveStar
  InvolutiveStar.toStar
attribute [local instance] starRingOfComm
local instance instTrivialStarHermitianDiagBridge {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- **Anisotropy bridge for right ideals**: if the diagonal Hermitian form
`v ↦ ∑ i, star (v i) * h i * v i` on `Fin k → D` is anisotropic, then the only
`hermitianDiagStar`-isotropic right ideal of `Matrix (Fin k) (Fin k) D` is `⊥`. -/
theorem isStarIsotropicRightIdeal_matrix_hermitianDiag_iff_eq_bot_of_anisotropic
    {k : ℕ} {D : Type*} [Ring D] [StarRing D] (h : Fin k → Dˣ)
    (hh : ∀ i, star (h i : D) = (h i : D))
    (haniso : ∀ v : Fin k → D, (∑ i, star (v i) * (h i : D) * v i = 0) → v = 0)
    (I : Submodule (_root_.Matrix (Fin k) (Fin k) D)ᵐᵒᵖ (_root_.Matrix (Fin k) (Fin k) D)) :
    let _ : StarRing (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarRing h hh
    IsStarIsotropicRightIdeal I ↔ I = ⊥ := by
  intro _
  refine ⟨fun hI ↦ eq_bot_iff.mpr fun X hX ↦ (Submodule.mem_bot _).mpr ?_,
    fun hbot ↦ hbot ▸ isStarIsotropicRightIdeal_bot⟩
  have hXX : hermitianDiagStar h X * X = 0 := hI X hX X hX
  ext i j; refine congrFun (haniso (fun r ↦ X r j) ?_) i
  have hmul : (h j : D) * ∑ r : Fin k, hermitianDiagStar h X j r * X r j = 0 := by
    rw [← _root_.Matrix.mul_apply,
      show (hermitianDiagStar h X * X) j j = 0 by rw [hXX]; rfl, mul_zero]
  rw [Finset.mul_sum] at hmul
  exact (Finset.sum_congr rfl fun r _ ↦ by
    simp [hermitianDiagStar_apply, mul_assoc]).symm.trans hmul

/-- **Anisotropy bridge for `involutionIndex`**: an anisotropic diagonal Hermitian form
`v ↦ ∑ i, star (v i) * h i * v i` induces an anisotropic involution on `Matrix (Fin k) (Fin k) D`,
i.e., `involutionIndex K (Matrix (Fin k) (Fin k) D) = {0}`. -/
theorem involutionIndex_matrix_hermitianDiag_eq_zero_of_anisotropic
    (K : Type*) [Field K] {k : ℕ} {D : Type*} [Ring D] [Algebra K D] [StarRing D]
    (h : Fin k → Dˣ) (hh : ∀ i, star (h i : D) = (h i : D))
    (haniso : ∀ v : Fin k → D, (∑ i, star (v i) * (h i : D) * v i = 0) → v = 0) :
    let _ : StarRing (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarRing h hh
    involutionIndex K (_root_.Matrix (Fin k) (Fin k) D) = {0} := by
  intro _; ext r
  simp only [mem_involutionIndex_iff,
    isStarIsotropicRightIdeal_matrix_hermitianDiag_iff_eq_bot_of_anisotropic h hh haniso,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, rfl, hr⟩ ↦ hr ▸ reducedDim_of_subsingleton K _ _,
    fun hr ↦ hr ▸ ⟨⊥, rfl, reducedDim_of_subsingleton K _ _⟩⟩

private lemma card_lt_fin_pair (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k * (k - 1) / 2 := by
  let e : {p : Fin k × Fin k // p.1 < p.2} ≃ Σ j : Fin k, Fin j.1 :=
    ⟨fun ⟨⟨i, j⟩, h⟩ ↦ ⟨j, ⟨i.1, h⟩⟩, fun ⟨j, i⟩ ↦ ⟨(⟨i.1, i.2.trans j.2⟩, j), i.2⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ n) k, Finset.sum_range_id]

/-- Exact `K`-dimension of `selfAdjoint (Matrix (Fin k) (Fin k) D)` for
`PaperLib.Matrix.hermitianDiagStar`:
`k * finrank K (selfAdjoint D) + (k * (k - 1) / 2) * finrank K D`. -/
theorem finrank_selfAdjoint_matrix_hermitianDiag (K : Type*) [Field K] {k : ℕ} {D : Type*}
    [Ring D] [Algebra K D] [FiniteDimensional K D] [StarRing D] [StarModule K D]
    (h : Fin k → Dˣ) (hh : ∀ i, star (h i : D) = (h i : D)) :
    let _ : StarRing (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarRing h hh
    let _ : StarModule K (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarModule h hh
    Module.finrank K (selfAdjoint (_root_.Matrix (Fin k) (Fin k) D)) =
      k * Module.finrank K (selfAdjoint D) + k * (k - 1) / 2 * Module.finrank K D := by
  intro _ _
  have _ : FiniteDimensional K (selfAdjoint D) :=
    inferInstanceAs (FiniteDimensional K (selfAdjoint.submodule K D))
  have hXeq (X : selfAdjoint (_root_.Matrix (Fin k) (Fin k) D)) (a b) :
      (h a : D) * X.1 a b = star (X.1 b a) * (h b : D) := by
    have h0 : ((h a)⁻¹ : Dˣ) * star (X.1 b a) * (h b : D) = X.1 a b :=
      congrFun (congrFun (X.2 : hermitianDiagStar h X.1 = X.1) a) b
    rw [← h0]; simp [mul_assoc]
  let e : selfAdjoint (_root_.Matrix (Fin k) (Fin k) D) ≃ₗ[K]
      (Fin k → selfAdjoint D) × ({p : Fin k × Fin k // p.1 < p.2} → D) :=
    { toFun := fun X ↦ (fun i ↦ ⟨(h i : D) * X.1 i i,
          selfAdjoint.mem_iff.mpr (by rw [star_mul, hh i, hXeq X i i])⟩,
        fun p ↦ (h p.1.1 : D) * X.1 p.1.1 p.1.2)
      invFun := fun q ↦ ⟨_root_.Matrix.of fun i j ↦ ((h i)⁻¹ : Dˣ) *
          (if hij : i < j then q.2 ⟨(i, j), hij⟩
           else if hji : j < i then star (q.2 ⟨(j, i), hji⟩) else (q.1 i : D)), by
        rw [selfAdjoint.mem_iff]; ext i j
        rw [hermitianDiagStarRing_star, hermitianDiagStar_apply, _root_.Matrix.of_apply,
          _root_.Matrix.of_apply, star_mul, star_inv_unit_eq_of_star_eq (hh j),
          mul_assoc (((h i)⁻¹ : Dˣ) : D), mul_assoc _ (((h j)⁻¹ : Dˣ) : D), Units.inv_mul, mul_one]
        by_cases hij : i < j
        · simp [hij, not_lt_of_gt hij]
        · by_cases hji : j < i
          · simp [hij, hji]
          · have heq := le_antisymm (not_lt.mp hji) (not_lt.mp hij); subst heq
            simp only [lt_irrefl, ↓reduceDIte, (q.1 i).2.star_eq]⟩
      left_inv := fun X ↦ Subtype.ext <| _root_.Matrix.ext fun i j ↦ by
        change ((h i)⁻¹ : Dˣ) * _ = X.1 i j
        by_cases hij : i < j
        · simp [hij]
        · by_cases hji : j < i
          · simp only [hij, hji, ↓reduceDIte, star_mul, hh j]
            rw [← hXeq X i j, ← mul_assoc, Units.inv_mul, one_mul]
          · have heq := le_antisymm (not_lt.mp hji) (not_lt.mp hij); subst heq; simp
      right_inv := fun q ↦ Prod.ext
        (funext fun i ↦ Subtype.ext <| by change (h i : D) * (((h i)⁻¹ : Dˣ) * _) = _; simp)
        (funext fun ⟨⟨i, j⟩, hij⟩ ↦ by change (h i : D) * (((h i)⁻¹ : Dˣ) * _) = _; simp [hij])
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ Subtype.ext (mul_add _ _ _))
        (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c X ↦ Prod.ext
        (funext fun i ↦ Subtype.ext (mul_smul_comm c (h i : D) (X.1 i i)))
        (funext fun p ↦ mul_smul_comm c (h p.1.1 : D) (X.1 p.1.1 p.1.2)) }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    card_lt_fin_pair, smul_eq_mul, smul_eq_mul]

private lemma hermitianDiag_orth_arith (k d : ℕ) :
    k * (d * (d + 1) / 2) + k * (k - 1) / 2 * d ^ 2 = (k * d) * (k * d + 1) / 2 := by
  rcases k with _ | m; · simp
  have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
  have h3 := Nat.mul_div_cancel' (Nat.even_mul_succ_self ((m + 1) * d)).two_dvd
  simp only [Nat.add_sub_cancel] at h2 ⊢
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by nlinarith)

private lemma hermitianDiag_symp_arith (k d : ℕ) :
    k * (d * (d - 1) / 2) + k * (k - 1) / 2 * d ^ 2 = (k * d) * (k * d - 1) / 2 := by
  rcases k with _ | m; · simp
  rcases d with _ | n; · simp
  have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
  have h3 := Nat.mul_div_cancel' (Nat.even_mul_pred_self ((m + 1) * (n + 1))).two_dvd
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  have hsub : (m + 1) * (n + 1) - 1 = m * n + m + n := by
    have : (m + 1) * (n + 1) = (m * n + m + n) + 1 := by ring
    omega
  rw [hsub] at h3 ⊢; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by nlinarith)

/-- For `[NeZero k]`, the diagonal Hermitian adjoint involution on `Matrix (Fin k) (Fin k) D` is
**orthogonal** if and only if the involution on `D` is orthogonal. -/
theorem isOrthogonalInvolution_matrix_hermitianDiag_iff (K : Type*) [Field K] {k : ℕ} [NeZero k]
    {D : Type*} [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    [FiniteDimensional K D] [StarRing D] [StarModule K D]
    (h : Fin k → Dˣ) (hh : ∀ i, star (h i : D) = (h i : D)) :
    let _ : StarRing (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarRing h hh
    let _ : StarModule K (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarModule h hh
    IsOrthogonalInvolution K (_root_.Matrix (Fin k) (Fin k) D) ↔ IsOrthogonalInvolution K D := by
  intro _ _
  rw [isOrthogonalInvolution_iff, isOrthogonalInvolution_iff,
    finrank_selfAdjoint_matrix_hermitianDiag K h hh, deg_matrix, ← deg_sq K D,
    ← hermitianDiag_orth_arith k (deg K D)]
  exact ⟨fun heq ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k))
      (Nat.add_right_cancel heq), fun heq ↦ by rw [heq]⟩

/-- For `[NeZero k]`, the diagonal Hermitian adjoint involution on `Matrix (Fin k) (Fin k) D` is
**symplectic** if and only if the involution on `D` is symplectic. -/
theorem isSymplecticInvolution_matrix_hermitianDiag_iff (K : Type*) [Field K] {k : ℕ} [NeZero k]
    {D : Type*} [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    [FiniteDimensional K D] [StarRing D] [StarModule K D]
    (h : Fin k → Dˣ) (hh : ∀ i, star (h i : D) = (h i : D)) :
    let _ : StarRing (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarRing h hh
    let _ : StarModule K (_root_.Matrix (Fin k) (Fin k) D) := hermitianDiagStarModule h hh
    IsSymplecticInvolution K (_root_.Matrix (Fin k) (Fin k) D) ↔ IsSymplecticInvolution K D := by
  intro _ _
  rw [isSymplecticInvolution_iff, isSymplecticInvolution_iff,
    finrank_selfAdjoint_matrix_hermitianDiag K h hh, deg_matrix, ← deg_sq K D,
    ← hermitianDiag_symp_arith k (deg K D)]
  exact ⟨fun heq ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k))
      (Nat.add_right_cancel heq), fun heq ↦ by rw [heq]⟩

/-- Active `[Nontrivial]` witness: the identity diagonal form on `Matrix (Fin 2) (Fin 2) ℝ` gives
an anisotropic orthogonal involution (`involutionIndex = {0}`). -/
private theorem hermitianDiag_real_fin_two_witness :
    let h : Fin 2 → ℝˣ := fun _ ↦ 1
    let hh : ∀ i, star (h i : ℝ) = (h i : ℝ) := fun _ ↦ rfl
    let _ : StarRing (_root_.Matrix (Fin 2) (Fin 2) ℝ) := hermitianDiagStarRing h hh
    let _ : StarModule ℝ (_root_.Matrix (Fin 2) (Fin 2) ℝ) := hermitianDiagStarModule h hh
    involutionIndex ℝ (_root_.Matrix (Fin 2) (Fin 2) ℝ) = {0} ∧
      IsOrthogonalInvolution ℝ (_root_.Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h hh _ _
  refine ⟨involutionIndex_matrix_hermitianDiag_eq_zero_of_anisotropic ℝ h hh fun v hv ↦ ?_,
    (isOrthogonalInvolution_matrix_hermitianDiag_iff ℝ h hh).mpr ?_⟩
  · ext i; simp only [h, Units.val_one, mul_one, star_trivial, Fin.sum_univ_two] at hv
    fin_cases i <;>
      exact mul_self_eq_zero.mp (by dsimp; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
  · rw [isOrthogonalInvolution_iff, deg_self]
    change Module.finrank ℝ (selfAdjoint.submodule ℝ ℝ) = 1
    have htop : selfAdjoint.submodule ℝ ℝ = ⊤ :=
      Submodule.eq_top_iff'.mpr fun x ↦ star_trivial x
    rw [htop, finrank_top, Module.finrank_self]

end HermitianDiagBridge

/-! ### 3. Twisted involutions and Petersson's inner conjugation -/

section TwistedInvolution

variable {B : Type*} [Ring B] [StarRing B]

/-- The **twisted involution** $\tau^{(u)}(x) = u^{-1} \star(x) u$ determined by a unit `u : Bˣ`. -/
def twistedStar (u : Bˣ) (x : B) : B := ((u⁻¹ : Bˣ) : B) * star x * (u : B)

/-- Definitional formula for `PaperLib.Algebra.twistedStar`. -/
theorem twistedStar_def (u : Bˣ) (x : B) :
    twistedStar u x = ((u⁻¹ : Bˣ) : B) * star x * (u : B) := (rfl)

/-- Evaluation formula for `PaperLib.Algebra.twistedStar`. -/
@[simp, grind =]
theorem twistedStar_apply (u : Bˣ) (x : B) :
    twistedStar u x = ((u⁻¹ : Bˣ) : B) * star x * (u : B) := (rfl)

/-- Additivity of `PaperLib.Algebra.twistedStar`. -/
theorem twistedStar_add (u : Bˣ) (x y : B) :
    twistedStar u (x + y) = twistedStar u x + twistedStar u y := by
  simp [star_add, mul_add, add_mul]

/-- Anti-multiplicativity of `PaperLib.Algebra.twistedStar`. -/
theorem twistedStar_mul (u : Bˣ) (x y : B) :
    twistedStar u (x * y) = twistedStar u y * twistedStar u x := by
  simp [star_mul, mul_assoc]

/-- `twistedStar u` fixes `1`. -/
theorem twistedStar_one (u : Bˣ) : twistedStar u 1 = 1 := by simp

/-- When `u : Bˣ` is symmetric or skew-symmetric (`star u = u ∨ star u = -u`), `twistedStar u` is
an involution. -/
theorem twistedStar_twistedStar {u : Bˣ} (hu : star (u : B) = (u : B) ∨ star (u : B) = -(u : B))
    (x : B) : twistedStar u (twistedStar u x) = x := by
  simp only [twistedStar_def, star_mul, star_star]
  rcases hu with h | h
  · rw [h, star_inv_unit_eq_of_star_eq h]; simp [mul_assoc]
  · rw [h, star_inv_unit_eq_of_star_eq_neg h]; simp [mul_assoc]

/-- The `StarRing` structure on `B` given by `twistedStar u` for a symmetric or skew-symmetric
unit `u : Bˣ`. -/
@[instance_reducible]
def twistedStarRing (u : Bˣ) (hu : star (u : B) = (u : B) ∨ star (u : B) = -(u : B)) :
    StarRing B where
  star := twistedStar u
  star_involutive := twistedStar_twistedStar hu
  star_mul := twistedStar_mul u
  star_add := twistedStar_add u

/-- Evaluation formula for `PaperLib.Algebra.twistedStarRing`. -/
theorem twistedStarRing_star (u : Bˣ) (hu : star (u : B) = (u : B) ∨ star (u : B) = -(u : B))
    (x : B) :
    @Star.star _ (twistedStarRing u hu).toStar x = twistedStar u x := (rfl)

/-- **Petersson's inner conjugation identity**: for any symmetric or skew-symmetric unit `u : Bˣ`,
inner conjugation `x ↦ u * x * u⁻¹` intertwines `twistedStar u` with `twistedStar u⁻¹`. -/
theorem twistedStar_conj_eq_inv {u : Bˣ} (hu : star (u : B) = (u : B) ∨ star (u : B) = -(u : B))
    (x : B) :
    (u : B) * twistedStar u x * ((u⁻¹ : Bˣ) : B) =
      twistedStar u⁻¹ ((u : B) * x * ((u⁻¹ : Bˣ) : B)) := by
  simp only [twistedStar_def, inv_inv, star_mul]
  rcases hu with h | h
  · rw [h, star_inv_unit_eq_of_star_eq h]; simp [mul_assoc]
  · rw [h, star_inv_unit_eq_of_star_eq_neg h]; simp [mul_assoc]

end TwistedInvolution

section TwistedAlgebra

attribute [local instance] starRingOfComm
local instance instTrivialStarTwistedAlgebra {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- `twistedStarRing` preserves first-kind `K`-linearity (`StarModule K B`). -/
theorem twistedStarModule {K B : Type*} [CommSemiring K] [Ring B] [Algebra K B] [StarRing B]
    [StarModule K B] (u : Bˣ) (hu : star (u : B) = (u : B) ∨ star (u : B) = -(u : B)) :
    @StarModule K B _ (twistedStarRing u hu).toStar _ :=
  @StarModule.mk K B _ (twistedStarRing u hu).toStar _ fun c x ↦ by
    change ((u⁻¹ : Bˣ) : B) * star (c • x) * (u : B) =
      c • (((u⁻¹ : Bˣ) : B) * star x * (u : B))
    rw [star_smul, star_trivial c, mul_smul_comm, smul_mul_assoc]

/-- `twistedStarRing` preserves second-kind `L / K`-unitarity (`IsUnitaryInvolution K L ι B`). -/
theorem twistedIsUnitaryInvolution {K L B : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] (ι : L ≃ₐ[K] L) [Ring B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
    [StarRing B] [IsUnitaryInvolution K L ι B] (u : Bˣ)
    (hu : star (u : B) = (u : B) ∨ star (u : B) = -(u : B)) :
    @IsUnitaryInvolution K L _ _ _ ι B (twistedStarRing u hu).toStar _ _ :=
  @IsUnitaryInvolution.of_star_smul K L _ _ _ ι B (twistedStarRing u hu).toStar _ _ _ fun l x ↦ by
    change ((u⁻¹ : Bˣ) : B) * star (l • x) * (u : B) =
      ι l • (((u⁻¹ : Bˣ) : B) * star x * (u : B))
    rw [IsUnitaryInvolution.star_smul_apply (K := K) (ι := ι), mul_smul_comm, smul_mul_assoc]

/-- Inner conjugation `x ↦ u * x * u⁻¹` as a `K`-algebra automorphism `B ≃ₐ[K] B`. -/
def twistedStarConjAlgEquiv (K : Type*) {B : Type*} [CommSemiring K] [Ring B] [Algebra K B]
    (u : Bˣ) : B ≃ₐ[K] B where
  toFun x := (u : B) * x * ((u⁻¹ : Bˣ) : B)
  invFun x := ((u⁻¹ : Bˣ) : B) * x * (u : B)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by rw [← _root_.Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- Evaluation of `twistedStarConjAlgEquiv`. -/
@[simp, grind =]
theorem twistedStarConjAlgEquiv_apply (K : Type*) {B : Type*} [CommSemiring K] [Ring B]
    [Algebra K B] (u : Bˣ) (x : B) :
    twistedStarConjAlgEquiv K u x = (u : B) * x * ((u⁻¹ : Bˣ) : B) := (rfl)

/-- Inverse evaluation of `twistedStarConjAlgEquiv`. -/
@[simp, grind =]
theorem twistedStarConjAlgEquiv_symm_apply (K : Type*) {B : Type*} [CommSemiring K] [Ring B]
    [Algebra K B] (u : Bˣ) (x : B) :
    (twistedStarConjAlgEquiv K u).symm x = ((u⁻¹ : Bˣ) : B) * x * (u : B) := (rfl)

/-- **Petersson's inner conjugation `⋆`-isomorphism**: for `star u = u ∨ star u = -u`,
`x ↦ u * x * u⁻¹` is a `K`-algebra `⋆`-isomorphism from `(B, τ^(u))` to `(B, τ^(u⁻¹))`. -/
def twistedStarConjStarAlgEquiv (K : Type*) {B : Type*} [CommSemiring K] [Ring B] [Algebra K B]
    [StarRing B] (u : Bˣ) (hu : star (u : B) = (u : B) ∨ star (u : B) = -(u : B)) :
    let hinv := hu.imp star_inv_unit_eq_of_star_eq star_inv_unit_eq_of_star_eq_neg
    @StarAlgEquiv K B B _ _ _ _ _ _ (twistedStarRing u hu).toStar
      (twistedStarRing u⁻¹ hinv).toStar :=
  @StarAlgEquiv.mk K B B _ _ _ _ _ _ (twistedStarRing u hu).toStar
    (twistedStarRing u⁻¹ (hu.imp star_inv_unit_eq_of_star_eq
      star_inv_unit_eq_of_star_eq_neg)).toStar
    (@StarRingEquiv.mk B B _ _ _ _ (twistedStarRing u hu).toStar
      (twistedStarRing u⁻¹ (hu.imp star_inv_unit_eq_of_star_eq
        star_inv_unit_eq_of_star_eq_neg)).toStar
      (twistedStarConjAlgEquiv K u).toRingEquiv (twistedStar_conj_eq_inv hu))
    (map_smul (twistedStarConjAlgEquiv K u))

section TwistedFinrankHelpers
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem finrank_selfAdjoint_twisted_eq_self [hS : StarRing A] [hM : StarModule K A]
    {u : Aˣ} (hu : star (u : A) = (u : A)) :
    @Module.finrank K (@selfAdjoint A _ (twistedStarRing u (Or.inl hu)).toStarAddMonoid) _ _
        (@selfAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
          (twistedStarRing u (Or.inl hu)).toStarAddMonoid _ _
          (@twistedStarModule K A _ _ _ hS hM u (Or.inl hu))) =
      @Module.finrank K (@selfAdjoint A _ hS.toStarAddMonoid) _ _
        (@selfAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
          hS.toStarAddMonoid _ _ hM) := by
  let _ := @selfAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
    (twistedStarRing u (Or.inl hu)).toStarAddMonoid _ _
    (@twistedStarModule K A _ _ _ hS hM u (Or.inl hu))
  let _ := @selfAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
    hS.toStarAddMonoid _ _ hM
  have hmem (a : A) (hx : twistedStar u a = a) : star ((u : A) * a) = (u : A) * a := by
    rw [star_mul, hu]; conv_rhs => rw [← hx]; simp [mul_assoc]
  refine LinearEquiv.finrank_eq (R := K)
    { toFun := fun x ↦ ⟨(u : A) * x.1, hmem x.1 x.2⟩
      invFun := fun y ↦ ⟨((u⁻¹ : Aˣ) : A) * y.1, by
        change ((u⁻¹ : Aˣ) : A) * star (((u⁻¹ : Aˣ) : A) * y.1) * (u : A) = _
        rw [star_mul, star_inv_unit_eq_of_star_eq hu, y.2]; simp [mul_assoc]⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (mul_smul_comm c (u : A) x.1) }

private theorem finrank_selfAdjoint_twisted_eq_skew [hS : StarRing A] [hM : StarModule K A]
    {u : Aˣ} (hu : star (u : A) = -(u : A)) :
    @Module.finrank K (@selfAdjoint A _ (twistedStarRing u (Or.inr hu)).toStarAddMonoid) _ _
        (@selfAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
          (twistedStarRing u (Or.inr hu)).toStarAddMonoid _ _
          (@twistedStarModule K A _ _ _ hS hM u (Or.inr hu))) =
      @Module.finrank K (@skewAdjoint A _ hS.toStarAddMonoid) _ _
        (@skewAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
          hS.toStarAddMonoid _ _ hM) := by
  let _ := @selfAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
    (twistedStarRing u (Or.inr hu)).toStarAddMonoid _ _
    (@twistedStarModule K A _ _ _ hS hM u (Or.inr hu))
  let _ := @skewAdjoint.instModuleSubtypeMemAddSubgroupOfStarModule K A _ _ _
    hS.toStarAddMonoid _ _ hM
  have hmem (a : A) (hx : twistedStar u a = a) : star ((u : A) * a) = -((u : A) * a) := by
    rw [star_mul, hu, mul_neg]; conv_rhs => rw [← hx]; simp [mul_assoc]
  refine LinearEquiv.finrank_eq (R := K)
    { toFun := fun x ↦ ⟨(u : A) * x.1, hmem x.1 x.2⟩
      invFun := fun y ↦ ⟨((u⁻¹ : Aˣ) : A) * y.1, by
        change ((u⁻¹ : Aˣ) : A) * star (((u⁻¹ : Aˣ) : A) * y.1) * (u : A) = _
        rw [star_mul, star_inv_unit_eq_of_star_eq_neg hu, y.2, neg_mul_neg]; simp [mul_assoc]⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (mul_smul_comm c (u : A) x.1) }

end TwistedFinrankHelpers

/-- Twisting by a **symmetric** unit `star u = u` preserves orthogonality. -/
theorem isOrthogonalInvolution_twistedStar_iff_of_symm {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [hS : StarRing A] [hM : StarModule K A] {u : Aˣ} (hu : star (u : A) = (u : A)) :
    @IsOrthogonalInvolution K A _ _ _ (twistedStarRing u (Or.inl hu))
        (twistedStarModule u (Or.inl hu)) ↔ @IsOrthogonalInvolution K A _ _ _ hS hM := by
  rw [@isOrthogonalInvolution_iff K A _ _ _ (twistedStarRing u (Or.inl hu))
      (twistedStarModule u (Or.inl hu)), @isOrthogonalInvolution_iff K A _ _ _ hS hM,
    finrank_selfAdjoint_twisted_eq_self hu]

/-- Twisting by a **symmetric** unit `star u = u` preserves symplecticity. -/
theorem isSymplecticInvolution_twistedStar_iff_of_symm {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [hS : StarRing A] [hM : StarModule K A] {u : Aˣ} (hu : star (u : A) = (u : A)) :
    @IsSymplecticInvolution K A _ _ _ (twistedStarRing u (Or.inl hu))
        (twistedStarModule u (Or.inl hu)) ↔ @IsSymplecticInvolution K A _ _ _ hS hM := by
  rw [@isSymplecticInvolution_iff K A _ _ _ (twistedStarRing u (Or.inl hu))
      (twistedStarModule u (Or.inl hu)), @isSymplecticInvolution_iff K A _ _ _ hS hM,
    finrank_selfAdjoint_twisted_eq_self hu]

/-- **Parity flip (symplectic → orthogonal)**: over `(2 : K) ≠ 0`, twisting a symplectic involution
on a central simple `K`-algebra `A` by a skew-symmetric unit `u : Aˣ` produces an orthogonal
involution. -/
theorem isOrthogonalInvolution_twistedStar_of_skew {K A : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [StarRing A] [StarModule K A] (hsymp : IsSymplecticInvolution K A) {u : Aˣ}
    (hu : star (u : A) = -(u : A)) :
    @IsOrthogonalInvolution K A _ _ _ (twistedStarRing u (Or.inr hu))
      (twistedStarModule u (Or.inr hu)) := by
  rw [@isOrthogonalInvolution_iff K A _ _ _ (twistedStarRing u (Or.inr hu))
      (twistedStarModule u (Or.inr hu)), finrank_selfAdjoint_twisted_eq_skew hu]
  exact (isSymplecticInvolution_iff_finrank_skewAdjoint K A h2).mp hsymp

/-- **Parity flip (orthogonal → symplectic)**: over `(2 : K) ≠ 0`, twisting an orthogonal involution
on a central simple `K`-algebra `A` by a skew-symmetric unit `u : Aˣ` produces a symplectic
involution. -/
theorem isSymplecticInvolution_twistedStar_of_skew {K A : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [StarRing A] [StarModule K A] (horth : IsOrthogonalInvolution K A) {u : Aˣ}
    (hu : star (u : A) = -(u : A)) :
    @IsSymplecticInvolution K A _ _ _ (twistedStarRing u (Or.inr hu))
      (twistedStarModule u (Or.inr hu)) := by
  rw [@isSymplecticInvolution_iff K A _ _ _ (twistedStarRing u (Or.inr hu))
      (twistedStarModule u (Or.inr hu)), finrank_selfAdjoint_twisted_eq_skew hu]
  exact (isOrthogonalInvolution_iff_finrank_skewAdjoint K A h2).mp horth

/-- Active `[Nontrivial]` parity-flip witness: twisting canonical quaternion conjugation on `ℍ[ℝ]`
by the skew-symmetric unit `i = ⟨0, 1, 0, 0⟩` produces an orthogonal involution on `ℍ[ℝ]`. -/
theorem isOrthogonalInvolution_twistedStar_real_quaternion :
    ∃ (u : ℍ[ℝ]ˣ) (hu : star (u : ℍ[ℝ]) = -(u : ℍ[ℝ])),
      @IsOrthogonalInvolution ℝ ℍ[ℝ] _ _ _ (twistedStarRing u (Or.inr hu))
        (twistedStarModule u (Or.inr hu)) := by
  let u : ℍ[ℝ]ˣ := ⟨⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  have hu : star (u : ℍ[ℝ]) = -(u : ℍ[ℝ]) := by ext <;> norm_num
  exact ⟨u, hu, isOrthogonalInvolution_twistedStar_of_skew two_ne_zero
    isSymplecticInvolution_real_quaternion hu⟩

end TwistedAlgebra

/-! ### 4. Multiquaternion division algebras of arbitrary `2`-power degree -/

section Multiquaternion

attribute [local instance] starRingOfComm
local instance instTrivialStarMultiquaternion {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

private def HahnField (Γ : Type) (F : Type u) [PartialOrder Γ] [Zero F] : Type u := HahnSeries Γ F
private noncomputable instance {Γ : Type} {F : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Field F] : Field (HahnField Γ F) :=
  inferInstanceAs (Field (HahnSeries Γ F))
private noncomputable instance {Γ : Type} {F : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Field F] : Algebra F (HahnField Γ F) :=
  inferInstanceAs (Algebra F (HahnSeries Γ F))
private noncomputable def hahnFieldEquiv (Γ : Type) (F : Type u) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Field F] : HahnField Γ F ≃+* HahnSeries Γ F := RingEquiv.refl _
private lemma hahnFieldEquiv_smul {Γ : Type} {F : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Field F] (c : F) (s : HahnField Γ F) (g : Γ) :
    (hahnFieldEquiv Γ F (c • s)).coeff g = c * (hahnFieldEquiv Γ F s).coeff g := by
  rw [_root_.Algebra.smul_def, map_mul]
  change (HahnSeries.C c * hahnFieldEquiv Γ F s).coeff g = _
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
private noncomputable def hahnFieldTensorHom (Γ : Type) (F D : Type u) [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [Field F] [Ring D] [Algebra F D] :
    HahnField Γ F ⊗[F] D →+* HahnSeries Γ D :=
  let φ : HahnField Γ F ⊗[F] D →ₗ[F] HahnSeries Γ D := TensorProduct.lift <| LinearMap.mk₂ F
    (fun s d ↦ HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv Γ F s) * HahnSeries.C d)
    (fun _ _ _ ↦ by simp [map_add, add_mul])
    (fun c s d ↦ by
      ext g; rw [HahnSeries.coeff_smul, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
        HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom,
        hahnFieldEquiv_smul, map_mul, _root_.Algebra.smul_def, mul_assoc])
    (fun _ _ _ ↦ by simp [map_add, mul_add])
    (fun c s d ↦ by
      ext g; simp only [HahnSeries.coeff_smul, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
        HahnSeries.coeff_mapRingHom]
      rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, ← mul_assoc, _root_.Algebra.commutes,
        mul_assoc])
  { toFun := φ, map_zero' := map_zero φ, map_add' := map_add φ
    map_one' := by change φ (1 ⊗ₜ[F] 1) = 1; simp [φ]
    map_mul' := fun z₁ z₂ ↦ by
      induction z₁ using TensorProduct.inductionOn with
      | tmul s₁ d₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul s₂ d₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          simp only [φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_mul, mul_assoc]
          have hcomm (s : HahnSeries Γ F) (d : D) :
              HahnSeries.mapRingHom (algebraMap F D) s * HahnSeries.C d =
                HahnSeries.C d * HahnSeries.mapRingHom (algebraMap F D) s := by
            ext g; rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
              HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_mapRingHom]
            exact _root_.Algebra.commutes (s.coeff g) d
          congr 1; rw [← mul_assoc (HahnSeries.mapRingHom (algebraMap F D) _), hcomm, mul_assoc]
        | add _ _ hu hv => simp [mul_add, map_add, hu, hv]
      | add _ _ hu hv => simp [add_mul, map_add, hu, hv] }
private lemma hahnFieldTensorHom_smul {Γ : Type} {F D : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Field F] [Ring D] [Algebra F D]
    (f : HahnField Γ F) (z : HahnField Γ F ⊗[F] D) :
    hahnFieldTensorHom Γ F D (f • z) =
      HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv Γ F f) *
        hahnFieldTensorHom Γ F D z := by
  induction z using TensorProduct.inductionOn with
  | tmul s d =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    change HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv Γ F (f * s)) * HahnSeries.C d =
      HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv Γ F f) *
        (HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv Γ F s) * HahnSeries.C d)
    rw [map_mul, map_mul, mul_assoc]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, mul_add, h₁, h₂]
private lemma hahnFieldTensorHom_injective (Γ : Type) (F D : Type u) [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [Field F] [Ring D] [Algebra F D]
    [FiniteDimensional F D] : Function.Injective (hahnFieldTensorHom Γ F D) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  let b := Module.finBasis F D; let bL := b.baseChange (HahnField Γ F)
  have hz_sum : z = ∑ i, bL.repr z i ⊗ₜ[F] b i := by
    conv_lhs => rw [← bL.sum_repr z]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hcoeff (g : Γ) : ∑ i, (hahnFieldEquiv Γ F (bL.repr z i)).coeff g • b i = 0 := by
    have h0 := congrArg (fun s : HahnSeries Γ D ↦ s.coeff g) hz
    rw [hz_sum, map_sum, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h0
    change (HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv Γ F (bL.repr z i)) *
      HahnSeries.C (b i)).coeff g = _
    rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_mapRingHom,
      _root_.Algebra.smul_def]
  have hzero (i) : bL.repr z i = 0 := (hahnFieldEquiv Γ F).injective <| by
    rw [map_zero]; ext g; exact Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun j ↦ (hahnFieldEquiv Γ F (bL.repr z j)).coeff g) (hcoeff g) i
  rw [hz_sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, TensorProduct.zero_tmul]
private lemma hahnSeries_sum_ne_zero {Γ D ι : Type*} [LinearOrder Γ]
    [Ring D] {s : Finset ι} {f : ι → HahnSeries Γ D}
    {r : ι} (hr : r ∈ s) (hr_ne : (f r).orderTop ≠ ⊤)
    (hlt : ∀ i ∈ s, i ≠ r → (f r).orderTop < (f i).orderTop) : ∑ i ∈ s, f i ≠ 0 := by
  classical
  have htail : ∀ t : Finset ι, (∀ i ∈ t, (f r).orderTop < (f i).orderTop) →
      (f r).orderTop < (∑ i ∈ t, f i).orderTop := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro _; rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact lt_top_iff_ne_top.mpr hr_ne
    | insert a t ha ih =>
      intro hlt'; rw [Finset.sum_insert ha]
      exact lt_of_lt_of_le (lt_min (hlt' a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hlt' i (Finset.mem_insert_of_mem hi)))
        HahnSeries.min_orderTop_le_orderTop_add
  have hlt_rest := htail (s.erase r) fun i hi ↦
    hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  intro hsum; rw [← Finset.add_sum_erase s f hr] at hsum
  exact hlt_rest.ne (by rw [eq_neg_of_add_eq_zero_left hsum, HahnSeries.orderTop_neg])

private lemma fin4_val_0 : (0 : Fin 4).1 = 0 := rfl
private lemma fin4_val_1 : (1 : Fin 4).1 = 1 := rfl
private lemma fin4_val_2 : (2 : Fin 4).1 = 2 := rfl
private lemma fin4_val_3 : (3 : Fin 4).1 = 3 := rfl
private def xor4 (p q : Fin 4) : Fin 4 :=
  match p.1, q.1 with
  | 0, _ => q | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, _ => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, _ => 1 | _, 0 => 3 | _, 1 => 2 | _, 2 => 1 | _, _ => 0
private def shift4 (p : Fin 4) : Lex (Fin 2 → ℤ) :=
  match p.1 with
  | 0 => toLex (![0, 0] : Fin 2 → ℤ) | 1 => toLex (![1, 0] : Fin 2 → ℤ)
  | 2 => toLex (![0, 1] : Fin 2 → ℤ) | _ => toLex (![1, 1] : Fin 2 → ℤ)
private def qFac {R : Type*} [Ring R] (x y : R) (p q : Fin 4) : R :=
  match p.1, q.1 with
  | 0, _ => 1 | 1, 0 => 1 | 1, 1 => x | 1, 2 => 1 | 1, _ => x
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => y | 2, _ => -y
  | _, 0 => 1 | _, 1 => -x | _, 2 => y | _, _ => -(x * y)
private def qBasis {R : Type*} [CommRing R] (x y : R) (k : Fin 4) : ℍ[R,x,y] :=
  match k.1 with | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | _ => ⟨0, 0, 0, 1⟩
private def qCoord {R : Type*} [CommRing R] {x y : R} (q : ℍ[R,x,y]) (k : Fin 4) : R :=
  match k.1 with | 0 => q.re | 1 => q.imI | 2 => q.imJ | _ => q.imK
private noncomputable def quatTensorEquiv (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (x y : R) : A ⊗[R] ℍ[R,x,y] ≃ₗ[R] (Fin 4 → A) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift <| LinearMap.mk₂ R (fun a q k ↦ qCoord q k • a)
      (fun _ _ _ ↦ by ext k; exact smul_add _ _ _) (fun _ _ _ ↦ by ext k; exact smul_comm _ _ _)
      (fun _ _ _ ↦ by ext k; fin_cases k <;> simp [qCoord, add_smul])
      (fun _ _ _ ↦ by ext k; fin_cases k <;> simp [qCoord, mul_smul]))
    { toFun := fun v ↦ ∑ k : Fin 4, v k ⊗ₜ[R] qBasis x y k
      map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [TensorProduct.smul_tmul', Finset.smul_sum] }
    (LinearMap.ext fun v ↦ funext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Finset.sum_apply]
      fin_cases k <;> simp [Fin.sum_univ_four, qBasis, qCoord])
    (TensorProduct.ext' fun a q ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, Fin.sum_univ_four, qCoord, fin4_val_0,
        fin4_val_1, fin4_val_2, fin4_val_3, TensorProduct.smul_tmul]
      have hq : q = q.re • qBasis x y 0 + q.imI • qBasis x y 1 + q.imJ • qBasis x y 2 +
          q.imK • qBasis x y 3 := by apply _root_.QuaternionAlgebra.ext <;> simp [qBasis]
      conv_rhs => rw [hq]; simp only [TensorProduct.tmul_add])
private lemma quatTensorEquiv_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x y : R)
    (u v : A ⊗[R] ℍ[R,x,y]) (t : Fin 4) :
    quatTensorEquiv R A x y (u * v) t =
      ∑ p : Fin 4, qFac x y p (xor4 t p) •
        (quatTensorEquiv R A x y u p * quatTensorEquiv R A x y v (xor4 t p)) := by
  let e := quatTensorEquiv R A x y
  have hdecomp (w : A ⊗[R] ℍ[R,x,y]) : w = ∑ k : Fin 4, e w k ⊗ₜ[R] qBasis x y k :=
    (e.symm_apply_apply w).symm
  have htmul (a : A) (q : ℍ[R,x,y]) (k : Fin 4) : e (a ⊗ₜ[R] q) k = qCoord q k • a := rfl
  change e (u * v) t = _; conv_lhs => rw [hdecomp u, hdecomp v]
  simp only [Fin.sum_univ_four, qBasis, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3,
    add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, _root_.QuaternionAlgebra.mk_mul_mk,
    mul_zero, zero_mul, add_zero, mul_one, sub_zero, zero_sub, map_add, Pi.add_apply, htmul]
  fin_cases t <;> simp only [qCoord, xor4, qFac, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3,
    zero_smul, one_smul, neg_smul, add_zero, zero_add] <;> abel
private lemma withTop_orderTop_strict_min_unique {D : Type*} [Ring D]
    {a : Fin 4 → HahnSeries (Lex (Fin 2 → ℤ)) D} (hne : ∃ i : Fin 4, a i ≠ 0) :
    let w : Fin 4 → WithTop (Lex (Fin 2 → ℤ)) := fun i ↦ (2 : ℕ) • (a i).orderTop + ↑(shift4 i)
    ∃ r : Fin 4, w r ≠ ⊤ ∧ ∀ s : Fin 4, s ≠ r → w r < w s := by
  intro w; obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_ne : w i₀ ≠ ⊤ := by
    simp only [w, two_nsmul, ne_eq, WithTop.add_eq_top, WithTop.coe_ne_top, or_false, or_self]
    exact HahnSeries.orderTop_eq_top.not.mpr hi₀
  obtain ⟨r, -, hr_min⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hr_ne : w r ≠ ⊤ := ne_top_of_le_ne_top hi₀_ne (hr_min i₀ (Finset.mem_univ _))
  refine ⟨r, hr_ne, fun s hsr ↦ lt_of_le_of_ne (hr_min s (Finset.mem_univ _)) fun heq ↦ ?_⟩
  have hpair (i : Fin 4) (hi : w i ≠ ⊤) :
      ∃ g : Lex (Fin 2 → ℤ), w i = ↑((2 : ℕ) • g + shift4 i) := by
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp
      (fun h0 : (a i).orderTop = ⊤ ↦ hi (by simp [w, h0, two_nsmul]))
    exact ⟨g, by rw [show w i = (2 : ℕ) • (a i).orderTop + ↑(shift4 i) from rfl, ← hg,
      two_nsmul, WithTop.coe_add, two_nsmul, WithTop.coe_add]⟩
  obtain ⟨g₁, hg₁⟩ := hpair r hr_ne; obtain ⟨g₂, hg₂⟩ := hpair s (heq ▸ hr_ne)
  have hcoe := WithTop.coe_injective (hg₁.symm.trans (heq.trans hg₂))
  have h0 := congrArg (fun p : Lex (Fin 2 → ℤ) ↦ ofLex p 0) hcoe
  have h1 := congrArg (fun p : Lex (Fin 2 → ℤ) ↦ ofLex p 1) hcoe
  simp only [two_nsmul, ofLex_add, Pi.add_apply] at h0 h1
  fin_cases r <;> fin_cases s <;> simp_all [shift4] <;> omega
private lemma hahnQuaternion_fac_orderTop {D : Type u} [DivisionRing D] (p q : Fin 4) :
    let xD : HahnSeries (Lex (Fin 2 → ℤ)) D := HahnSeries.single (toLex (![1, 0] : Fin 2 → ℤ)) 1
    let yD : HahnSeries (Lex (Fin 2 → ℤ)) D := HahnSeries.single (toLex (![0, 1] : Fin 2 → ℤ)) 1
    (2 : ℕ) • (qFac xD yD p q).orderTop + ↑(shift4 (xor4 p q)) = ↑(shift4 p) + ↑(shift4 q) := by
  intro xD yD
  have hvec (a b c d : ℤ) : (toLex (![a, b] : Fin 2 → ℤ)) + toLex (![c, d] : Fin 2 → ℤ) =
      toLex (![a + c, b + d] : Fin 2 → ℤ) := ofLex.injective (funext fun i ↦ by fin_cases i <;> rfl)
  have hs (a b : ℤ) : (2 : ℕ) • (HahnSeries.single (toLex (![a, b] : Fin 2 → ℤ)) (1 : D)).orderTop =
      ↑(toLex (![a + a, b + b] : Fin 2 → ℤ)) := by
    rw [HahnSeries.orderTop_single (one_ne_zero : (1 : D) ≠ 0), two_nsmul, ← WithTop.coe_add, hvec]
  have h1 : (2 : ℕ) • (1 : HahnSeries (Lex (Fin 2 → ℤ)) D).orderTop =
      ↑(toLex (![0, 0] : Fin 2 → ℤ)) := by
    rw [HahnSeries.orderTop_one, nsmul_zero, ← WithTop.coe_zero]
    exact congrArg _ (ofLex.injective (funext fun i ↦ by fin_cases i <;> rfl))
  have hx : (2 : ℕ) • xD.orderTop = ↑(toLex (![2, 0] : Fin 2 → ℤ)) := hs 1 0
  have hy : (2 : ℕ) • yD.orderTop = ↑(toLex (![0, 2] : Fin 2 → ℤ)) := hs 0 1
  have hxy : (2 : ℕ) • (xD * yD).orderTop = ↑(toLex (![2, 2] : Fin 2 → ℤ)) := by
    rw [HahnSeries.orderTop_mul, nsmul_add, hx, hy, ← WithTop.coe_add, hvec]; rfl
  fin_cases p <;> fin_cases q <;>
    simp only [qFac, shift4, xor4, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3,
      HahnSeries.orderTop_neg, h1, hx, hy, hxy, ← WithTop.coe_add, hvec] <;> rfl
private lemma noZeroDivisors_hahnQuaternion (F D : Type u) [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] :
    let F' := HahnField (Lex (Fin 2 → ℤ)) F
    let x : F' := (hahnFieldEquiv _ F).symm (HahnSeries.single (toLex (![1, 0] : Fin 2 → ℤ)) 1)
    let y : F' := (hahnFieldEquiv _ F).symm (HahnSeries.single (toLex (![0, 1] : Fin 2 → ℤ)) 1)
    NoZeroDivisors ((F' ⊗[F] D) ⊗[F'] ℍ[F',x,y]) := by
  intro F' x y; let eR := hahnFieldTensorHom (Lex (Fin 2 → ℤ)) F D
  have heR_inj : Function.Injective eR := hahnFieldTensorHom_injective (Lex (Fin 2 → ℤ)) F D
  let xD : HahnSeries (Lex (Fin 2 → ℤ)) D := HahnSeries.single (toLex (![1, 0] : Fin 2 → ℤ)) 1
  let yD : HahnSeries (Lex (Fin 2 → ℤ)) D := HahnSeries.single (toLex (![0, 1] : Fin 2 → ℤ)) 1
  have hms (g₀ : Lex (Fin 2 → ℤ)) :
      HahnSeries.mapRingHom (algebraMap F D) (HahnSeries.single g₀ (1 : F)) =
        HahnSeries.single g₀ (1 : D) := by
    ext g; simp only [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single]; split_ifs <;> simp
  have hmap_qFac (p q : Fin 4) :
      HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv _ F (qFac x y p q)) =
        qFac xD yD p q := by
    have hx : HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv _ F x) = xD := by
      simpa [x, xD] using hms (toLex (![1, 0] : Fin 2 → ℤ))
    have hy : HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv _ F y) = yD := by
      simpa [y, yD] using hms (toLex (![0, 1] : Fin 2 → ℤ))
    fin_cases p <;> fin_cases q <;> simp [qFac, hx, hy]
  let e4 := quatTensorEquiv F' (F' ⊗[F] D) x y
  let coord (u : (F' ⊗[F] D) ⊗[F'] ℍ[F',x,y]) (k : Fin 4) := eR (e4 u k)
  have hcoord_mul (u v : (F' ⊗[F] D) ⊗[F'] ℍ[F',x,y]) (t : Fin 4) :
      coord (u * v) t =
        ∑ p : Fin 4, qFac xD yD p (xor4 t p) * (coord u p * coord v (xor4 t p)) := by
    change eR (e4 (u * v) t) = _; rw [quatTensorEquiv_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [show eR (qFac x y p (xor4 t p) • (e4 u p * e4 v (xor4 t p))) =
        HahnSeries.mapRingHom (algebraMap F D) (hahnFieldEquiv _ F (qFac x y p (xor4 t p))) *
          eR (e4 u p * e4 v (xor4 t p)) from hahnFieldTensorHom_smul _ _, hmap_qFac, map_mul]
  refine ⟨fun {u v} huv ↦ ?_⟩; by_contra hne; push Not at hne; rcases hne with ⟨hu0, hv0⟩
  have hex_nz (w : (F' ⊗[F] D) ⊗[F'] ℍ[F',x,y]) (hw : w ≠ 0) : ∃ k : Fin 4, coord w k ≠ 0 := by
    by_contra! hall; exact hw (e4.injective <| (LinearEquiv.map_zero e4).symm ▸
      funext fun k ↦ heR_inj (by rw [Pi.zero_apply, map_zero]; exact hall k))
  let wu (i : Fin 4) : WithTop (Lex (Fin 2 → ℤ)) := (2 : ℕ) • (coord u i).orderTop + ↑(shift4 i)
  let wv (j : Fin 4) : WithTop (Lex (Fin 2 → ℤ)) := (2 : ℕ) • (coord v j).orderTop + ↑(shift4 j)
  obtain ⟨r, hr_ne, hr_min⟩ := withTop_orderTop_strict_min_unique (hex_nz u hu0)
  obtain ⟨s, hs_ne, hs_min⟩ := withTop_orderTop_strict_min_unique (hex_nz v hv0)
  let t : Fin 4 := xor4 r s
  have hterm_ord (p q : Fin 4) :
      (2 : ℕ) • (qFac xD yD p q * (coord u p * coord v q)).orderTop + ↑(shift4 (xor4 p q)) =
        wu p + wv q := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, nsmul_add, nsmul_add]
    have hfac := hahnQuaternion_fac_orderTop (D := D) p q
    calc (2 : ℕ) • (qFac xD yD p q).orderTop +
          ((2 : ℕ) • (coord u p).orderTop + (2 : ℕ) • (coord v q).orderTop) + ↑(shift4 (xor4 p q))
      _ = (2 : ℕ) • (coord u p).orderTop + (2 : ℕ) • (coord v q).orderTop +
            ((2 : ℕ) • (qFac xD yD p q).orderTop + ↑(shift4 (xor4 p q))) := by abel
      _ = wu p + wv q := by rw [hfac]; simp only [wu, wv]; abel
  have htsum : ∑ p : Fin 4, qFac xD yD p (xor4 t p) * (coord u p * coord v (xor4 t p)) = 0 := by
    rw [← hcoord_mul u v t, huv]; simp [coord]
  have htr : xor4 t r = s := (by decide : ∀ r s, xor4 (xor4 r s) r = s) r s
  have htx (p : Fin 4) : xor4 p (xor4 t p) = t := (by decide : ∀ t p, xor4 p (xor4 t p) = t) t p
  have hord_r : (qFac xD yD r (xor4 t r) * (coord u r * coord v (xor4 t r))).orderTop ≠ ⊤ := by
    intro htop; have h0 := hterm_ord r (xor4 t r)
    rw [htop, two_nsmul, WithTop.top_add, WithTop.top_add, htr] at h0
    exact WithTop.add_ne_top.mpr ⟨hr_ne, hs_ne⟩ h0.symm
  refine hahnSeries_sum_ne_zero (Finset.mem_univ r) hord_r (fun p _ hpr ↦ ?_) htsum
  have hlt_w := WithTop.add_lt_add_of_lt_of_le hs_ne (hr_min p hpr)
    (if h : xor4 t p = s then h ▸ le_rfl else le_of_lt (hs_min _ h))
  have h0 := hterm_ord r (xor4 t r); rw [htx r] at h0
  have h1 := hterm_ord p (xor4 t p); rw [htx p] at h1
  rw [← htr, ← h0, ← h1] at hlt_w
  exact lt_of_not_ge fun hge ↦ not_lt_of_ge (add_le_add (nsmul_le_nsmul_right hge 2)
    (le_refl (↑(shift4 t) : WithTop (Lex (Fin 2 → ℤ))))) hlt_w

/-- **Quaternion doubling step for central division algebras with first-kind involution**:
given a field `F` of characteristic `0` and a finite-dimensional central division `F`-algebra `D`
with first-kind involution, tensoring with the generic Hahn-series quaternion algebra over
`F' = HahnSeries (Lex (Fin 2 → ℤ)) F` produces a central division `F'`-algebra `D'` of degree
`2 * deg F D` with a first-kind involution of opposite parity and a skew-symmetric unit. -/
theorem exists_divisionRing_deg_two_mul_of_divisionRing (F : Type u) [Field F] [CharZero F]
    (D : Type u) [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    [StarRing D] [StarModule F D] :
    ∃ (F' : Type u) (_ : Field F') (_ : CharZero F') (D' : Type u) (_ : DivisionRing D')
      (_ : Algebra F' D') (_ : Algebra.IsCentral F' D') (_ : FiniteDimensional F' D')
      (_ : StarRing D') (_ : StarModule F' D'),
      deg F' D' = 2 * deg F D ∧ index F' D' = 2 * deg F D ∧
        (IsOrthogonalInvolution F D → IsSymplecticInvolution F' D') ∧
        (IsSymplecticInvolution F D → IsOrthogonalInvolution F' D') ∧
        ∃ u : D'ˣ, star (u : D') = -(u : D') := by
  let F' := HahnField (Lex (Fin 2 → ℤ)) F
  have _ : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  let x : F' := (hahnFieldEquiv _ F).symm (HahnSeries.single (toLex (![1, 0] : Fin 2 → ℤ)) 1)
  let y : F' := (hahnFieldEquiv _ F).symm (HahnSeries.single (toLex (![0, 1] : Fin 2 → ℤ)) 1)
  have hne (g : Lex (Fin 2 → ℤ)) : (hahnFieldEquiv _ F).symm (HahnSeries.single g (1 : F)) ≠ 0 :=
    fun h ↦ HahnSeries.single_ne_zero (a := g) (one_ne_zero (α := F))
      (by simpa using congrArg (hahnFieldEquiv _ F) h)
  have hx : x ≠ 0 := hne _; have hy : y ≠ 0 := hne _
  have ⟨_, _, hQsymp⟩ := isSymplecticInvolution_quaternionAlgebra (two_ne_zero (α := F')) hx hy
  let _ : StarRing (F' ⊗[F] D) := baseChangeStarRing F F' D
  let _ : StarModule F' (F' ⊗[F] D) := baseChangeStarModule F F' D
  let D' : Type u := (F' ⊗[F] D) ⊗[F'] ℍ[F',x,y]
  have _ : NoZeroDivisors D' := noZeroDivisors_hahnQuaternion F D
  have _ : IsDomain D' := {}; let _ : DivisionRing D' := divisionRingOfFiniteDimensional F' D'
  have hdegQ : deg F' ℍ[F',x,y] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)
  have hdegD' : deg F' D' = 2 * deg F D := by
    rw [deg_tensorProduct, deg_baseChange, hdegQ, mul_comm]
  let qI : ℍ[F',x,y]ˣ := ⟨⟨0, 1, 0, 0⟩, ⟨0, x⁻¹, 0, 0⟩,
    by apply _root_.QuaternionAlgebra.ext <;> simp [mul_inv_cancel₀ hx],
    by apply _root_.QuaternionAlgebra.ext <;> simp [mul_inv_cancel₀ hx]⟩
  let u : D'ˣ := ⟨(1 : F' ⊗[F] D) ⊗ₜ[F'] (qI : ℍ[F',x,y]),
    (1 : F' ⊗[F] D) ⊗ₜ[F'] ((qI⁻¹ : ℍ[F',x,y]ˣ) : ℍ[F',x,y]),
    by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv]; rfl,
    by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul]; rfl⟩
  have hu : star (u : D') = -(u : D') := by
    change star ((1 : F' ⊗[F] D) ⊗ₜ[F'] (⟨0, 1, 0, 0⟩ : ℍ[F',x,y])) = _
    rw [TensorProduct.star_tmul, star_one, show star (⟨0, 1, 0, 0⟩ : ℍ[F',x,y]) =
      -(⟨0, 1, 0, 0⟩ : ℍ[F',x,y]) by apply _root_.QuaternionAlgebra.ext <;> simp,
      TensorProduct.tmul_neg]
  refine ⟨F', inferInstance, inferInstance, D', inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hdegD',
    by rw [index_eq_deg_of_divisionRing D', hdegD'], ?_, ?_, ⟨u, hu⟩⟩
  · intro horth; rw [isSymplecticInvolution_tensorProduct_iff F' (F' ⊗[F] D) ℍ[F',x,y] two_ne_zero]
    exact ⟨fun _ ↦ hQsymp,
      fun _ ↦ (isOrthogonalInvolution_baseChange_iff F F' D two_ne_zero).mpr horth⟩
  · intro hsymp; rw [isOrthogonalInvolution_tensorProduct_iff F' (F' ⊗[F] D) ℍ[F',x,y] two_ne_zero]
    have h1 := (isSymplecticInvolution_iff_not_isOrthogonalInvolution F' (F' ⊗[F] D)
      two_ne_zero).mp ((isSymplecticInvolution_baseChange_iff F F' D two_ne_zero).mpr hsymp)
    have h2 := (isSymplecticInvolution_iff_not_isOrthogonalInvolution F' ℍ[F',x,y]
      two_ne_zero).mp hQsymp
    tauto

/-- For every `s : ℕ`, there exist a field `F : Type` of characteristic `0` and a finite-dimensional
central division `F`-algebra `D : Type` of degree `2 ^ s` carrying an **orthogonal** involution. -/
theorem exists_divisionRing_deg_two_pow_orthogonal (s : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (D : Type) (_ : DivisionRing D)
      (_ : Algebra F D) (_ : Algebra.IsCentral F D) (_ : FiniteDimensional F D)
      (_ : StarRing D) (_ : StarModule F D),
      deg F D = 2 ^ s ∧ index F D = 2 ^ s ∧ IsOrthogonalInvolution F D := by
  induction s with
  | zero =>
    refine ⟨ℚ, inferInstance, inferInstance, ℚ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, by rw [deg_self, pow_zero],
      by rw [index_eq_deg_of_divisionRing ℚ, deg_self, pow_zero], ?_⟩
    rw [isOrthogonalInvolution_iff, deg_self]
    change Module.finrank ℚ (selfAdjoint.submodule ℚ ℚ) = 1
    have htop : selfAdjoint.submodule ℚ ℚ = ⊤ :=
      Submodule.eq_top_iff'.mpr fun x ↦ star_trivial x
    rw [htop, finrank_top, Module.finrank_self]
  | succ s ih =>
    obtain ⟨F, _, _, D, _, _, _, _, _, _, hdeg, -, horth⟩ := ih
    obtain ⟨F', _, _, D', _, _, _, _, _, _, hdeg', hidx', hsymp', -, ⟨u, hu⟩⟩ :=
      exists_divisionRing_deg_two_mul_of_divisionRing F D
    exact ⟨F', inferInstance, inferInstance, D', inferInstance, inferInstance, inferInstance,
      inferInstance, twistedStarRing u (Or.inr hu), twistedStarModule u (Or.inr hu),
      hdeg'.trans (by rw [hdeg, pow_succ']), hidx'.trans (by rw [hdeg, pow_succ']),
      isOrthogonalInvolution_twistedStar_of_skew two_ne_zero (hsymp' horth) hu⟩

/-- For every `s ≥ 1`, there exist a field `F : Type` of characteristic `0` and a
finite-dimensional central division `F`-algebra `D : Type` of degree `2 ^ s` carrying a
**symplectic** involution. -/
theorem exists_divisionRing_deg_two_pow_symplectic {s : ℕ} (hs : 1 ≤ s) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (D : Type) (_ : DivisionRing D)
      (_ : Algebra F D) (_ : Algebra.IsCentral F D) (_ : FiniteDimensional F D)
      (_ : StarRing D) (_ : StarModule F D),
      deg F D = 2 ^ s ∧ index F D = 2 ^ s ∧ IsSymplecticInvolution F D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨F, _, _, D, _, _, _, _, _, _, hdeg, -, horth⟩ :=
    exists_divisionRing_deg_two_pow_orthogonal k
  obtain ⟨F', _, _, D', _, _, _, _, _, _, hdeg', hidx', hsymp', -, -⟩ :=
    exists_divisionRing_deg_two_mul_of_divisionRing F D
  exact ⟨F', inferInstance, inferInstance, D', inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hdeg'.trans (by rw [hdeg, pow_succ']),
    hidx'.trans (by rw [hdeg, pow_succ']), hsymp' horth⟩

private noncomputable def hahnParityAut (F : Type u) [Field F] :
    HahnSeries ℤ F ≃+* HahnSeries ℤ F :=
  let f : HahnSeries ℤ F → HahnSeries ℤ F := fun s ↦
    { coeff := fun n ↦ if Even n then s.coeff n else -s.coeff n
      isPWO_support' := s.isPWO_support.mono fun n hn ↦ by
        simp only [Function.mem_support, ne_eq] at hn ⊢; split_ifs at hn <;> simpa using hn }
  have hf_inv (s : HahnSeries ℤ F) : f (f s) = s := by ext n; dsimp [f]; split_ifs <;> simp
  { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv
    map_add' := fun _ _ ↦ by ext n; dsimp [f]; split_ifs <;> simp [add_comm]
    map_mul' := fun a b ↦ by
      ext n; change (if Even n then (a * b).coeff n else -(a * b).coeff n) = (f a * f b).coeff n
      rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
      have hsupp (s : HahnSeries ℤ F) : (f s).support = s.support := by
        ext k; simp only [HahnSeries.mem_support, ne_eq, f]; split_ifs <;> simp
      rw [show Finset.antidiagonal (f a).isPWO_support (f b).isPWO_support n =
        Finset.antidiagonal a.isPWO_support b.isPWO_support n by ext p; simp [hsupp]]
      split_ifs with hn
      · exact Finset.sum_congr rfl fun p hp ↦ by
          have hpe := Int.even_add.mp ((Finset.mem_antidiagonal.mp hp).2.2.symm ▸ hn)
          dsimp [f]; by_cases h1 : Even p.1 <;> simp [h1, hpe.mp, mt hpe.mpr]
      · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p hp ↦ by
          have hpe := mt Int.even_add.mpr ((Finset.mem_antidiagonal.mp hp).2.2.symm ▸ hn)
          dsimp [f]; by_cases h1 : Even p.1 <;> by_cases h2 : Even p.2 <;> simp_all }

/-- For every `s : ℕ`, there exist a quadratic Galois extension `L / F₀` of characteristic-`0`
fields (`finrank F₀ L = 2`, nontrivial automorphism `ι : L ≃ₐ[F₀] L`) and a finite-dimensional
central division `L`-algebra `D : Type` of degree `2 ^ s` carrying an `L / F₀`-**unitary**
involution. -/
theorem exists_divisionRing_deg_two_pow_unitary (s : ℕ) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : CharZero F₀) (L : Type) (_ : Field L) (_ : CharZero L)
      (_ : Algebra F₀ L) (_ : IsGalois F₀ L) (ι : L ≃ₐ[F₀] L) (D : Type) (_ : DivisionRing D)
      (_ : Algebra F₀ D) (_ : Algebra L D) (_ : IsScalarTower F₀ L D) (_ : Algebra.IsCentral L D)
      (_ : FiniteDimensional L D) (_ : StarRing D) (_ : IsUnitaryInvolution F₀ L ι D),
      Module.finrank F₀ L = 2 ∧ ι ≠ AlgEquiv.refl ∧ deg L D = 2 ^ s ∧ index L D = 2 ^ s := by
  obtain ⟨F, _, _, D₀, _, _, _, _, _, _, hdeg0, -, -⟩ :=
    exists_divisionRing_deg_two_pow_orthogonal s
  let L := HahnField ℤ F
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have _ : NoZeroDivisors (L ⊗[F] D₀) := Function.Injective.noZeroDivisors
    (hahnFieldTensorHom ℤ F D₀) (hahnFieldTensorHom_injective ℤ F D₀) (map_zero _) (map_mul _)
  have _ : IsDomain (L ⊗[F] D₀) := {}; let _ := divisionRingOfFiniteDimensional L (L ⊗[F] D₀)
  let τ : L ≃+* L := ((hahnFieldEquiv ℤ F).trans (hahnParityAut F)).trans (hahnFieldEquiv ℤ F).symm
  have hτ_inv (x : L) : τ (τ x) = x := (hahnFieldEquiv ℤ F).injective <| by
    ext n; change (if Even n then (if Even n then _ else _) else -(if Even n then _ else _)) = _
    split_ifs <;> simp
  have hτ_ne : τ ≠ RingEquiv.refl L := fun h ↦ by
    let t : L := (hahnFieldEquiv ℤ F).symm (HahnSeries.single (1 : ℤ) (1 : F))
    have h1 := congrArg (fun e : L ≃+* L ↦ (hahnFieldEquiv ℤ F (e t)).coeff 1) h
    have hτ1 : (hahnFieldEquiv ℤ F (τ t)).coeff 1 = -1 := by
      change (if Even (1 : ℤ) then (HahnSeries.single (1 : ℤ) (1 : F)).coeff 1
        else -(HahnSeries.single (1 : ℤ) (1 : F)).coeff 1) = -1; simp
    rw [hτ1, RingEquiv.refl_apply, RingEquiv.apply_symm_apply, HahnSeries.coeff_single_same] at h1
    exact (two_ne_zero (α := F))
      (one_add_one_eq_two.symm.trans (add_eq_zero_iff_eq_neg.mpr h1.symm))
  let G := Multiplicative (ZMod 2); let g0 : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hGc (g : G) : g = 1 ∨ g = g0 :=
    ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (Multiplicative.toAdd g)).imp
      (Multiplicative.toAdd.injective ·) (Multiplicative.toAdd.injective ·)
  have hg1 : g0 ≠ (1 : G) := by decide
  have hsq : g0 * g0 = (1 : G) := by decide
  let _ : MulSemiringAction G L :=
    { smul := fun g x ↦ if g = 1 then x else τ x
      one_smul := fun x ↦ by change (if (1 : G) = 1 then x else τ x) = x; simp
      mul_smul := fun g₁ g₂ x ↦ by
        change (if g₁ * g₂ = 1 then x else τ x) =
          if g₁ = 1 then (if g₂ = 1 then x else τ x) else τ (if g₂ = 1 then x else τ x)
        rcases hGc g₁ with rfl | rfl <;> rcases hGc g₂ with rfl | rfl <;> simp [hg1, hsq, hτ_inv]
      smul_zero := fun g ↦ by change (if g = 1 then (0 : L) else τ 0) = 0; split_ifs <;> simp
      smul_add := fun g x y ↦ by
        change (if g = 1 then x + y else τ (x + y)) =
          (if g = 1 then x else τ x) + (if g = 1 then y else τ y); split_ifs <;> simp
      smul_one := fun g ↦ by change (if g = 1 then (1 : L) else τ 1) = 1; split_ifs <;> simp
      smul_mul := fun g x y ↦ by
        change (if g = 1 then x * y else τ (x * y)) =
          (if g = 1 then x else τ x) * (if g = 1 then y else τ y); split_ifs <;> simp }
  have _ : FaithfulSMul G L := ⟨fun {g₁ g₂} h ↦ by
    rcases hGc g₁ with rfl | rfl <;> rcases hGc g₂ with rfl | rfl <;> try rfl
    · exact absurd (RingEquiv.ext fun x ↦ by
        have hx := h x; change x = if _ then x else τ x at hx; simpa [hg1] using hx.symm) hτ_ne
    · exact absurd (RingEquiv.ext fun x ↦ by
        have hx := h x; change (if _ then x else τ x) = x at hx; simpa [hg1] using hx) hτ_ne⟩
  let F₀ : Type := FixedPoints.subfield G L; have _ : IsGalois F₀ L := {}
  have _ : CharZero F₀ := ⟨fun _ _ h ↦ Nat.cast_injective (R := L)
    (by simpa only [map_natCast] using congrArg (algebraMap F₀ L) h)⟩
  have hfinL : Module.finrank F₀ L = 2 := by
    rw [FixedPoints.finrank_eq_card G L]; change Fintype.card (Multiplicative (ZMod 2)) = 2
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let ι : L ≃ₐ[F₀] L := MulSemiringAction.toAlgAut G F₀ L g0
  have hι_apply (x : L) : ι x = τ x := by change (if g0 = (1 : G) then x else τ x) = τ x; simp [hg1]
  have hι_ne : ι ≠ AlgEquiv.refl := fun h ↦
    hτ_ne (RingEquiv.ext fun x ↦ (hι_apply x).symm.trans (AlgEquiv.congr_fun h x))
  let hStarL : StarRing L := { star := τ, star_involutive := hτ_inv, star_add := map_add τ
                               star_mul := fun _ _ ↦ by rw [map_mul, mul_comm] }
  have hSMFL : @StarModule F L _ hStarL.toStar _ := ⟨fun c x ↦ (hahnFieldEquiv ℤ F).injective <| by
    ext n; change (if Even n then (hahnFieldEquiv ℤ F (c • x)).coeff n
      else -(hahnFieldEquiv ℤ F (c • x)).coeff n) = (hahnFieldEquiv ℤ F (c • τ x)).coeff n
    rw [hahnFieldEquiv_smul, hahnFieldEquiv_smul]
    change (if Even n then c * (hahnFieldEquiv ℤ F x).coeff n else -(c * _)) =
      c * (if Even n then (hahnFieldEquiv ℤ F x).coeff n else -_)
    split_ifs <;> simp⟩
  let hAlgF₀ : Algebra F₀ (L ⊗[F] D₀) := _root_.Algebra.compHom (L ⊗[F] D₀) (algebraMap F₀ L)
  have hTow : @IsScalarTower F₀ L (L ⊗[F] D₀) _ _ hAlgF₀.toSMul :=
    @IsScalarTower.of_algebraMap_eq' F₀ L (L ⊗[F] D₀) _ _ _ _ _ hAlgF₀ rfl
  let hStarD : StarRing (L ⊗[F] D₀) :=
    let _ : StarRing L := hStarL; let _ : StarModule F L := hSMFL; inferInstance
  have hUnitaryD : @IsUnitaryInvolution F₀ L _ _ _ ι (L ⊗[F] D₀) hStarD.toStar _ _ :=
    @IsUnitaryInvolution.of_star_smul F₀ L _ _ _ ι (L ⊗[F] D₀) hStarD.toStar _ _ _ fun l z ↦ by
      let _ : StarRing L := hStarL; let _ : StarModule F L := hSMFL
      induction z using TensorProduct.inductionOn with
      | tmul l' d =>
        change star ((l * l') ⊗ₜ[F] d) = (ι l * star l') ⊗ₜ[F] star d
        rw [TensorProduct.star_tmul]; change τ (l * l') ⊗ₜ[F] star d = _
        rw [map_mul, hι_apply]; rfl
      | add _ _ hz₁ hz₂ => rw [smul_add, @star_add (L ⊗[F] D₀) _ hStarD.toStarAddMonoid, hz₁, hz₂,
          @star_add (L ⊗[F] D₀) _ hStarD.toStarAddMonoid, smul_add]
  have hdegD : deg L (L ⊗[F] D₀) = 2 ^ s := (deg_baseChange _ _ _).trans hdeg0
  exact ⟨F₀, inferInstance, inferInstance, L, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, L ⊗[F] D₀, inferInstance, hAlgF₀, inferInstance, hTow, inferInstance,
    inferInstance, hStarD, hUnitaryD, hfinL, hι_ne, hdegD,
    by rw [index_eq_deg_of_divisionRing (L ⊗[F] D₀), hdegD]⟩

/-- **Existence of central division algebras of every `2`-power degree with all three involution
kinds**: for every `s : ℕ`, there exist characteristic-`0` central division algebras of degree and
Schur index `2 ^ s` carrying orthogonal, symplectic (when `1 ≤ s`), and unitary involutions. -/
theorem exists_divisionRing_deg_two_pow (s : ℕ) :
    (∃ (F : Type) (_ : Field F) (_ : CharZero F) (D : Type) (_ : DivisionRing D)
        (_ : Algebra F D) (_ : Algebra.IsCentral F D) (_ : FiniteDimensional F D)
        (_ : StarRing D) (_ : StarModule F D),
        deg F D = 2 ^ s ∧ index F D = 2 ^ s ∧ IsOrthogonalInvolution F D) ∧
      (1 ≤ s → ∃ (F : Type) (_ : Field F) (_ : CharZero F) (D : Type) (_ : DivisionRing D)
        (_ : Algebra F D) (_ : Algebra.IsCentral F D) (_ : FiniteDimensional F D)
        (_ : StarRing D) (_ : StarModule F D),
        deg F D = 2 ^ s ∧ index F D = 2 ^ s ∧ IsSymplecticInvolution F D) ∧
      (∃ (F₀ : Type) (_ : Field F₀) (_ : CharZero F₀) (L : Type) (_ : Field L) (_ : CharZero L)
        (_ : Algebra F₀ L) (_ : IsGalois F₀ L) (ι : L ≃ₐ[F₀] L) (D : Type) (_ : DivisionRing D)
        (_ : Algebra F₀ D) (_ : Algebra L D) (_ : IsScalarTower F₀ L D)
        (_ : Algebra.IsCentral L D) (_ : FiniteDimensional L D) (_ : StarRing D)
        (_ : IsUnitaryInvolution F₀ L ι D),
        Module.finrank F₀ L = 2 ∧ ι ≠ AlgEquiv.refl ∧ deg L D = 2 ^ s ∧ index L D = 2 ^ s) :=
  ⟨exists_divisionRing_deg_two_pow_orthogonal s,
   fun hs ↦ exists_divisionRing_deg_two_pow_symplectic hs,
   exists_divisionRing_deg_two_pow_unitary s⟩
end Multiquaternion
end PaperLib.Algebra
