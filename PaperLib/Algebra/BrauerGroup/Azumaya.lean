module

public import PaperLib.LinearAlgebra.LinearMap.BaseChange
public import PaperLib.RingTheory.Azumaya.Progenerator
public import Mathlib.Algebra.Azumaya.Basic
public import Mathlib.Algebra.Azumaya.Matrix
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Jacobson.Semiperfect

import TauCeti.Algebra.CentralSimple.Opposite
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Azumaya Algebras over Commutative Rings and Auslander-Goldman Ideal Theory

This module develops the foundational module-theoretic and ring-theoretic properties of Azumaya
algebras over an arbitrary commutative ring `R`, following Auslander and Goldman.

We first establish Bass's trace-ideal theorem for finitely generated, projective, faithful
`R`-modules `P`: the trace ideal `⨆ φ : Module.Dual R P, LinearMap.range φ` equals `⊤`, yielding
finite dual-element decompositions of `1 : R`, permanence of faithfulness under duals, base change,
and tensor products, and an `R`-linear retraction `φ : A →ₗ[R] R` with `φ 1 = 1` (splitting
`Algebra.linearMap R A` as an `R`-module direct summand) for every finitely generated, projective,
faithful `R`-algebra `A`.

From the unit retraction we deduce unconditional centrality `Algebra.IsCentral R A` for every
Azumaya `R`-algebra `A` (dropping Mathlib's freeness hypothesis), construct the Auslander-Goldman
order isomorphism `Ideal R ≃o TwoSidedIdeal A`, characterize simplicity of `A` by `IsField R`, and
identify Azumaya `K`-algebras over a field `K` with finite-dimensional central simple `K`-algebras.
Finally, we construct endomorphism algebra equivalences for finite projective modules, prove closure
of `IsAzumaya` under opposite algebras, tensor products, scalar extension, and endomorphism
algebras, and exhibit active positive and negative witnesses over `ℤ`.

## Main declarations

* `Module.Projective.traceIdeal_eq_top`: `Module.traceIdeal R P = ⊤` for finitely generated,
  projective, faithful `P`.
* `Module.Projective.exists_finset_sum_dual_apply_eq_one`: finite dual decomposition
  `∑ i, φ i (p i) = 1` for finitely generated, projective, faithful `P`.
* `Module.Projective.faithfulSMul_dual`, `Module.Projective.faithfulSMul_baseChange`,
  `Module.Projective.faithfulSMul_tensorProduct`: permanence of `FaithfulSMul` under dualization,
  scalar extension, and tensor product.
* `Module.Projective.range_applyₗ_one_eq_top`, `Module.Projective.exists_linearMap_one_eq_one`,
  `Module.Projective.exists_comp_algebraLinearMap_eq_id`,
  `Module.Projective.exists_isCompl_range_algebraLinearMap`,
  `Module.Projective.comap_algebraMap_smul_top`: unit evaluation surjectivity, existence of
  `φ : A →ₗ[R] R` with `φ 1 = 1`, `R`-linear split injectivity and direct-summand complement for
  `Algebra.linearMap R A`, and contraction identity `(I • ⊤) ∩ R = I`.
* `IsAzumaya.isCentral`, `IsAzumaya.algebraMap_injective`,
  `IsAzumaya.range_algebraMap_eq_center`: unconditional centrality `Algebra.IsCentral R A`,
  injectivity of `algebraMap R A`, and `Set.range (algebraMap R A) = Subalgebra.center R A`.
* `IsAzumaya.idealToTwoSidedIdeal`, `IsAzumaya.twoSidedIdealToIdeal`, `IsAzumaya.idealOrderIso`:
  the Auslander-Goldman order isomorphism `Ideal R ≃o TwoSidedIdeal A`.
* `IsAzumaya.nontrivial_iff`, `IsAzumaya.isSimpleRing_iff_isField`: `Nontrivial A ↔ Nontrivial R`
  and unconditional `IsSimpleRing A ↔ IsField R`.
* `isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional`: over a field `K`, Azumaya
  algebras coincide with finite-dimensional central simple `K`-algebras.
* `LinearMap.tensorProductEndAlgEquiv`, `LinearMap.endMulOppositeAlgEquivDualEnd`: bundled
  endomorphism algebra equivalences for finite projective modules (alongside re-exported
  `LinearMap.baseChangeEndAlgEquiv` from `PaperLib.LinearAlgebra.LinearMap.BaseChange` and
  `Module.endTensorEndAlgEquiv` from `PaperLib.RingTheory.Azumaya.Progenerator`).
* `IsAzumaya.mulOpposite`, `IsAzumaya.tensorProduct`, `IsAzumaya.baseChange`: closure properties
  of `IsAzumaya` (alongside re-exported `IsAzumaya.moduleEnd` from
  `PaperLib.RingTheory.Azumaya.Progenerator`).
* `isAzumaya_matrix_two_int`, `not_isAzumaya_dualNumber_int`: active positive and negative
  witnesses over `ℤ`.
-/

public section

open scoped TensorProduct
open MulOpposite

/-! ### Bass trace ideal, split unit retraction, and faithfulness permanence -/

namespace Module.Projective

section FaithfulProjective

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]

private lemma smul_top_ne_top_of_isMaximal [Module.Finite R P] [FaithfulSMul R P]
    {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) :
    𝔪 • (⊤ : Submodule R P) ≠ ⊤ := by
  intro htop
  have hle : (⊤ : Submodule R P) ≤ 𝔪 • (⊤ : Submodule R P) := htop.symm.le
  obtain ⟨r, hr𝔪, hr0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 ⊤ Module.Finite.fg_top hle
  have hr : r = 0 :=
    eq_of_smul_eq_smul (α := P) fun p ↦ by rw [hr0 p Submodule.mem_top, zero_smul]
  have h1 : (1 : R) ∈ 𝔪 := by
    simpa [hr] using 𝔪.neg_mem hr𝔪
  exact h𝔪.ne_top (𝔪.eq_top_of_isUnit_mem h1 isUnit_one)

private lemma exists_dual_mk_eq_one_of_notMem_smul_top [Module.Projective R P]
    {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) {p₀ : P} (hp₀ : p₀ ∉ 𝔪 • (⊤ : Submodule R P)) :
    ∃ φ : Module.Dual R P, Ideal.Quotient.mk 𝔪 (φ p₀) = 1 := by
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let N : Submodule R P := 𝔪 • ⊤
  have hmk : N.mkQ p₀ ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let g : R →ₗ[R] P →ₗ[R] P ⧸ N :=
    (LinearMap.compRight R N.mkQ).comp (LinearMap.lsmul R P)
  have hg : 𝔪 ≤ LinearMap.ker g := fun r hr ↦ LinearMap.ext fun p ↦ by
    simp only [g, LinearMap.coe_comp, Function.comp_apply, LinearMap.compRight_apply,
      LinearMap.lsmul_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)
  let barG : (R ⧸ 𝔪) →ₗ[R] P →ₗ[R] P ⧸ N := 𝔪.liftQ g hg
  have h1p₀ : ((1 : R ⧸ 𝔪) ⊗ₜ[R] p₀ : (R ⧸ 𝔪) ⊗[R] P) ≠ 0 := by
    intro hz
    have eval0 := congrArg (TensorProduct.lift barG) hz
    have eval1 : TensorProduct.lift barG ((1 : R ⧸ 𝔪) ⊗ₜ[R] p₀) = N.mkQ p₀ := by
      change barG (Ideal.Quotient.mk 𝔪 1) p₀ = N.mkQ p₀
      change g 1 p₀ = N.mkQ p₀
      simp [g]
    exact hmk (by simpa [eval1] using eval0)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (R ⧸ 𝔪) h1p₀
  let ψR : P →ₗ[R] R ⧸ 𝔪 :=
    (ψ.restrictScalars R).comp (TensorProduct.mk R (R ⧸ 𝔪) P 1)
  obtain ⟨φ, hφ⟩ :=
    Module.projective_lifting_property 𝔪.mkQ ψR (Submodule.mkQ_surjective 𝔪)
  refine ⟨φ, ?_⟩
  have happ := DFunLike.congr_fun hφ p₀
  simpa [ψR, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk, hψ] using happ

variable (R P) in
/-- For a finitely generated, projective, faithful `R`-module `P`, the Bass trace ideal
`Module.traceIdeal R P` equals the unit ideal `⊤`. -/
theorem traceIdeal_eq_top [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P] :
    Module.traceIdeal R P = ⊤ :=
  Module.isGenerator_iff_traceIdeal_eq_top.mp
    ((Module.isProgenerator_iff_faithfulSMul (R := R) (P := P)).mpr inferInstance).toIsGenerator

variable (R P) in
/-- If `P` is a finitely generated, projective, faithful `R`-module, then `P` is a generator of
the category of `R`-modules (`TauCeti.Module.IsGenerator R P`). -/
theorem isGenerator_of_faithfulSMul [Module.Finite R P] [Module.Projective R P]
    [FaithfulSMul R P] :
    TauCeti.Module.IsGenerator R P :=
  ((Module.isProgenerator_iff_faithfulSMul (R := R) (P := P)).mpr inferInstance).toIsGenerator

variable (R P) in
/-- If `P` is a finitely generated, projective, faithful `R`-module, then `1 : R` is a finite sum
`∑ i, φ i (p i)` with `φ i : Module.Dual R P` and `p i : P`. -/
theorem exists_finset_sum_dual_apply_eq_one [Module.Finite R P] [Module.Projective R P]
    [FaithfulSMul R P] :
    ∃ (n : ℕ) (φ : Fin n → Module.Dual R P) (p : Fin n → P), ∑ i, φ i (p i) = 1 :=
  Module.mem_traceIdeal_iff.mp (by simp [traceIdeal_eq_top R P])

variable (R P) in
/-- If `P` is a finitely generated, projective, faithful `R`-module, then its dual module
`Module.Dual R P` is faithful over `R`. -/
theorem faithfulSMul_dual [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P] :
    FaithfulSMul R (Module.Dual R P) := by
  refine ⟨fun {r₁ r₂} hr ↦ ?_⟩
  rw [← sub_eq_zero]
  set r := r₁ - r₂
  obtain ⟨n, φ, p, hsum⟩ := exists_finset_sum_dual_apply_eq_one R P
  have hi : ∀ i : Fin n, r * φ i (p i) = 0 := fun i ↦ by
    have h0 := LinearMap.congr_fun (hr (φ i)) (p i)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← sub_eq_zero, ← sub_mul] at h0
    exact h0
  calc
    r = r * 1 := (mul_one r).symm
    _ = r * ∑ i, φ i (p i) := by rw [hsum]
    _ = ∑ i, r * φ i (p i) := Finset.mul_sum _ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ hi i

variable (R P) in
/-- Scalar extension along any commutative `R`-algebra `S` preserves faithfulness of a finitely
generated, projective, faithful `R`-module `P`. -/
theorem faithfulSMul_baseChange (S : Type*) [CommRing S] [Algebra R S]
    [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P] :
    FaithfulSMul S (S ⊗[R] P) := by
  refine ⟨fun {s₁ s₂} hs ↦ ?_⟩
  obtain ⟨n, φ, p, hsum⟩ := exists_finset_sum_dual_apply_eq_one R P
  have hi : ∀ i : Fin n, s₁ * algebraMap R S (φ i (p i)) = s₂ * algebraMap R S (φ i (p i)) :=
    fun i ↦ by
      have h0 := congrArg (Module.Dual.baseChange S (φ i)) (hs (1 ⊗ₜ[R] p i))
      simpa [TensorProduct.smul_tmul', Module.Dual.baseChange_apply_tmul, Algebra.smul_def,
        mul_comm] using h0
  calc
    s₁ = s₁ * 1 := (mul_one s₁).symm
    _ = s₁ * algebraMap R S (∑ i, φ i (p i)) := by rw [hsum, map_one]
    _ = ∑ i, s₁ * algebraMap R S (φ i (p i)) := by simp [map_sum, Finset.mul_sum]
    _ = ∑ i, s₂ * algebraMap R S (φ i (p i)) := Finset.sum_congr rfl fun i _ ↦ hi i
    _ = s₂ * algebraMap R S (∑ i, φ i (p i)) := by simp [map_sum, Finset.mul_sum]
    _ = s₂ * 1 := by rw [hsum, map_one]
    _ = s₂ := mul_one s₂

variable (R P) in
/-- The tensor product of two finitely generated, projective, faithful `R`-modules is faithful
over `R`. -/
theorem faithfulSMul_tensorProduct (Q : Type*) [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [FaithfulSMul R P]
    [Module.Finite R Q] [Module.Projective R Q] [FaithfulSMul R Q] :
    FaithfulSMul R (P ⊗[R] Q) := by
  refine ⟨fun {r₁ r₂} hr ↦ ?_⟩
  rw [← sub_eq_zero]
  set r := r₁ - r₂
  have hkill : ∀ z : P ⊗[R] Q, r • z = 0 := fun z ↦ by
    rw [sub_smul, hr z, sub_self]
  obtain ⟨m, φ, p, hP⟩ := exists_finset_sum_dual_apply_eq_one R P
  obtain ⟨n, ψ, q, hQ⟩ := exists_finset_sum_dual_apply_eq_one R Q
  have hij : ∀ (i : Fin m) (j : Fin n), r * (φ i (p i) * ψ j (q j)) = 0 := fun i j ↦ by
    let f : P ⊗[R] Q →ₗ[R] R := TensorProduct.dualDistrib R P Q (φ i ⊗ₜ[R] ψ j)
    have h0 := congrArg f (hkill (p i ⊗ₜ[R] q j))
    simpa [f, map_smul, smul_eq_mul, mul_assoc] using h0
  calc
    r = r * (1 * 1) := by ring
    _ = r * ((∑ i, φ i (p i)) * (∑ j, ψ j (q j))) := by rw [hP, hQ]
    _ = ∑ i, ∑ j, r * (φ i (p i) * ψ j (q j)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hij i j

end FaithfulProjective

section FaithfulAlgebra

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
  [Module.Finite R A] [Module.Projective R A] [FaithfulSMul R A]

/-- For a finitely generated, projective, faithful `R`-algebra `A`, the evaluation ideal
`{φ 1 | φ : Module.Dual R A}` equals `⊤`. -/
theorem range_applyₗ_one_eq_top :
    LinearMap.range (LinearMap.applyₗ (R := R) (M₂ := R) (1 : A)) = ⊤ := by
  let evOne : Module.Dual R A →ₗ[R] R := LinearMap.applyₗ (R := R) (M₂ := R) (1 : A)
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (LinearMap.range evOne) hne
  have h1not : (1 : A) ∉ 𝔪 • (⊤ : Submodule R A) := by
    intro h1mem
    apply smul_top_ne_top_of_isMaximal (P := A) h𝔪
    refine le_antisymm Submodule.smul_le_right fun a _ ↦ ?_
    let mulRightA : A →ₗ[R] A := LinearMap.mulRight R a
    have hmap : mulRightA 1 ∈ 𝔪 • (⊤ : Submodule R A) := by
      refine Submodule.smul_induction_on h1mem ?_ ?_
      · intro r hr x _
        simpa [mulRightA] using Submodule.smul_mem_smul hr (Submodule.mem_top : x * a ∈ ⊤)
      · intro x y hx hy
        simpa [map_add] using add_mem hx hy
    simpa [mulRightA] using hmap
  obtain ⟨φ, hφ⟩ := exists_dual_mk_eq_one_of_notMem_smul_top h𝔪 h1not
  have hmem : φ 1 ∈ 𝔪 := hle ⟨φ, rfl⟩
  have hzero : Ideal.Quotient.mk 𝔪 (φ 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  exact zero_ne_one (hzero.symm.trans hφ)

/-- Every finitely generated, projective, faithful `R`-algebra `A` admits an `R`-linear functional
`φ : A →ₗ[R] R` sending `1 : A` to `1 : R`. -/
theorem exists_linearMap_one_eq_one : ∃ φ : A →ₗ[R] R, φ 1 = 1 := by
  have h1 : (1 : R) ∈ LinearMap.range (LinearMap.applyₗ (R := R) (M₂ := R) (1 : A)) := by
    rw [range_applyₗ_one_eq_top R A]
    exact Submodule.mem_top
  rcases h1 with ⟨φ, hφ⟩
  exact ⟨φ, hφ⟩

/-- For a finitely generated, projective, faithful `R`-algebra `A`, the structure map
`Algebra.linearMap R A` is an `R`-linearly split injection. -/
theorem exists_comp_algebraLinearMap_eq_id :
    ∃ φ : A →ₗ[R] R, φ.comp (Algebra.linearMap R A) = LinearMap.id := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_one_eq_one R A
  refine ⟨φ, LinearMap.ext fun r ↦ ?_⟩
  rw [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    map_smul, hφ, smul_eq_mul, mul_one, LinearMap.id_apply]

/-- For a finitely generated, projective, faithful `R`-algebra `A`, the image `R · 1_A` of
`Algebra.linearMap R A` is an `R`-module direct summand of `A`. -/
theorem exists_isCompl_range_algebraLinearMap :
    ∃ Q : Submodule R A, IsCompl (LinearMap.range (Algebra.linearMap R A)) Q := by
  obtain ⟨φ, hφ⟩ := exists_comp_algebraLinearMap_eq_id R A
  refine ⟨LinearMap.ker φ, IsCompl.of_eq ?_ ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨⟨r, rfl⟩, hxker⟩
    have hr0 : r = 0 := by
      have happ := LinearMap.congr_fun hφ r
      rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hxker] at happ
      exact happ.symm
    simp [hr0]
  · rw [eq_top_iff]
    intro x _
    have hmem₁ : Algebra.linearMap R A (φ x) ∈ LinearMap.range (Algebra.linearMap R A) :=
      ⟨φ x, rfl⟩
    have hmem₂ : x - Algebra.linearMap R A (φ x) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub]
      have happ := LinearMap.congr_fun hφ (φ x)
      rw [LinearMap.comp_apply, LinearMap.id_apply] at happ
      exact sub_eq_zero.mpr happ.symm
    have hsum := Submodule.add_mem_sup hmem₁ hmem₂
    simpa using hsum

variable {R A} in
/-- For a finitely generated, projective, faithful `R`-algebra `A` and any ideal `I` of `R`,
contracting `I • (⊤ : Submodule R A)` along `Algebra.linearMap R A` recovers `I`. -/
@[grind =]
theorem comap_algebraMap_smul_top (I : Ideal R) :
    (I • (⊤ : Submodule R A)).comap (Algebra.linearMap R A) = I := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_one_eq_one R A
  refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · change algebraMap R A r ∈ I • (⊤ : Submodule R A) at hr
    have hφI : ∀ x ∈ I • (⊤ : Submodule R A), φ x ∈ I := fun x hx ↦
      Submodule.smul_induction_on hx
        (fun c hc y _ ↦ by simpa [smul_eq_mul] using I.mul_mem_right (φ y) hc)
        (fun x y hx hy ↦ by simpa [map_add] using I.add_mem hx hy)
    have hφr : φ (algebraMap R A r) = r := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul, mul_one]
    exact hφr ▸ hφI (algebraMap R A r) hr
  · change algebraMap R A r ∈ I • (⊤ : Submodule R A)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem_smul hr Submodule.mem_top

end FaithfulAlgebra

end Module.Projective

/-! ### Unconditional centrality and Auslander-Goldman ideal correspondence -/

namespace IsAzumaya

section IdealCorrespondenceDefs

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

private lemma mul_left_mem_smul_top (I : Ideal R) (a : A) {x : A}
    (hx : x ∈ I • (⊤ : Submodule R A)) :
    a * x ∈ I • (⊤ : Submodule R A) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [Algebra.mul_smul_comm]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y₁ y₂ hy₁ hy₂
    rw [mul_add]
    exact add_mem hy₁ hy₂

private lemma mul_right_mem_smul_top (I : Ideal R) (a : A) {x : A}
    (hx : x ∈ I • (⊤ : Submodule R A)) :
    x * a ∈ I • (⊤ : Submodule R A) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y₁ y₂ hy₁ hy₂
    rw [add_mul]
    exact add_mem hy₁ hy₂

/-- Extension of an ideal `I` of `R` to the two-sided ideal `I • A` of an `R`-algebra `A`, whose
underlying set is `((I • (⊤ : Submodule R A) : Submodule R A) : Set A)`. -/
def idealToTwoSidedIdeal (I : Ideal R) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' ((I • (⊤ : Submodule R A) : Submodule R A) : Set A)
    (zero_mem _)
    (fun hx hy ↦ add_mem hx hy)
    (fun hx ↦ neg_mem hx)
    (fun {x _} hy ↦ mul_left_mem_smul_top R A I x hy)
    (fun {_ y} hx ↦ mul_right_mem_smul_top R A I y hx)

/-- Unfolding equation for the carrier set of `IsAzumaya.idealToTwoSidedIdeal`. -/
theorem idealToTwoSidedIdeal_def (I : Ideal R) :
    (idealToTwoSidedIdeal R A I : Set A) =
      ((I • (⊤ : Submodule R A) : Submodule R A) : Set A) :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

variable {R A} in
/-- Membership in `IsAzumaya.idealToTwoSidedIdeal R A I` is membership in `I • ⊤`. -/
@[simp, grind =]
theorem mem_idealToTwoSidedIdeal_iff {I : Ideal R} {x : A} :
    x ∈ idealToTwoSidedIdeal R A I ↔ x ∈ I • (⊤ : Submodule R A) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Contraction of a two-sided ideal `J` of an `R`-algebra `A` to an ideal of `R` along
`algebraMap R A`. -/
def twoSidedIdealToIdeal (J : TwoSidedIdeal A) : Ideal R where
  carrier := {r : R | algebraMap R A r ∈ J}
  zero_mem' := by simp
  add_mem' {r₁ r₂} hr₁ hr₂ := by
    change algebraMap R A (r₁ + r₂) ∈ J
    rw [map_add]
    exact J.add_mem hr₁ hr₂
  smul_mem' c {r} hr := by
    change algebraMap R A (c • r) ∈ J
    rw [smul_eq_mul, map_mul]
    exact J.mul_mem_left _ _ hr

/-- Unfolding equation for the carrier set of `IsAzumaya.twoSidedIdealToIdeal`. -/
theorem twoSidedIdealToIdeal_def (J : TwoSidedIdeal A) :
    (twoSidedIdealToIdeal R A J : Set R) = {r : R | algebraMap R A r ∈ J} := by
  rfl

variable {R A} in
/-- An element `r : R` lies in `IsAzumaya.twoSidedIdealToIdeal R A J` iff `algebraMap R A r ∈ J`. -/
@[simp, grind =]
theorem mem_twoSidedIdealToIdeal_iff {J : TwoSidedIdeal A} {r : R} :
    r ∈ twoSidedIdealToIdeal R A J ↔ algebraMap R A r ∈ J :=
  Iff.rfl

end IdealCorrespondenceDefs

section CentralAndIdeals

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A]

/-- Every Azumaya algebra `A` over a commutative ring `R` is central over `R`, with no freeness
assumption on `A`. -/
instance isCentral : Algebra.IsCentral R A where
  out z hz := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_linearMap_one_eq_one R A
    let T : Module.End R A := (Algebra.linearMap R A).comp φ
    obtain ⟨u, hu⟩ := (IsAzumaya.bij (R := R) (A := A)).surjective T
    have hcomm : ∀ w : A ⊗[R] Aᵐᵒᵖ, Commute (z ⊗ₜ[R] (1 : Aᵐᵒᵖ)) w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          Subalgebra.mem_center_iff.mp hz a]
      | add x y hx hy => exact hx.add_right hy
    have hcomm_end : Commute (AlgHom.mulLeftRight R A (z ⊗ₜ[R] 1)) T := by
      rw [← hu]
      exact (hcomm u).map (AlgHom.mulLeftRight R A)
    have heval := LinearMap.congr_fun hcomm_end.eq 1
    simp only [mul_apply_eq_comp, AlgHom.mulLeftRight_apply, unop_one, mul_one, T,
      LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, hφ, map_one] at heval
    exact ⟨φ z, heval.symm⟩

/-- For any Azumaya `R`-algebra `A`, the structure map `algebraMap R A` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R A) :=
  FaithfulSMul.algebraMap_injective R A

/-- For any Azumaya `R`-algebra `A`, the image of `algebraMap R A` equals the center of `A`. -/
theorem range_algebraMap_eq_center :
    Set.range (algebraMap R A) = (Subalgebra.center R A : Set A) := by
  rw [← Algebra.coe_bot, le_antisymm bot_le (IsAzumaya.isCentral R A).out]

private lemma algebraMap_apply_mem_twoSidedIdeal (J : TwoSidedIdeal A) (ψ : Module.Dual R A)
    {x : A} (hx : x ∈ J) :
    algebraMap R A (ψ x) ∈ J := by
  let S : Module.End R A := (Algebra.linearMap R A).comp ψ
  obtain ⟨u, hu⟩ := (IsAzumaya.bij (R := R) (A := A)).surjective S
  have hmem : ∀ w : A ⊗[R] Aᵐᵒᵖ, AlgHom.mulLeftRight R A w x ∈ J := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [AlgHom.mulLeftRight_apply]
      exact J.mul_mem_right _ b.unop (J.mul_mem_left a x hx)
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, LinearMap.add_apply]
      exact J.add_mem hw₁ hw₂
  have hSx : S x ∈ J := hu ▸ hmem u
  simpa [S] using hSx

private lemma idealToTwoSidedIdeal_twoSidedIdealToIdeal (J : TwoSidedIdeal A) :
    idealToTwoSidedIdeal R A (twoSidedIdealToIdeal R A J) = J := by
  ext x
  rw [mem_idealToTwoSidedIdeal_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      rw [Algebra.smul_def]
      exact J.mul_mem_right _ y hr
    · intro y₁ y₂ hy₁ hy₂
      exact J.add_mem hy₁ hy₂
  · obtain ⟨t, ht⟩ := (dualTensorHom_bijective (R := R) (M := A) (N := A)).surjective LinearMap.id
    obtain ⟨s, hts⟩ := TensorProduct.exists_finset t
    have hx_eq : ∑ p ∈ s, p.1 x • p.2 = x := by
      have h1 := LinearMap.congr_fun ht x
      rw [hts, map_sum, LinearMap.coe_sum, Finset.sum_apply] at h1
      simpa [dualTensorHom_apply] using h1
    rw [← hx_eq]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [mem_twoSidedIdealToIdeal_iff]
    exact algebraMap_apply_mem_twoSidedIdeal R A J p.1 hx

private lemma twoSidedIdealToIdeal_idealToTwoSidedIdeal (I : Ideal R) :
    twoSidedIdealToIdeal R A (idealToTwoSidedIdeal R A I) = I := by
  ext r
  rw [mem_twoSidedIdealToIdeal_iff, mem_idealToTwoSidedIdeal_iff]
  exact SetLike.ext_iff.mp (Module.Projective.comap_algebraMap_smul_top (R := R) (A := A) I) r

/-- The Auslander-Goldman ideal correspondence: extension `I ↦ I • A` and contraction
`J ↦ (algebraMap R A)⁻¹(J)` form an order isomorphism `Ideal R ≃o TwoSidedIdeal A` for any Azumaya
`R`-algebra `A`. -/
def idealOrderIso : Ideal R ≃o TwoSidedIdeal A where
  toFun := idealToTwoSidedIdeal R A
  invFun := twoSidedIdealToIdeal R A
  left_inv := twoSidedIdealToIdeal_idealToTwoSidedIdeal R A
  right_inv := idealToTwoSidedIdeal_twoSidedIdealToIdeal R A
  map_rel_iff' {I₁ I₂} := by
    change idealToTwoSidedIdeal R A I₁ ≤ idealToTwoSidedIdeal R A I₂ ↔ I₁ ≤ I₂
    refine ⟨fun h r hr ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [← twoSidedIdealToIdeal_idealToTwoSidedIdeal R A I₂, mem_twoSidedIdealToIdeal_iff]
      apply h
      rw [← mem_twoSidedIdealToIdeal_iff, twoSidedIdealToIdeal_idealToTwoSidedIdeal R A I₁]
      exact hr
    · rw [mem_idealToTwoSidedIdeal_iff] at hx ⊢
      exact Submodule.smul_mono_left h hx

/-- Forward direction of `IsAzumaya.idealOrderIso` equals `IsAzumaya.idealToTwoSidedIdeal`. -/
theorem idealOrderIso_def (I : Ideal R) :
    idealOrderIso R A I = idealToTwoSidedIdeal R A I := by
  rfl

/-- Inverse direction of `IsAzumaya.idealOrderIso` equals `IsAzumaya.twoSidedIdealToIdeal`. -/
theorem idealOrderIso_symm_def (J : TwoSidedIdeal A) :
    (idealOrderIso R A).symm J = twoSidedIdealToIdeal R A J := by
  rfl

variable {R A} in
/-- Membership characterization for `IsAzumaya.idealOrderIso R A I`. -/
@[simp, grind =]
theorem mem_idealOrderIso_apply_iff {I : Ideal R} {x : A} :
    x ∈ idealOrderIso R A I ↔ x ∈ I • (⊤ : Submodule R A) :=
  mem_idealToTwoSidedIdeal_iff

variable {R A} in
/-- Membership characterization for `(IsAzumaya.idealOrderIso R A).symm J`. -/
@[simp, grind =]
theorem mem_idealOrderIso_symm_apply_iff {J : TwoSidedIdeal A} {r : R} :
    r ∈ (idealOrderIso R A).symm J ↔ algebraMap R A r ∈ J :=
  Iff.rfl

/-- `IsAzumaya.idealOrderIso` sends `⊥` to `⊥`. -/
@[grind =]
theorem idealOrderIso_bot : idealOrderIso R A ⊥ = ⊥ :=
  (idealOrderIso R A).map_bot

/-- `IsAzumaya.idealOrderIso` sends `⊤` to `⊤`. -/
@[grind =]
theorem idealOrderIso_top : idealOrderIso R A ⊤ = ⊤ :=
  (idealOrderIso R A).map_top

variable {R A} in
/-- An Azumaya `R`-algebra `A` is nontrivial if and only if the base ring `R` is nontrivial. -/
theorem nontrivial_iff : Nontrivial A ↔ Nontrivial R :=
  ⟨fun _ ↦ (algebraMap R A).domain_nontrivial,
    fun _ ↦ Function.Injective.nontrivial (FaithfulSMul.algebraMap_injective R A)⟩

variable {R A} in
/-- An Azumaya `R`-algebra `A` is a simple ring if and only if `R` is a field (when `R` is trivial,
both sides are false). -/
theorem isSimpleRing_iff_isField : IsSimpleRing A ↔ IsField R := by
  rw [isSimpleRing_iff, Ring.isField_iff_isSimpleOrder_ideal]
  exact ⟨fun _ ↦ (idealOrderIso R A).isSimpleOrder,
    fun _ ↦ (idealOrderIso R A).symm.isSimpleOrder⟩

end CentralAndIdeals

end IsAzumaya

section FieldCharacterization

/-- Over a field `K`, a `K`-algebra `A` is an Azumaya `K`-algebra if and only if `A` is central,
simple, and finite-dimensional over `K`. -/
theorem isAzumaya_iff_isCentral_and_isSimpleRing_and_finiteDimensional
    {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    IsAzumaya K A ↔ Algebra.IsCentral K A ∧ IsSimpleRing A ∧ FiniteDimensional K A := by
  refine ⟨fun h ↦ ?_, fun ⟨hC, hS, hF⟩ ↦ IsSimpleRing.isAzumaya K A⟩
  exact ⟨IsAzumaya.isCentral K A,
    (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := A)).mpr (Field.toIsField K),
    inferInstance⟩

end FieldCharacterization

/-! ### Endomorphism algebra equivalences for finite projective modules -/

namespace LinearMap

section EndEquivs

/-- For finite projective `R`-modules `P` and `Q`, the tensor product of their endomorphism
algebras is canonically isomorphic as an `R`-algebra to `Module.End R (P ⊗[R] Q)` (delegating to
`Module.endTensorEndAlgEquiv`). -/
noncomputable def tensorProductEndAlgEquiv (R P Q : Type*) [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q] :
    Module.End R P ⊗[R] Module.End R Q ≃ₐ[R] Module.End R (P ⊗[R] Q) :=
  Module.endTensorEndAlgEquiv R P Q

/-- Unfolding characterization of `LinearMap.tensorProductEndAlgEquiv` via `homTensorHomEquiv`. -/
theorem tensorProductEndAlgEquiv_def {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (x : Module.End R P ⊗[R] Module.End R Q) :
    tensorProductEndAlgEquiv R P Q x = homTensorHomEquiv R P Q P Q x :=
  DFunLike.congr_fun (Module.endTensorEndAlgEquiv_toLinearEquiv R P Q) x

/-- Evaluation of `LinearMap.tensorProductEndAlgEquiv` on pure tensors. -/
@[simp, grind =]
theorem tensorProductEndAlgEquiv_tmul_apply {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (f : Module.End R P) (g : Module.End R Q) (p : P) (q : Q) :
    tensorProductEndAlgEquiv R P Q (f ⊗ₜ[R] g) (p ⊗ₜ[R] q) = f p ⊗ₜ[R] g q :=
  Module.endTensorEndAlgEquiv_tmul_apply_tmul R P Q f g p q

/-- Inverse evaluation of `LinearMap.tensorProductEndAlgEquiv` on `TensorProduct.map f g`. -/
@[simp, grind =]
theorem tensorProductEndAlgEquiv_symm_map {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (f : Module.End R P) (g : Module.End R Q) :
    (tensorProductEndAlgEquiv R P Q).symm (TensorProduct.map f g) = f ⊗ₜ[R] g :=
  (tensorProductEndAlgEquiv R P Q).symm_apply_eq.mpr
    (TensorProduct.ext' fun p q ↦ (tensorProductEndAlgEquiv_tmul_apply f g p q).symm)

/-- Evaluation of `LinearMap.baseChangeEndAlgEquiv` on pure tensors. -/
@[grind =]
theorem baseChangeEndAlgEquiv_tmul_apply {R S P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (s t : S) (f : Module.End R P) (p : P) :
    baseChangeEndAlgEquiv R S P (s ⊗ₜ[R] f) (t ⊗ₜ[R] p) = (s * t) ⊗ₜ[R] f p := by
  rw [baseChangeEndAlgEquiv_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul]

/-- For a finite projective `R`-module `P`, transposition `op f ↦ f.dualMap` is an `R`-algebra
isomorphism `(Module.End R P)ᵐᵒᵖ ≃ₐ[R] Module.End R (Module.Dual R P)`. -/
noncomputable def endMulOppositeAlgEquivDualEnd (R P : Type*) [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    (Module.End R P)ᵐᵒᵖ ≃ₐ[R] Module.End R (Module.Dual R P) :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun f ↦ f.unop.dualMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      invFun := fun F ↦ op ((Module.evalEquiv R P).symm.toLinearMap ∘ₗ
        F.dualMap ∘ₗ (Module.evalEquiv R P).toLinearMap)
      left_inv := fun f ↦ by
        apply unop_injective
        ext p
        have hnat := LinearMap.congr_fun (Module.Dual.eval_naturality f.unop) p
        have heq : f.unop.dualMap.dualMap (Module.evalEquiv R P p) =
            Module.evalEquiv R P (f.unop p) := hnat
        change (Module.evalEquiv R P).symm (f.unop.dualMap.dualMap (Module.evalEquiv R P p)) =
          f.unop p
        rw [heq, LinearEquiv.symm_apply_apply]
      right_inv := fun F ↦ by
        ext φ p
        simp [LinearMap.dualMap_apply, Module.apply_evalEquiv_symm_apply] }
    (by ext φ p; rfl)
    (fun f g ↦ by ext φ p; rfl)

/-- Forward evaluation of `LinearMap.endMulOppositeAlgEquivDualEnd`. -/
@[simp, grind =]
theorem endMulOppositeAlgEquivDualEnd_apply {R P : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (f : (Module.End R P)ᵐᵒᵖ) :
    endMulOppositeAlgEquivDualEnd R P f = f.unop.dualMap := by
  rfl

/-- Inverse evaluation of `LinearMap.endMulOppositeAlgEquivDualEnd` via bidual reflexivity. -/
@[simp, grind =]
theorem endMulOppositeAlgEquivDualEnd_symm_apply {R P : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (F : Module.End R (Module.Dual R P)) :
    (endMulOppositeAlgEquivDualEnd R P).symm F =
      op ((Module.evalEquiv R P).symm.toLinearMap ∘ₗ
        F.dualMap ∘ₗ (Module.evalEquiv R P).toLinearMap) := by
  rfl

end EndEquivs

end LinearMap

/-! ### Closure operations for Azumaya algebras -/

namespace IsAzumaya

section Closure

/-- The opposite algebra `Aᵐᵒᵖ` of an Azumaya `R`-algebra `A` is an Azumaya `R`-algebra. -/
instance mulOpposite {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A] :
    IsAzumaya R Aᵐᵒᵖ := by
  let opE : A ≃ₗ[R] Aᵐᵒᵖ := MulOpposite.opLinearEquiv R
  let _ : Module.Projective R Aᵐᵒᵖ := Module.Projective.of_equiv opE
  let _ : Module.Finite R Aᵐᵒᵖ := Module.Finite.equiv opE
  let _ : FaithfulSMul R Aᵐᵒᵖ :=
    ⟨fun {r₁ r₂} h ↦ eq_of_smul_eq_smul (α := A) fun a ↦ op_injective <| by
      simpa using h (op a)⟩
  refine { bij := ?_ }
  let swap : A ⊗[R] Aᵐᵒᵖ ≃ₗ[R] Aᵐᵒᵖ ⊗[R] (Aᵐᵒᵖ)ᵐᵒᵖ :=
    (TensorProduct.comm R A Aᵐᵒᵖ).trans
      (TensorProduct.congr (.refl R Aᵐᵒᵖ) (opE.trans (MulOpposite.opLinearEquiv R)))
  let conjOp : Module.End R A ≃ₗ[R] Module.End R Aᵐᵒᵖ := opE.conj
  have hcomm : (AlgHom.mulLeftRight R Aᵐᵒᵖ).toLinearMap.comp swap.toLinearMap =
      conjOp.toLinearMap.comp (AlgHom.mulLeftRight R A).toLinearMap := by
    ext a b x
    obtain ⟨b, rfl⟩ := op_surjective b
    obtain ⟨x, rfl⟩ := op_surjective x
    simp [swap, conjOp, opE, LinearEquiv.conj_apply, mul_assoc]
  have hbij_comp : Function.Bijective
      ((AlgHom.mulLeftRight R Aᵐᵒᵖ).toLinearMap.comp swap.toLinearMap) := by
    rw [hcomm]
    exact conjOp.bijective.comp (IsAzumaya.bij (R := R) (A := A))
  exact (Function.Bijective.of_comp_iff _ swap.bijective).mp hbij_comp

/-- The tensor product `A ⊗[R] B` of two Azumaya `R`-algebras is an Azumaya `R`-algebra. -/
instance tensorProduct {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] [IsAzumaya R A] [IsAzumaya R B] :
    IsAzumaya R (A ⊗[R] B) := by
  let _ : FaithfulSMul R (A ⊗[R] B) := Module.Projective.faithfulSMul_tensorProduct R A B
  refine { bij := ?_ }
  let opAB : Aᵐᵒᵖ ⊗[R] Bᵐᵒᵖ ≃ₗ[R] (A ⊗[R] B)ᵐᵒᵖ :=
    (TensorProduct.congr (MulOpposite.opLinearEquiv R).symm
      (MulOpposite.opLinearEquiv R).symm).trans (MulOpposite.opLinearEquiv R)
  let srcEquiv : (A ⊗[R] Aᵐᵒᵖ) ⊗[R] (B ⊗[R] Bᵐᵒᵖ) ≃ₗ[R]
      (A ⊗[R] B) ⊗[R] (A ⊗[R] B)ᵐᵒᵖ :=
    (TensorProduct.tensorTensorTensorComm R A Aᵐᵒᵖ B Bᵐᵒᵖ).trans
      (TensorProduct.congr (.refl R (A ⊗[R] B)) opAB)
  let etaAB : (A ⊗[R] Aᵐᵒᵖ) ⊗[R] (B ⊗[R] Bᵐᵒᵖ) →ₗ[R] Module.End R (A ⊗[R] B) :=
    (LinearMap.tensorProductEndAlgEquiv R A B).toLinearMap.comp
      (TensorProduct.map (AlgHom.mulLeftRight R A).toLinearMap
        (AlgHom.mulLeftRight R B).toLinearMap)
  have heq : (AlgHom.mulLeftRight R (A ⊗[R] B)).toLinearMap.comp srcEquiv.toLinearMap = etaAB := by
    refine TensorProduct.ext_fourfold' fun a₁ a₂ b₁ b₂ ↦ TensorProduct.ext' fun x y ↦ ?_
    obtain ⟨a₂, rfl⟩ := op_surjective a₂
    obtain ⟨b₂, rfl⟩ := op_surjective b₂
    simp [srcEquiv, opAB, etaAB]
  have hbij_eta : Function.Bijective etaAB :=
    (LinearMap.tensorProductEndAlgEquiv R A B).bijective.comp
      (TensorProduct.map_bijective (IsAzumaya.bij (R := R) (A := A))
        (IsAzumaya.bij (R := R) (A := B)))
  have hbij_comp : Function.Bijective
      ((AlgHom.mulLeftRight R (A ⊗[R] B)).toLinearMap.comp srcEquiv.toLinearMap) := by
    rwa [heq]
  exact (Function.Bijective.of_comp_iff _ srcEquiv.bijective).mp hbij_comp

/-- Base change `S ⊗[R] A` of an Azumaya `R`-algebra `A` along any commutative `R`-algebra `S` is
an Azumaya `S`-algebra. -/
instance baseChange (S : Type*) {R A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring A] [Algebra R A] [IsAzumaya R A] :
    IsAzumaya S (S ⊗[R] A) := by
  let _ : FaithfulSMul S (S ⊗[R] A) := Module.Projective.faithfulSMul_baseChange R A S
  refine { bij := ?_ }
  let srcEquiv : S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A Aᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr (.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A)
        (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R S A))
  let etaEquiv : S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) ≃ₐ[S] Module.End S (S ⊗[R] A) :=
    (Algebra.TensorProduct.congr (.refl : S ≃ₐ[S] S)
      (TauCeti.Algebra.tensorOpAlgEquivEnd R A)).trans
      (LinearMap.baseChangeEndAlgEquiv R S A)
  have heq : (AlgHom.mulLeftRight S (S ⊗[R] A)).comp srcEquiv.toAlgHom =
      etaEquiv.toAlgHom := by
    refine DFunLike.ext _ _ fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s w =>
      induction w using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul a b =>
        refine LinearMap.ext fun u ↦ ?_
        induction u using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul t x => simp [srcEquiv, etaEquiv, TensorProduct.smul_tmul']
  have hbij_comp : Function.Bijective
      ((AlgHom.mulLeftRight S (S ⊗[R] A)).comp srcEquiv.toAlgHom) := by
    rw [heq]
    exact etaEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ srcEquiv.bijective).mp hbij_comp

end Closure

end IsAzumaya

/-! ### Active nontrivial witnesses over `ℤ` -/

section IntWitnesses

/-- The `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) ℤ` is an Azumaya algebra over the non-field
base ring `ℤ` (active positive witness). -/
theorem isAzumaya_matrix_two_int : IsAzumaya ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  IsAzumaya.matrix ℤ (Fin 2)

/-- The ring of integral dual numbers `DualNumber ℤ` is faithful as a `ℤ`-module. -/
theorem faithfulSMul_dualNumber_int : FaithfulSMul ℤ (DualNumber ℤ) :=
  ⟨fun {n₁ n₂} h ↦ by
    have h1 := congrArg TrivSqZeroExt.fst (h 1)
    simpa using h1⟩

/-- The ring of integral dual numbers `DualNumber ℤ` is finitely generated as a `ℤ`-module. -/
theorem moduleFinite_dualNumber_int : Module.Finite ℤ (DualNumber ℤ) :=
  TauCeti.dualNumberModuleFinite ℤ

/-- The ring of integral dual numbers `DualNumber ℤ` is free as a `ℤ`-module. -/
theorem moduleFree_dualNumber_int : Module.Free ℤ (DualNumber ℤ) :=
  Module.Free.of_basis (TauCeti.dualNumberBasis ℤ)

/-- The ring of integral dual numbers `DualNumber ℤ` is projective as a `ℤ`-module. -/
theorem moduleProjective_dualNumber_int : Module.Projective ℤ (DualNumber ℤ) :=
  Module.Projective.of_basis (TauCeti.dualNumberBasis ℤ)

/-- The ring of integral dual numbers `DualNumber ℤ` has `ℤ`-rank `2`. -/
theorem finrank_dualNumber_int : Module.finrank ℤ (DualNumber ℤ) = 2 := by
  rw [Module.finrank_eq_card_basis (TauCeti.dualNumberBasis ℤ), Fintype.card_fin]

/-- The center of `DualNumber ℤ` is strictly larger than the scalar subalgebra `ℤ · 1`. -/
theorem center_dualNumber_int_ne_bot : Subalgebra.center ℤ (DualNumber ℤ) ≠ ⊥ := by
  intro hbot
  have heps : (DualNumber.eps : DualNumber ℤ) ∈ (⊥ : Subalgebra ℤ (DualNumber ℤ)) := by
    rw [← hbot, Subalgebra.mem_center_iff]
    exact fun x ↦ (DualNumber.commute_eps_right x).eq
  obtain ⟨n, hn⟩ := Algebra.mem_bot.mp heps
  have hsnd := congrArg TrivSqZeroExt.snd hn
  simp at hsnd

/-- The ring of integral dual numbers `DualNumber ℤ` is not an Azumaya `ℤ`-algebra, even though it
is finitely generated, free of rank `2` (hence projective), and faithful over `ℤ` (active negative
witness). -/
theorem not_isAzumaya_dualNumber_int : ¬ IsAzumaya ℤ (DualNumber ℤ) := fun _ ↦
  center_dualNumber_int_ne_bot (le_antisymm (IsAzumaya.isCentral ℤ (DualNumber ℤ)).out bot_le)

end IntWitnesses
