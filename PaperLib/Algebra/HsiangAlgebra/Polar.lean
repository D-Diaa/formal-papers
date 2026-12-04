module

public import PaperLib.Algebra.HsiangAlgebra.Defs
public import PaperLib.Algebra.HsiangAlgebra.CliffordSystem

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection

/-!
# Polar Algebras, Mutant Classification, and Elduque--Okubo Eikonal Invariance

Structural theory of polar Hsiang algebras, Killing-metrizability and the mutant dichotomy, the
Elduque--Okubo invariance theorem for Euclidean eikonal algebras, and Peirce decompositions of
polar idempotents (`HsiangAlgebra` namespace).

## Main declarations

1. **Polar decompositions, Clifford systems, exactness, Hsiang identity, and Killing trace**:
   `HsiangAlgebra.IsPolarDecomposition.inf_eq_bot`, `isCompl`, `finrank_add`, `mul_mem_right`,
   `mul_mul_left_of_mem`, `exists_symmetricCliffordSystem`, `even_finrank_right`,
   `radonHurwitz_bound`, `isExact`, `quartic_identity`, `isNormalizedRadialHsiang`,
   `IsPolarAlg.isNormalizedRadialHsiang`, `IsPolarDecomposition.killingBilinForm_apply`.
2. **Mutant polar algebras and Killing-metrizability**:
   `HsiangAlgebra.IsMutantPolarAlg.finrank_mem`, `finrank_total_mem`, `killingBilinForm_eq`,
   `isKillingMetrized`, `IsPolarAlg.isKillingMetrized_iff_mutant`, `killingBilinForm_of_algEquiv`,
   `isKillingMetrized_of_algEquiv`, `isKillingMetrized_iff_of_algEquiv`,
   `isMutantPolar_of_isAlgebraIsoToPolar_of_isKillingMetrized`.
3. **Elduque--Okubo invariance for eikonal algebras and exceptionality**:
   `HsiangAlgebra.IsEikonalAlg.sq_norm_eq`, `theta_pos`, `isInvariantMetric`,
   `isExactRadialHsiang`, `not_isAlgebraIsoToPolar`, `isExceptionalHsiangAlg`,
   `killingBilinForm_eq`, `isKillingMetrized`.
4. **Polar idempotents, Peirce multiplicities, and hidden Jordan non-simplicity**:
   `HsiangAlgebra.IsPolarDecomposition.idempotent_decomp`, `peirceDims`,
   `hiddenMul_central_idempotent`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### Private linear-algebra and trace utilities -/

section PrivateHelpers

private lemma smul_mul_of_comm {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
    [SMulCommClass ℝ A A] (r : ℝ) (x y : A) : (r • x) * y = r • (x * y) := by
  rw [mul_comm, mul_smul_comm, mul_comm]

private lemma exists_orthonormalBasis_submodule {A : Type*} [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    (S : Submodule ℝ A) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ S)) ℝ S,
      ∀ i j, B (b i).1 (b j).1 = if i = j then 1 else 0 := by
  let _ : NormedAddCommGroup A := hB.toCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ A := InnerProductSpace.ofCore hB.toCore.toCore
  let ob := stdOrthonormalBasis ℝ S
  exact ⟨ob.toBasis, fun i j ↦ (orthonormal_iff_ite.mp ob.orthonormal) i j⟩

/-- An endomorphism swapping two complementary subspaces has trace zero. -/
private lemma trace_eq_zero_of_swap {A : Type*} [AddCommGroup A] [Module ℝ A]
    {U V : Submodule ℝ A} (hUV : IsCompl U V) (T : Module.End ℝ A)
    (hU : ∀ u ∈ U, T u ∈ V) (hV : ∀ v ∈ V, T v ∈ U) :
    LinearMap.trace ℝ A T = 0 := by
  let e : (U × V) ≃ₗ[ℝ] A := Submodule.prodEquivOfIsCompl U V hUV
  let S : Module.End ℝ A :=
    e.conj (LinearMap.prodMap (LinearMap.id (R := ℝ) (M := U)) (-LinearMap.id))
  have he_apply : ∀ (u : U) (v : V), e (u, v) = u.1 + v.1 := fun _ _ ↦ rfl
  have hS_sq : S ∘ₗ S = LinearMap.id := by
    ext x; rcases he : e.symm x with ⟨u, v⟩
    rw [show x = e (u, v) by rw [← he, e.apply_symm_apply]]
    simp [S, LinearEquiv.conj_apply]
  have hS_u : ∀ u : U, S u.1 = u.1 := fun u ↦ by
    have h : e.symm u.1 = (u, 0) := by
      rw [← show e (u, 0) = u.1 by simp [he_apply], e.symm_apply_apply]
    simp [S, LinearEquiv.conj_apply, h, he_apply]
  have hS_v : ∀ v : V, S v.1 = -v.1 := fun v ↦ by
    have h : e.symm v.1 = (0, v) := by
      rw [← show e (0, v) = v.1 by simp [he_apply], e.symm_apply_apply]
    simp [S, LinearEquiv.conj_apply, h, he_apply]
  have hST : S ∘ₗ T ∘ₗ S = -T := by
    ext x; rcases he : e.symm x with ⟨u, v⟩
    rw [show x = u.1 + v.1 by rw [← he_apply u v, ← he, e.apply_symm_apply]]
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_add, hS_u, hS_v, map_neg,
      hS_v ⟨T u.1, hU u.1 u.2⟩, hS_u ⟨T v.1, hV v.1 v.2⟩]
  have htr : LinearMap.trace ℝ A (S ∘ₗ (T ∘ₗ S)) = LinearMap.trace ℝ A T := by
    have hcomm := LinearMap.trace_mul_comm ℝ S (T * S)
    simp only [Module.End.mul_eq_comp] at hcomm
    rw [hcomm, LinearMap.comp_assoc, hS_sq, LinearMap.comp_id]
  rw [hST, map_neg] at htr; linarith

/-- Trace of a block-diagonal endomorphism equals the sum of the block traces. -/
private lemma trace_eq_add_of_blockDiag {A : Type*} [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] {U V : Submodule ℝ A} (hUV : IsCompl U V) (T : Module.End ℝ A)
    (T₀ : Module.End ℝ U) (T₁ : Module.End ℝ V)
    (h₀ : ∀ u : U, T u.1 = (T₀ u).1) (h₁ : ∀ v : V, T v.1 = (T₁ v).1) :
    LinearMap.trace ℝ A T = LinearMap.trace ℝ U T₀ + LinearMap.trace ℝ V T₁ := by
  let e : (U × V) ≃ₗ[ℝ] A := Submodule.prodEquivOfIsCompl U V hUV
  have hconj : e.conj (LinearMap.prodMap T₀ T₁) = T := by
    ext x; rcases he : e.symm x with ⟨u, v⟩
    rw [show x = e (u, v) by rw [← he, e.apply_symm_apply], LinearEquiv.conj_apply]
    change e (LinearMap.prodMap T₀ T₁ (e.symm (e (u, v)))) = T (e (u, v))
    rw [e.symm_apply_apply]; change (T₀ u).1 + (T₁ v).1 = T (u.1 + v.1); rw [map_add, h₀ u, h₁ v]
  rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap']

/-- An involution `E² = id` decomposes any space into its `+1` and `-1` eigenspaces. -/
private lemma involution_isCompl {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Module.End ℝ V} (hE : E ∘ₗ E = LinearMap.id) :
    IsCompl (LinearMap.ker (E - LinearMap.id)) (LinearMap.ker (E + LinearMap.id)) := by
  have hEa : ∀ x : V, E (E x) = x := DFunLike.congr_fun hE
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxp, hxm⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · have h1 : E x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hxp)
    have h2 : E x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hxm)
    exact (smul_eq_zero.mp (show (2 : ℝ) • x = 0 by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (h1.symm.trans h2))).resolve_left
        (two_ne_zero' ℝ)
  · have hxp : (1 / 2 : ℝ) • (x + E x) ∈ LinearMap.ker (E - LinearMap.id) := by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, hEa]
      module
    have hxm : (1 / 2 : ℝ) • (x - E x) ∈ LinearMap.ker (E + LinearMap.id) := by
      simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hEa]
      module
    exact (show (1 / 2 : ℝ) • (x + E x) + (1 / 2 : ℝ) • (x - E x) = x by module) ▸
      Submodule.add_mem_sup hxp hxm

/-- A traceless involution on a finite-dimensional real vector space has equal `+1` and `-1`
eigenspace dimensions. -/
private lemma involution_finrank_eq_of_trace_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {E : Module.End ℝ V}
    (hE : E ∘ₗ E = LinearMap.id) (htr : LinearMap.trace ℝ V E = 0) :
    Module.finrank ℝ (LinearMap.ker (E - LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (E + LinearMap.id)) := by
  have htr_eq := trace_eq_add_of_blockDiag (involution_isCompl hE) E LinearMap.id (-LinearMap.id)
    (fun u ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp u.2))
    (fun v ↦ eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp v.2))
  rw [htr, map_neg, LinearMap.trace_id, LinearMap.trace_id] at htr_eq
  exact_mod_cast (show (Module.finrank ℝ (LinearMap.ker (E - LinearMap.id)) : ℝ) =
    (Module.finrank ℝ (LinearMap.ker (E + LinearMap.id)) : ℝ) by linarith)

private lemma isMetric_smul {A : Type*} [AddCommGroup A] [Module ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsMetric B) {c : ℝ} (hc : c ≠ 0) :
    IsMetric (c • B) :=
  ⟨⟨fun x y ↦ by simp [hB.1.eq x y]⟩,
    ⟨fun x hx ↦ hB.2.1 x fun z ↦ (mul_eq_zero.mp (by simpa using hx z)).resolve_left hc,
     fun y hy ↦ hB.2.2 y fun z ↦ (mul_eq_zero.mp (by simpa using hy z)).resolve_left hc⟩⟩

private lemma isInvariantMetric_smul {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hI : IsInvariantMetric B) (c : ℝ) :
    IsInvariantMetric (c • B) :=
  ⟨⟨fun x y ↦ by simp [hI.1.eq x y]⟩, fun x y z ↦ by simp [hI.2 x y z]⟩

private lemma bilinForm_eq_of_diag_eq {A : Type*} [AddCommGroup A] [Module ℝ A]
    {B₁ B₂ : LinearMap.BilinForm ℝ A} (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm)
    (hdiag : ∀ x : A, B₁ x x = B₂ x x) : B₁ = B₂ := by
  ext x y
  have hxy := hdiag (x + y); have hx := hdiag x; have hy := hdiag y
  simp only [map_add, LinearMap.add_apply, h₁.eq y x, h₂.eq y x] at hxy
  linarith

end PrivateHelpers

/-! ### 1. Polar decomposition structure, Clifford system, exactness, and Killing trace -/

section PolarStructure

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- The summands of a polar decomposition intersect trivially under a Euclidean metric. -/
theorem IsPolarDecomposition.inf_eq_bot {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) : A₀ ⊓ A₁ = ⊥ :=
  eq_bot_iff.mpr fun x ⟨hx₀, hx₁⟩ ↦ (hB.self_eq_zero_iff x).mp (hP.2.2.1 x hx₀ x hx₁)

/-- A polar decomposition splits `A` into complementary submodules `A₀` and `A₁`. -/
theorem IsPolarDecomposition.isCompl {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) : IsCompl A₀ A₁ :=
  ⟨disjoint_iff.mpr (hP.inf_eq_bot hB), codisjoint_iff.mpr hP.2.2.2.1⟩

/-- Dimension additivity $\dim A_0 + \dim A_1 = \dim A$ for a polar decomposition. -/
theorem IsPolarDecomposition.finrank_add [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) :
    Module.finrank ℝ A₀ + Module.finrank ℝ A₁ = Module.finrank ℝ A := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A₀ A₁
  rw [hP.2.2.2.1, hP.inf_eq_bot hB, finrank_top, finrank_bot, add_zero] at h
  exact h.symm

/-- Positive dimension of `A₀` in a finite-dimensional polar decomposition. -/
theorem IsPolarDecomposition.finrank_left_pos [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) : 0 < Module.finrank ℝ A₀ :=
  Nat.pos_iff_ne_zero.mpr fun h0 ↦ hP.1 (Submodule.finrank_eq_zero.mp h0)

/-- Positive dimension of `A₁` in a finite-dimensional polar decomposition. -/
theorem IsPolarDecomposition.finrank_right_pos [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) : 0 < Module.finrank ℝ A₁ :=
  Nat.pos_iff_ne_zero.mpr fun h0 ↦ hP.2.1 (Submodule.finrank_eq_zero.mp h0)

/-- Every element of `A` decomposes as `x₀ + x₁` with `x₀ ∈ A₀` and `x₁ ∈ A₁`. -/
theorem IsPolarDecomposition.exists_add_mem {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (x : A) :
    ∃ x₀ ∈ A₀, ∃ x₁ ∈ A₁, x = x₀ + x₁ := by
  obtain ⟨x₀, hx₀, x₁, hx₁, hsum⟩ := Submodule.mem_sup.mp (hP.2.2.2.1.symm ▸ Submodule.mem_top)
  exact ⟨x₀, hx₀, x₁, hx₁, hsum.symm⟩

/-- Uniqueness of the polar decomposition components. -/
theorem IsPolarDecomposition.eq_of_add_eq {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B)
    {x₀ y₀ x₁ y₁ : A} (hx₀ : x₀ ∈ A₀) (hy₀ : y₀ ∈ A₀) (hx₁ : x₁ ∈ A₁) (hy₁ : y₁ ∈ A₁)
    (heq : x₀ + x₁ = y₀ + y₁) : x₀ = y₀ ∧ x₁ = y₁ := by
  have hsub : x₀ - y₀ = y₁ - x₁ := by
    rw [show x₀ - y₀ = (x₀ + x₁) - y₀ - x₁ by abel, heq]; abel
  have hmem : x₀ - y₀ ∈ A₀ ⊓ A₁ := ⟨A₀.sub_mem hx₀ hy₀, hsub.symm ▸ A₁.sub_mem hy₁ hx₁⟩
  rw [hP.inf_eq_bot hB, Submodule.mem_bot] at hmem
  exact ⟨sub_eq_zero.mp hmem, (sub_eq_zero.mp (hsub ▸ hmem)).symm⟩

/-- Any vector `B`-orthogonal to `A₀` belongs to `A₁`. -/
theorem IsPolarDecomposition.mem_right_of_ortho {B : LinearMap.BilinForm ℝ A}
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B)
    {v : A} (hv : ∀ z ∈ A₀, B v z = 0) : v ∈ A₁ := by
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := hP.exists_add_mem v
  have h1 := hv v₀ hv₀
  rw [B.add_left, hB.symm v₁ v₀, hP.2.2.1 v₀ hv₀ v₁ hv₁, add_zero] at h1
  rwa [(hB.self_eq_zero_iff v₀).mp h1, zero_add]

/-- Any vector `B`-orthogonal to `A₁` belongs to `A₀`. -/
theorem IsPolarDecomposition.mem_left_of_ortho {B : LinearMap.BilinForm ℝ A}
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B)
    {v : A} (hv : ∀ z ∈ A₁, B v z = 0) : v ∈ A₀ := by
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := hP.exists_add_mem v
  have h1 := hv v₁ hv₁
  rw [B.add_left, hP.2.2.1 v₀ hv₀ v₁ hv₁, zero_add] at h1
  rwa [(hB.self_eq_zero_iff v₁).mp h1, add_zero]

/-- The mixed product satisfies $A_0 \cdot A_1 \subseteq A_1$. -/
theorem IsPolarDecomposition.mul_mem_right {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {x y : A} (hx : x ∈ A₀) (_hy : y ∈ A₁) : x * y ∈ A₁ :=
  hP.mem_right_of_ortho hB fun z hz ↦ by
    rw [mul_comm x y, hI.2 y x z, hP.2.2.2.2.1 x hx z hz, map_zero]

/-- Polarized Clifford anticommutation: $x (z y) + z (x y) = 2 B(x, z) y$ for $x, z \in A_0$,
$y \in A_1$. -/
theorem IsPolarDecomposition.mul_mul_add_mul_mul {B : LinearMap.BilinForm ℝ A}
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B)
    {x z y : A} (hx : x ∈ A₀) (hz : z ∈ A₀) (hy : y ∈ A₁) :
    x * (z * y) + z * (x * y) = (2 * B x z) • y := by
  have hxz := hP.2.2.2.2.2.2.1 (x + z) (A₀.add_mem hx hz) y hy
  simp only [add_mul, mul_add, B.add_left, B.add_right, hB.symm z x,
    hP.2.2.2.2.2.2.1 x hx y hy, hP.2.2.2.2.2.2.1 z hz y hy] at hxz
  rw [show x * (z * y) + z * (x * y) =
    ((B x x • y + z * (x * y) + (x * (z * y) + B z z • y)) -
      (B x x + B x z + (B x z + B z z)) • y) + (2 * B x z) • y by module,
    sub_eq_zero.mpr hxz, zero_add]

/-- Dual quadratic identity $y (y x) = B(y, y) x$ for $x \in A_0$ and $y \in A_1$. -/
theorem IsPolarDecomposition.mul_mul_left_of_mem {B : LinearMap.BilinForm ℝ A}
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁)
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {x y : A} (hx : x ∈ A₀) (hy : y ∈ A₁) : y * (y * x) = B y y • x := by
  have hyx : y * x ∈ A₁ := mul_comm x y ▸ hP.mul_mem_right hB hI hx hy
  have hmem : y * (y * x) - B y y • x ∈ A₀ :=
    A₀.sub_mem (hP.2.2.2.2.2.1 y hy (y * x) hyx) (A₀.smul_mem (B y y) hx)
  have hortho : ∀ z ∈ A₀, B (y * (y * x) - B y y • x) z = 0 := fun z hz ↦ by
    have hpol := congr_arg (fun w ↦ B w y) (hP.mul_mul_add_mul_mul hB hx hz hy)
    simp only [B.add_left, B.smul_left] at hpol
    have h1 : B (x * (z * y)) y = B (y * x) (y * z) := by
      rw [mul_comm x (z * y), hI.2 (z * y) x y, mul_comm z y, mul_comm x y, hB.symm]
    have h2 : B (z * (x * y)) y = B (y * x) (y * z) := by
      rw [mul_comm z (x * y), hI.2 (x * y) z y, mul_comm x y, mul_comm z y]
    have h3 : B (y * (y * x)) z = B (y * x) (y * z) := by rw [mul_comm y (y * x), hI.2 (y * x) y z]
    rw [h1, h2] at hpol; rw [B.sub_left, B.smul_left, h3]; linarith
  exact sub_eq_zero.mp ((hB.self_eq_zero_iff _).mp (hortho _ hmem))

private def restrictMulLeft {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (x : A₀) : Module.End ℝ A₁ :=
  (LinearMap.mulLeft ℝ x.1).restrict fun _ hy ↦ hP.mul_mem_right hB hI x.2 hy

/-- A finite-dimensional polar decomposition induces a symmetric Clifford system of size
$\dim A_0$ on $(A_1, B|_{A_1})$. -/
theorem IsPolarDecomposition.exists_symmetricCliffordSystem [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    ∃ (e : Module.Basis (Fin (Module.finrank ℝ A₀)) ℝ A₀)
      (P : Fin (Module.finrank ℝ A₀) → Module.End ℝ A₁),
      (∀ i j, B (e i).1 (e j).1 = if i = j then 1 else 0) ∧
      (∀ (i : Fin (Module.finrank ℝ A₀)) (y : A₁), (P i y).1 = (e i).1 * y.1) ∧
      IsSymmetricCliffordSystem (B.comp A₁.subtype A₁.subtype) P := by
  obtain ⟨e, he⟩ := exists_orthonormalBasis_submodule hB A₀
  let P : Fin (Module.finrank ℝ A₀) → Module.End ℝ A₁ :=
    fun i ↦ restrictMulLeft hP hB hI (e i)
  refine ⟨e, P, he, fun _ _ ↦ rfl, fun i x y ↦ ?_, fun i j ↦ ?_⟩
  · change B ((e i).1 * x.1) y.1 = B x.1 ((e i).1 * y.1)
    rw [mul_comm (e i).1 x.1, hI.2 x.1 (e i).1 y.1]
  · ext y
    change (e i).1 * ((e j).1 * y.1) + (e j).1 * ((e i).1 * y.1) =
      ((if i = j then (2 : ℝ) • LinearMap.id else (0 : Module.End ℝ A₁)) y).1
    rw [hP.mul_mul_add_mul_mul hB (e i).2 (e j).2 y.2, he i j]
    by_cases hij : i = j <;> simp [hij]

private lemma trace_mulLeft_eq_restrict [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (x : A₀) :
    LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x.1) =
      LinearMap.trace ℝ A₁ (restrictMulLeft hP hB hI x) := by
  have h := trace_eq_add_of_blockDiag (hP.isCompl hB) (LinearMap.mulLeft ℝ x.1)
    (0 : Module.End ℝ A₀) (restrictMulLeft hP hB hI x)
    (fun u ↦ hP.2.2.2.2.1 x.1 x.2 u.1 u.2) (fun _ ↦ rfl)
  rwa [map_zero, zero_add] at h

/-- Left multiplication by any $x \in A_0$ is traceless on $A$. -/
theorem IsPolarDecomposition.trace_mulLeft_eq_zero_of_mem_left [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {x : A} (hx : x ∈ A₀) : LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0 := by
  have hq : 0 < Module.finrank ℝ A₀ := hP.finrank_left_pos
  by_cases hq1 : Module.finrank ℝ A₀ = 1
  · exact hP.2.2.2.2.2.2.2 hq1 x hx
  · obtain ⟨e, P, _, hPapply, hCliff⟩ := hP.exists_symmetricCliffordSystem hB hI
    have htr_e : ∀ i, LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (e i).1) = 0 := fun i ↦ by
      rw [trace_mulLeft_eq_restrict hP hB hI (e i),
        show restrictMulLeft hP hB hI (e i) = P i by ext y; exact (hPapply i y).symm]
      exact hCliff.trace_eq_zero (by omega) i
    have hx_eq : x = ∑ i, e.repr ⟨x, hx⟩ i • (e i).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congr_arg Subtype.val (e.sum_repr ⟨x, hx⟩).symm
    have hmul_eq : LinearMap.mulLeft ℝ x =
        ∑ i, e.repr ⟨x, hx⟩ i • LinearMap.mulLeft ℝ (e i).1 := by
      ext y; change x * y = (∑ i, e.repr ⟨x, hx⟩ i • LinearMap.mulLeft ℝ (e i).1) y
      conv_lhs => rw [hx_eq]
      rw [Finset.sum_mul, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_mul_of_comm]
    rw [hmul_eq, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, htr_e i, smul_zero]

/-- Left multiplication by any $y \in A_1$ is traceless on $A$. -/
theorem IsPolarDecomposition.trace_mulLeft_eq_zero_of_mem_right
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {y : A} (hy : y ∈ A₁) : LinearMap.trace ℝ A (LinearMap.mulLeft ℝ y) = 0 :=
  trace_eq_zero_of_swap (hP.isCompl hB) (LinearMap.mulLeft ℝ y)
    (fun u hu ↦ by rw [LinearMap.mulLeft_apply, mul_comm]; exact hP.mul_mem_right hB hI hu hy)
    (fun v hv ↦ hP.2.2.2.2.2.1 y hy v hv)

/-- Every finite-dimensional polar decomposition has even right dimension $2 \mid \dim A_1$. -/
theorem IsPolarDecomposition.even_finrank_right [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    Even (Module.finrank ℝ A₁) := by
  have hq : 0 < Module.finrank ℝ A₀ := hP.finrank_left_pos
  obtain ⟨e, P, _, hPapply, hCliff⟩ := hP.exists_symmetricCliffordSystem hB hI
  by_cases hq1 : Module.finrank ℝ A₀ = 1
  · let i₀ : Fin (Module.finrank ℝ A₀) := ⟨0, hq⟩
    have hE : P i₀ ∘ₗ P i₀ = LinearMap.id := hCliff.comp_self i₀
    have htr : LinearMap.trace ℝ A₁ (P i₀) = 0 := by
      rw [show P i₀ = restrictMulLeft hP hB hI (e i₀) by ext y; exact hPapply i₀ y,
        ← trace_mulLeft_eq_restrict hP hB hI (e i₀)]
      exact hP.2.2.2.2.2.2.2 hq1 (e i₀).1 (e i₀).2
    have heq := involution_finrank_eq_of_trace_zero hE htr
    have hcompl := involution_isCompl hE
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (P i₀ - LinearMap.id)) (LinearMap.ker (P i₀ + LinearMap.id))
    rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero] at hsum
    exact even_iff_two_dvd.mpr ⟨Module.finrank ℝ (LinearMap.ker (P i₀ - LinearMap.id)), by omega⟩
  · exact hCliff.even_finrank (by omega)

/-- Divisibility form $2 \mid \dim A_1$ of `IsPolarDecomposition.even_finrank_right`. -/
theorem IsPolarDecomposition.two_dvd_finrank_right [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    2 ∣ Module.finrank ℝ A₁ :=
  even_iff_two_dvd.mp (hP.even_finrank_right hB hI)

/-- **Radon--Hurwitz bound for polar algebras**: $\dim A_0 - 1 \le \rho(\dim A_1 / 2)$. -/
theorem IsPolarDecomposition.radonHurwitz_bound [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    Module.finrank ℝ A₀ - 1 ≤ TauCeti.radonHurwitz (Module.finrank ℝ A₁ / 2) := by
  obtain ⟨_, P, _, _, hCliff⟩ := hP.exists_symmetricCliffordSystem hB hI
  obtain ⟨p, hp_eq⟩ := hP.two_dvd_finrank_right hB hI
  have hp_pos : 0 < p := by have := hP.finrank_right_pos; omega
  rw [show Module.finrank ℝ A₁ / 2 = p by omega]
  exact symmetricCliffordSystem_card_sub_one_le_radonHurwitz hp_pos hP.finrank_left_pos hp_eq hCliff

/-- Every finite-dimensional polar algebra is exact ($\mathrm{tr}\, L(x) = 0$ for all $x$). -/
theorem IsPolarDecomposition.isExact [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    IsExact A := by
  intro x; obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hP.exists_add_mem x
  have hadd : LinearMap.mulLeft ℝ (x₀ + x₁) = LinearMap.mulLeft ℝ x₀ + LinearMap.mulLeft ℝ x₁ := by
    ext z; simp [add_mul]
  rw [hadd, map_add, hP.trace_mulLeft_eq_zero_of_mem_left hB hI hx₀,
    hP.trace_mulLeft_eq_zero_of_mem_right hB hI hx₁, add_zero]

/-- Quartic radial Hsiang identity $B(x^2, x^3) = \frac{4}{3} B(x, x) B(x, x^2)$ for every
polar decomposition. -/
theorem IsPolarDecomposition.quartic_identity {B : LinearMap.BilinForm ℝ A}
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁)
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) (x : A) :
    B (x * x) ((x * x) * x) = (4 / 3 : ℝ) * B x x * B x (x * x) := by
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hP.exists_add_mem x
  have h11 : x₁ * x₁ ∈ A₀ := hP.2.2.2.2.2.1 x₁ hx₁ x₁ hx₁
  have h01 : x₀ * x₁ ∈ A₁ := hP.mul_mem_right hB hI hx₀ hx₁
  have hsq : (x₀ + x₁) * (x₀ + x₁) = x₁ * x₁ + (2 : ℝ) • (x₀ * x₁) := by
    rw [add_mul, mul_add, mul_add, hP.2.2.2.2.1 x₀ hx₀ x₀ hx₀, zero_add, mul_comm x₁ x₀, two_smul]
    abel
  have hcube : ((x₀ + x₁) * (x₀ + x₁)) * (x₀ + x₁) =
      (2 * B x₁ x₁) • x₀ + ((x₁ * x₁) * x₁ + (2 * B x₀ x₀) • x₁) := by
    rw [hsq, add_mul, mul_add, mul_add, hP.2.2.2.2.1 _ h11 x₀ hx₀, zero_add, smul_mul_of_comm,
      smul_mul_of_comm, mul_comm (x₀ * x₁) x₀, hP.2.2.2.2.2.2.1 x₀ hx₀ x₁ hx₁,
      mul_comm (x₀ * x₁) x₁, mul_comm x₀ x₁, hP.mul_mul_left_of_mem hB hI hx₀ hx₁,
      smul_smul, smul_smul]; abel
  have hBxx : B (x₀ + x₁) (x₀ + x₁) = B x₀ x₀ + B x₁ x₁ := by
    simp only [B.add_left, B.add_right, hP.2.2.1 x₀ hx₀ x₁ hx₁, hB.symm x₁ x₀, add_zero, zero_add]
  have hB10 : B x₁ (x₀ * x₁) = B x₀ (x₁ * x₁) := by rw [hB.symm x₁ (x₀ * x₁), hI.2 x₀ x₁ x₁]
  have hBxsq : B (x₀ + x₁) ((x₀ + x₁) * (x₀ + x₁)) = 3 * B x₀ (x₁ * x₁) := by
    rw [hsq]
    simp only [B.add_left, B.add_right, B.smul_right, hP.2.2.1 x₀ hx₀ _ h01,
      hB.symm x₁ (x₁ * x₁), hP.2.2.1 _ h11 x₁ hx₁, hB10]; ring
  have hterm1 : B (x₁ * x₁) ((2 * B x₁ x₁) • x₀) = 2 * B x₁ x₁ * B x₀ (x₁ * x₁) := by
    rw [B.smul_right, hB.symm (x₁ * x₁) x₀]
  have hterm2 : B (x₀ * x₁) ((x₁ * x₁) * x₁) = B x₁ x₁ * B x₀ (x₁ * x₁) := by
    rw [mul_comm (x₁ * x₁) x₁, ← hI.2 (x₀ * x₁) x₁ (x₁ * x₁), mul_comm (x₀ * x₁) x₁,
      mul_comm x₀ x₁, hP.mul_mul_left_of_mem hB hI hx₀ hx₁, B.smul_left]
  have hterm3 : B (x₀ * x₁) ((2 * B x₀ x₀) • x₁) = 2 * B x₀ x₀ * B x₀ (x₁ * x₁) := by
    rw [B.smul_right, hB.symm (x₀ * x₁) x₁, hB10]
  have horth1 : B (x₁ * x₁) ((x₁ * x₁) * x₁ + (2 * B x₀ x₀) • x₁) = 0 :=
    hP.2.2.1 _ h11 _ (A₁.add_mem (hP.mul_mem_right hB hI h11 hx₁) (A₁.smul_mem _ hx₁))
  have horth2 : B ((2 : ℝ) • (x₀ * x₁)) ((2 * B x₁ x₁) • x₀) = 0 := by
    rw [hB.symm]; exact hP.2.2.1 _ (A₀.smul_mem _ hx₀) _ (A₁.smul_mem _ h01)
  rw [hcube, hBxx, hBxsq, hsq, B.add_left, B.add_right, horth1, add_zero, B.add_right, horth2,
    zero_add, B.smul_left, B.add_right, hterm1, hterm2, hterm3]
  ring

/-- Every finite-dimensional polar decomposition yields a normalized radial Hsiang algebra. -/
theorem IsPolarDecomposition.isNormalizedRadialHsiang [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    IsNormalizedRadialHsiang B :=
  isExactRadialHsiang_iff.mpr ⟨hB, hI, hP.isExact hB hI, hP.quartic_identity hB hI⟩

/-- Every finite-dimensional polar algebra is exact. -/
theorem IsPolarAlg.isExact [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (hP : IsPolarAlg B) : IsExact A :=
  let ⟨hB, hI, _, _, hD⟩ := hP; hD.isExact hB hI

/-- Every finite-dimensional polar algebra is a normalized radial Hsiang algebra. -/
theorem IsPolarAlg.isNormalizedRadialHsiang [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hP : IsPolarAlg B) : IsNormalizedRadialHsiang B :=
  let ⟨hB, hI, _, _, hD⟩ := hP; hD.isNormalizedRadialHsiang hB hI

/-- **Killing trace formula for polar algebras**: for $x_0, y_0 \in A_0$ and $x_1, y_1 \in A_1$,
$\kappa(x_0 + x_1, y_0 + y_1) = B(x_0, y_0) \dim A_1 + 2 B(x_1, y_1) \dim A_0$. -/
theorem IsPolarDecomposition.killingBilinForm_apply [FiniteDimensional ℝ A] [IsScalarTower ℝ A A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {x₀ x₁ y₀ y₁ : A} (hx₀ : x₀ ∈ A₀) (hx₁ : x₁ ∈ A₁) (hy₀ : y₀ ∈ A₀) (hy₁ : y₁ ∈ A₁) :
    killingBilinForm A (x₀ + x₁) (y₀ + y₁) =
      B x₀ y₀ * (Module.finrank ℝ A₁ : ℝ) + 2 * B x₁ y₁ * (Module.finrank ℝ A₀ : ℝ) := by
  have hdiag : ∀ u₀ ∈ A₀, ∀ u₁ ∈ A₁,
      killingBilinForm A (u₀ + u₁) (u₀ + u₁) =
        B u₀ u₀ * (Module.finrank ℝ A₁ : ℝ) + 2 * B u₁ u₁ * (Module.finrank ℝ A₀ : ℝ) := by
    intro u₀ hu₀ u₁ hu₁
    have h00 : killingBilinForm A u₀ u₀ = B u₀ u₀ * (Module.finrank ℝ A₁ : ℝ) := by
      rw [HsiangAlgebra.killingBilinForm_apply,
        trace_eq_add_of_blockDiag (hP.isCompl hB)
          (LinearMap.mulLeft ℝ u₀ ∘ₗ LinearMap.mulLeft ℝ u₀)
          (0 : Module.End ℝ A₀) (B u₀ u₀ • LinearMap.id)
          (fun a ↦ by simp [hP.2.2.2.2.1 u₀ hu₀ a.1 a.2])
          (fun b ↦ by simpa using hP.2.2.2.2.2.2.1 u₀ hu₀ b.1 b.2),
        map_zero, zero_add, map_smul, LinearMap.trace_id, smul_eq_mul]
    have h01 : killingBilinForm A u₀ u₁ = 0 :=
      trace_eq_zero_of_swap (hP.isCompl hB) (LinearMap.mulLeft ℝ u₀ ∘ₗ LinearMap.mulLeft ℝ u₁)
        (fun a ha ↦ by
          change u₀ * (u₁ * a) ∈ A₁
          exact hP.mul_mem_right hB hI hu₀ (mul_comm a u₁ ▸ hP.mul_mem_right hB hI ha hu₁))
        (fun b hb ↦ by
          change u₀ * (u₁ * b) ∈ A₀
          rw [hP.2.2.2.2.1 u₀ hu₀ (u₁ * b) (hP.2.2.2.2.2.1 u₁ hu₁ b hb)]; exact A₀.zero_mem)
    have h11 : killingBilinForm A u₁ u₁ = 2 * B u₁ u₁ * (Module.finrank ℝ A₀ : ℝ) := by
      let F : A₁ →ₗ[ℝ] A₀ :=
        { toFun := fun b ↦ ⟨u₁ * b.1, hP.2.2.2.2.2.1 u₁ hu₁ b.1 b.2⟩
          map_add' := fun b₁ b₂ ↦ by ext; exact mul_add u₁ b₁.1 b₂.1
          map_smul' := fun r b ↦ by ext; exact mul_smul_comm r u₁ b.1 }
      let G : A₀ →ₗ[ℝ] A₁ :=
        { toFun := fun a ↦ ⟨u₁ * a.1, mul_comm a.1 u₁ ▸ hP.mul_mem_right hB hI a.2 hu₁⟩
          map_add' := fun a₁ a₂ ↦ by ext; exact mul_add u₁ a₁.1 a₂.1
          map_smul' := fun r a ↦ by ext; exact mul_smul_comm r u₁ a.1 }
      have hFG : F ∘ₗ G = B u₁ u₁ • LinearMap.id := by
        ext a; exact hP.mul_mul_left_of_mem hB hI a.2 hu₁
      rw [HsiangAlgebra.killingBilinForm_apply,
        trace_eq_add_of_blockDiag (hP.isCompl hB)
          (LinearMap.mulLeft ℝ u₁ ∘ₗ LinearMap.mulLeft ℝ u₁)
          (F ∘ₗ G) (G ∘ₗ F) (fun _ ↦ rfl) (fun _ ↦ rfl),
        LinearMap.trace_comp_comm' F G, hFG, map_smul, LinearMap.trace_id, smul_eq_mul]; ring
    simp only [map_add, LinearMap.add_apply, isSymm_killingBilinForm.eq u₁ u₀, h00, h01, h11]; ring
  set X := x₀ + x₁; set Y := y₀ + y₁
  have hsum := hdiag (x₀ + y₀) (A₀.add_mem hx₀ hy₀) (x₁ + y₁) (A₁.add_mem hx₁ hy₁)
  have hx := hdiag x₀ hx₀ x₁ hx₁; have hy := hdiag y₀ hy₀ y₁ hy₁
  rw [show (x₀ + y₀) + (x₁ + y₁) = X + Y by simp only [X, Y]; abel,
    (killingBilinForm A).add_left X Y, (killingBilinForm A).add_right X X Y,
    (killingBilinForm A).add_right Y X Y, isSymm_killingBilinForm.eq Y X] at hsum
  simp only [B.add_left, B.add_right, hB.symm y₀ x₀, hB.symm y₁ x₁] at hsum; linarith

end PolarStructure

/-! ### 2. Mutant polar algebras, Killing-metrizability, and isomorphism invariance -/

section MutantAndKilling

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- In a mutant polar decomposition ($\dim A_1 = 2 \dim A_0$), $\dim A_0 \in \{1, 2, 4, 8\}$. -/
theorem IsPolarDecomposition.finrank_left_mem_of_mutant [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hmut : Module.finrank ℝ A₁ = 2 * Module.finrank ℝ A₀) :
    Module.finrank ℝ A₀ ∈ ({1, 2, 4, 8} : Set ℕ) := by
  have hrh := hP.radonHurwitz_bound hB hI
  rw [show Module.finrank ℝ A₁ / 2 = Module.finrank ℝ A₀ by omega] at hrh
  simpa using (sub_one_le_radonHurwitz_iff hP.finrank_left_pos).mp hrh

/-- For a mutant polar decomposition, the Killing trace form equals $(\dim A_1) \cdot B$. -/
theorem IsPolarDecomposition.killingBilinForm_eq_of_mutant [FiniteDimensional ℝ A]
    [IsScalarTower ℝ A A] {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hmut : Module.finrank ℝ A₁ = 2 * Module.finrank ℝ A₀) :
    killingBilinForm A = (Module.finrank ℝ A₁ : ℝ) • B := by
  ext x y
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hP.exists_add_mem x
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hP.exists_add_mem y
  rw [hP.killingBilinForm_apply hB hI hx₀ hx₁ hy₀ hy₁]
  have hBxy : B (x₀ + x₁) (y₀ + y₁) = B x₀ y₀ + B x₁ y₁ := by
    simp only [B.add_left, B.add_right, hP.2.2.1 x₀ hx₀ y₁ hy₁, hB.symm x₁ y₀,
      hP.2.2.1 y₀ hy₀ x₁ hx₁, add_zero, zero_add]
  have hcast : (Module.finrank ℝ A₁ : ℝ) = 2 * (Module.finrank ℝ A₀ : ℝ) := by exact_mod_cast hmut
  simp only [LinearMap.smul_apply, smul_eq_mul, hBxy, hcast]; ring

/-- A polar decomposition yields a Killing-metrized algebra iff $\dim A_1 = 2 \dim A_0$. -/
theorem IsPolarDecomposition.isKillingMetrized_iff [FiniteDimensional ℝ A] [IsScalarTower ℝ A A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    IsKillingMetrized A ↔ Module.finrank ℝ A₁ = 2 * Module.finrank ℝ A₀ := by
  refine ⟨fun ⟨_, hKI⟩ ↦ ?_, fun hmut ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP.1
    obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP.2.1
    set y₁ := x₀ * x₁
    have hy₁ : y₁ ∈ A₁ := hP.mul_mem_right hB hI hx₀ hx₁
    have hy₁0 : y₁ ≠ 0 := fun h0 ↦ by
      have h1 := hP.2.2.2.2.2.2.1 x₀ hx₀ x₁ hx₁
      rw [show x₀ * x₁ = 0 from h0, mul_zero] at h1
      exact hx₁0 ((smul_eq_zero.mp h1.symm).resolve_left (hB.pos hx₀0).ne')
    have hinv := hKI.2 x₀ x₁ y₁
    have hL : killingBilinForm A (x₀ * x₁) y₁ = 2 * B y₁ y₁ * (Module.finrank ℝ A₀ : ℝ) := by
      simpa using hP.killingBilinForm_apply hB hI A₀.zero_mem hy₁ A₀.zero_mem hy₁
    have hR : killingBilinForm A x₀ (x₁ * y₁) = B y₁ y₁ * (Module.finrank ℝ A₁ : ℝ) := by
      simpa [← hI.2 x₀ x₁ y₁] using hP.killingBilinForm_apply hB hI hx₀ A₁.zero_mem
        (hP.2.2.2.2.2.1 x₁ hx₁ y₁ hy₁) A₁.zero_mem
    rw [hL, hR] at hinv
    exact_mod_cast mul_left_cancel₀ (hB.pos hy₁0).ne' (show B y₁ y₁ * (Module.finrank ℝ A₁ : ℝ) =
      B y₁ y₁ * (2 * (Module.finrank ℝ A₀ : ℝ)) by linarith)
  · rw [isKillingMetrized_def, hP.killingBilinForm_eq_of_mutant hB hI hmut]
    exact ⟨isMetric_smul hB.isMetric (Nat.cast_ne_zero.mpr hP.finrank_right_pos.ne'),
      isInvariantMetric_smul hI _⟩

/-- Every mutant polar algebra is a polar algebra. -/
theorem IsMutantPolarAlg.isPolarAlg {B : LinearMap.BilinForm ℝ A} (hM : IsMutantPolarAlg B) :
    IsPolarAlg B := let ⟨hB, hI, A₀, A₁, hP, _⟩ := hM; ⟨hB, hI, A₀, A₁, hP⟩

/-- Every finite-dimensional mutant polar algebra is Killing-metrized. -/
theorem IsMutantPolarAlg.isKillingMetrized [FiniteDimensional ℝ A] [IsScalarTower ℝ A A]
    {B : LinearMap.BilinForm ℝ A} (hM : IsMutantPolarAlg B) : IsKillingMetrized A :=
  let ⟨hB, hI, _, _, hP, hmut⟩ := hM; (hP.isKillingMetrized_iff hB hI).mpr hmut

/-- In a mutant polar algebra, $\kappa = (\dim A_1) \cdot B$ for every polar decomposition. -/
theorem IsMutantPolarAlg.killingBilinForm_eq [FiniteDimensional ℝ A] [IsScalarTower ℝ A A]
    {B : LinearMap.BilinForm ℝ A} (hM : IsMutantPolarAlg B)
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁) :
    killingBilinForm A = (Module.finrank ℝ A₁ : ℝ) • B :=
  hP.killingBilinForm_eq_of_mutant hM.1 hM.2.1
    ((hP.isKillingMetrized_iff hM.1 hM.2.1).mp hM.isKillingMetrized)

/-- In a mutant polar algebra, every polar decomposition satisfies $\dim A_0 \in \{1, 2, 4, 8\}$. -/
theorem IsMutantPolarAlg.finrank_mem [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hM : IsMutantPolarAlg B)
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁) :
    Module.finrank ℝ A₀ ∈ ({1, 2, 4, 8} : Set ℕ) := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_of_comm r x y⟩
  exact hP.finrank_left_mem_of_mutant hM.1 hM.2.1
    ((hP.isKillingMetrized_iff hM.1 hM.2.1).mp hM.isKillingMetrized)

/-- Every finite-dimensional mutant polar algebra has total dimension in $\{3, 6, 12, 24\}$. -/
theorem IsMutantPolarAlg.finrank_total_mem [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hM : IsMutantPolarAlg B) :
    Module.finrank ℝ A ∈ ({3, 6, 12, 24} : Set ℕ) := by
  rcases hM with ⟨hB, hI, A₀, A₁, hP, hmut⟩
  have hsum := hP.finrank_add hB
  have hmem := hP.finrank_left_mem_of_mutant hB hI hmut
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢; omega

/-- A finite-dimensional polar algebra is Killing-metrized if and only if it is a mutant. -/
theorem IsPolarAlg.isKillingMetrized_iff_mutant [FiniteDimensional ℝ A] [IsScalarTower ℝ A A]
    {B : LinearMap.BilinForm ℝ A} (hP : IsPolarAlg B) :
    IsKillingMetrized A ↔ IsMutantPolarAlg B :=
  ⟨fun hK ↦ let ⟨hB, hI, A₀, A₁, hD⟩ := hP; ⟨hB, hI, A₀, A₁, hD,
    (hD.isKillingMetrized_iff hB hI).mp hK⟩, IsMutantPolarAlg.isKillingMetrized⟩

/-- The Killing trace form is preserved by any non-unital `ℝ`-algebra isomorphism. -/
theorem killingBilinForm_of_algEquiv {C P : Type*}
    [NonUnitalNonAssocRing C] [Module ℝ C] [SMulCommClass ℝ C C] [IsScalarTower ℝ C C]
    [NonUnitalNonAssocRing P] [Module ℝ P] [SMulCommClass ℝ P P] [IsScalarTower ℝ P P]
    (e : C ≃ₗ[ℝ] P) (he : ∀ x y : C, e (x * y) = e x * e y) (x y : C) :
    killingBilinForm C x y = killingBilinForm P (e x) (e y) := by
  rw [killingBilinForm_apply, killingBilinForm_apply, ← show
    e.conj (LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ y) =
      LinearMap.mulLeft ℝ (e x) ∘ₗ LinearMap.mulLeft ℝ (e y) by
        ext p; simp [LinearEquiv.conj_apply, he],
    LinearMap.trace_conj']

/-- Killing-metrizability transfers forward along any non-unital `ℝ`-algebra isomorphism. -/
theorem isKillingMetrized_of_algEquiv {C P : Type*}
    [NonUnitalNonAssocRing C] [Module ℝ C] [SMulCommClass ℝ C C] [IsScalarTower ℝ C C]
    [NonUnitalNonAssocRing P] [Module ℝ P] [SMulCommClass ℝ P P] [IsScalarTower ℝ P P]
    (e : C ≃ₗ[ℝ] P) (he : ∀ x y : C, e (x * y) = e x * e y)
    (hK : IsKillingMetrized C) : IsKillingMetrized P := by
  have hpull : ∀ x y : P, killingBilinForm P x y = killingBilinForm C (e.symm x) (e.symm y) :=
    fun x y ↦ by simpa using (killingBilinForm_of_algEquiv e he (e.symm x) (e.symm y)).symm
  have hmul : ∀ x y : P, e.symm (x * y) = e.symm x * e.symm y :=
    fun x y ↦ e.injective (by simp [he])
  refine ⟨⟨isSymm_killingBilinForm,
    ⟨fun x hx ↦ by simpa using congr_arg e (hK.1.2.1 (e.symm x) fun z ↦ by
        simpa [hpull] using hx (e z)),
     fun y hy ↦ by simpa using congr_arg e (hK.1.2.2 (e.symm y) fun z ↦ by
        simpa [hpull] using hy (e z))⟩⟩,
    ⟨isSymm_killingBilinForm, fun x y z ↦ by rw [hpull, hpull, hmul, hmul, hK.2.2]⟩⟩

/-- Killing-metrizability is invariant under non-unital `ℝ`-algebra isomorphisms. -/
theorem isKillingMetrized_iff_of_algEquiv {C P : Type*}
    [NonUnitalNonAssocRing C] [Module ℝ C] [SMulCommClass ℝ C C] [IsScalarTower ℝ C C]
    [NonUnitalNonAssocRing P] [Module ℝ P] [SMulCommClass ℝ P P] [IsScalarTower ℝ P P]
    (e : C ≃ₗ[ℝ] P) (he : ∀ x y : C, e (x * y) = e x * e y) :
    IsKillingMetrized C ↔ IsKillingMetrized P :=
  ⟨isKillingMetrized_of_algEquiv e he,
    isKillingMetrized_of_algEquiv e.symm fun x y ↦ e.injective (by simp [he])⟩

/-- Any finite-dimensional polar algebra isomorphic to a Killing-metrized algebra is a mutant. -/
theorem isMutantPolarAlg_of_algEquiv_of_isKillingMetrized {C P : Type*}
    [NonUnitalNonAssocCommRing C] [Module ℝ C] [SMulCommClass ℝ C C] [IsScalarTower ℝ C C]
    [FiniteDimensional ℝ C] [NonUnitalNonAssocCommRing P] [Module ℝ P] [SMulCommClass ℝ P P]
    {BP : LinearMap.BilinForm ℝ P} (hP : IsPolarAlg BP)
    (e : C ≃ₗ[ℝ] P) (he : ∀ x y : C, e (x * y) = e x * e y)
    (hK : IsKillingMetrized C) : IsMutantPolarAlg BP := by
  let _ : FiniteDimensional ℝ P := Module.Finite.equiv e
  let _ : IsScalarTower ℝ P P := ⟨fun r x y ↦ smul_mul_of_comm r x y⟩
  exact hP.isKillingMetrized_iff_mutant.mp (isKillingMetrized_of_algEquiv e he hK)

/-- A finite-dimensional Killing-metrized algebra isomorphic to a polar algebra is isomorphic to
a mutant polar algebra. -/
theorem isMutantPolar_of_isAlgebraIsoToPolar_of_isKillingMetrized.{u}
    {C : Type u} [NonUnitalNonAssocCommRing C] [Module ℝ C] [SMulCommClass ℝ C C]
    [IsScalarTower ℝ C C] [FiniteDimensional ℝ C]
    (hIso : IsAlgebraIsoToPolar C) (hK : IsKillingMetrized C) :
    ∃ (P : Type u) (_ : NonUnitalNonAssocCommRing P) (_ : Module ℝ P)
      (_ : SMulCommClass ℝ P P) (BP : LinearMap.BilinForm ℝ P),
      IsMutantPolarAlg BP ∧ ∃ e : C ≃ₗ[ℝ] P, ∀ x y : C, e (x * y) = e x * e y := by
  rcases hIso with ⟨P, _, _, _, BP, hP, e, he⟩
  exact ⟨P, inferInstance, inferInstance, inferInstance, BP,
    isMutantPolarAlg_of_algEquiv_of_isKillingMetrized hP e he hK, e, he⟩

end MutantAndKilling

/-! ### 3. Elduque--Okubo invariance for eikonal algebras and exceptionality -/

section EikonalInvariance

variable {C : Type*} [NonUnitalNonAssocCommRing C] [Module ℝ C]

/-- Linearization of the eikonal identity $x^3 = \theta h(x, x) x$:
$2 x (x y) + x^2 y = \theta h(x, x) y + 2 \theta h(x, y) x$. -/
theorem IsEikonalAlg.linearized
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) (x y : C) :
    (2 : ℝ) • (x * (x * y)) + (x * x) * y = (θ * h x x) • y + (2 * θ * h x y) • x := by
  have h1 := hE.2.2 (x + y); have hm1 := hE.2.2 (x + -y); have hy := hE.2.2 y
  simp only [add_mul, mul_add, neg_mul, mul_neg, neg_neg, h.add_left, h.add_right, h.neg_left,
    h.neg_right, hE.1.symm y x, mul_comm y x] at h1 hm1
  have hsub := congr_arg₂ (· - ·) h1 hm1
  rw [show (((x * x) * x + (x * y) * x + ((x * y) * x + (y * y) * x)) +
      ((x * x) * y + (x * y) * y + ((x * y) * y + (y * y) * y))) -
      (((x * x) * x + -((x * y) * x) + -((x * y) * x + -((y * y) * x))) +
      -((x * x) * y + -((x * y) * y) + -((x * y) * y + -((y * y) * y)))) =
      (2 : ℝ) • ((2 : ℝ) • (x * (x * y)) + (x * x) * y) + (2 : ℝ) • ((y * y) * y) by
        rw [mul_comm x (x * y)]; module,
    show (θ * h x x + θ * h x y + (θ * h x y + θ * h y y)) • (x + y) -
      (θ * h x x + -(θ * h x y) + (-(θ * h x y) + θ * h y y)) • (x + -y) =
      (2 : ℝ) • ((θ * h x x) • y + (2 * θ * h x y) • x) + (2 : ℝ) • ((θ * h y y) • y) by module,
    hy] at hsub
  exact smul_right_injective C (two_ne_zero' ℝ) (add_right_cancel hsub)

/-- Fourth-power identity $(x^2)^2 = 2 \theta h(x, x^2) x - \theta h(x, x) x^2$. -/
theorem IsEikonalAlg.sq_mul_sq [SMulCommClass ℝ C C]
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) (x : C) :
    (x * x) * (x * x) = (2 * θ * h x (x * x)) • x - (θ * h x x) • (x * x) := by
  have hlin := hE.linearized x (x * x)
  rw [mul_comm x (x * x), hE.2.2 x, mul_smul_comm] at hlin
  rw [← add_sub_cancel_left ((2 : ℝ) • ((θ * h x x) • (x * x))) ((x * x) * (x * x)), hlin]; module

/-- In an eikonal algebra, $x^2 = 0$ if and only if $x = 0$. -/
theorem IsEikonalAlg.sq_eq_zero_iff {h : LinearMap.BilinForm ℝ C} {θ : ℝ}
    (hE : IsEikonalAlg h θ) (x : C) : x * x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, zero_mul]⟩
  have h1 := hE.2.2 x; rw [hx, zero_mul] at h1
  rcases smul_eq_zero.mp h1.symm with hsc | h0
  · exact (hE.1.self_eq_zero_iff x).mp ((mul_eq_zero.mp hsc).resolve_left hE.2.1)
  · exact h0

/-- Norm-squaring law $h(x^2, x^2) = \theta h(x, x)^2$ in every eikonal algebra. -/
theorem IsEikonalAlg.sq_norm_eq [SMulCommClass ℝ C C]
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) (x : C) :
    h (x * x) (x * x) = θ * (h x x) ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hx2 : x * x ≠ 0 := mt (hE.sq_eq_zero_iff x).mp hx
    have hcube1 := hE.2.2 (x * x)
    rw [show ((x * x) * (x * x)) * (x * x) = ((θ * h x x) ^ 2) • (x * x) by
      rw [hE.sq_mul_sq x, sub_mul, smul_mul_of_comm, smul_mul_of_comm, mul_comm x (x * x),
        hE.2.2 x, hE.sq_mul_sq x]; module] at hcube1
    have hsc : (θ * h x x) ^ 2 = θ * h (x * x) (x * x) := sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, hcube1, sub_self])).resolve_right hx2)
    exact mul_left_cancel₀ hE.2.1 (by linarith [hsc])

/-- For a nontrivial eikonal algebra, the parameter $\theta$ is strictly positive. -/
theorem IsEikonalAlg.theta_pos [SMulCommClass ℝ C C] [Nontrivial C]
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) : 0 < θ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : C)
  have h1 : 0 < h (x * x) (x * x) := hE.1.pos (mt (hE.sq_eq_zero_iff x).mp hx)
  rw [hE.sq_norm_eq x] at h1
  exact pos_of_mul_pos_left h1 (sq_pos_of_pos (hE.1.pos hx)).le

private lemma eikonal_bilin_sq_mul [SMulCommClass ℝ C C]
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) (x y : C) :
    h (x * x) (x * y) = θ * h x x * h x y := by
  have hexp : ∀ t : ℝ,
      t * (4 * (h (x * x) (x * y) - θ * h x x * h x y)) +
      t ^ 2 * (2 * h (x * x) (y * y) + 4 * h (x * y) (x * y) -
        θ * (2 * h x x * h y y + 4 * (h x y) ^ 2)) +
      t ^ 3 * (4 * (h (x * y) (y * y) - θ * h y y * h x y)) = 0 := fun t ↦ by
    have ht := hE.sq_norm_eq (x + t • y)
    have hsq_t : (x + t • y) * (x + t • y) = x * x + (2 * t) • (x * y) + t ^ 2 • (y * y) := by
      rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_of_comm, smul_mul_of_comm,
        mul_smul_comm, mul_comm y x]; module
    rw [hsq_t] at ht
    simp only [h.add_left, h.add_right, h.smul_left, h.smul_right, hE.1.symm (x * y) (x * x),
      hE.1.symm (y * y) (x * x), hE.1.symm (y * y) (x * y), hE.1.symm y x] at ht
    rw [← sub_eq_zero] at ht; rw [← ht, hE.sq_norm_eq x, hE.sq_norm_eq y]; ring
  linarith [hexp 1, hexp (-1), hexp 2]

private lemma eikonal_assoc_of_unit_ortho [SMulCommClass ℝ C C]
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ)
    {x : C} (hnorm : θ * h x x = 1) (hortho : h x (x * x) = 0) (y : C) :
    h (x * x) y = h x (x * y) := by
  have hsq2 : (x * x) * (x * x) = -(x * x) := by rw [hE.sq_mul_sq x, hortho, hnorm]; simp
  have hnorm2 : θ * h (x * x) (x * x) = 1 := by rw [hE.sq_norm_eq x]; nlinarith [hnorm]
  have h1 : h (x * x) ((x * x) * y) = -h (x * x) y := by
    have ha := eikonal_bilin_sq_mul hE (x * x) y
    rw [hsq2, h.neg_left, hnorm2, one_mul] at ha; linarith
  have h2 : h (x * x) (x * (x * y)) = h x (x * y) := by
    have ha := eikonal_bilin_sq_mul hE x (x * y); rwa [hnorm, one_mul] at ha
  have hlin := congr_arg (fun w ↦ h (x * x) w) (hE.linearized x y)
  simp only [h.add_right, h.smul_right, h1, h2, hnorm, one_mul, hE.1.symm (x * x) x,
    hortho] at hlin
  linarith

private lemma trig_three_points_zero {u p q α : ℝ}
    (h0 : u + p * Real.cos α + q * Real.sin α = 0)
    (h1 : u + p * Real.cos (α + 2 * Real.pi / 3) + q * Real.sin (α + 2 * Real.pi / 3) = 0)
    (h2 : u + p * Real.cos (α + 4 * Real.pi / 3) + q * Real.sin (α + 4 * Real.pi / 3) = 0) :
    u = 0 ∧ p = 0 := by
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hs23 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; norm_num
  have hs43 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
  rw [Real.cos_add, Real.sin_add, hc23, hs23] at h1
  rw [Real.cos_add, Real.sin_add, hc43, hs43] at h2
  have hu : u = 0 := by linarith
  rw [hu, zero_add] at h0 h1
  have horth : -p * Real.sin α + q * Real.cos α = 0 := by
    have h0' : (√3 / 2) * (-p * Real.sin α + q * Real.cos α) = 0 := by linarith
    exact (mul_eq_zero.mp h0').resolve_left (by positivity)
  have hp : p = 0 := by
    have : p * (Real.cos α ^ 2 + Real.sin α ^ 2) =
        Real.cos α * (p * Real.cos α + q * Real.sin α) -
          Real.sin α * (-p * Real.sin α + q * Real.cos α) := by ring
    rw [Real.cos_sq_add_sin_sq α, mul_one, h0, horth] at this; linarith
  exact ⟨hu, hp⟩

/-- **Elduque--Okubo invariance theorem** for Euclidean eikonal algebras: the Euclidean metric `h`
of any eikonal algebra $x^3 = \theta h(x, x) x$ is automatically associative. -/
theorem IsEikonalAlg.isInvariantMetric [SMulCommClass ℝ C C]
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) :
    IsInvariantMetric h := by
  refine ⟨hE.1.1, ?_⟩
  rcases subsingleton_or_nontrivial C with hsub | hnt
  · intro x y z; rw [Subsingleton.elim (x * y) x, Subsingleton.elim (y * z) z]
  · have hθ : 0 < θ := hE.theta_pos
    have hdiag : ∀ x y : C, h (x * x) y = h x (x * y) := by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp
      · have hnorm_pos : 0 < θ * h x x := mul_pos hθ (hE.1.pos hx)
        set r := (√(θ * h x x))⁻¹; set u := r • x
        have hr_ne : r ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hnorm_pos)
        have hu_norm : θ * h u u = 1 := by
          simp only [u, h.smul_left, h.smul_right, r]
          rw [show θ * ((√(θ * h x x))⁻¹ * ((√(θ * h x x))⁻¹ * h x x)) =
            (θ * h x x) / (√(θ * h x x) * √(θ * h x x)) by ring,
            Real.mul_self_sqrt hnorm_pos.le, div_self hnorm_pos.ne']
        suffices hu_assoc : h (u * u) y = h u (u * y) by
          simp only [u, smul_mul_of_comm, mul_smul_comm, h.smul_left, h.smul_right] at hu_assoc
          exact mul_left_cancel₀ (mul_ne_zero hr_ne hr_ne) (by linarith)
        set c := θ * h u (u * u)
        have hu2_norm : θ * h (u * u) (u * u) = 1 := by rw [hE.sq_norm_eq u]; nlinarith [hu_norm]
        have hdiff_norm : θ * h (u * u - c • u) (u * u - c • u) = 1 - c ^ 2 := by
          simp only [h.sub_left, h.sub_right, h.smul_left, h.smul_right, hE.1.symm (u * u) u]
          nlinarith [hu_norm, hu2_norm]
        have hcs_nonneg : 0 ≤ 1 - c ^ 2 :=
          hdiff_norm ▸ mul_nonneg hθ.le (hE.1.nonneg _)
        by_cases hc_eq : c ^ 2 = 1
        · have hu2_eq : u * u = c • u := sub_eq_zero.mp ((hE.1.self_eq_zero_iff _).mp
            ((mul_eq_zero.mp (by rw [hc_eq, sub_self] at hdiff_norm; exact hdiff_norm)).resolve_left
              hθ.ne'))
          have ha := eikonal_bilin_sq_mul hE u y
          rw [hu2_eq, h.smul_left, hu_norm, one_mul] at ha
          have hmul : c * (c * h u (u * y)) = c * h u y := congr_arg (c * ·) ha
          rw [← mul_assoc, ← sq, hc_eq, one_mul] at hmul; rw [hu2_eq, h.smul_left, hmul]
        · have hc_lt : c ^ 2 < 1 := lt_of_le_of_ne (by linarith) hc_eq
          set s := √(1 - c ^ 2); set e₁ := u; set e₂ := s⁻¹ • (u * u - c • u)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
          have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
          have he₁₂ : h e₁ e₂ = 0 := by
            simp only [e₁, e₂, h.sub_right, h.smul_right]
            have h0 : θ * (h u (u * u) - c * h u u) = 0 := by
              rw [mul_sub, mul_left_comm, hu_norm]; simp [c]
            rw [(mul_eq_zero.mp h0).resolve_left hθ.ne', mul_zero]
          have he₂_norm : θ * h e₂ e₂ = 1 := by
            simp only [e₂, h.smul_left, h.smul_right]
            rw [show θ * (s⁻¹ * (s⁻¹ * h (u * u - c • u) (u * u - c • u))) =
              s⁻¹ * s⁻¹ * (θ * h (u * u - c • u) (u * u - c • u)) by ring, hdiff_norm, ← hs_sq]
            field_simp [hs_pos.ne']
          have he₁_mul_e₁ : e₁ * e₁ = c • e₁ + s • e₂ := by
            simp only [e₁, e₂, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; abel
          have hu3 : (u * u) * u = u := by rw [hE.2.2 u, hu_norm, one_smul]
          have he₁_mul_e₂ : e₁ * e₂ = s • e₁ - c • e₂ := by
            have h1 : s⁻¹ * (1 - c ^ 2) = s := by rw [← hs_sq]; field_simp [hs_pos.ne']
            have h2 : s⁻¹ * (c * s) = c := by field_simp [hs_pos.ne']
            calc e₁ * e₂ = s⁻¹ • ((u * u) * u - c • (u * u)) := by
                  simp only [e₁, e₂, mul_smul_comm, mul_sub, mul_comm u (u * u)]
              _ = (s⁻¹ * (1 - c ^ 2)) • e₁ - (s⁻¹ * (c * s)) • e₂ := by
                  rw [hu3, show u * u = c • e₁ + s • e₂ from he₁_mul_e₁]; module
              _ = s • e₁ - c • e₂ := by rw [h1, h2]
          have he₂_mul_e₂ : e₂ * e₂ = -(c • e₁ + s • e₂) := by
            have hu4 : (u * u) * (u * u) = (2 * c) • u - u * u := by
              have h4 := hE.sq_mul_sq u; rw [hu_norm, one_smul] at h4
              simpa [c, mul_assoc] using h4
            have hinv : s⁻¹ * s⁻¹ * (1 - c ^ 2) = 1 := by rw [← hs_sq]; field_simp [hs_pos.ne']
            have hexp : (u * u - c • u) * (u * u - c • u) = -(1 - c ^ 2) • (u * u) := by
              simp only [sub_mul, mul_sub, smul_mul_of_comm, mul_smul_comm, mul_comm u (u * u),
                hu4, hu3]; module
            rw [show e₂ * e₂ = (s⁻¹ * s⁻¹) • ((u * u - c • u) * (u * u - c • u)) by
                simp only [e₂, smul_mul_of_comm, mul_smul_comm, smul_smul],
              hexp, smul_smul, show s⁻¹ * s⁻¹ * -(1 - c ^ 2) = -1 by linarith [hinv],
              neg_one_smul, ← he₁_mul_e₁]
          set φ := Real.arccos c / 3
          have hcos3φ : Real.cos (3 * φ) = c := by
            rw [show 3 * φ = Real.arccos c by ring]
            exact Real.cos_arccos (by nlinarith) (by nlinarith)
          have hsin3φ : Real.sin (3 * φ) = s := by
            rw [show 3 * φ = Real.arccos c by ring]; exact Real.sin_arccos c
          let v : ℝ → C := fun α ↦ Real.cos α • e₁ + Real.sin α • e₂
          have hv_norm : ∀ α, θ * h (v α) (v α) = 1 := fun α ↦ by
            simp only [v, h.add_left, h.add_right, h.smul_left, h.smul_right,
              hE.1.symm e₂ e₁, he₁₂, mul_zero, add_zero, zero_add]
            nlinarith [hu_norm, he₂_norm, Real.cos_sq_add_sin_sq α]
          have hv_cubic : ∀ α, θ * h (v α) (v α * v α) = Real.cos (3 * α - 3 * φ) := fun α ↦ by
            have hv2 : v α * v α =
                (c * Real.cos (2 * α) + s * Real.sin (2 * α)) • e₁ +
                (s * Real.cos (2 * α) - c * Real.sin (2 * α)) • e₂ := by
              simp only [v, add_mul, mul_add, smul_mul_of_comm, mul_smul_comm, mul_comm e₂ e₁,
                he₁_mul_e₁, he₁_mul_e₂, he₂_mul_e₂, Real.cos_two_mul', Real.sin_two_mul]; module
            rw [hv2]; simp only [v, h.add_left, h.add_right, h.smul_left, h.smul_right,
              hE.1.symm e₂ e₁, he₁₂, mul_zero, add_zero, zero_add]
            rw [show θ * (Real.cos α * ((c * Real.cos (2 * α) + s * Real.sin (2 * α)) * h e₁ e₁) +
                Real.sin α * ((s * Real.cos (2 * α) - c * Real.sin (2 * α)) * h e₂ e₂)) =
              Real.cos α * (c * Real.cos (2 * α) + s * Real.sin (2 * α)) * (θ * h e₁ e₁) +
              Real.sin α * (s * Real.cos (2 * α) - c * Real.sin (2 * α)) * (θ * h e₂ e₂) by ring,
              hu_norm, he₂_norm, ← hcos3φ, ← hsin3φ,
              show 3 * α - 3 * φ = α + (2 * α - 3 * φ) by ring, Real.cos_add,
              Real.cos_sub, Real.sin_sub]; ring
          let A₁ := h (e₁ * e₁) y - h e₁ (e₁ * y)
          let A₂ := 2 * h (e₁ * e₂) y - h e₁ (e₂ * y) - h e₂ (e₁ * y)
          let A₃ := h (e₂ * e₂) y - h e₂ (e₂ * y)
          have hD_zero : ∀ α, Real.cos (3 * α - 3 * φ) = 0 →
              (A₁ + A₃) / 2 + ((A₁ - A₃) / 2) * Real.cos (2 * α) +
                (A₂ / 2) * Real.sin (2 * α) = 0 := fun α hcos0 ↦ by
            have hD_eq : h (v α * v α) y - h (v α) (v α * y) =
                (A₁ + A₃) / 2 + ((A₁ - A₃) / 2) * Real.cos (2 * α) +
                  (A₂ / 2) * Real.sin (2 * α) := by
              simp only [v, add_mul, mul_add, smul_mul_of_comm, mul_smul_comm, mul_comm e₂ e₁,
                h.add_left, h.add_right, h.smul_left, h.smul_right, A₁, A₂, A₃,
                Real.cos_two_mul', Real.sin_two_mul]
              linear_combination ((h (e₁ * e₁) y - h e₁ (e₁ * y) +
                (h (e₂ * e₂) y - h e₂ (e₂ * y))) / 2) * Real.cos_sq_add_sin_sq α
            rw [← hD_eq]
            exact sub_eq_zero.mpr (eikonal_assoc_of_unit_ortho hE (hv_norm α)
              ((mul_eq_zero.mp (by rw [hv_cubic α, hcos0])).resolve_left hθ.ne') y)
          have hz0 := hD_zero (φ + Real.pi / 6) (by
            rw [show 3 * (φ + Real.pi / 6) - 3 * φ = Real.pi / 2 by ring, Real.cos_pi_div_two])
          have hz1 := hD_zero (φ + Real.pi / 6 + Real.pi / 3) (by
            rw [show 3 * (φ + Real.pi / 6 + Real.pi / 3) - 3 * φ =
              Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
          have hz2 := hD_zero (φ + Real.pi / 6 + 2 * Real.pi / 3) (by
            rw [show 3 * (φ + Real.pi / 6 + 2 * Real.pi / 3) - 3 * φ =
              Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi_div_two])
          have hpair := trig_three_points_zero (α := 2 * (φ + Real.pi / 6)) hz0
            (by simpa [show 2 * (φ + Real.pi / 6 + Real.pi / 3) =
              2 * (φ + Real.pi / 6) + 2 * Real.pi / 3 by ring] using hz1)
            (by simpa [show 2 * (φ + Real.pi / 6 + 2 * Real.pi / 3) =
              2 * (φ + Real.pi / 6) + 4 * Real.pi / 3 by ring] using hz2)
          exact sub_eq_zero.mp (show A₁ = 0 by linarith [hpair.1, hpair.2])
    have hpol : ∀ x y z : C, 2 * h (x * z) y = h x (z * y) + h z (x * y) := fun x y z ↦ by
      have hxz := hdiag (x + z) y; have hx := hdiag x y; have hz := hdiag z y
      simp only [add_mul, mul_add, h.add_left, h.add_right, mul_comm z x] at hxz; linarith
    intro x y z
    have h1 := hpol x y z; have h2 := hpol y z x
    rw [mul_comm z y, hE.1.symm z (x * y)] at h1
    rw [mul_comm y x, hE.1.symm y (x * z)] at h2; linarith

/-- Every exact eikonal algebra with parameter $\theta$ is exact radial Hsiang. -/
theorem IsEikonalAlg.isExactRadialHsiang [SMulCommClass ℝ C C]
    {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) (hEx : IsExact C) :
    IsExactRadialHsiang h θ :=
  isExactRadialHsiang_iff.mpr ⟨hE.1, hE.isInvariantMetric, hEx, fun x ↦ by
    rw [hE.2.2 x, h.smul_right, hE.1.symm (x * x) x, mul_assoc]⟩

/-- Every exact eikonal algebra with $\theta = 4 / 3$ is normalized radial Hsiang. -/
theorem IsEikonalAlg.isNormalizedRadialHsiang [SMulCommClass ℝ C C]
    {h : LinearMap.BilinForm ℝ C} (hE : IsEikonalAlg h (4 / 3 : ℝ)) (hEx : IsExact C) :
    IsNormalizedRadialHsiang h :=
  hE.isExactRadialHsiang hEx

end EikonalInvariance

/-- No eikonal algebra is algebra-isomorphic to any polar algebra. -/
theorem IsEikonalAlg.not_isAlgebraIsoToPolar.{u} {C : Type u} [NonUnitalNonAssocCommRing C]
    [Module ℝ C] {h : LinearMap.BilinForm ℝ C} {θ : ℝ} (hE : IsEikonalAlg h θ) :
    ¬ IsAlgebraIsoToPolar C := by
  rintro ⟨P, _, _, _, BP, ⟨_, _, P₀, _, hPD⟩, e, he⟩
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPD.1
  set x := e.symm u
  have hx0 : x ≠ 0 := fun h0 ↦ hu0 (by simpa [x] using congr_arg e h0)
  have hx2 : x * x = 0 := e.injective (by simp [he, x, hPD.2.2.2.2.1 u hu u hu])
  exact hx0 ((hE.sq_eq_zero_iff x).mp hx2)

section EikonalInvarianceCont

variable {C : Type*} [NonUnitalNonAssocCommRing C] [Module ℝ C]

/-- Every nontrivial exact eikonal algebra with $\theta = 4 / 3$ is exceptional Hsiang. -/
theorem IsEikonalAlg.isExceptionalHsiangAlg [SMulCommClass ℝ C C] [Nontrivial C]
    {h : LinearMap.BilinForm ℝ C} (hE : IsEikonalAlg h (4 / 3 : ℝ)) (hEx : IsExact C) :
    IsExceptionalHsiangAlg h :=
  ⟨hE.isNormalizedRadialHsiang hEx,
    let ⟨x, hx⟩ := exists_ne (0 : C); ⟨x, x, mt (hE.sq_eq_zero_iff x).mp hx⟩,
    hE.not_isAlgebraIsoToPolar⟩

/-- For any finite-dimensional exact eikonal algebra, $\kappa = \frac{\theta}{2}(\dim C + 2) h$. -/
theorem IsEikonalAlg.killingBilinForm_eq [FiniteDimensional ℝ C] [SMulCommClass ℝ C C]
    [IsScalarTower ℝ C C] {h : LinearMap.BilinForm ℝ C} {θ : ℝ}
    (hE : IsEikonalAlg h θ) (hEx : IsExact C) :
    killingBilinForm C = (θ / 2 * ((Module.finrank ℝ C : ℝ) + 2)) • h := by
  refine bilinForm_eq_of_diag_eq isSymm_killingBilinForm
    ⟨fun x y ↦ by simp [hE.1.symm x y]⟩ fun x ↦ ?_
  have htr := congr_arg (LinearMap.trace ℝ C) (show
    (2 : ℝ) • (LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ x) + LinearMap.mulLeft ℝ (x * x) =
      (θ * h x x) • LinearMap.id + (2 * θ) • (h x).smulRight x by
    ext y; simpa [mul_assoc, smul_smul] using hE.linearized x y)
  simp only [map_add, map_smul, hEx (x * x), add_zero, LinearMap.trace_id,
    LinearMap.trace_smulRight, smul_eq_mul] at htr
  simp only [killingBilinForm_apply, LinearMap.smul_apply, smul_eq_mul]; linarith

/-- Every finite-dimensional exact eikonal algebra is Killing-metrized. -/
theorem IsEikonalAlg.isKillingMetrized [FiniteDimensional ℝ C] [SMulCommClass ℝ C C]
    [IsScalarTower ℝ C C] {h : LinearMap.BilinForm ℝ C} {θ : ℝ}
    (hE : IsEikonalAlg h θ) (hEx : IsExact C) : IsKillingMetrized C := by
  rw [isKillingMetrized_def, hE.killingBilinForm_eq hEx]
  exact ⟨isMetric_smul hE.1.isMetric (mul_ne_zero (div_ne_zero hE.2.1 two_ne_zero) (by positivity)),
    isInvariantMetric_smul hE.isInvariantMetric _⟩

end EikonalInvarianceCont

/-! ### 4. Polar idempotents, Peirce dimensions, and hidden Jordan non-simplicity -/

section PolarPeirce

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Component identities for any nonzero idempotent $c = c_0 + c_1$ in a polar algebra. -/
theorem IsPolarDecomposition.idempotent_decomp {B : LinearMap.BilinForm ℝ A}
    {A₀ A₁ : Submodule ℝ A} (hP : IsPolarDecomposition B A₀ A₁)
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {c c₀ c₁ : A} (hc0 : c ≠ 0) (hc : c * c = c)
    (hc₀ : c₀ ∈ A₀) (hc₁ : c₁ ∈ A₁) (hsum : c = c₀ + c₁) :
    c₁ * c₁ = c₀ ∧ c₀ * c₁ = (1 / 2 : ℝ) • c₁ ∧
      B c₀ c₀ = 1 / 4 ∧ B c₁ c₁ = 1 / 2 ∧ B c c = 3 / 4 := by
  have hsq : c₁ * c₁ + (2 : ℝ) • (c₀ * c₁) = c₀ + c₁ := by
    have h1 := hc
    rw [hsum, add_mul, mul_add, mul_add, hP.2.2.2.2.1 c₀ hc₀ c₀ hc₀, zero_add,
      mul_comm c₁ c₀] at h1
    rw [← h1, two_smul]; abel
  obtain ⟨hc1sq, h2c01⟩ := hP.eq_of_add_eq hB (hP.2.2.2.2.2.1 c₁ hc₁ c₁ hc₁) hc₀
    (A₁.smul_mem _ (hP.mul_mem_right hB hI hc₀ hc₁)) hc₁ hsq
  have hc01 : c₀ * c₁ = (1 / 2 : ℝ) • c₁ := by
    simpa [smul_smul] using congr_arg ((1 / 2 : ℝ) • ·) h2c01
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hc0 (by rw [hsum, ← hc1sq, h0, zero_mul, add_zero])
  have hBc₀ : B c₀ c₀ = 1 / 4 := by
    have h1 := hP.2.2.2.2.2.2.1 c₀ hc₀ c₁ hc₁
    rw [hc01, mul_smul_comm, hc01, smul_smul] at h1
    linarith [(smul_eq_zero.mp (show ((1 / 2 * (1 / 2) : ℝ) - B c₀ c₀) • c₁ = 0 by
      rw [sub_smul, h1, sub_self])).resolve_right hc₁_ne]
  have hBc₁ : B c₁ c₁ = 1 / 2 := by
    rw [show B c₁ c₁ = 2 * B (c₀ * c₁) c₁ by rw [hc01, B.smul_left]; ring,
      hI.2 c₀ c₁ c₁, hc1sq, hBc₀]; norm_num
  exact ⟨hc1sq, hc01, hBc₀, hBc₁, by
    rw [hsum, B.add_left, B.add_right, B.add_right, hP.2.2.1 c₀ hc₀ c₁ hc₁, hB.symm c₁ c₀,
      hP.2.2.1 c₀ hc₀ c₁ hc₁, hBc₀, hBc₁]; norm_num⟩

private def polarOrthoLeft (B : LinearMap.BilinForm ℝ A) (A₀ : Submodule ℝ A) (c₀ : A) :
    Submodule ℝ A where
  carrier := {u | u ∈ A₀ ∧ B u c₀ = 0}
  add_mem' hu hv := ⟨A₀.add_mem hu.1 hv.1, by rw [B.add_left, hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨A₀.zero_mem, by simp⟩
  smul_mem' r _ hu := ⟨A₀.smul_mem r hu.1, by rw [B.smul_left, hu.2, mul_zero]⟩

private def polarKernel (A₁ : Submodule ℝ A) (c₀ c₁ : A) : Submodule ℝ A where
  carrier := {w | w ∈ A₁ ∧ c₀ * w = (-1 / 2 : ℝ) • w ∧ c₁ * w = 0}
  add_mem' hu hv := ⟨A₁.add_mem hu.1 hv.1, by rw [mul_add, hu.2.1, hv.2.1, smul_add],
    by rw [mul_add, hu.2.2, hv.2.2, add_zero]⟩
  zero_mem' := ⟨A₁.zero_mem, by simp, by simp⟩
  smul_mem' r _ hu := ⟨A₁.smul_mem r hu.1, by rw [mul_smul_comm, hu.2.1, smul_comm],
    by rw [mul_smul_comm, hu.2.2, smul_zero]⟩

private lemma polar_peirce_characterization [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {c c₀ c₁ : A} (hc0 : c ≠ 0) (hc : c * c = c)
    (hc₀ : c₀ ∈ A₀) (hc₁ : c₁ ∈ A₁) (hsum : c = c₀ + c₁) :
    Module.finrank ℝ (polarOrthoLeft B A₀ c₀) = Module.finrank ℝ A₀ - 1 ∧
    Module.finrank ℝ (polarKernel A₁ c₀ c₁) + Module.finrank ℝ A₀ =
      Module.finrank ℝ A₁ / 2 + 1 ∧
    (∀ x : A, x ∈ peirceEigenspace c (-1) ↔
      ∃ u ∈ polarOrthoLeft B A₀ c₀, x = u - (2 : ℝ) • (u * c₁)) ∧
    (∀ x : A, x ∈ peirceEigenspace c (-1 / 2) ↔
      ∃ (t : ℝ), ∃ w ∈ polarKernel A₁ c₀ c₁, x = t • ((2 : ℝ) • c₀ - c₁) + w) ∧
    (∀ x : A, x ∈ peirceEigenspace c 1 ↔ ∃ a : ℝ, x = a • c) := by
  obtain ⟨hc1sq, hc01, hBc₀, hBc₁, _⟩ := hP.idempotent_decomp hB hI hc0 hc hc₀ hc₁ hsum
  set A₀' := polarOrthoLeft B A₀ c₀; set W₀ := polarKernel A₁ c₀ c₁
  have hA₀'_dim : Module.finrank ℝ A₀' = Module.finrank ℝ A₀ - 1 := by
    let φ : A₀ →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ B u.1 c₀, map_add' := fun u v ↦ B.add_left u.1 v.1 c₀
        map_smul' := fun r u ↦ by simp }
    have hsurj : Function.Surjective φ := fun r ↦
      ⟨⟨(4 * r) • c₀, A₀.smul_mem _ hc₀⟩,
        by change B ((4 * r) • c₀) c₀ = r; rw [B.smul_left, hBc₀]; ring⟩
    have hker_eq : (LinearMap.ker φ).map A₀.subtype = A₀' := by
      ext u; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, φ]
      exact ⟨fun ⟨⟨v, hv⟩, hBv, hvu⟩ ↦ hvu ▸ ⟨hv, hBv⟩, fun ⟨hu, hBu⟩ ↦ ⟨⟨u, hu⟩, hBu, rfl⟩⟩
    have hdim_ker : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ A₀' := by
      rw [← hker_eq]
      exact ((LinearMap.ker φ).equivMapOfInjective A₀.subtype A₀.injective_subtype).finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim_ker] at hrn
    have := hP.finrank_left_pos; omega
  let E : Module.End ℝ A₁ := (2 : ℝ) • restrictMulLeft hP hB hI ⟨c₀, hc₀⟩
  have hE_sq : E ∘ₗ E = LinearMap.id := by
    ext v; change (2 : ℝ) • (c₀ * ((2 : ℝ) • (c₀ * v.1))) = v.1
    rw [mul_smul_comm, smul_smul, hP.2.2.2.2.2.2.1 c₀ hc₀ v.1 v.2, hBc₀, smul_smul]; norm_num
  have hE_tr : LinearMap.trace ℝ A₁ E = 0 := by
    rw [map_smul, ← trace_mulLeft_eq_restrict hP hB hI ⟨c₀, hc₀⟩,
      hP.trace_mulLeft_eq_zero_of_mem_left hB hI hc₀, smul_zero]
  set Vm := LinearMap.ker (E + LinearMap.id)
  have hVm_mem : ∀ v : A₁, v ∈ Vm ↔ c₀ * v.1 = (-1 / 2 : ℝ) • v.1 := fun v ↦ by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, Subtype.ext_iff]
    change (2 : ℝ) • (c₀ * v.1) + v.1 = 0 ↔ c₀ * v.1 = (-1 / 2 : ℝ) • v.1
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul]; module⟩
    simpa [smul_smul, neg_div] using congr_arg ((1 / 2 : ℝ) • ·) (eq_neg_of_add_eq_zero_left h)
  have hVm_dim : Module.finrank ℝ Vm = Module.finrank ℝ A₁ / 2 := by
    have heq : Module.finrank ℝ (LinearMap.ker (E - LinearMap.id)) = Module.finrank ℝ Vm :=
      involution_finrank_eq_of_trace_zero hE_sq hE_tr
    have hcompl := involution_isCompl hE_sq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (E - LinearMap.id)) Vm
    rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero] at hsum
    omega
  have hPhi_mem : ∀ u (hu : u ∈ A₀'), (⟨u * c₁, hP.mul_mem_right hB hI hu.1 hc₁⟩ : A₁) ∈ Vm := by
    rintro u ⟨hu, hBu⟩; rw [hVm_mem]
    have hpol := hP.mul_mul_add_mul_mul hB hc₀ hu hc₁
    rw [hB.symm c₀ u, hBu, mul_zero, zero_smul, hc01, mul_smul_comm] at hpol
    simpa [neg_div] using eq_neg_of_add_eq_zero_left hpol
  have hPsi_mem : ∀ v : A₁, v ∈ Vm → c₁ * v.1 ∈ A₀' := fun v hv ↦ by
    refine ⟨hP.2.2.2.2.2.1 c₁ hc₁ v.1 v.2, ?_⟩
    have h1 : B (c₀ * c₁) v.1 = B c₁ (c₀ * v.1) := by rw [mul_comm c₀ c₁, hI.2 c₁ c₀ v.1]
    rw [hc01, (hVm_mem v).mp hv, B.smul_left, B.smul_right] at h1
    rw [mul_comm c₁ v.1, hI.2 v.1 c₁ c₀, mul_comm c₁ c₀, hc01, B.smul_right, hB.symm v.1 c₁,
      show B c₁ v.1 = 0 by linarith, mul_zero]
  let Ψ : Vm →ₗ[ℝ] A₀' :=
    { toFun := fun v ↦ ⟨(2 : ℝ) • (c₁ * v.1.1), A₀'.smul_mem _ (hPsi_mem v.1 v.2)⟩
      map_add' := fun v w ↦ by ext; simp [mul_add, smul_add]
      map_smul' := fun r v ↦ by
        ext; change (2 : ℝ) • (c₁ * (r • v.1.1)) = r • ((2 : ℝ) • (c₁ * v.1.1))
        rw [mul_smul_comm]; module }
  have hPsi_surj : Function.Surjective Ψ := fun ⟨u, hu⟩ ↦
    ⟨⟨⟨u * c₁, hP.mul_mem_right hB hI hu.1 hc₁⟩, hPhi_mem u hu⟩, by
      ext; change (2 : ℝ) • (c₁ * (u * c₁)) = u
      rw [mul_comm u c₁, hP.mul_mul_left_of_mem hB hI hu.1 hc₁, hBc₁, smul_smul]; norm_num⟩
  have hW₀_eq : (LinearMap.ker Ψ).map (A₁.subtype.comp Vm.subtype) = W₀ := by
    ext w; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype]
    refine ⟨fun ⟨⟨⟨v, hvA₁⟩, hvVm⟩, hker, hvw⟩ ↦ hvw ▸ ⟨hvA₁, (hVm_mem ⟨v, hvA₁⟩).mp hvVm,
      (smul_eq_zero.mp (congr_arg Subtype.val hker)).resolve_left (two_ne_zero' ℝ)⟩,
      fun ⟨hwA₁, hwc₀, hwc₁⟩ ↦ ⟨⟨⟨w, hwA₁⟩, (hVm_mem ⟨w, hwA₁⟩).mpr hwc₀⟩,
        by ext; change (2 : ℝ) • (c₁ * w) = 0; rw [hwc₁, smul_zero], rfl⟩⟩
  have hW₀_dim : Module.finrank ℝ W₀ + Module.finrank ℝ A₀ = Module.finrank ℝ A₁ / 2 + 1 := by
    have hdim_ker : Module.finrank ℝ (LinearMap.ker Ψ) = Module.finrank ℝ W₀ := by
      rw [← hW₀_eq]
      exact ((LinearMap.ker Ψ).equivMapOfInjective (A₁.subtype.comp Vm.subtype)
        (A₁.injective_subtype.comp Vm.injective_subtype)).finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [LinearMap.range_eq_top.mpr hPsi_surj, finrank_top, hdim_ker, hVm_dim, hA₀'_dim] at hrn
    have := hP.finrank_left_pos; omega
  have hpeirce_comp : ∀ (μ : ℝ) {x₀ x₁ : A}, x₀ ∈ A₀ → x₁ ∈ A₁ →
      (c * (x₀ + x₁) = μ • (x₀ + x₁) ↔ c₁ * x₁ = μ • x₀ ∧ c₀ * x₁ + c₁ * x₀ = μ • x₁) := by
    intro μ x₀ x₁ hx₀ hx₁
    have hcx : c * (x₀ + x₁) = (c₁ * x₁) + (c₀ * x₁ + c₁ * x₀) := by
      rw [hsum, add_mul, mul_add, mul_add, hP.2.2.2.2.1 c₀ hc₀ x₀ hx₀, zero_add]; abel
    rw [hcx, smul_add]
    exact ⟨hP.eq_of_add_eq hB (hP.2.2.2.2.2.1 c₁ hc₁ x₁ hx₁) (A₀.smul_mem _ hx₀)
      (A₁.add_mem (hP.mul_mem_right hB hI hc₀ hx₁)
        (mul_comm x₀ c₁ ▸ hP.mul_mem_right hB hI hx₀ hc₁)) (A₁.smul_mem _ hx₁),
      fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩
  have hc0_c1_mul : ∀ {x₀ : A}, x₀ ∈ A₀ →
      c₀ * (c₁ * x₀) = (2 * B c₀ x₀) • c₁ - (1 / 2 : ℝ) • (c₁ * x₀) := fun {x₀} hx₀ ↦ by
    have hpol := hP.mul_mul_add_mul_mul hB hc₀ hx₀ hc₁
    rw [hc01, mul_smul_comm, mul_comm x₀ c₁] at hpol; exact eq_sub_of_add_eq hpol
  refine ⟨hA₀'_dim, hW₀_dim, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [mem_peirceEigenspace_iff]; constructor
    · intro hcx; obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hP.exists_add_mem x
      obtain ⟨hE0, hE1⟩ := (hpeirce_comp (-1) hx₀ hx₁).mp hcx
      have hB0 : B x₀ c₀ = 0 := by
        have h1 := congr_arg (fun w ↦ B w c₀) hE0; have h2 := congr_arg (fun w ↦ B w c₁) hE1
        rw [mul_comm c₁ x₁, hI.2 x₁ c₁ c₀, mul_comm c₁ c₀, hc01, B.smul_right, B.smul_left] at h1
        rw [B.add_left, mul_comm c₀ x₁, hI.2 x₁ c₀ c₁, hc01, B.smul_right,
          mul_comm c₁ x₀, hI.2 x₀ c₁ c₁, hc1sq, B.smul_left] at h2; linarith
      have hmul0 := congr_arg (c₀ * ·) hE1
      rw [mul_add, hP.2.2.2.2.2.2.1 c₀ hc₀ x₁ hx₁, hBc₀, hc0_c1_mul hx₀, hB.symm c₀ x₀, hB0,
        mul_zero, zero_smul, zero_sub, mul_smul_comm, eq_sub_of_add_eq hE1] at hmul0
      have h3 : (3 / 4 : ℝ) • x₁ = (-3 / 2 : ℝ) • (c₁ * x₀) := by
        have h0 := sub_eq_zero.mpr hmul0
        calc (3 / 4 : ℝ) • x₁ = -((1 / 4 : ℝ) • x₁ + -((1 / 2 : ℝ) • (c₁ * x₀)) -
              ((-1 : ℝ) • ((-1 : ℝ) • x₁ - c₁ * x₀))) + (-3 / 2 : ℝ) • (c₁ * x₀) := by module
          _ = (-3 / 2 : ℝ) • (c₁ * x₀) := by rw [h0, neg_zero, zero_add]
      have h4 := congr_arg ((4 / 3 : ℝ) • ·) h3
      rw [smul_smul, smul_smul] at h4; norm_num at h4
      exact ⟨x₀, ⟨hx₀, hB0⟩, by rw [h4, mul_comm x₀ c₁]; module⟩
    · rintro ⟨u, hu, rfl⟩
      rw [show u - (2 : ℝ) • (u * c₁) = u + (-(2 : ℝ) • (u * c₁)) by module,
        hpeirce_comp (-1) hu.1 (A₁.smul_mem _ (hP.mul_mem_right hB hI hu.1 hc₁))]
      exact ⟨by rw [mul_smul_comm, mul_comm u c₁, hP.mul_mul_left_of_mem hB hI hu.1 hc₁, hBc₁]
                module,
        by rw [mul_smul_comm, mul_comm u c₁, hc0_c1_mul hu.1, hB.symm c₀ u, hu.2]; module⟩
  · rw [mem_peirceEigenspace_iff]; constructor
    · intro hcx; obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hP.exists_add_mem x
      obtain ⟨hE0, hE1⟩ := (hpeirce_comp (-1 / 2) hx₀ hx₁).mp hcx
      have hmul0 := congr_arg (c₀ * ·) hE1
      rw [mul_add, hP.2.2.2.2.2.2.1 c₀ hc₀ x₁ hx₁, hBc₀, hc0_c1_mul hx₀, mul_smul_comm,
        eq_sub_of_add_eq hE1] at hmul0
      have hc1x0 : c₁ * x₀ = (2 * B c₀ x₀) • c₁ := (sub_eq_zero.mp (by
        rw [show (2 * B c₀ x₀) • c₁ - c₁ * x₀ = (1 / 4 : ℝ) • x₁ +
          ((2 * B c₀ x₀) • c₁ - (1 / 2 : ℝ) • (c₁ * x₀)) -
          (-1 / 2 : ℝ) • ((-1 / 2 : ℝ) • x₁ - c₁ * x₀) by module, sub_eq_zero.mpr hmul0])).symm
      set t := 2 * B c₀ x₀
      have hx₀_eq : x₀ = (2 * t) • c₀ := by
        have h1 := congr_arg (c₁ * ·) hc1x0
        rw [hP.mul_mul_left_of_mem hB hI hx₀ hc₁, hBc₁, mul_smul_comm, hc1sq] at h1
        simpa [smul_smul] using congr_arg ((2 : ℝ) • ·) h1
      refine ⟨t, x₁ + t • c₁, ⟨A₁.add_mem hx₁ (A₁.smul_mem _ hc₁),
        by rw [mul_add, mul_smul_comm, hc01, eq_sub_of_add_eq hE1, hc1x0]; module,
        by rw [mul_add, mul_smul_comm, hc1sq, hE0, hx₀_eq]; module⟩, by rw [hx₀_eq]; module⟩
    · rintro ⟨t, w, hw, rfl⟩
      rw [show t • ((2 : ℝ) • c₀ - c₁) + w = (2 * t) • c₀ + (w - t • c₁) by module,
        hpeirce_comp (-1 / 2) (A₀.smul_mem _ hc₀) (A₁.sub_mem hw.1 (A₁.smul_mem _ hc₁))]
      exact ⟨by rw [mul_sub, mul_smul_comm, hw.2.2, hc1sq]; module,
        by rw [mul_sub, mul_smul_comm, mul_smul_comm, hw.2.1, hc01, mul_comm c₁ c₀, hc01]; module⟩
  · rw [mem_peirceEigenspace_iff]; constructor
    · intro hcx; obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hP.exists_add_mem x
      obtain ⟨hE0, hE1⟩ := (hpeirce_comp 1 hx₀ hx₁).mp hcx; rw [one_smul] at hE0 hE1
      have hmul0 := congr_arg (c₀ * ·) hE1
      rw [mul_add, hP.2.2.2.2.2.2.1 c₀ hc₀ x₁ hx₁, hBc₀, hc0_c1_mul hx₀,
        eq_sub_of_add_eq hE1] at hmul0
      have hrel : (3 / 4 : ℝ) • x₁ - (1 / 2 : ℝ) • (c₁ * x₀) = (2 * B c₀ x₀) • c₁ := by
        rw [show (3 / 4 : ℝ) • x₁ - (1 / 2 : ℝ) • (c₁ * x₀) =
          -((1 / 4 : ℝ) • x₁ + ((2 * B c₀ x₀) • c₁ - (1 / 2 : ℝ) • (c₁ * x₀)) - (x₁ - c₁ * x₀)) +
          (2 * B c₀ x₀) • c₁ by module, sub_eq_zero.mpr hmul0, neg_zero, zero_add]
      set a := 4 * B c₀ x₀
      have hx₀_eq : x₀ = a • c₀ := by
        have h1 := congr_arg (c₁ * ·) hrel
        rw [mul_sub, mul_smul_comm, mul_smul_comm, hE0, hP.mul_mul_left_of_mem hB hI hx₀ hc₁,
          hBc₁, mul_smul_comm, hc1sq] at h1
        have h2 : (1 / 2 : ℝ) • x₀ = (2 * B c₀ x₀) • c₀ := by
          rw [show (1 / 2 : ℝ) • x₀ = (3 / 4 : ℝ) • x₀ - (1 / 2 : ℝ) • ((1 / 2 : ℝ) • x₀) by
            module, h1]
        simpa [a, smul_smul, show (2 : ℝ) * (2 * B c₀ x₀) = 4 * B c₀ x₀ by ring] using
          congr_arg ((2 : ℝ) • ·) h2
      have hx₁_eq : x₁ = a • c₁ := by
        rw [show c₁ * x₀ = (a / 2) • c₁ by rw [hx₀_eq, mul_smul_comm, mul_comm c₁ c₀, hc01]; module]
          at hrel
        have h2 : (3 / 4 : ℝ) • x₁ = (3 / 4 * a) • c₁ := by
          rw [show (3 / 4 : ℝ) • x₁ = ((3 / 4 : ℝ) • x₁ - (1 / 2 : ℝ) • ((a / 2) • c₁) -
            (2 * B c₀ x₀) • c₁) + (3 / 4 * a) • c₁ by simp only [a]; module,
            sub_eq_zero.mpr hrel, zero_add]
        have h3 := congr_arg ((4 / 3 : ℝ) • ·) h2
        rw [smul_smul, smul_smul, ← mul_assoc] at h3; norm_num at h3; exact h3
      exact ⟨a, by rw [hx₀_eq, hx₁_eq, hsum, smul_add]⟩
    · rintro ⟨a, rfl⟩; rw [mul_smul_comm, hc, one_smul]

/-- **Peirce dimension formulas for polar algebras**: at every nonzero idempotent $c$,
$n_1(c) = \dim A_0 - 1$ and $n_2(c) + \dim A_0 = \dim A_1 / 2 + 2$. -/
theorem IsPolarDecomposition.peirceDims [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {c : A} (hc0 : c ≠ 0) (hc : c * c = c) :
    peirceDimNegOne c = Module.finrank ℝ A₀ - 1 ∧
      peirceDimNegHalf c + Module.finrank ℝ A₀ = Module.finrank ℝ A₁ / 2 + 2 ∧
      2 * peirceDimNegHalf c + 2 * Module.finrank ℝ A₀ = Module.finrank ℝ A₁ + 4 := by
  obtain ⟨c₀, hc₀, c₁, hc₁, hsum⟩ := hP.exists_add_mem c
  obtain ⟨_, _, hBc₀, _, _⟩ := hP.idempotent_decomp hB hI hc0 hc hc₀ hc₁ hsum
  obtain ⟨hA₀'_dim, hW₀_dim, hNeg1, hNegHalf, _⟩ :=
    polar_peirce_characterization hP hB hI hc0 hc hc₀ hc₁ hsum
  let f₁ : polarOrthoLeft B A₀ c₀ →ₗ[ℝ] peirceEigenspace c (-1) :=
    { toFun := fun u ↦ ⟨u.1 - (2 : ℝ) • (u.1 * c₁), (hNeg1 _).mpr ⟨u.1, u.2, rfl⟩⟩
      map_add' := fun u v ↦ by
        ext; dsimp only [Submodule.coe_add]; rw [add_mul]; module
      map_smul' := fun r u ↦ by
        ext; dsimp only [Submodule.coe_smul, RingHom.id_apply]; rw [smul_mul_of_comm]; module }
  have heqv1 : polarOrthoLeft B A₀ c₀ ≃ₗ[ℝ] peirceEigenspace c (-1) :=
    LinearEquiv.ofBijective f₁
      ⟨fun u v huv ↦ by
        have h0 : u.1 - (2 : ℝ) • (u.1 * c₁) = v.1 - (2 : ℝ) • (v.1 * c₁) :=
          congr_arg Subtype.val huv
        have h1 : u.1 + (-(2 : ℝ)) • (u.1 * c₁) = v.1 + (-(2 : ℝ)) • (v.1 * c₁) := by
          simpa [neg_smul, ← sub_eq_add_neg] using h0
        exact Subtype.ext (hP.eq_of_add_eq hB u.2.1 v.2.1
          (A₁.smul_mem _ (hP.mul_mem_right hB hI u.2.1 hc₁))
          (A₁.smul_mem _ (hP.mul_mem_right hB hI v.2.1 hc₁)) h1).1,
       fun ⟨x, hx⟩ ↦ let ⟨u, hu, hxu⟩ := (hNeg1 x).mp hx; ⟨⟨u, hu⟩, Subtype.ext hxu.symm⟩⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by rw [h0] at hBc₀; simp at hBc₀
  let f₂ : (ℝ × polarKernel A₁ c₀ c₁) →ₗ[ℝ] peirceEigenspace c (-1 / 2) :=
    { toFun := fun p ↦ ⟨p.1 • ((2 : ℝ) • c₀ - c₁) + p.2.1,
        (hNegHalf _).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
      map_add' := fun p q ↦ by
        ext; dsimp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun r p ↦ by
        ext; dsimp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
          smul_eq_mul]; module }
  have heqv2 : (ℝ × polarKernel A₁ c₀ c₁) ≃ₗ[ℝ] peirceEigenspace c (-1 / 2) :=
    LinearEquiv.ofBijective f₂
      ⟨fun ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ htw ↦ by
        have h1 : t₁ • ((2 : ℝ) • c₀ - c₁) + w₁.1 = t₂ • ((2 : ℝ) • c₀ - c₁) + w₂.1 :=
          congr_arg Subtype.val htw
        have h2 : (2 * t₁) • c₀ + (-t₁ • c₁ + w₁.1) = (2 * t₂) • c₀ + (-t₂ • c₁ + w₂.1) := by
          rw [show (2 * t₁) • c₀ + (-t₁ • c₁ + w₁.1) = t₁ • ((2 : ℝ) • c₀ - c₁) + w₁.1 by module,
            h1]; module
        obtain ⟨hL, hR⟩ := hP.eq_of_add_eq hB (A₀.smul_mem _ hc₀) (A₀.smul_mem _ hc₀)
          (A₁.add_mem (A₁.smul_mem _ hc₁) w₁.2.1) (A₁.add_mem (A₁.smul_mem _ hc₁) w₂.2.1) h2
        have ht : t₁ = t₂ := by
          linarith [(smul_eq_zero.mp (show (2 * t₁ - 2 * t₂) • c₀ = 0 by
            rw [sub_smul, hL, sub_self])).resolve_right hc₀_ne]
        subst ht; exact Prod.ext rfl (Subtype.ext (add_left_cancel hR)),
       fun ⟨x, hx⟩ ↦ let ⟨t, w, hw, hxw⟩ := (hNegHalf x).mp hx
         ⟨(t, ⟨w, hw⟩), Subtype.ext hxw.symm⟩⟩
  have hn1 : peirceDimNegOne c = Module.finrank ℝ A₀ - 1 := by
    change Module.finrank ℝ (peirceEigenspace c (-1)) = Module.finrank ℝ A₀ - 1
    rw [← heqv1.finrank_eq, hA₀'_dim]
  have hn2 : peirceDimNegHalf c + Module.finrank ℝ A₀ = Module.finrank ℝ A₁ / 2 + 2 := by
    change Module.finrank ℝ (peirceEigenspace c (-1 / 2)) + Module.finrank ℝ A₀ =
      Module.finrank ℝ A₁ / 2 + 2
    rw [← heqv2.finrank_eq, Module.finrank_prod, Module.finrank_self]; omega
  obtain ⟨p, hp⟩ := hP.two_dvd_finrank_right hB hI; exact ⟨hn1, hn2, by omega⟩

/-- Left Peirce multiplicity $n_1(c) = \dim A_0 - 1$ at any nonzero polar idempotent. -/
theorem IsPolarDecomposition.peirceDimNegOne_eq [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {c : A} (hc0 : c ≠ 0) (hc : c * c = c) : peirceDimNegOne c = Module.finrank ℝ A₀ - 1 :=
  (hP.peirceDims hB hI hc0 hc).1

/-- Peirce multiplicity sum $n_2(c) + \dim A_0 = \dim A_1 / 2 + 2$ at a polar idempotent. -/
theorem IsPolarDecomposition.peirceDimNegHalf_add [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {c : A} (hc0 : c ≠ 0) (hc : c * c = c) :
    peirceDimNegHalf c + Module.finrank ℝ A₀ = Module.finrank ℝ A₁ / 2 + 2 :=
  (hP.peirceDims hB hI hc0 hc).2.1

/-- Doubled Peirce multiplicity $2 n_2(c) = \dim A_1 + 4 - 2 \dim A_0$ at a polar idempotent. -/
theorem IsPolarDecomposition.two_mul_peirceDimNegHalf_eq [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {c : A} (hc0 : c ≠ 0) (hc : c * c = c) :
    2 * peirceDimNegHalf c = Module.finrank ℝ A₁ + 4 - 2 * Module.finrank ℝ A₀ := by
  have h := (hP.peirceDims hB hI hc0 hc).2.2; omega

/-- **Central idempotent in the hidden Jordan algebra of a polar algebra**: for any nonzero
idempotent $c = c_0 + c_1$, $p = 2 c_0 \in \mathbb{B}_c = A_c(1) \sqcup A_c(-1/2)$ is distinct from
$0$ and $2 c$ and satisfies $p \ast p = p$, $p \ast x = B(x, p) p$, and
$B(x \ast y, p) = B(x, p) B(y, p)$ on $\mathbb{B}_c$. Hence $\mathbb{B}_c$ is never simple. -/
theorem IsPolarDecomposition.hiddenMul_central_idempotent [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B A₀ A₁) (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {c c₀ c₁ : A} (hc0 : c ≠ 0) (hc : c * c = c)
    (hc₀ : c₀ ∈ A₀) (hc₁ : c₁ ∈ A₁) (hsum : c = c₀ + c₁) :
    let p : A := (2 : ℝ) • c₀
    p ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) ∧
      p ≠ 0 ∧ p ≠ (2 : ℝ) • c ∧
      hiddenMul B c p p = p ∧
      (∀ x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2),
        hiddenMul B c p x = B x p • p) ∧
      (∀ x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2),
        ∀ y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2),
          B (hiddenMul B c x y) p = B x p * B y p) := by
  obtain ⟨_, hc01, hBc₀, hBc₁, _⟩ := hP.idempotent_decomp hB hI hc0 hc hc₀ hc₁ hsum
  obtain ⟨_, _, _, hNegHalf, hPos1⟩ :=
    polar_peirce_characterization hP hB hI hc0 hc hc₀ hc₁ hsum
  intro p
  have hp_mem : p ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) := by
    rw [show p = (2 / 3 : ℝ) • c + (2 / 3 : ℝ) • ((2 : ℝ) • c₀ - c₁) by simp only [p, hsum]; module]
    exact Submodule.add_mem_sup ((hPos1 _).mpr ⟨2 / 3, rfl⟩)
      ((hNegHalf _).mpr ⟨2 / 3, 0, (polarKernel A₁ c₀ c₁).zero_mem, by simp⟩)
  have hBp_p : B p p = 1 := by simp only [p, B.smul_left, B.smul_right, hBc₀]; norm_num
  have hBp_c : B p c = 1 / 2 := by
    simp only [p, hsum, B.smul_left, B.add_right, hBc₀, hP.2.2.1 c₀ hc₀ c₁ hc₁]; norm_num
  have hBwp : ∀ w ∈ A₁, B w p = 0 := fun w hw ↦ by
    simp only [p, B.smul_right, hB.symm w c₀, hP.2.2.1 c₀ hc₀ w hw, mul_zero]
  have hp_ne0 : p ≠ 0 := fun h0 ↦ by rw [h0] at hBp_p; simp at hBp_p
  have hp_ne2c : p ≠ (2 : ℝ) • c := fun h0 ↦ by
    have h1 : (2 : ℝ) • c₁ = 0 := by
      rw [← show (2 : ℝ) • c - p = (2 : ℝ) • c₁ by simp only [p, hsum]; module, h0, sub_self]
    rw [(smul_eq_zero.mp h1).resolve_left (two_ne_zero' ℝ)] at hBc₁; simp at hBc₁
  have hp_idem : hiddenMul B c p p = p := by
    have hp_sq : p * p = 0 := by
      simp only [p, smul_mul_of_comm, mul_smul_comm, hP.2.2.2.2.1 c₀ hc₀ c₀ hc₀, smul_zero]
    simp only [hiddenMul_def, hp_sq, hBp_c, map_zero, LinearMap.zero_apply, mul_zero, zero_smul,
      smul_zero, zero_add, sub_zero]; module
  have hhm_add_r : ∀ u v₁ v₂ : A,
      hiddenMul B c u (v₁ + v₂) = hiddenMul B c u v₁ + hiddenMul B c u v₂ := fun u v₁ v₂ ↦ by
    simp only [hiddenMul_def, mul_add, smul_add, B.add_left, add_smul, mul_add]; abel
  have hhm_smul_r : ∀ (r : ℝ) (u v : A), hiddenMul B c u (r • v) = r • hiddenMul B c u v :=
    fun r u v ↦ by simp only [hiddenMul_def, mul_smul_comm, B.smul_left]; module
  have hhm_comm : ∀ u v : A, hiddenMul B c u v = hiddenMul B c v u := fun u v ↦ by
    simp only [hiddenMul_def, mul_comm u v]; abel
  have hhm_pc₁ : hiddenMul B c p c₁ = 0 := by
    have hpc₁ : p * c₁ = c₁ := by simp only [p, smul_mul_of_comm, hc01, smul_smul]; norm_num
    have hBc₁_c : B c₁ c = 1 / 2 := by
      rw [hsum, B.add_right, hB.symm c₁ c₀, hP.2.2.1 c₀ hc₀ c₁ hc₁, hBc₁, zero_add]
    rw [hiddenMul_def, hpc₁, hBp_c, hBc₁_c]; simp only [p, hsum]; module
  have hhm_pw : ∀ w ∈ polarKernel A₁ c₀ c₁, hiddenMul B c p w = 0 := by
    rintro w ⟨hwA₁, hwc₀, _⟩
    have hpw : p * w = -w := by simp only [p, smul_mul_of_comm, hwc₀, smul_smul]; norm_num
    have hBwc₁ : B w c₁ = 0 := by
      have h1 : B (c₀ * w) c₁ = B w (c₀ * c₁) := by rw [mul_comm c₀ w, hI.2 w c₀ c₁]
      rw [hwc₀, hc01, B.smul_left, B.smul_right] at h1; linarith
    have hBwc : B w c = 0 := by
      rw [hsum, B.add_right, hB.symm w c₀, hP.2.2.1 c₀ hc₀ w hwA₁, hBwc₁, add_zero]
    rw [hiddenMul_def, hpw, hBp_c, hBwc, B.neg_left, hBwc]; module
  have hBc_split : ∀ x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2),
      ∃ (a : ℝ) (u : A), u ∈ A₁ ∧ hiddenMul B c p u = 0 ∧ x = a • p + u := by
    intro x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨α, rfl⟩ := (hPos1 x₁).mp hx₁; obtain ⟨t, w, hw, rfl⟩ := (hNegHalf x₂).mp hx₂
    refine ⟨α / 2 + t, (α - t) • c₁ + w, A₁.add_mem (A₁.smul_mem _ hc₁) hw.1, ?_,
      by simp only [p, hsum]; module⟩
    rw [hhm_add_r, hhm_smul_r (α - t) p c₁, hhm_pc₁, hhm_pw w hw, smul_zero, add_zero]
  have hBap : ∀ (a : ℝ) {u : A}, u ∈ A₁ → B (a • p + u) p = a := fun a _ hu ↦ by
    simp only [B.add_left, B.smul_left, hBp_p, hBwp _ hu]; ring
  have hhm_px : ∀ x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2),
      hiddenMul B c p x = B x p • p := by
    intro x hx; obtain ⟨a, u, hu, hpu, rfl⟩ := hBc_split x hx
    rw [hBap a hu, hhm_add_r, hhm_smul_r a p p, hp_idem, hpu, add_zero]
  have hhm_char : ∀ x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2),
      ∀ y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2),
        B (hiddenMul B c x y) p = B x p * B y p := by
    intro x hx y hy
    obtain ⟨a₁, u₁, hu₁, hpu₁, rfl⟩ := hBc_split x hx
    obtain ⟨a₂, u₂, hu₂, hpu₂, rfl⟩ := hBc_split y hy
    have hmul_zero : B (hiddenMul B c u₁ u₂) p = 0 := by
      simp only [hiddenMul_def, B.sub_left, B.add_left, B.smul_left, hBwp u₁ hu₁, hBwp u₂ hu₂,
        mul_zero, add_zero, hB.symm c p, hBp_c]
      rw [show B (u₁ * u₂) c = B (u₁ * u₂) c₀ by
          rw [hsum, B.add_right, hP.2.2.1 _ (hP.2.2.2.2.2.1 u₁ hu₁ u₂ hu₂) c₁ hc₁, add_zero],
        show B (u₁ * u₂) p = 2 * B (u₁ * u₂) c₀ by simp only [p, B.smul_right]]; ring
    have hadd_l : ∀ z₁ z₂ w, hiddenMul B c (z₁ + z₂) w = hiddenMul B c z₁ w + hiddenMul B c z₂ w :=
      fun z₁ z₂ w ↦ by rw [hhm_comm, hhm_add_r, hhm_comm w z₁, hhm_comm w z₂]
    have hsmul_l : ∀ (r : ℝ) z w, hiddenMul B c (r • z) w = r • hiddenMul B c z w :=
      fun r z w ↦ by rw [hhm_comm, hhm_smul_r, hhm_comm w z]
    rw [hBap a₁ hu₁, hBap a₂ hu₂, hadd_l, hhm_add_r, hhm_add_r, hsmul_l a₁ p (a₂ • p),
      hhm_smul_r a₂ p p, hsmul_l a₁ p u₂, hhm_comm u₁ (a₂ • p), hsmul_l a₂ p u₁, hp_idem, hpu₂,
      hpu₁, smul_zero, smul_zero, add_zero, zero_add, B.add_left, B.smul_left, B.smul_left, hBp_p,
      hmul_zero]; ring
  exact ⟨hp_mem, hp_ne0, hp_ne2c, hp_idem, hhm_px, hhm_char⟩

end PolarPeirce

end HsiangAlgebra
