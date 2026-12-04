module

public import PaperLib.Algebra.HsiangAlgebra.Defs
public import PaperLib.Algebra.HsiangAlgebra.Basic
public import PaperLib.Algebra.HsiangAlgebra.HiddenJordan
public import PaperLib.Algebra.HsiangAlgebra.CliffordSystem
public import PaperLib.Algebra.HsiangAlgebra.Polar
public import PaperLib.Algebra.Jordan.EuclideanSpectral.SimpleFactor

import PaperLib.Algebra.HsiangAlgebra.RankThreeJordan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Polar Metric Uniqueness, Peirce Clifford Operators, and Hidden Jordan Simplicity

Structural characterization of polar and exceptional normalized radial Hsiang algebras
(`HsiangAlgebra` namespace):

1. **Simplicity and metric uniqueness of polar algebras**:
   - `HsiangAlgebra.IsPolarDecomposition.invariant_bilin_eq_smul`: every invariant symmetric
     bilinear form on a finite-dimensional polar algebra is a scalar multiple of the polar metric.
   - `HsiangAlgebra.IsNormalizedRadialHsiang.isPolarAlg_iff_isAlgebraIsoToPolar` and
     `HsiangAlgebra.IsNormalizedRadialHsiang.isMutantPolarAlg_iff_isAlgebraIsoToMutantPolar`:
     for finite-dimensional normalized radial Hsiang algebras ($\theta = 4/3$), being polar
     (resp. mutant polar) with respect to the given metric `B` is equivalent to being algebra-
     isomorphic to a polar (resp. mutant polar) algebra.
2. **Peirce-to-Clifford identities and the Table 1 Radon--Hurwitz bound**:
   - `HsiangAlgebra.mul_mul_of_mem_peirceNegOne_negHalf`,
     `HsiangAlgebra.mul_mem_peirceNegHalf_sup_half`,
     `HsiangAlgebra.mul_mem_peirceHalf_of_mem_peirceNegOne_half_ortho`,
     `HsiangAlgebra.mul_mul_of_mem_peirceNegOne_half_ortho`: quadratic actions of $L(u)^2$ for
     $u \in A_c(-1)$ on $A_c(-1/2)$ and $A_c(1/2)$.
   - `HsiangAlgebra.peirceCliffordOp`, `HsiangAlgebra.exists_peirce_symmetricCliffordSystem`, and
     `HsiangAlgebra.peirce_radonHurwitz_bound`: the symmetric Clifford system on
     $A_c(-1/2) \oplus A_c(1/2)$ yielding $n_1 - 1 \le \rho(n_1 + n_2 - 1)$.
3. **Hidden Jordan simplicity versus exceptionality**:
   - `HsiangAlgebra.mulLeft_cube_eq_of_sq_zero`,
     `HsiangAlgebra.isPolarDecomposition_of_central_rankOne`, and
     `HsiangAlgebra.isSimple_hiddenJordan_iff_isExceptional`: a finite-dimensional normalized
     radial Hsiang algebra with nonzero idempotent `c` is exceptional if and only if its hidden
     Euclidean Jordan algebra `HiddenJordanAlg h hc hcc` is simple.

## Main declarations

- `HsiangAlgebra.IsPolarDecomposition.invariant_bilin_eq_smul`,
  `HsiangAlgebra.IsPolarAlg.invariant_bilin_eq_smul`,
  `HsiangAlgebra.IsNormalizedRadialHsiang.isPolarAlg_iff_isAlgebraIsoToPolar`,
  `HsiangAlgebra.IsNormalizedRadialHsiang.isMutantPolarAlg_iff_isAlgebraIsoToMutantPolar`
- `HsiangAlgebra.mul_mem_peirceNegHalf_sup_half`,
  `HsiangAlgebra.mul_mul_of_mem_peirceNegOne_negHalf`,
  `HsiangAlgebra.mul_mem_peirceHalf_of_mem_peirceNegOne_half_ortho`,
  `HsiangAlgebra.mul_mul_of_mem_peirceNegOne_half_ortho`,
  `HsiangAlgebra.peirceCliffordOp`, `HsiangAlgebra.peirceCliffordOp_apply`,
  `HsiangAlgebra.peirceCliffordOp_selfAdjoint`, `HsiangAlgebra.peirceCliffordOp_comp_self`,
  `HsiangAlgebra.peirceCliffordOp_anticomm`,
  `HsiangAlgebra.exists_peirce_symmetricCliffordSystem`,
  `HsiangAlgebra.peirce_radonHurwitz_bound`
- `HsiangAlgebra.mulLeft_cube_eq_of_sq_zero`,
  `HsiangAlgebra.isPolarDecomposition_of_central_rankOne`,
  `HsiangAlgebra.isPolarAlg_of_central_rankOne`,
  `HsiangAlgebra.isSimple_hiddenJordan_iff_isExceptional`

## Source correspondence

- Literature: Nadirashvili--Tkachev--Vlăduţ, *Nonlinear Elliptic Equations and Nonassociative
  Algebras* (AMS, 2014), Ch. 6.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### Private algebraic helpers -/

section PrivateHelpers

private lemma smul_mul_comm_aux {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
    [SMulCommClass ℝ A A] (r : ℝ) (x y : A) : (r • x) * y = r • (x * y) := by
  rw [mul_comm, mul_smul_comm, mul_comm]

private lemma exists_orthonormalBasis_sub {A : Type*} [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    (S : Submodule ℝ A) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ S)) ℝ S,
      ∀ i j, B (b i).1 (b j).1 = if i = j then 1 else 0 := by
  let _ : NormedAddCommGroup A := hB.toCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ A := InnerProductSpace.ofCore hB.toCore.toCore
  let ob := stdOrthonormalBasis ℝ S
  exact ⟨ob.toBasis, fun i j ↦ (orthonormal_iff_ite.mp ob.orthonormal) i j⟩

/-- Extract all three coefficients of a degree-3 vector polynomial vanishing identically on `ℝ`. -/
private lemma poly3_coeffs_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v₁ v₂ v₃ : V} (h : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ = 0) :
    v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 := by
  have h1 : (1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃ = 0 := by simpa using h 1
  have hm1 : (-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃ = 0 := by
    have := h (-1); norm_num at this ⊢; simpa [neg_one_smul] using this
  have h2 : (2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (8 : ℝ) • v₃ = 0 := by
    have := h 2; norm_num at this; exact this
  have hv₂ : v₂ = 0 := (smul_eq_zero.mp (show (2 : ℝ) • v₂ = 0 by
    linear_combination (norm := module) h1 + hm1)).resolve_left (by norm_num)
  rw [hv₂, smul_zero, add_zero] at h1 h2
  have hv₃ : v₃ = 0 := (smul_eq_zero.mp (show (6 : ℝ) • v₃ = 0 by
    linear_combination (norm := module) h2 - (2 : ℝ) • h1)).resolve_left (by norm_num)
  rw [hv₃, smul_zero, add_zero, one_smul] at h1
  exact ⟨h1, hv₂, hv₃⟩

private def comapEquiv {A P : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup P] [Module ℝ P]
    (e : A ≃ₗ[ℝ] P) (S : Submodule ℝ P) : S.comap e.toLinearMap ≃ₗ[ℝ] S where
  toFun a := ⟨e a.1, a.2⟩
  map_add' a b := Subtype.ext (map_add e a.1 b.1)
  map_smul' r a := Subtype.ext (map_smul e r a.1)
  invFun u := ⟨e.symm u.1, by change e (e.symm u.1) ∈ S; simp⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv u := Subtype.ext (e.apply_symm_apply u.1)

end PrivateHelpers

/-! ### 1. Simplicity and metric uniqueness of polar algebras -/

section PolarMetricUniqueness

section InvariantBilin

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- **Metric uniqueness for polar algebras**: on a finite-dimensional polar algebra `(A, B₁)` with
polar decomposition `(A₀, A₁)`, every invariant symmetric bilinear form `B₂` is a real scalar
multiple of `B₁`. -/
theorem IsPolarDecomposition.invariant_bilin_eq_smul [FiniteDimensional ℝ A]
    {B₁ B₂ : LinearMap.BilinForm ℝ A} {A₀ A₁ : Submodule ℝ A}
    (hP : IsPolarDecomposition B₁ A₀ A₁) (hB₁ : IsEuclideanMetric B₁) (hI₁ : IsInvariantMetric B₁)
    (hI₂ : IsInvariantMetric B₂) :
    ∃ r : ℝ, B₂ = r • B₁ := by
  let _ : NormedAddCommGroup A := hB₁.toCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ A := InnerProductSpace.ofCore hB₁.toCore.toCore
  let e : A ≃ₗ[ℝ] Module.Dual ℝ A := B₁.toDual hB₁.isMetric.2
  let M : Module.End ℝ A := e.symm.toLinearMap.comp B₂
  have hM_bilin : ∀ x y : A, B₁ (M x) y = B₂ x y := fun x y ↦ by
    change (e (e.symm (B₂ x))) y = B₂ x y; rw [e.apply_symm_apply]
  have hM_symm : M.IsSymmetric := fun x y ↦ by
    change B₁ (M x) y = B₁ x (M y); rw [hM_bilin, hI₂.1.eq x y, ← hM_bilin y x, hB₁.symm]
  have hM_mul : ∀ x y : A, M (x * y) = x * M y := fun x y ↦
    hB₁.ext_left fun z ↦ by
      rw [hM_bilin, hI₂.mul_left_comm x y z, ← hM_bilin, ← hI₁.mul_left_comm x (M y) z]
  have hn_pos : 0 < Module.finrank ℝ A := by
    have := hP.finrank_left_pos; have := hP.finrank_add hB₁; omega
  set n := Module.finrank ℝ A
  let i₀ : Fin n := ⟨0, hn_pos⟩
  set μ : ℝ := hM_symm.eigenvalues (rfl : Module.finrank ℝ A = n) i₀
  set z : A := hM_symm.eigenvectorBasis (rfl : Module.finrank ℝ A = n) i₀
  have hz_eig : M z = μ • z := hM_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ A = n) i₀
  have hz_ne : z ≠ 0 :=
    (hM_symm.hasEigenvector_eigenvectorBasis (rfl : Module.finrank ℝ A = n) i₀).2
  set I : Submodule ℝ A := LinearMap.ker (M - μ • LinearMap.id)
  have hmemI : ∀ x : A, x ∈ I ↔ M x = μ • x := fun x ↦ by simp [I, sub_eq_zero]
  have hz_mem : z ∈ I := (hmemI z).mpr hz_eig
  have hI_ideal : ∀ x y : A, y ∈ I → x * y ∈ I := fun x y hy ↦ by
    rw [hmemI, hM_mul, (hmemI y).mp hy, mul_smul_comm]
  have hA₁_of_A₀ : ∀ a₀ ∈ A₀, a₀ ≠ 0 → a₀ ∈ I → A₁ ≤ I := fun a₀ ha₀ ha₀0 ha₀I a₁ ha₁ ↦ by
    have h1 := hI_ideal a₀ (a₀ * a₁) (mul_comm a₁ a₀ ▸ hI_ideal a₁ a₀ ha₀I)
    rw [hP.2.2.2.2.2.2.1 a₀ ha₀ a₁ ha₁] at h1
    simpa [smul_smul, inv_mul_cancel₀ (hB₁.pos ha₀0).ne'] using I.smul_mem (B₁ a₀ a₀)⁻¹ h1
  have hA₀_of_A₁ : ∀ a₁ ∈ A₁, a₁ ≠ 0 → a₁ ∈ I → A₀ ≤ I := fun a₁ ha₁ ha₁0 ha₁I a₀ ha₀ ↦ by
    have h1 := hI_ideal a₁ (a₁ * a₀) (mul_comm a₀ a₁ ▸ hI_ideal a₀ a₁ ha₁I)
    rw [hP.mul_mul_left_of_mem hB₁ hI₁ ha₀ ha₁] at h1
    simpa [smul_smul, inv_mul_cancel₀ (hB₁.pos ha₁0).ne'] using I.smul_mem (B₁ a₁ a₁)⁻¹ h1
  obtain ⟨z₀, hz₀, z₁, hz₁, hz_eq⟩ := hP.exists_add_mem z
  have hI_top : I = ⊤ := by
    have hle : A₀ ≤ I ∧ A₁ ≤ I := by
      by_cases hz₁0 : z₁ = 0
      · have hz₀_eq : z = z₀ := by rw [hz_eq, hz₁0, add_zero]
        have hA₁ := hA₁_of_A₀ z₀ hz₀ (hz₀_eq ▸ hz_ne) (hz₀_eq ▸ hz_mem)
        obtain ⟨a₁, ha₁, ha₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP.2.1
        exact ⟨hA₀_of_A₁ a₁ ha₁ ha₁0 (hA₁ ha₁), hA₁⟩
      · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP.1
        have hu_eq : w * z = w * z₁ := by
          simp only [hz_eq, mul_add, hP.2.2.2.2.1 w hw z₀ hz₀, zero_add]
        have hu_ne : w * z ≠ 0 := fun h0 ↦ by
          have h1 := hP.2.2.2.2.2.2.1 w hw z₁ hz₁; rw [← hu_eq, h0, mul_zero] at h1
          exact hz₁0 ((smul_eq_zero.mp h1.symm).resolve_left (hB₁.pos hw0).ne')
        have hA₀ := hA₀_of_A₁ (w * z) (hu_eq ▸ hP.mul_mem_right hB₁ hI₁ hw hz₁) hu_ne
          (hI_ideal w z hz_mem)
        exact ⟨hA₀, hA₁_of_A₀ w hw hw0 (hA₀ hw)⟩
    rw [eq_top_iff, ← hP.2.2.2.1]; exact sup_le hle.1 hle.2
  refine ⟨μ, ?_⟩
  ext x y
  rw [← hM_bilin, (hmemI x).mp (hI_top.symm ▸ Submodule.mem_top), B₁.smul_left]; rfl

/-- Wrapper of `IsPolarDecomposition.invariant_bilin_eq_smul` for `IsPolarAlg`. -/
theorem IsPolarAlg.invariant_bilin_eq_smul [FiniteDimensional ℝ A]
    {B₁ B₂ : LinearMap.BilinForm ℝ A} (hP : IsPolarAlg B₁) (hI₂ : IsInvariantMetric B₂) :
    ∃ r : ℝ, B₂ = r • B₁ :=
  let ⟨hB₁, hI₁, _, _, hD⟩ := hP
  hD.invariant_bilin_eq_smul hB₁ hI₁ hI₂

end InvariantBilin

section PolarPullback

/-- Pull back a polar decomposition `(P₀, P₁)` along a non-unital `ℝ`-algebra equivalence
`e : A ≃ₗ[ℝ] P`. -/
private lemma isPolarDecomposition_comap {A P : Type*}
    [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    [NonUnitalNonAssocCommRing P] [Module ℝ P] [SMulCommClass ℝ P P]
    {BP : LinearMap.BilinForm ℝ P} {P₀ P₁ : Submodule ℝ P}
    (hPD : IsPolarDecomposition BP P₀ P₁)
    (e : A ≃ₗ[ℝ] P) (he : ∀ x y : A, e (x * y) = e x * e y) :
    IsPolarDecomposition (pullBilin e BP)
      (P₀.comap e.toLinearMap) (P₁.comap e.toLinearMap) := by
  have hne : ∀ S : Submodule ℝ P, S ≠ ⊥ → S.comap e.toLinearMap ≠ ⊥ := fun S hS hbot ↦ by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    have hmem : e.symm u ∈ S.comap e.toLinearMap := by simpa using hu
    rw [hbot, Submodule.mem_bot] at hmem; exact hu0 (by simpa using congrArg e hmem)
  refine ⟨hne P₀ hPD.1, hne P₁ hPD.2.1, fun x hx y hy ↦ hPD.2.2.1 (e x) hx (e y) hy, ?_,
    fun x hx y hy ↦ e.injective (by rw [he, map_zero]; exact hPD.2.2.2.2.1 (e x) hx (e y) hy),
    fun x hx y hy ↦ by change e (x * y) ∈ P₀; rw [he]; exact hPD.2.2.2.2.2.1 (e x) hx (e y) hy,
    fun x hx y hy ↦ e.injective (by
      rw [he, he, map_smul]; exact hPD.2.2.2.2.2.2.1 (e x) hx (e y) hy), ?_⟩
  · rw [eq_top_iff]; intro x _
    obtain ⟨u₀, hu₀, u₁, hu₁, hsum⟩ :=
      Submodule.mem_sup.mp (hPD.2.2.2.1.symm ▸ (Submodule.mem_top : e x ∈ ⊤))
    exact (e.injective (by simp [hsum]) : x = e.symm u₀ + e.symm u₁) ▸
      Submodule.add_mem_sup (by simpa using hu₀) (by simpa using hu₁)
  · intro hdim x hx
    have hP₀_dim : Module.finrank ℝ P₀ = 1 := by rw [← (comapEquiv e P₀).finrank_eq, hdim]
    have hconj : e.conj (LinearMap.mulLeft ℝ x) = LinearMap.mulLeft ℝ (e x) := by
      ext u; simp [LinearEquiv.conj_apply, he]
    rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℝ x) e, hconj]
    exact hPD.2.2.2.2.2.2.2 hP₀_dim (e x) hx

/-- Under `IsNormalizedRadialHsiang B`, pulling back a polar structure `(P, BP, P₀, P₁)` along an
algebra equivalence `e : A ≃ₗ[ℝ] P` recovers a polar decomposition for `B` itself (with
`pullBilin e BP = B`). -/
private lemma isPolarDecomposition_of_algEquiv {A P : Type*}
    [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A] [FiniteDimensional ℝ A]
    [NonUnitalNonAssocCommRing P] [Module ℝ P] [SMulCommClass ℝ P P]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {BP : LinearMap.BilinForm ℝ P} (hBP : IsEuclideanMetric BP) (hIP : IsInvariantMetric BP)
    {P₀ P₁ : Submodule ℝ P} (hPD : IsPolarDecomposition BP P₀ P₁)
    (e : A ≃ₗ[ℝ] P) (he : ∀ x y : A, e (x * y) = e x * e y) :
    IsPolarDecomposition B (P₀.comap e.toLinearMap) (P₁.comap e.toLinearMap) ∧
      Module.finrank ℝ (P₀.comap e.toLinearMap) = Module.finrank ℝ P₀ ∧
      Module.finrank ℝ (P₁.comap e.toLinearMap) = Module.finrank ℝ P₁ := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  set B₁ := pullBilin e BP; set A₀ := P₀.comap e.toLinearMap; set A₁ := P₁.comap e.toLinearMap
  have hB₁ : IsEuclideanMetric B₁ := (isEuclideanMetric_pullBilin_iff e BP).mpr hBP
  have hI₁ : IsInvariantMetric B₁ := ⟨⟨fun x y ↦ hIP.1.eq (e x) (e y)⟩, fun x y z ↦ by
    simp only [B₁, pullBilin_apply, he]; exact hIP.2 (e x) (e y) (e z)⟩
  have hPD₁ : IsPolarDecomposition B₁ A₀ A₁ := isPolarDecomposition_comap hPD e he
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  obtain ⟨r, hr⟩ := hPD₁.invariant_bilin_eq_smul hB₁ hI₁ hI
  have hmul_ne : ∃ x y : A, x * y ≠ 0 := by
    obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPD₁.1
    obtain ⟨a₁, ha₁, ha₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPD₁.2.1
    refine ⟨a₀, a₁, fun h0 ↦ ?_⟩
    have h1 := hPD₁.2.2.2.2.2.2.1 a₀ ha₀ a₁ ha₁; rw [h0, mul_zero] at h1
    exact ha₁0 ((smul_eq_zero.mp h1.symm).resolve_left (hB₁.pos ha₀0).ne')
  obtain ⟨c, hc0, hcc⟩ := exists_ne_zero_idempotent_of_mul_ne_zero hB₁ hI₁ hmul_ne
  have hr1 : r = 1 := by
    have hpair : B c c = r * B₁ c c := by rw [hr]; rfl
    rw [h.idempotent_norm hc0 hcc, (hPD₁.isNormalizedRadialHsiang hB₁ hI₁).idempotent_norm hc0 hcc]
      at hpair
    linarith
  have hBeq : B = B₁ := by rw [hr, hr1, one_smul]
  exact ⟨hBeq.symm ▸ hPD₁, (comapEquiv e P₀).finrank_eq, (comapEquiv e P₁).finrank_eq⟩

/-- **Polar isomorphism equivalence**: a finite-dimensional normalized radial Hsiang algebra
`(A, B)` is polar with respect to `B` if and only if `A` is algebra-isomorphic to a polar
algebra. -/
theorem IsNormalizedRadialHsiang.isPolarAlg_iff_isAlgebraIsoToPolar.{u}
    {A : Type u} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B) :
    IsPolarAlg B ↔ IsAlgebraIsoToPolar A := by
  refine ⟨fun hP ↦ ⟨A, inferInstance, inferInstance, inferInstance, B, hP,
    LinearEquiv.refl ℝ A, fun _ _ ↦ rfl⟩, fun hIso ↦ ?_⟩
  rcases hIso with ⟨P, _, _, _, BP, ⟨hBP, hIP, P₀, P₁, hPD⟩, e, he⟩
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  exact ⟨hB, hI, P₀.comap e.toLinearMap, P₁.comap e.toLinearMap,
    (isPolarDecomposition_of_algEquiv h hBP hIP hPD e he).1⟩

/-- **Mutant polar isomorphism equivalence**: a finite-dimensional normalized radial Hsiang algebra
`(A, B)` is a mutant polar algebra with respect to `B` if and only if `A` is algebra-isomorphic to
a mutant polar algebra. -/
theorem IsNormalizedRadialHsiang.isMutantPolarAlg_iff_isAlgebraIsoToMutantPolar.{u}
    {A : Type u} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B) :
    IsMutantPolarAlg B ↔
      ∃ (P : Type u) (_ : NonUnitalNonAssocCommRing P) (_ : Module ℝ P)
        (_ : SMulCommClass ℝ P P) (BP : LinearMap.BilinForm ℝ P),
        IsMutantPolarAlg BP ∧ ∃ e : A ≃ₗ[ℝ] P, ∀ x y : A, e (x * y) = e x * e y := by
  refine ⟨fun hM ↦ ⟨A, inferInstance, inferInstance, inferInstance, B, hM,
    LinearEquiv.refl ℝ A, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨P, _, _, _, BP, ⟨hBP, hIP, P₀, P₁, hPD, hmut⟩, e, he⟩
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  obtain ⟨hPD', hd0, hd1⟩ := isPolarDecomposition_of_algEquiv h hBP hIP hPD e he
  exact ⟨hB, hI, P₀.comap e.toLinearMap, P₁.comap e.toLinearMap, hPD', by rw [hd0, hd1, hmut]⟩

end PolarPullback

end PolarMetricUniqueness

/-! ### Private quartic polarization utilities -/

section QuarticPolarization

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- First and second directional polarizations of the linearized quartic identity for an exact
radial Hsiang algebra at `a + t • b`. -/
private lemma quartic_polar12 {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) (a b : A) :
    ((4 : ℝ) • (((a * a) * a) * b + a * ((a * a) * b) + (2 : ℝ) • (a * (a * (a * b)))) +
        (4 : ℝ) • ((a * a) * (a * b)) =
      (6 * θ * B a a) • (a * b) + (6 * θ * B a b) • (a * a) +
        (2 * θ * B (a * a) a) • b + (6 * θ * B (a * a) b) • a) ∧
    ((4 : ℝ) • (b * ((a * a) * b) + (2 : ℝ) • (b * (a * (a * b))) +
          (2 : ℝ) • (a * (b * (a * b))) + a * ((b * b) * a)) +
        (2 : ℝ) • ((a * a) * (b * b)) + (4 : ℝ) • ((a * b) * (a * b)) =
      (3 * θ * B a a) • (b * b) + (12 * θ * B a b) • (a * b) +
        (3 * θ * B b b) • (a * a) + (6 * θ * B (a * a) b) • b +
        (6 * θ * B (b * b) a) • a) := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp h
  have hBaba : B (a * b) a = B (a * a) b := by rw [mul_comm a b, hI.2 b a a, hB.symm b (a * a)]
  have hBabb : B (a * b) b = B (b * b) a := by rw [hI.2 a b b, hB.symm a (b * b)]
  let v₁ : A := (4 : ℝ) • (((a * a) * a) * b + a * ((a * a) * b) + (2 : ℝ) • (a * (a * (a * b)))) +
      (4 : ℝ) • ((a * a) * (a * b)) - ((6 * θ * B a a) • (a * b) + (6 * θ * B a b) • (a * a) +
        (2 * θ * B (a * a) a) • b + (6 * θ * B (a * a) b) • a)
  let v₂ : A := (4 : ℝ) • (b * ((a * a) * b) + (2 : ℝ) • (b * (a * (a * b))) +
        (2 : ℝ) • (a * (b * (a * b))) + a * ((b * b) * a)) +
      (2 : ℝ) • ((a * a) * (b * b)) + (4 : ℝ) • ((a * b) * (a * b)) -
      ((3 * θ * B a a) • (b * b) + (12 * θ * B a b) • (a * b) + (3 * θ * B b b) • (a * a) +
        (6 * θ * B (a * a) b) • b + (6 * θ * B (b * b) a) • a)
  let v₃ : A := (4 : ℝ) • ((2 : ℝ) • (b * (b * (a * b))) + b * ((b * b) * a) + a * ((b * b) * b)) +
      (4 : ℝ) • ((b * b) * (a * b)) - ((6 * θ * B a b) • (b * b) + (6 * θ * B b b) • (a * b) +
        (6 * θ * B (b * b) a) • b + (2 * θ * B (b * b) b) • a)
  have hpoly : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ = 0 := fun t ↦ by
    have hQt := sub_eq_zero.mpr (h.linearized_quartic (a + t • b))
    have hsq : (a + t • b) * (a + t • b) = a * a + (2 * t) • (a * b) + (t ^ 2) • (b * b) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm b a]; module
    have hcub : ((a + t • b) * (a + t • b)) * (a + t • b) =
        (a * a) * a + t • ((a * a) * b + (2 : ℝ) • (a * (a * b))) +
          (t ^ 2) • ((2 : ℝ) • (b * (a * b)) + (b * b) * a) + (t ^ 3) • ((b * b) * b) := by
      rw [hsq]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm (a * b) a,
        mul_comm (a * b) b]; module
    have hB1 : B (a + t • b) (a + t • b) = B a a + 2 * t * B a b + t ^ 2 * B b b := by
      simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hB.symm b a]; ring
    have hB2 : B ((a + t • b) * (a + t • b)) (a + t • b) =
        B (a * a) a + 3 * t * B (a * a) b + 3 * t ^ 2 * B (b * b) a + t ^ 3 * B (b * b) b := by
      rw [hsq]; simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hBaba, hBabb]; ring
    rw [hB1, hB2, hcub, hsq] at hQt
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      mul_comm ((a * a) * b + (2 : ℝ) • (a * (a * b))) a,
      mul_comm ((a * a) * b + (2 : ℝ) • (a * (a * b))) b,
      mul_comm ((2 : ℝ) • (b * (a * b)) + (b * b) * a) a,
      mul_comm ((2 : ℝ) • (b * (a * b)) + (b * b) * a) b, mul_comm ((b * b) * b) a,
      mul_comm (a * b) (a * a), mul_comm (b * b) (a * a), mul_comm (a * b) (b * b),
      mul_add, mul_smul_comm] at hQt
    dsimp only [v₁, v₂, v₃]
    linear_combination (norm := module)
      hQt - h.linearized_quartic a - (t ^ 4) • h.linearized_quartic b
  obtain ⟨h1, h2, _⟩ := poly3_coeffs_zero hpoly
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

end QuarticPolarization

/-! ### 2. Peirce-to-Clifford identities and Table 1 Radon--Hurwitz bound -/

section PeirceClifford

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Uniqueness of zero sum in `A_c(-1/2) ⊔ A_c(1/2)`. -/
private lemma peirce_negHalf_half_eq_zero {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) (c : A)
    {v w : A} (hv : v ∈ peirceEigenspace c (-1 / 2)) (hw : w ∈ peirceEigenspace c (1 / 2))
    (hsum : v + w = 0) : v = 0 ∧ w = 0 := by
  have horth1 : B v w = 0 := peirce_orthog_of_ne hI c (by norm_num) hv hw
  exact ⟨(hB.self_eq_zero_iff v).mp (by
      have h := congrArg (B v) hsum; simpa [B.add_right, horth1] using h),
    (hB.self_eq_zero_iff w).mp (by
      have h := congrArg (B w) hsum; simpa [B.add_right, hB.symm w v, horth1] using h)⟩

/-- Linear and quadratic identities in `u ∈ A_c(-1)` acting on any `y` orthogonal to `c` and `u`
in a normalized radial Hsiang algebra (`θ = 4 / 3`). -/
private lemma peirceNegOne_ortho_identities {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u y : A} (hu : u ∈ peirceEigenspace c (-1)) (hcy : B c y = 0) (huy : B u y = 0) :
    ((4 : ℝ) • (c * (c * (u * y)) + c * (u * (c * y)) + u * (c * (c * y))) -
        (2 : ℝ) • (c * (u * y) + u * (c * y)) - u * y = 0) ∧
    ((4 : ℝ) • (c * (u * (u * y)) + u * (c * (u * y)) + u * (u * (c * y)) -
          (2 : ℝ) • (u * (u * y))) =
      ((4 / 3 : ℝ) * B u u) • ((4 : ℝ) • (c * (c * y)) + c * y - (3 : ℝ) • y)) := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  have hBcu : B c u = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hu
  have hcu : c * u = -u := by simpa using (mem_peirceEigenspace_iff c (-1) u).mp hu
  have huu : u * u = -((4 / 3 : ℝ) * B u u) • c := mul_self_of_mem_peirceNegOne hEx hc hcc hu
  set lam : ℝ := (4 / 3 : ℝ) * B u u
  let v₁ : A := (4 : ℝ) • (c * (c * (u * y)) + c * (u * (c * y)) + u * (c * (c * y))) -
      (2 : ℝ) • (c * (u * y) + u * (c * y)) - u * y
  let v₂ : A := (4 : ℝ) • (c * (u * (u * y)) + u * (c * (u * y)) + u * (u * (c * y)) -
        (2 : ℝ) • (u * (u * y))) - lam • ((4 : ℝ) • (c * (c * y)) + c * y - (3 : ℝ) • y)
  let v₃ : A :=
    (4 : ℝ) • (u * (u * (u * y))) - (2 * lam) • (u * (c * y) + c * (u * y)) - lam • (u * y)
  have hpoly : ∀ s : ℝ, s • v₁ + (s ^ 2) • v₂ + (s ^ 3) • v₃ = 0 := fun s ↦ by
    set a := c + s • u
    have ha2 : a * a = (1 - lam * s ^ 2) • c + (-2 * s) • u := by
      simp only [a, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm u c, hcc, hcu, huu]
      module
    have ha3 : (a * a) * a = (1 + lam * s ^ 2) • a := by
      rw [ha2]
      simp only [a, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm u c, hcc, hcu, huu]
      module
    have hBaa : (4 / 3 : ℝ) * B a a = 1 + lam * s ^ 2 := by
      simp only [a, B.add_left, B.add_right, B.smul_left, B.smul_right, hBcc, hBcu, hB.symm u c,
        lam]
      ring
    have hBa2a : (4 / 3 : ℝ) * B (a * a) a = 1 - 3 * lam * s ^ 2 := by
      rw [ha2]
      simp only [a, B.add_left, B.add_right, B.smul_left, B.smul_right, hBcc, hBcu, hB.symm u c,
        lam]
      ring
    have hq := (quartic_polar12 hEx a y).1
    rw [ha3, show B a y = 0 by simp [a, hcy, huy],
      show B (a * a) y = 0 by rw [ha2]; simp [hcy, huy]] at hq
    simp only [mul_zero, zero_smul, add_zero] at hq
    rw [show 6 * (4 / 3 : ℝ) * B a a = 6 * (1 + lam * s ^ 2) by linarith,
      show 2 * (4 / 3 : ℝ) * B (a * a) a = 2 * (1 - 3 * lam * s ^ 2) by linarith] at hq
    have hq2 : (4 : ℝ) • (a * (a * (a * y))) + (2 : ℝ) • (a * ((a * a) * y)) +
        (2 : ℝ) • ((a * a) * (a * y)) - (1 + lam * s ^ 2) • (a * y) -
        (1 - 3 * lam * s ^ 2) • y = 0 :=
      (smul_eq_zero.mp (show (2 : ℝ) • ((4 : ℝ) • (a * (a * (a * y))) +
          (2 : ℝ) • (a * ((a * a) * y)) + (2 : ℝ) • ((a * a) * (a * y)) -
          (1 + lam * s ^ 2) • (a * y) - (1 - 3 * lam * s ^ 2) • y) = 0 by
        simp only [smul_mul_assoc] at hq; linear_combination (norm := module) hq)).resolve_left
        (by norm_num)
    rw [ha2] at hq2; simp only [a, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at hq2
    dsimp only [v₁, v₂, v₃]
    linear_combination (norm := module) hq2 - peirce_cubic_on_ortho hEx hc hcc hcy
  obtain ⟨hv1, hv2, _⟩ := poly3_coeffs_zero hpoly
  exact ⟨hv1, sub_eq_zero.mp hv2⟩

/-- Peirce fusion rule between `A_c(-1)` and `A_c(1/2)`: for `u ∈ A_c(-1)` and `w ∈ A_c(1/2)`,
`u * w ∈ A_c(-1/2) ⊔ A_c(1/2)`. -/
theorem mul_mem_peirceNegHalf_sup_half {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u w : A} (hu : u ∈ peirceEigenspace c (-1)) (hw : w ∈ peirceEigenspace c (1 / 2)) :
    u * w ∈ peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2) := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hcw : c * w = (1 / 2 : ℝ) • w := (mem_peirceEigenspace_iff c (1 / 2) w).mp hw
  have hccw : c * (c * w) = (1 / 4 : ℝ) • w := by rw [hcw, mul_smul_comm, hcw, smul_smul]; norm_num
  have hlin := (peirceNegOne_ortho_identities h hc hcc hu
    (peirce_orthog_of_ne hI c (by norm_num) hc1 hw)
    (peirce_orthog_of_ne hI c (by norm_num) hu hw)).1
  rw [hccw, hcw, mul_smul_comm, mul_smul_comm, mul_smul_comm] at hlin
  have hquad : (4 : ℝ) • (c * (c * (u * w))) - u * w = 0 := by
    linear_combination (norm := module) hlin
  obtain ⟨p, huw, _⟩ := peirce_decomp_exactRadialHsiang hEx hc hcc (u * w)
  have hcc_uw : c * (c * (u * w)) = p.1.1 + p.2.1.1 +
      (1 / 4 : ℝ) • p.2.2.1.1 + (1 / 4 : ℝ) • p.2.2.2.1 := by
    rw [huw]; simp only [mul_add, (mem_peirceEigenspace_iff c 1 p.1.1).mp p.1.2,
      (mem_peirceEigenspace_iff c (-1) p.2.1.1).mp p.2.1.2,
      (mem_peirceEigenspace_iff c (-1 / 2) p.2.2.1.1).mp p.2.2.1.2,
      (mem_peirceEigenspace_iff c (1 / 2) p.2.2.2.1).mp p.2.2.2.2, mul_smul_comm, smul_smul]; module
  rw [hcc_uw, huw] at hquad
  have hsum0 : (3 : ℝ) • p.1.1 + (3 : ℝ) • p.2.1.1 = 0 := by
    linear_combination (norm := module) hquad
  have h10 : p.1.1 = 0 := by
    have h0 : B p.1.1 ((3 : ℝ) • p.1.1 + (3 : ℝ) • p.2.1.1) = 0 := by rw [hsum0, map_zero]
    rw [B.add_right, B.smul_right, B.smul_right,
      peirce_orthog_of_ne hI c (by norm_num) p.1.2 p.2.1.2, mul_zero, add_zero] at h0
    exact (hB.self_eq_zero_iff p.1.1).mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  have h20 : p.2.1.1 = 0 := by
    rw [h10, smul_zero, zero_add] at hsum0; exact (smul_eq_zero.mp hsum0).resolve_left (by norm_num)
  rw [huw, h10, h20, zero_add, zero_add]; exact Submodule.add_mem_sup p.2.2.1.2 p.2.2.2.2

/-- Quadratic Peirce identity on `A_c(-1/2)`: for `u ∈ A_c(-1)` and `v ∈ A_c(-1/2)`,
`u * (u * v) = (1 / 3 * B u u) • v`. -/
theorem mul_mul_of_mem_peirceNegOne_negHalf {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u v : A} (hu : u ∈ peirceEigenspace c (-1)) (hv : v ∈ peirceEigenspace c (-1 / 2)) :
    u * (u * v) = (1 / 3 * B u u) • v := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hcv := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  have hccv : c * (c * v) = (1 / 4 : ℝ) • v := by rw [hcv, mul_smul_comm, hcv, smul_smul]; norm_num
  have huv := mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv
  have hquad := (peirceNegOne_ortho_identities h hc hcc hu
    (peirce_orthog_of_ne hI c (by norm_num) hc1 hv)
    (peirce_orthog_of_ne hI c (by norm_num) hu hv)).2
  rw [hccv, hcv, (mem_peirceEigenspace_iff c (1 / 2) _).mp huv,
    mul_smul_comm, mul_smul_comm, mul_smul_comm] at hquad
  obtain ⟨zm, hzm, zp, hzp, hsum⟩ :=
    Submodule.mem_sup.mp (mul_mem_peirceNegHalf_sup_half h hc hcc hu huv)
  rw [← hsum, mul_add, (mem_peirceEigenspace_iff c (-1 / 2) zm).mp hzm,
    (mem_peirceEigenspace_iff c (1 / 2) zp).mp hzp] at hquad
  obtain ⟨h1, h2⟩ := peirce_negHalf_half_eq_zero hB hI c
    (Submodule.smul_mem _ (-10 : ℝ)
      (Submodule.sub_mem _ hzm (Submodule.smul_mem _ (1 / 3 * B u u) hv)))
    (Submodule.smul_mem _ (-6 : ℝ) hzp) (by linear_combination (norm := module) hquad)
  rw [← hsum, sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (by norm_num)),
    (smul_eq_zero.mp h2).resolve_left (by norm_num), add_zero]

/-- If `u ∈ A_c(-1)` and `w ∈ A_c(1/2)` is `B`-orthogonal to `u * A_c(-1/2)`, then
`u * w ∈ A_c(1/2)`. -/
theorem mul_mem_peirceHalf_of_mem_peirceNegOne_half_ortho {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u w : A} (hu : u ∈ peirceEigenspace c (-1)) (hw : w ∈ peirceEigenspace c (1 / 2))
    (horth : ∀ v ∈ peirceEigenspace c (-1 / 2), B w (u * v) = 0) :
    u * w ∈ peirceEigenspace c (1 / 2) := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  obtain ⟨zm, hzm, zp, hzp, hsum⟩ :=
    Submodule.mem_sup.mp (mul_mem_peirceNegHalf_sup_half h hc hcc hu hw)
  have hBz : B zm zm = 0 := by
    calc B zm zm = B (zm + zp) zm := by
          rw [B.add_left, peirce_orthog_of_ne hI c (by norm_num) hzp hzm, add_zero]
      _ = B (u * w) zm := by rw [hsum]
      _ = B w (u * zm) := hI.mul_left_comm u w zm
      _ = 0 := horth zm hzm
  rw [← hsum, (hB.self_eq_zero_iff zm).mp hBz, zero_add]; exact hzp

/-- Quadratic Peirce identity on the orthogonal complement in `A_c(1/2)`: if `u ∈ A_c(-1)` and
`w ∈ A_c(1/2)` is `B`-orthogonal to `u * A_c(-1/2)`, then `u * (u * w) = B u u • w`. -/
theorem mul_mul_of_mem_peirceNegOne_half_ortho {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u w : A} (hu : u ∈ peirceEigenspace c (-1)) (hw : w ∈ peirceEigenspace c (1 / 2))
    (horth : ∀ v ∈ peirceEigenspace c (-1 / 2), B w (u * v) = 0) :
    u * (u * w) = B u u • w := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hcw := (mem_peirceEigenspace_iff c (1 / 2) w).mp hw
  have hccw : c * (c * w) = (1 / 4 : ℝ) • w := by rw [hcw, mul_smul_comm, hcw, smul_smul]; norm_num
  have huw := mul_mem_peirceHalf_of_mem_peirceNegOne_half_ortho h hc hcc hu hw horth
  have hquad := (peirceNegOne_ortho_identities h hc hcc hu
    (peirce_orthog_of_ne hI c (by norm_num) hc1 hw)
    (peirce_orthog_of_ne hI c (by norm_num) hu hw)).2
  rw [hccw, hcw, (mem_peirceEigenspace_iff c (1 / 2) _).mp huw,
    mul_smul_comm, mul_smul_comm, mul_smul_comm] at hquad
  obtain ⟨zm, hzm, zp, hzp, hsum⟩ :=
    Submodule.mem_sup.mp (mul_mem_peirceNegHalf_sup_half h hc hcc hu huw)
  rw [← hsum, mul_add, (mem_peirceEigenspace_iff c (-1 / 2) zm).mp hzm,
    (mem_peirceEigenspace_iff c (1 / 2) zp).mp hzp] at hquad
  obtain ⟨h1, h2⟩ := peirce_negHalf_half_eq_zero hB hI c
    (Submodule.smul_mem _ (-6 : ℝ) hzm)
    (Submodule.smul_mem _ (-2 : ℝ) (Submodule.sub_mem _ hzp (Submodule.smul_mem _ _ hw)))
    (by linear_combination (norm := module) hquad)
  rw [← hsum, (smul_eq_zero.mp h1).resolve_left (by norm_num),
    sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num)), zero_add]

/-- The subspace `W = A_c(-1/2) ⊔ A_c(1/2)` is invariant under `L(u)` for every `u ∈ A_c(-1)`. -/
private lemma mul_mem_peirceNegHalf_sup_half_of_mem_sup {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u x : A} (hu : u ∈ peirceEigenspace c (-1))
    (hx : x ∈ peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2)) :
    u * x ∈ peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2) := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mul_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_right (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv))
    (mul_mem_peirceNegHalf_sup_half h hc hcc hu hw)

/-- The Peirce-to-Clifford operator
`P_u = √3 • L(u)|_W + (1 - √3) • (L(c) L(u) + L(u) L(c))|_W` on `W = A_c(-1/2) ⊔ A_c(1/2)`
associated with `u ∈ A_c(-1)`. -/
noncomputable def peirceCliffordOp {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : u ∈ peirceEigenspace c (-1)) :
    Module.End ℝ ↥(peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2)) :=
  ((Real.sqrt 3 • LinearMap.mulLeft ℝ u) +
    ((1 - Real.sqrt 3) •
      (LinearMap.mulLeft ℝ c ∘ₗ LinearMap.mulLeft ℝ u +
        LinearMap.mulLeft ℝ u ∘ₗ LinearMap.mulLeft ℝ c))).restrict fun x hx ↦ by
    have hcW : ∀ y ∈ peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2),
        c * y ∈ peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2) := fun y hy ↦ by
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
      rw [mul_add, (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv,
        (mem_peirceEigenspace_iff c (1 / 2) w).mp hw]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hw)
    have hux := mul_mem_peirceNegHalf_sup_half_of_mem_sup h hc hcc hu hx
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hux) (Submodule.smul_mem _ _
      (Submodule.add_mem _ (hcW _ hux) (mul_mem_peirceNegHalf_sup_half_of_mem_sup h hc hcc hu
        (hcW x hx))))

/-- Pointwise formula for `HsiangAlgebra.peirceCliffordOp`. -/
@[simp, grind =]
theorem peirceCliffordOp_apply {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : u ∈ peirceEigenspace c (-1))
    (x : ↥(peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2))) :
    (peirceCliffordOp h hc hcc hu x).1 =
      Real.sqrt 3 • (u * x.1) + (1 - Real.sqrt 3) • (c * (u * x.1) + u * (c * x.1)) := rfl

/-- `peirceCliffordOp` is `B`-self-adjoint on `A_c(-1/2) ⊔ A_c(1/2)`. -/
theorem peirceCliffordOp_selfAdjoint {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : u ∈ peirceEigenspace c (-1))
    (x y : ↥(peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2))) :
    B (peirceCliffordOp h hc hcc hu x).1 y.1 = B x.1 (peirceCliffordOp h hc hcc hu y).1 := by
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  simp only [peirceCliffordOp_apply, B.add_left, B.add_right, B.smul_left, B.smul_right,
    hI.mul_left_comm u x.1 y.1, hI.mul_left_comm c (u * x.1) y.1,
    hI.mul_left_comm u (c * x.1) y.1, hI.mul_left_comm u x.1 (c * y.1),
    hI.mul_left_comm c x.1 (u * y.1)]
  ring

/-- `peirceCliffordOp` squares to `B u u • id` on `A_c(-1/2) ⊔ A_c(1/2)`. -/
theorem peirceCliffordOp_comp_self {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : u ∈ peirceEigenspace c (-1)) :
    peirceCliffordOp h hc hcc hu ∘ₗ peirceCliffordOp h hc hcc hu = B u u • LinearMap.id := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  set W := peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2)
  set P := peirceCliffordOp h hc hcc hu
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext x
  by_cases hu0 : u = 0
  · subst hu0; simp [P, peirceCliffordOp_apply]
  · have hBuu_ne : B u u ≠ 0 := (hB.pos hu0).ne'
    have hP_negHalf : ∀ (v : A) (hv : v ∈ peirceEigenspace c (-1 / 2)),
        P ⟨v, Submodule.mem_sup_left hv⟩ = Real.sqrt 3 • (⟨u * v, Submodule.mem_sup_right
            (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv)⟩ : W) := fun v hv ↦
      Subtype.ext (by
        rw [peirceCliffordOp_apply, (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv,
          (mem_peirceEigenspace_iff c (1 / 2) _).mp
            (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv), mul_smul_comm]
        simp; module)
    have hP_img : ∀ (v : A) (hv : v ∈ peirceEigenspace c (-1 / 2)),
        P ⟨u * v, Submodule.mem_sup_right
          (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv)⟩ =
          (Real.sqrt 3 / 3 * B u u) • (⟨v, Submodule.mem_sup_left hv⟩ : W) := fun v hv ↦
      Subtype.ext (by
        rw [peirceCliffordOp_apply, (mem_peirceEigenspace_iff c (1 / 2) _).mp
            (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv), mul_smul_comm,
          mul_mul_of_mem_peirceNegOne_negHalf h hc hcc hu hv, mul_smul_comm,
          (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv]; simp; module)
    have hP2_negHalf : ∀ (v : A) (hv : v ∈ peirceEigenspace c (-1 / 2)),
        (P (P ⟨v, Submodule.mem_sup_left hv⟩)).1 = B u u • v := fun v hv ↦ by
      rw [hP_negHalf v hv, map_smul, hP_img v hv, Submodule.coe_smul, Submodule.coe_smul,
        smul_smul]; congr 1
      rw [show Real.sqrt 3 * (Real.sqrt 3 / 3 * B u u) =
        (Real.sqrt 3 * Real.sqrt 3) / 3 * B u u by ring, hsq3]; ring
    have hP2_img : ∀ (v : A) (hv : v ∈ peirceEigenspace c (-1 / 2)),
        (P (P ⟨u * v, Submodule.mem_sup_right
          (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv)⟩)).1 =
          B u u • (u * v) := fun v hv ↦ by
      rw [hP_img v hv, map_smul, hP_negHalf v hv, Submodule.coe_smul, Submodule.coe_smul,
        smul_smul]; congr 1
      rw [show Real.sqrt 3 / 3 * B u u * Real.sqrt 3 =
        (Real.sqrt 3 * Real.sqrt 3) / 3 * B u u by ring, hsq3]; ring
    have hP_ortho : ∀ (w : A) (hw : w ∈ peirceEigenspace c (1 / 2))
        (horth : ∀ v ∈ peirceEigenspace c (-1 / 2), B w (u * v) = 0),
        P ⟨w, Submodule.mem_sup_right hw⟩ = ⟨u * w, Submodule.mem_sup_right
          (mul_mem_peirceHalf_of_mem_peirceNegOne_half_ortho h hc hcc hu hw horth)⟩ :=
      fun w hw horth ↦ Subtype.ext (by
        rw [peirceCliffordOp_apply, (mem_peirceEigenspace_iff c (1 / 2) w).mp hw,
          (mem_peirceEigenspace_iff c (1 / 2) _).mp
            (mul_mem_peirceHalf_of_mem_peirceNegOne_half_ortho h hc hcc hu hw horth),
          mul_smul_comm]; module)
    have hP2_ortho : ∀ (w : A) (hw : w ∈ peirceEigenspace c (1 / 2)),
        (∀ v ∈ peirceEigenspace c (-1 / 2), B w (u * v) = 0) →
        (P (P ⟨w, Submodule.mem_sup_right hw⟩)).1 = B u u • w := fun w hw horth ↦ by
      have huw_orth : ∀ v ∈ peirceEigenspace c (-1 / 2), B (u * w) (u * v) = 0 := fun v hv ↦ by
        rw [hI.mul_left_comm u w (u * v), mul_mul_of_mem_peirceNegOne_negHalf h hc hcc hu hv,
          B.smul_right, peirce_orthog_of_ne hI c (by norm_num) hw hv, mul_zero]
      rw [hP_ortho w hw horth,
        hP_ortho _ (mul_mem_peirceHalf_of_mem_peirceNegOne_half_ortho h hc hcc hu hw horth)
          huw_orth]
      exact mul_mul_of_mem_peirceNegOne_half_ortho h hc hcc hu hw horth
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp x.2
    obtain ⟨zm, hzm, zp, hzp, huw_eq⟩ :=
      Submodule.mem_sup.mp (mul_mem_peirceNegHalf_sup_half h hc hcc hu hw)
    let w₂ : A := w - (3 / B u u) • (u * zm)
    have hw₂_mem : w₂ ∈ peirceEigenspace c (1 / 2) := Submodule.sub_mem _ hw
      (Submodule.smul_mem _ _ (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hzm))
    have hw₂_orth : ∀ v' ∈ peirceEigenspace c (-1 / 2), B w₂ (u * v') = 0 := fun v' hv' ↦ by
      simp only [w₂, B.sub_left, B.smul_left]
      have h1 : B w (u * v') = B zm v' := by
        rw [← hI.mul_left_comm u w v', ← huw_eq, B.add_left,
          peirce_orthog_of_ne hI c (by norm_num) hzp hv', add_zero]
      have h2 : B (u * zm) (u * v') = (1 / 3 * B u u) * B zm v' := by
        rw [hI.mul_left_comm u zm (u * v'), mul_mul_of_mem_peirceNegOne_negHalf h hc hcc hu hv',
          B.smul_right]
      rw [h1, h2]; field_simp [hBuu_ne]; ring
    have hx_split : x = (⟨v, Submodule.mem_sup_left hv⟩ : W) +
        (3 / B u u) • (⟨u * zm, Submodule.mem_sup_right
          (mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hzm)⟩ : W) +
        (⟨w₂, Submodule.mem_sup_right hw₂_mem⟩ : W) := by
      ext; simp only [Submodule.coe_add, Submodule.coe_smul, w₂, ← hvw]; module
    change (P (P x)).1 = B u u • x.1
    rw [hx_split]; simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
      hP2_negHalf v hv, hP2_img zm hzm, hP2_ortho w₂ hw₂_mem hw₂_orth]; module

/-- Polarized anticommutation relation for `peirceCliffordOp`:
`P_{u₁} P_{u₂} + P_{u₂} P_{u₁} = (2 * B u₁ u₂) • id`. -/
theorem peirceCliffordOp_anticomm {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u₁ u₂ : A} (hu₁ : u₁ ∈ peirceEigenspace c (-1)) (hu₂ : u₂ ∈ peirceEigenspace c (-1)) :
    peirceCliffordOp h hc hcc hu₁ ∘ₗ peirceCliffordOp h hc hcc hu₂ +
        peirceCliffordOp h hc hcc hu₂ ∘ₗ peirceCliffordOp h hc hcc hu₁ =
      (2 * B u₁ u₂) • LinearMap.id := by
  obtain ⟨hB, _, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  have hadd : peirceCliffordOp h hc hcc (Submodule.add_mem _ hu₁ hu₂) =
      peirceCliffordOp h hc hcc hu₁ + peirceCliffordOp h hc hcc hu₂ := by
    ext x; simp only [peirceCliffordOp_apply, LinearMap.add_apply, Submodule.coe_add, add_mul,
      mul_add]; module
  have h12 := peirceCliffordOp_comp_self h hc hcc (Submodule.add_mem _ hu₁ hu₂)
  rw [hadd, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    peirceCliffordOp_comp_self h hc hcc hu₁, peirceCliffordOp_comp_self h hc hcc hu₂,
    B.add_left, B.add_right, B.add_right, hB.symm u₂ u₁] at h12
  linear_combination (norm := module) h12

/-- **Peirce symmetric Clifford system**: in a finite-dimensional normalized radial Hsiang algebra,
an orthonormal basis of `A_c(-1)` yields a symmetric Clifford system of size `n₁(c)` on
`W = A_c(-1/2) ⊔ A_c(1/2)` via `peirceCliffordOp`. -/
theorem exists_peirce_symmetricCliffordSystem [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    ∃ (e : Module.Basis (Fin (peirceDimNegOne c)) ℝ (peirceEigenspace c (-1)))
      (P : Fin (peirceDimNegOne c) →
        Module.End ℝ ↥(peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2))),
      (∀ i j, B (e i).1 (e j).1 = if i = j then 1 else 0) ∧
      (∀ i, P i = peirceCliffordOp h hc hcc (e i).2) ∧
      IsSymmetricCliffordSystem
        (B.comp (peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2)).subtype
          (peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2)).subtype) P := by
  obtain ⟨hB, _, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  obtain ⟨e, he⟩ := exists_orthonormalBasis_sub hB (peirceEigenspace c (-1))
  have he' : ∀ i j : Fin (peirceDimNegOne c), B (e i).1 (e j).1 = if i = j then 1 else 0 := he
  refine ⟨e, fun i ↦ peirceCliffordOp h hc hcc (e i).2, he', fun _ ↦ rfl,
    fun i x y ↦ peirceCliffordOp_selfAdjoint h hc hcc (e i).2 x y, fun i j ↦ ?_⟩
  rw [peirceCliffordOp_anticomm h hc hcc (e i).2 (e j).2, he' i j]
  by_cases hij : i = j <;> simp [hij]

/-- **Table 1 Radon--Hurwitz bound**: in a finite-dimensional normalized radial Hsiang algebra with
nonzero idempotent `c`, if `1 ≤ n₁(c)` and `2 ≤ n₁(c) + n₂(c)`, then
`n₁(c) - 1 ≤ ρ(n₁(c) + n₂(c) - 1)`. -/
theorem peirce_radonHurwitz_bound [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (hn1 : 1 ≤ peirceDimNegOne c)
    (hsum : 2 ≤ peirceDimNegOne c + peirceDimNegHalf c) :
    peirceDimNegOne c - 1 ≤ TauCeti.radonHurwitz (peirceDimNegOne c + peirceDimNegHalf c - 1) := by
  let _ : IsScalarTower ℝ A A := ⟨fun r x y ↦ smul_mul_comm_aux r x y⟩
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  obtain ⟨_, P, _, _, hCliff⟩ := exists_peirce_symmetricCliffordSystem h hc hcc
  have hdisj : Disjoint (peirceEigenspace c (-1 / 2)) (peirceEigenspace c (1 / 2)) := by
    rw [Submodule.disjoint_def]
    exact fun x hx1 hx2 ↦
      (hB.self_eq_zero_iff x).mp (peirce_orthog_of_ne hI c (by norm_num) hx1 hx2)
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq
    (peirceEigenspace c (-1 / 2)) (peirceEigenspace c (1 / 2))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hfr
  have hhalf := peirceDimHalf_add_two hEx hc hcc
  have hdim : Module.finrank ℝ ↥(peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2)) =
      2 * (peirceDimNegOne c + peirceDimNegHalf c - 1) := by
    have hfr' : Module.finrank ℝ ↥(peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2)) =
        peirceDimNegHalf c + peirceDimHalf c := hfr
    omega
  exact symmetricCliffordSystem_card_sub_one_le_radonHurwitz (by omega) (by omega) hdim hCliff

end PeirceClifford

/-! ### 3. Hidden Jordan simplicity versus exceptionality -/

section HiddenJordanSimplicity

section SqZeroOperator

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Scaled cubic operator identity for any nilpotent element `p * p = 0` in a normalized radial
Hsiang algebra: `p * (p * (p * y)) = B p p • (p * y)`. -/
private lemma mulLeft_cube_eq_smul_of_sq_zero {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {p : A} (hp2 : p * p = 0) (y : A) :
    p * (p * (p * y)) = B p p • (p * y) := by
  have hq := (quartic_polar12 ((isNormalizedRadialHsiang_def B).mp h) p y).1
  rw [hp2] at hq
  simp only [zero_mul, mul_zero, add_zero, zero_add, B.zero_left, smul_zero, zero_smul] at hq
  have h8 : (8 : ℝ) • (p * (p * (p * y))) = (8 : ℝ) • (B p p • (p * y)) := by
    linear_combination (norm := module) hq
  exact smul_right_injective A (by norm_num : (8 : ℝ) ≠ 0) h8

/-- **Cubic law for unit square-zero elements**: if `p * p = 0` and `B p p = 1` in a normalized
radial Hsiang algebra, then `L(p)³ = L(p)`, i.e. `p * (p * (p * y)) = p * y`. -/
theorem mulLeft_cube_eq_of_sq_zero {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {p : A} (hp2 : p * p = 0) (hBpp : B p p = 1) (y : A) :
    p * (p * (p * y)) = p * y := by
  simpa [hBpp] using mulLeft_cube_eq_smul_of_sq_zero h hp2 y

/-- Second polarization of the normalized quartic identity at a unit square-zero element `p`. -/
private lemma sq_zero_polar2 {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {p : A} (hp2 : p * p = 0) (hBpp : B p p = 1) (z : A) :
    (2 : ℝ) • (z * (p * (p * z))) + (2 : ℝ) • (p * (z * (p * z))) +
        p * (p * (z * z)) + (p * z) * (p * z) =
      z * z + (4 * B p z) • (p * z) + (2 * B (z * z) p) • p := by
  have hq := (quartic_polar12 ((isNormalizedRadialHsiang_def B).mp h) p z).2
  rw [hp2, hBpp] at hq
  simp only [zero_mul, mul_zero, zero_add, add_zero, B.zero_left, smul_zero, zero_smul,
    mul_comm (z * z) p] at hq
  have h4 : (4 : ℝ) • ((2 : ℝ) • (z * (p * (p * z))) + (2 : ℝ) • (p * (z * (p * z))) +
      p * (p * (z * z)) + (p * z) * (p * z)) =
      (4 : ℝ) • (z * z + (4 * B p z) • (p * z) + (2 * B (z * z) p) • p) := by
    linear_combination (norm := module) hq
  exact smul_right_injective A (by norm_num : (4 : ℝ) ≠ 0) h4

/-- Three-eigenspace decomposition `A = ker L(p) ⊕ ker(L(p) - id) ⊕ ker(L(p) + id)` and
multiplicative fusion laws attached to a unit square-zero element `p` (`p * p = 0`, `B p p = 1`).
-/
private lemma sq_zero_eigenspace_decomp {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {p : A} (hp2 : p * p = 0) (hBpp : B p p = 1) :
    let A₀ := LinearMap.ker (LinearMap.mulLeft ℝ p)
    let Ep := LinearMap.ker (LinearMap.mulLeft ℝ p - LinearMap.id)
    let Em := LinearMap.ker (LinearMap.mulLeft ℝ p + LinearMap.id)
    (∀ x : A, x - p * (p * x) ∈ A₀ ∧
        (1 / 2 : ℝ) • (p * (p * x) + p * x) ∈ Ep ∧
        (1 / 2 : ℝ) • (p * (p * x) - p * x) ∈ Em ∧
        (x - p * (p * x)) + (1 / 2 : ℝ) • (p * (p * x) + p * x) +
          (1 / 2 : ℝ) • (p * (p * x) - p * x) = x) ∧
    (∀ a₀ ∈ A₀, ∀ ap ∈ Ep, ∀ am ∈ Em,
        B a₀ ap = 0 ∧ B a₀ am = 0 ∧ B ap am = 0 ∧
        (a₀ + ap + am = 0 → a₀ = 0 ∧ ap = 0 ∧ am = 0)) ∧
    (∀ z ∈ Em, z * z = (-B z z) • p) ∧
    (∀ y₁ ∈ Ep ⊔ Em, ∀ y₂ ∈ Ep ⊔ Em, y₁ * y₂ ∈ A₀) ∧
    (∀ x ∈ A₀, p * (p * (x * x)) = x * x) ∧
    (∀ x ∈ A₀, B p x = 0 → ∀ w ∈ Em, p * (p * (x * w)) - p * (x * w) = 0) := by
  intro A₀ Ep Em
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  have hcube : ∀ y : A, p * (p * (p * y)) = p * y := mulLeft_cube_eq_of_sq_zero h hp2 hBpp
  have hmem0 : ∀ x : A, x ∈ A₀ ↔ p * x = 0 := fun x ↦ by simp [A₀]
  have hmemp : ∀ x : A, x ∈ Ep ↔ p * x = x := fun x ↦ by simp [Ep, sub_eq_zero]
  have hmemm : ∀ x : A, x ∈ Em ↔ p * x = -x := fun x ↦ by simp [Em, add_eq_zero_iff_eq_neg]
  have hdecomp : ∀ x : A, x - p * (p * x) ∈ A₀ ∧
      (1 / 2 : ℝ) • (p * (p * x) + p * x) ∈ Ep ∧
      (1 / 2 : ℝ) • (p * (p * x) - p * x) ∈ Em ∧
      (x - p * (p * x)) + (1 / 2 : ℝ) • (p * (p * x) + p * x) +
        (1 / 2 : ℝ) • (p * (p * x) - p * x) = x := fun x ↦
    ⟨by rw [hmem0, mul_sub, hcube, sub_self],
     by rw [hmemp, mul_smul_comm, mul_add, hcube, add_comm (p * x)],
     by rw [hmemm, mul_smul_comm, mul_sub, hcube]; module, by module⟩
  have horth : ∀ a₀ ∈ A₀, ∀ ap ∈ Ep, ∀ am ∈ Em,
      B a₀ ap = 0 ∧ B a₀ am = 0 ∧ B ap am = 0 ∧
      (a₀ + ap + am = 0 → a₀ = 0 ∧ ap = 0 ∧ am = 0) := by
    intro a₀ ha₀ ap hap am ham
    have h0p : B a₀ ap = 0 := by
      rw [← (hmemp ap).mp hap, ← hI.mul_left_comm p a₀ ap, (hmem0 a₀).mp ha₀, B.zero_left]
    have h0m : B a₀ am = 0 := by
      have h1 : B a₀ (-am) = 0 := by
        rw [← (hmemm am).mp ham, ← hI.mul_left_comm p a₀ am, (hmem0 a₀).mp ha₀, B.zero_left]
      simpa using h1
    have hpm : B ap am = 0 := by
      have h1 : B ap am = -B ap am := by
        conv_lhs => rw [← (hmemp ap).mp hap, hI.mul_left_comm p ap am, (hmemm am).mp ham]
        exact B.neg_right ap am
      linarith
    refine ⟨h0p, h0m, hpm, fun hsum ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (hB.self_eq_zero_iff a₀).mp (by
        have h := congrArg (B a₀) hsum; simpa [B.add_right, h0p, h0m] using h)
    · exact (hB.self_eq_zero_iff ap).mp (by
        have h := congrArg (B ap) hsum; simpa [B.add_right, hB.symm ap a₀, h0p, hpm] using h)
    · exact (hB.self_eq_zero_iff am).mp (by
        have h := congrArg (B am) hsum
        simpa [B.add_right, hB.symm am a₀, hB.symm am ap, h0m, hpm] using h)
  have hp_mem0 : p ∈ A₀ := (hmem0 p).mpr hp2
  have hE_sq : ∀ (s : ℝ), s ^ 2 = 1 → ∀ z : A, p * z = s • z → z * z = (s * B z z) • p := by
    intro s hs z hpz
    have hs1 : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
    have hBpz : B p z = 0 := by
      have : B p (s • z) = 0 := by rw [← hpz, ← hI.mul_left_comm p p z, hp2, B.zero_left]
      rw [B.smul_right] at this
      exact (mul_eq_zero.mp this).resolve_left (by rcases hs1 with rfl | rfl <;> norm_num)
    have hBzzp : B (z * z) p = s * B z z := by rw [hI.2 z z p, mul_comm z p, hpz, B.smul_right]
    have hq := sq_zero_polar2 h hp2 hBpp z
    have hzz_s : (s • z) * (s • z) = z * z := by
      rw [smul_mul_comm_aux, mul_smul_comm, smul_smul, ← sq, hs, one_smul]
    have hpzs : p * (s • z) = z := by rw [mul_smul_comm, hpz, smul_smul, ← sq, hs, one_smul]
    rw [hpz, hpzs, mul_smul_comm, mul_smul_comm, hzz_s, hBpz, hBzzp] at hq
    obtain ⟨hw0, hwp, hwm, hsum⟩ := hdecomp (z * z)
    set w₀ := z * z - p * (p * (z * z))
    set wp := (1 / 2 : ℝ) • (p * (p * (z * z)) + p * (z * z))
    set wm := (1 / 2 : ℝ) • (p * (p * (z * z)) - p * (z * z))
    have hp_w : p * (z * z) = wp - wm := by
      rw [← hsum]; simp only [mul_add, (hmem0 w₀).mp hw0, (hmemp wp).mp hwp, (hmemm wm).mp hwm]
      module
    have hpp_w : p * (p * (z * z)) = wp + wm := by
      rw [hp_w, mul_sub, (hmemp wp).mp hwp, (hmemm wm).mp hwm]; module
    rw [hpp_w, hp_w, ← hsum] at hq
    have hzero : (2 : ℝ) • (w₀ - (s * B z z) • p) + (3 + 2 * s) • wp + (3 - 2 * s) • wm = 0 := by
      linear_combination (norm := module) hq
    obtain ⟨h0, h1, h2⟩ := (horth _ (A₀.smul_mem _ (A₀.sub_mem hw0 (A₀.smul_mem _ hp_mem0)))
      _ (Ep.smul_mem _ hwp) _ (Em.smul_mem _ hwm)).2.2.2 hzero
    have hw₀_eq : w₀ = (s * B z z) • p :=
      sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    have hwp_eq : wp = 0 :=
      (smul_eq_zero.mp h1).resolve_left (by rcases hs1 with rfl | rfl <;> norm_num)
    have hwm_eq : wm = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by rcases hs1 with rfl | rfl <;> norm_num)
    rw [← hsum, hw₀_eq, hwp_eq, hwm_eq, add_zero, add_zero]
  have hEm_sq : ∀ z ∈ Em, z * z = (-B z z) • p := fun z hz ↦ by
    simpa using hE_sq (-1) (by norm_num) z (by simpa using (hmemm z).mp hz)
  have hE_mul : ∀ (s : ℝ), s ^ 2 = 1 → ∀ u v : A, p * u = s • u → p * v = s • v → u * v ∈ A₀ := by
    intro s hs u v hu hv
    have h1 := hE_sq s hs (u + v) (by rw [mul_add, hu, hv, smul_add])
    have h2 := hE_sq s hs u hu; have h3 := hE_sq s hs v hv
    have h2uv : (2 : ℝ) • (u * v) = (2 : ℝ) • ((s * B u v) • p) := by
      simp only [add_mul, mul_add, mul_comm v u, B.add_left, B.add_right, hB.symm v u] at h1
      linear_combination (norm := module) h1 - h2 - h3
    rw [smul_right_injective A (by norm_num : (2 : ℝ) ≠ 0) h2uv]; exact A₀.smul_mem _ hp_mem0
  have hEp_Em : ∀ zp ∈ Ep, ∀ zm ∈ Em, zp * zm ∈ A₀ := by
    intro zp hzp zm hzm
    have hp_p := (hmemp zp).mp hzp; have hp_m := (hmemm zm).mp hzm
    have hBp_p := (horth p hp_mem0 zp hzp 0 Em.zero_mem).1
    have hBp_m := (horth p hp_mem0 0 Ep.zero_mem zm hzm).2.1
    have hBpmp : B (zp * zm) p = 0 := by
      rw [hI.2 zp zm p, mul_comm zm p, hp_m, B.neg_right,
        (horth 0 A₀.zero_mem zp hzp zm hzm).2.2.1, neg_zero]
    have hq := sq_zero_polar2 h hp2 hBpp (zp + zm)
    have hqp := sq_zero_polar2 h hp2 hBpp zp; have hqm := sq_zero_polar2 h hp2 hBpp zm
    have hdiff : (2 : ℝ) • (p * (p * (zp * zm))) = 0 := by
      simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, hp_p, hp_m, B.add_right,
        B.add_left, hBp_p, hBp_m, mul_comm zm zp, hBpmp] at hq hqp hqm
      linear_combination (norm := module) hq - hqp - hqm
    rw [hmem0, ← hcube, (smul_eq_zero.mp hdiff).resolve_left (by norm_num), mul_zero]
  have hA₁_mul : ∀ y₁ ∈ Ep ⊔ Em, ∀ y₂ ∈ Ep ⊔ Em, y₁ * y₂ ∈ A₀ := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨p₁, hp₁, m₁, hm₁, rfl⟩ := Submodule.mem_sup.mp hy₁
    obtain ⟨p₂, hp₂', m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hy₂
    simp only [add_mul, mul_add]
    exact A₀.add_mem
      (A₀.add_mem (hE_mul 1 (by norm_num) p₁ p₂ (by simpa using (hmemp p₁).mp hp₁)
        (by simpa using (hmemp p₂).mp hp₂'))
        (mul_comm m₁ p₂ ▸ hEp_Em p₂ hp₂' m₁ hm₁))
      (A₀.add_mem (hEp_Em p₁ hp₁ m₂ hm₂)
        (hE_mul (-1) (by norm_num) m₁ m₂ (by simpa using (hmemm m₁).mp hm₁)
          (by simpa using (hmemm m₂).mp hm₂)))
  have hA₀_sq : ∀ x ∈ A₀, p * (p * (x * x)) = x * x := fun x hx ↦ by
    have hpx := (hmem0 x).mp hx
    have hBxxp : B (x * x) p = 0 := by rw [hI.2 x x p, mul_comm x p, hpx, B.zero_right]
    have hq := sq_zero_polar2 h hp2 hBpp x
    rw [hpx, hBxxp] at hq
    simpa only [mul_zero, smul_zero, zero_smul, add_zero, zero_add] using hq
  have hA₀_Em : ∀ x ∈ A₀, B p x = 0 → ∀ w ∈ Em, p * (p * (x * w)) - p * (x * w) = 0 := by
    intro x hx hBpx w hw
    have hpx := (hmem0 x).mp hx; have hpw := (hmemm w).mp hw
    have hBpw := (horth p hp_mem0 0 Ep.zero_mem w hw).2.1
    have hBxwp : B (x * w) p = 0 := by
      rw [mul_comm x w, hI.2 w x p, mul_comm x p, hpx, B.zero_right]
    have hq := sq_zero_polar2 h hp2 hBpp (x + w)
    have hqx := sq_zero_polar2 h hp2 hBpp x; have hqw := sq_zero_polar2 h hp2 hBpp w
    have h2eq : (2 : ℝ) • (p * (p * (x * w)) - p * (x * w)) = 0 := by
      simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, hpx, hpw, zero_add, add_zero,
        mul_zero, B.add_right, B.add_left, hBpx, hBpw, mul_comm w x, hBxwp] at hq hqx hqw
      linear_combination (norm := module) hq - hqx - hqw
    exact (smul_eq_zero.mp h2eq).resolve_left (by norm_num)
  exact ⟨hdecomp, horth, hEm_sq, hA₁_mul, hA₀_sq, hA₀_Em⟩

/-- Dimension balance `finrank Ep = finrank Em` and `finrank A₀ + finrank Ep + finrank Em =
finrank A` for the three eigenspaces of a unit square-zero element `p`. -/
private lemma sq_zero_finrank_eq [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {p : A} (hp2 : p * p = 0) (hBpp : B p p = 1) :
    let A₀ := LinearMap.ker (LinearMap.mulLeft ℝ p)
    let Ep := LinearMap.ker (LinearMap.mulLeft ℝ p - LinearMap.id)
    let Em := LinearMap.ker (LinearMap.mulLeft ℝ p + LinearMap.id)
    Module.finrank ℝ Ep = Module.finrank ℝ Em ∧
      Module.finrank ℝ A₀ + Module.finrank ℝ Ep + Module.finrank ℝ Em = Module.finrank ℝ A := by
  intro A₀ Ep Em
  obtain ⟨hdecomp, horth, _, _, _, _⟩ := sq_zero_eigenspace_decomp h hp2 hBpp
  let Lp := LinearMap.mulLeft ℝ p
  let f : A →ₗ[ℝ] A₀ × Ep × Em :=
    LinearMap.prod ((LinearMap.id (R := ℝ) (M := A) - Lp ∘ₗ Lp).codRestrict A₀
        fun x ↦ (hdecomp x).1)
      (LinearMap.prod
        (((1 / 2 : ℝ) • (Lp ∘ₗ Lp + Lp)).codRestrict Ep fun x ↦ (hdecomp x).2.1)
        (((1 / 2 : ℝ) • (Lp ∘ₗ Lp - Lp)).codRestrict Em fun x ↦ (hdecomp x).2.2.1))
  let g : A₀ × Ep × Em →ₗ[ℝ] A :=
    (A₀.subtype.comp (LinearMap.fst ℝ A₀ (Ep × Em))) +
      ((Ep.subtype.comp (LinearMap.fst ℝ Ep Em)).comp (LinearMap.snd ℝ A₀ (Ep × Em))) +
      ((Em.subtype.comp (LinearMap.snd ℝ Ep Em)).comp (LinearMap.snd ℝ A₀ (Ep × Em)))
  let e : A ≃ₗ[ℝ] A₀ × Ep × Em :=
    LinearEquiv.ofLinearMap f g
      (by
        apply LinearMap.ext; rintro ⟨a₀, ap, am⟩
        set s := a₀.1 + ap.1 + am.1
        have hzero : ((s - p * (p * s)) - a₀.1) + ((1 / 2 : ℝ) • (p * (p * s) + p * s) - ap.1) +
            ((1 / 2 : ℝ) • (p * (p * s) - p * s) - am.1) = 0 := by
          have hs := (hdecomp s).2.2.2; dsimp only [s] at hs ⊢
          linear_combination (norm := module) hs
        obtain ⟨h0, h1, h2⟩ := (horth _ (A₀.sub_mem (hdecomp s).1 a₀.2)
          _ (Ep.sub_mem (hdecomp s).2.1 ap.2) _ (Em.sub_mem (hdecomp s).2.2.1 am.2)).2.2.2 hzero
        exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
          (Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (Subtype.ext (sub_eq_zero.mp h2))))
      (LinearMap.ext fun x ↦ (hdecomp x).2.2.2)
  have hfr : Module.finrank ℝ A =
      Module.finrank ℝ A₀ + (Module.finrank ℝ Ep + Module.finrank ℝ Em) := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod]
  let D : Module.End ℝ (A₀ × Ep × Em) :=
    LinearMap.prodMap (0 : Module.End ℝ A₀)
      (LinearMap.prodMap (LinearMap.id : Module.End ℝ Ep) (-LinearMap.id : Module.End ℝ Em))
  have hconj : e.conj Lp = D := by
    apply LinearMap.ext; rintro ⟨a₀, ap, am⟩
    have h0 : p * a₀.1 = 0 := LinearMap.mem_ker.mp a₀.2
    have h1 : p * ap.1 = ap.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp ap.2)
    have h2 : p * am.1 = -am.1 := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp am.2)
    have hps : p * (a₀.1 + ap.1 + am.1) = ap.1 - am.1 := by
      simp only [mul_add, h0, h1, h2]; abel
    have hpps : p * (ap.1 - am.1) = ap.1 + am.1 := by simp only [mul_sub, h1, h2]; abel
    have hppps : p * (ap.1 + am.1) = ap.1 - am.1 := by simp only [mul_add, h1, h2]; abel
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change p * (a₀.1 + ap.1 + am.1) - p * (p * (p * (a₀.1 + ap.1 + am.1))) = 0
      rw [hps, hpps, hppps]; module
    · change (1 / 2 : ℝ) • (p * (p * (p * (a₀.1 + ap.1 + am.1))) +
        p * (p * (a₀.1 + ap.1 + am.1))) = ap.1
      rw [hps, hpps, hppps]; module
    · change (1 / 2 : ℝ) • (p * (p * (p * (a₀.1 + ap.1 + am.1))) -
        p * (p * (a₀.1 + ap.1 + am.1))) = -am.1
      rw [hps, hpps, hppps]; module
  have htr0 : LinearMap.trace ℝ _ D = 0 := by
    rw [← hconj, LinearMap.trace_conj', ((isNormalizedRadialHsiang_def B).mp h).trace_eq_zero p]
  simp only [D, LinearMap.trace_prodMap', map_zero, map_neg, LinearMap.trace_id, zero_add] at htr0
  have heq : Module.finrank ℝ Ep = Module.finrank ℝ Em := by
    exact_mod_cast (show (Module.finrank ℝ Ep : ℝ) = (Module.finrank ℝ Em : ℝ) by linarith)
  exact ⟨heq, by omega⟩

end SqZeroOperator

section CentralRankOneToPolar

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- **Polar decomposition from a central rank-1 idempotent**: if `p` is a central idempotent of
the hidden Euclidean Jordan algebra `HiddenJordanAlg h hc hcc` with unit squared length
`B p.val p.val = 1`, then `(ker L(p), ker (L(p) - id) ⊔ ker (L(p) + id))` is a polar decomposition
of `(A, B)`. -/
theorem isPolarDecomposition_of_central_rankOne [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {h : IsNormalizedRadialHsiang B}
    {c : A} {hc : c ≠ 0} {hcc : c * c = c}
    {p : HiddenJordanAlg h hc hcc}
    (hp_cent : CommJordan.IsCentralIdempotent p) (hp_norm : B p.val p.val = 1) :
    IsPolarDecomposition B
      (LinearMap.ker (LinearMap.mulLeft ℝ p.val))
      (LinearMap.ker (LinearMap.mulLeft ℝ p.val - LinearMap.id) ⊔
        LinearMap.ker (LinearMap.mulLeft ℝ p.val + LinearMap.id)) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  set A₀ := LinearMap.ker (LinearMap.mulLeft ℝ p.val)
  set Ep := LinearMap.ker (LinearMap.mulLeft ℝ p.val - LinearMap.id)
  set Em := LinearMap.ker (LinearMap.mulLeft ℝ p.val + LinearMap.id)
  set A₁ := Ep ⊔ Em
  set H := peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have he_mem : (2 : ℝ) • c ∈ H := (1 : HiddenJordanAlg h hc hcc).mem
  have hp_idem : hiddenMul B c p.val p.val = p.val := congrArg HiddenJordanAlg.val hp_cent.1.eq
  have hBpe : B p.val ((2 : ℝ) • c) = 1 := by
    rw [← hp_idem, hiddenMul_bilin_assoc h hc hcc p.mem p.mem he_mem,
      hiddenMul_unit_right h hc hcc p.mem, hp_norm]
  have hBpc : B p.val c = 1 / 2 := by rw [B.smul_right] at hBpe; linarith
  have hp2 : p.val * p.val = 0 := by
    have hbr := hsiang_mul_self_eq_hiddenMul h hc hcc p.mem
    rw [hp_idem, hBpe, hp_norm] at hbr; rw [hbr]; module
  have hcp : c * p.val = c - (1 / 2 : ℝ) • p.val := by
    have h0 := mul_c_of_mem_hidden h hc hcc p.mem; rw [hBpc] at h0; rw [h0]; module
  have hp_ne0 : p.val ≠ 0 := fun h0 ↦ by rw [h0, B.zero_left] at hp_norm; norm_num at hp_norm
  have hp_prim : CommJordan.IsPrimitiveIdempotent p := by
    refine ⟨hp_cent.1, fun h0 ↦ hp_ne0 (congrArg HiddenJordanAlg.val h0),
      fun a b ha hb hab hadd ↦ ?_⟩
    by_contra hne; push Not at hne
    have ha1 : a ≠ 1 := fun h1 ↦ hne.2 (by rw [← one_mul b, ← h1, hab])
    have hb1 : b ≠ 1 := fun h1 ↦ hne.1 (by rw [← mul_one a, ← h1, hab])
    have ha_ge : 1 ≤ B a.val a.val := by
      rcases HiddenJordanAlg.inner_self_eq_one_or_two_of_isIdempotentElem ha hne.1 ha1 with
        h1 | h2 <;> linarith
    have hb_ge : 1 ≤ B b.val b.val := by
      rcases HiddenJordanAlg.inner_self_eq_one_or_two_of_isIdempotentElem hb hne.2 hb1 with
        h1 | h2 <;> linarith
    have hBab : B a.val b.val = 0 := by
      change ⟪a, b⟫_ℝ = 0
      rw [← mul_one b, ← CommJordan.EuclideanJordanAlgebra.inner_mul_assoc a b 1, hab,
        inner_zero_left]
    have hsum_norm : B p.val p.val = B a.val a.val + B b.val b.val := by
      rw [← congrArg HiddenJordanAlg.val hadd, HiddenJordanAlg.add_val,
        B.add_left, B.add_right, B.add_right, hBab, hB.symm b.val a.val, hBab]; ring
    linarith
  have hhm_px : ∀ x ∈ H, hiddenMul B c p.val x = B x p.val • p.val := by
    intro x hx
    let xJ : HiddenJordanAlg h hc hcc := ⟨x, hx⟩
    have hx_half : CommJordan.peirceProjHalf ℝ p xJ = 0 :=
      (Submodule.mem_bot ℝ).mp (hp_cent.2 ▸ CommJordan.peirceProjHalf_mem_peirceHalf ℝ hp_cent.1 xJ)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (((CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span hp_prim.1 hp_prim.2.1).mp hp_prim) ▸
        CommJordan.peirceProjOne_mem_peirceOne ℝ hp_cent.1 xJ)
    have hpxJ : p * xJ = r • p := by
      conv_lhs => rw [CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ p xJ]
      rw [hx_half, add_zero, mul_add, ← hr, mul_smul_comm, hp_cent.1.eq,
        (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.peirceProjZero_mem_peirceZero ℝ
          hp_cent.1 xJ), add_zero]
    have hr_eq : r = B x p.val := by
      have h1 : ⟪p * xJ, p⟫_ℝ = ⟪xJ, p⟫_ℝ := by
        rw [mul_comm p xJ, CommJordan.EuclideanJordanAlgebra.inner_mul_assoc xJ p p, hp_cent.1.eq]
      rw [hpxJ, real_inner_smul_left] at h1
      change r * B p.val p.val = B x p.val at h1; rwa [hp_norm, mul_one] at h1
    simpa [hr_eq] using congrArg HiddenJordanAlg.val hpxJ
  obtain ⟨hdecomp, horth, hEm_sq, hA₁_mul, hA₀_sq, hA₀_Em⟩ :=
    sq_zero_eigenspace_decomp h hp2 hp_norm
  obtain ⟨hdim_pm, hdim_tot⟩ := sq_zero_finrank_eq h hp2 hp_norm
  have hmem0 : ∀ x : A, x ∈ A₀ ↔ p.val * x = 0 := fun x ↦ by simp [A₀]
  have hmemp : ∀ x : A, x ∈ Ep ↔ p.val * x = x := fun x ↦ by simp [Ep, sub_eq_zero]
  have hmemm : ∀ x : A, x ∈ Em ↔ p.val * x = -x := fun x ↦ by simp [Em, add_eq_zero_iff_eq_neg]
  have hp_mem0 : p.val ∈ A₀ := (hmem0 p.val).mpr hp2
  set q : A := (2 : ℝ) • c - p.val
  have hq_mem : q ∈ H := Submodule.sub_mem _ he_mem p.mem
  have hq_Ep : q ∈ Ep := by
    rw [hmemp]; simp only [q, mul_sub, mul_smul_comm, mul_comm p.val c, hcp, hp2]; module
  have hBpq : B p.val q = 0 := by simp [q, B.sub_right, hBpe, hp_norm]
  have hBqq : B q q = 2 := by
    simp only [q, B.sub_left, B.sub_right, B.smul_left, B.smul_right, hBcc, hBpc, hp_norm,
      hB.symm c p.val]; ring
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by rw [h0, B.zero_left] at hBqq; norm_num at hBqq
  let φ : H →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (B x.1 p.val, B x.1 q)
      map_add' := fun x y ↦ Prod.ext (B.add_left x.1 y.1 p.val) (B.add_left x.1 y.1 q)
      map_smul' := fun r x ↦ Prod.ext (B.smul_left r x.1 p.val) (B.smul_left r x.1 q) }
  have hφ_surj : Function.Surjective φ := fun ⟨a, b⟩ ↦
    ⟨⟨a • p.val + (b / 2) • q, H.add_mem (H.smul_mem _ p.mem) (H.smul_mem _ hq_mem)⟩,
      Prod.ext (by simp [φ, hp_norm, hB.symm q p.val, hBpq])
        (by simp [φ, hBpq, hBqq])⟩
  set K : Submodule ℝ A := (LinearMap.ker φ).map H.subtype
  have hK_le_H : K ≤ H := fun _ hx ↦ by obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx; exact y.2
  have hK_le_Em : K ≤ Em := by
    intro _ hx
    obtain ⟨⟨x, hxH⟩, hxker, rfl⟩ := Submodule.mem_map.mp hx
    have hBxp : B x p.val = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hxker)
    have hBxq : B x q = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hxker)
    have hBxc : B x c = 0 := by
      simp only [q, B.sub_right, B.smul_right, hBxp, sub_zero] at hBxq; linarith
    have hBpxc : B (p.val * x) c = 0 := by
      rw [hI.mul_left_comm p.val x c, mul_comm p.val c, hcp, B.sub_right, B.smul_right,
        hBxc, hBxp]; ring
    have h0 := hhm_px x hxH
    rw [hiddenMul_def, hBpc, hBxc, hBxp, hBpxc] at h0
    simp only [zero_smul, mul_zero, add_zero, sub_zero] at h0
    have h1 : p.val * x + x = 0 :=
      smul_right_injective A (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa [smul_add] using h0)
    exact (hmemm x).mpr (eq_neg_of_add_eq_zero_left h1)
  have hK_dim : Module.finrank ℝ K + 1 = peirceDimNegHalf c := by
    have hdim_ker : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ K :=
      ((LinearMap.ker φ).equivMapOfInjective H.subtype H.injective_subtype).finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_prod, Module.finrank_self,
      hdim_ker] at hrn
    have hH_dim : Module.finrank ℝ H = 1 + peirceDimNegHalf c := by
      rw [← (HiddenJordanAlg.toSubmoduleLinearEquiv (h := h) (hc := hc) (hcc := hcc)).finrank_eq]
      exact HiddenJordanAlg.finrank_eq
    omega
  obtain ⟨r₀, v₀, hv₀, hp_split⟩ := (mem_hidden_iff_exists h hc hcc p.val).mp p.mem
  have hr₀ : r₀ = 1 / 3 := by
    have h1 := congrArg (fun z ↦ B z c) hp_split
    simp only [B.add_left, B.smul_left, hBpc, hBcc,
      peirce_orthog_of_ne hI c (by norm_num) hv₀ hc1, add_zero] at h1; linarith
  have hp_eq_v₀ : p.val = (2 / 3 : ℝ) • c + v₀ := by rw [hp_split, hr₀]; module
  have hBv₀ : B v₀ v₀ = 2 / 3 := by
    have h1 := congrArg (fun z ↦ B z z) hp_eq_v₀
    simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hp_norm, hBcc,
      peirce_orthog_of_ne hI c (by norm_num) hc1 hv₀,
      peirce_orthog_of_ne hI c (by norm_num) hv₀ hc1] at h1; linarith
  have hpu_formula : ∀ u ∈ peirceEigenspace c (-1),
      p.val * u = (-2 / 3 : ℝ) • u + v₀ * u ∧ v₀ * u ∈ peirceEigenspace c (1 / 2) ∧
      B (p.val * u) (p.val * u) = 2 / 3 * B u u ∧ p.val * (p.val * u) = -(p.val * u) := by
    intro u hu
    have hcu : c * u = -u := by simpa using (mem_peirceEigenspace_iff c (-1) u).mp hu
    have hpu : p.val * u = (-2 / 3 : ℝ) • u + v₀ * u := by
      rw [hp_eq_v₀, add_mul, smul_mul_assoc, hcu]; module
    have hv₀u : v₀ * u ∈ peirceEigenspace c (1 / 2) :=
      mul_comm u v₀ ▸ mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf hEx hc hcc hu hv₀
    have hBv₀u : B (v₀ * u) (v₀ * u) = 2 / 9 * B u u := by
      rw [hI.2 v₀ u (v₀ * u), mul_comm v₀ u, mul_mul_of_mem_peirceNegOne_negHalf h hc hcc hu hv₀,
        B.smul_right, hBv₀]; ring
    have horth_u : B u (v₀ * u) = 0 := peirce_orthog_of_ne hI c (by norm_num) hu hv₀u
    have hBpu_u : B (p.val * u) u = -(2 / 3) * B u u := by
      rw [hpu, B.add_left, B.smul_left, hB.symm (v₀ * u) u, horth_u]; ring
    have hBpu_pu : B (p.val * u) (p.val * u) = 2 / 3 * B u u := by
      rw [hpu, B.add_left, B.add_right, B.add_right, B.smul_left, B.smul_right, B.smul_left,
        B.smul_right, horth_u, hB.symm (v₀ * u) u, horth_u, hBv₀u]; ring
    have hcube := mulLeft_cube_eq_of_sq_zero h hp2 hp_norm
    have hBppu_ppu : B (p.val * (p.val * u)) (p.val * (p.val * u)) = 2 / 3 * B u u := by
      rw [hI.mul_left_comm p.val (p.val * u), hcube, hBpu_pu]
    have hBppu_pu : B (p.val * (p.val * u)) (p.val * u) = -(2 / 3) * B u u := by
      rw [← hI.mul_left_comm p.val (p.val * (p.val * u)) u, hcube, hBpu_u]
    have hsum_norm : B (p.val * (p.val * u) + p.val * u) (p.val * (p.val * u) + p.val * u) = 0 := by
      rw [B.add_left, B.add_right, B.add_right, hBppu_ppu, hBpu_pu, hBppu_pu,
        hB.symm (p.val * u) (p.val * (p.val * u)), hBppu_pu]; ring
    exact ⟨hpu, hv₀u, hBpu_pu, eq_neg_of_add_eq_zero_left ((hB.self_eq_zero_iff _).mp hsum_norm)⟩
  let Ψ : peirceEigenspace c (-1) →ₗ[ℝ] A := (LinearMap.mulLeft ℝ p.val).comp (Submodule.subtype _)
  let Φ : peirceEigenspace c (-1) →ₗ[ℝ] A := Submodule.subtype _ + Ψ
  have hΦ_le_A₀ : LinearMap.range Φ ≤ A₀ := by
    rintro _ ⟨u, rfl⟩; rw [hmem0]; change p.val * (u.1 + p.val * u.1) = 0
    rw [mul_add, (hpu_formula u.1 u.2).2.2.2, add_neg_cancel]
  have hΨ_le_Em : LinearMap.range Ψ ≤ Em := by
    rintro _ ⟨u, rfl⟩; rw [hmemm]; exact (hpu_formula u.1 u.2).2.2.2
  have horth_H : ∀ x ∈ H, ∀ u ∈ peirceEigenspace c (-1), B x u = 0 ∧ B x (v₀ * u) = 0 := by
    intro x hx u hu
    obtain ⟨_, hv₀u, _, _⟩ := hpu_formula u hu
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨by simp [peirce_orthog_of_ne hI c (by norm_num) hx₁ hu,
        peirce_orthog_of_ne hI c (by norm_num) hx₂ hu],
      by simp [peirce_orthog_of_ne hI c (by norm_num) hx₁ hv₀u,
        peirce_orthog_of_ne hI c (by norm_num) hx₂ hv₀u]⟩
  have hΦ_orth_H : ∀ x ∈ H, ∀ y ∈ LinearMap.range Φ, B x y = 0 := by
    rintro x hx _ ⟨u, rfl⟩
    obtain ⟨hpu, _, _, _⟩ := hpu_formula u.1 u.2
    obtain ⟨h1, h2⟩ := horth_H x hx u.1 u.2
    have hy : Φ u = (1 / 3 : ℝ) • u.1 + v₀ * u.1 := by
      change u.1 + p.val * u.1 = _; rw [hpu]; module
    rw [hy, B.add_right, B.smul_right, h1, h2]; ring
  have hΨ_orth_H : ∀ x ∈ H, ∀ y ∈ LinearMap.range Ψ, B x y = 0 := by
    rintro x hx _ ⟨u, rfl⟩
    obtain ⟨h1, h2⟩ := horth_H x hx u.1 u.2
    change B x (p.val * u.1) = 0
    rw [(hpu_formula u.1 u.2).1, B.add_right, B.smul_right, h1, h2]; ring
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨hpu, hv₀u, _, _⟩ := hpu_formula u.1 u.2
    have h1 : (1 / 3 : ℝ) • u.1 + v₀ * u.1 = 0 := by
      have : u.1 + p.val * u.1 = 0 := hu; rw [hpu] at this; linear_combination (norm := module) this
    have hBu : B u.1 ((1 / 3 : ℝ) • u.1 + v₀ * u.1) = 0 := by rw [h1, B.zero_right]
    rw [B.add_right, B.smul_right, peirce_orthog_of_ne hI c (by norm_num) u.2 hv₀u, add_zero] at hBu
    exact Subtype.ext ((hB.self_eq_zero_iff u.1).mp
      ((mul_eq_zero.mp hBu).resolve_left (by norm_num)))
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have h2 := (hpu_formula u.1 u.2).2.2.1
    rw [show p.val * u.1 = 0 from hu, B.zero_left] at h2
    exact Subtype.ext ((hB.self_eq_zero_iff u.1).mp (by linarith))
  have hS₀_dim : Module.finrank ℝ ↥(Submodule.span ℝ {p.val} ⊔ LinearMap.range Φ) =
      1 + peirceDimNegOne c := by
    have hdisj : Disjoint (Submodule.span ℝ {p.val}) (LinearMap.range Φ) := by
      rw [Submodule.disjoint_def]; intro _ hx1 hx2
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx1
      exact (hB.self_eq_zero_iff _).mp (hΦ_orth_H _ (H.smul_mem a p.mem) _ hx2)
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {p.val})
      (LinearMap.range Φ)
    rwa [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hp_ne0,
      LinearMap.finrank_range_of_inj hΦ_inj] at hfr
  have hSm_dim : Module.finrank ℝ ↥(K ⊔ LinearMap.range Ψ) =
      Module.finrank ℝ K + peirceDimNegOne c := by
    have hdisj : Disjoint K (LinearMap.range Ψ) := by
      rw [Submodule.disjoint_def]; intro x hx1 hx2
      exact (hB.self_eq_zero_iff x).mp (hΨ_orth_H x (hK_le_H hx1) x hx2)
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.range Ψ)
    rwa [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hΨ_inj] at hfr
  have hS₀_le : Submodule.span ℝ {p.val} ⊔ LinearMap.range Φ ≤ A₀ :=
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem0)) hΦ_le_A₀
  have hSm_le : K ⊔ LinearMap.range Ψ ≤ Em := sup_le hK_le_Em hΨ_le_Em
  have hle_A₀ : 1 + peirceDimNegOne c ≤ Module.finrank ℝ A₀ :=
    hS₀_dim ▸ Submodule.finrank_mono hS₀_le
  have hle_Em : Module.finrank ℝ K + peirceDimNegOne c ≤ Module.finrank ℝ Em :=
    hSm_dim ▸ Submodule.finrank_mono hSm_le
  have hdim_pm' : Module.finrank ℝ Ep = Module.finrank ℝ Em := hdim_pm
  have hdim_tot' : Module.finrank ℝ A₀ + Module.finrank ℝ Ep + Module.finrank ℝ Em =
      Module.finrank ℝ A := hdim_tot
  have hA_peirce := finrank_add_one_eq_peirceDims hEx hc hcc
  have hA₀_eq : Submodule.span ℝ {p.val} ⊔ LinearMap.range Φ = A₀ :=
    Submodule.eq_of_le_of_finrank_eq hS₀_le (by omega)
  have hΦ_sq : ∀ u : peirceEigenspace c (-1), Φ u * Φ u = 0 := by
    intro u
    set x := Φ u; set w := p.val * u.1
    have hx_A₀ : x ∈ A₀ := hΦ_le_A₀ ⟨u, rfl⟩
    have hw_Em : w ∈ Em := hΨ_le_Em ⟨u, rfl⟩
    have hBpx : B p.val x = 0 := hΦ_orth_H p.val p.mem x ⟨u, rfl⟩
    have hrel : x * x - (2 : ℝ) • (x * w) = (-(2 / 3) * B u.1 u.1) • q := by
      have huu : u.1 * u.1 = (-(2 / 3) * B u.1 u.1) • p.val + (-(2 / 3) * B u.1 u.1) • q := by
        rw [mul_self_of_mem_peirceNegOne hEx hc hcc u.2]; dsimp only [q]; module
      have hww : w * w = (-(2 / 3) * B u.1 u.1) • p.val := by
        rw [hEm_sq w hw_Em, (hpu_formula u.1 u.2).2.2.1]; module
      have h1 : u.1 * u.1 = x * x - (2 : ℝ) • (x * w) + w * w := by
        conv_lhs => rw [show u.1 = x - w by change u.1 = (u.1 + p.val * u.1) - p.val * u.1; abel]
        simp only [sub_mul, mul_sub, mul_comm w x]; module
      linear_combination (norm := module) huu - h1 - hww
    obtain ⟨h0_xx, hp_xx, hm_xx, hsum_xx⟩ := hdecomp (x * x)
    obtain ⟨h0_xw, hp_xw, hm_xw, hsum_xw⟩ := hdecomp (x * w)
    have hxx_m : (1 / 2 : ℝ) • (p.val * (p.val * (x * x)) - p.val * (x * x)) = 0 := by
      have hzero : (-((2 : ℝ) • (x * w - p.val * (p.val * (x * w))))) +
          ((1 / 2 : ℝ) • (p.val * (p.val * (x * x)) + p.val * (x * x)) -
            (2 : ℝ) • ((1 / 2 : ℝ) • (p.val * (p.val * (x * w)) + p.val * (x * w))) -
            (-(2 / 3) * B u.1 u.1) • q) +
          ((1 / 2 : ℝ) • (p.val * (p.val * (x * x)) - p.val * (x * x))) = 0 := by
        rw [sub_eq_zero.mpr (hA₀_sq x hx_A₀).symm, zero_add] at hsum_xx
        rw [hA₀_Em x hx_A₀ hBpx w hw_Em, smul_zero, add_zero] at hsum_xw
        linear_combination (norm := module) hsum_xx - (2 : ℝ) • hsum_xw + hrel
      exact ((horth _ (A₀.neg_mem (A₀.smul_mem _ h0_xw))
        _ (Ep.sub_mem (Ep.sub_mem hp_xx (Ep.smul_mem _ hp_xw)) (Ep.smul_mem _ hq_Ep))
        _ hm_xx).2.2.2 hzero).2.2
    have hpxx : p.val * (x * x) = x * x := by
      have h1 := (smul_eq_zero.mp hxx_m).resolve_left (by norm_num)
      rw [hA₀_sq x hx_A₀] at h1; exact (sub_eq_zero.mp h1).symm
    have hQx := congrArg (fun z ↦ B z p.val) (hEx.linearized_quartic x)
    have hpx := (hmem0 x).mp hx_A₀
    have h1 : B (((x * x) * x) * x) p.val = 0 := by
      rw [hI.2 ((x * x) * x) x p.val, mul_comm x p.val, hpx, B.zero_right]
    have h2 : B ((x * x) * (x * x)) p.val = B (x * x) (x * x) := by
      rw [hI.2 (x * x) (x * x) p.val, mul_comm (x * x) p.val, hpxx]
    have h3 : B (x * x) p.val = 0 := by rw [hI.2 x x p.val, mul_comm x p.val, hpx, B.zero_right]
    simp only [B.add_left, B.smul_left, h1, h2, h3, hB.symm x p.val, hBpx,
      mul_zero, add_zero, zero_add] at hQx
    exact (hB.self_eq_zero_iff (x * x)).mp hQx
  have hA₀_mul_self : ∀ a ∈ A₀, a * a = 0 := by
    intro a ha; rw [← hA₀_eq] at ha
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz₁; obtain ⟨u, rfl⟩ := hz₂
    have hpΦ := (hmem0 (Φ u)).mp (hΦ_le_A₀ ⟨u, rfl⟩)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp2, hpΦ, mul_comm (Φ u) p.val,
      hΦ_sq u, smul_zero, add_zero]
  have hA₀_mul : ∀ a ∈ A₀, ∀ b ∈ A₀, a * b = 0 := fun a ha b hb ↦ by
    have h1 := hA₀_mul_self (a + b) (A₀.add_mem ha hb)
    simp only [add_mul, mul_add, mul_comm b a, hA₀_mul_self a ha, hA₀_mul_self b hb,
      zero_add, add_zero] at h1
    exact smul_right_injective A (by norm_num : (2 : ℝ) ≠ 0) (by simpa [two_smul] using h1)
  have hA₀_A₁_orth : ∀ a ∈ A₀, ∀ y ∈ A₁, B a y = 0 := fun a ha y hy ↦ by
    obtain ⟨yp, hyp, ym, hym, rfl⟩ := Submodule.mem_sup.mp hy
    rw [B.add_right, (horth a ha yp hyp 0 Em.zero_mem).1,
      (horth a ha 0 Ep.zero_mem ym hym).2.1, add_zero]
  have hA₁_pp : ∀ y ∈ A₁, p.val * (p.val * y) = y := fun y hy ↦ by
    obtain ⟨yp, hyp, ym, hym, rfl⟩ := Submodule.mem_sup.mp hy
    simp only [mul_add, (hmemp yp).mp hyp, (hmemm ym).mp hym, mul_neg, neg_neg]
  have hA₁_mul_p : ∀ y ∈ A₁, p.val * y ∈ A₁ := fun y hy ↦ by
    obtain ⟨yp, hyp, ym, hym, rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add, (hmemp yp).mp hyp, (hmemm ym).mp hym]
    exact Submodule.add_mem_sup hyp (Em.neg_mem hym)
  have hA₀_mul_A₁ : ∀ a ∈ A₀, ∀ y ∈ A₁, a * y ∈ A₁ := fun a ha y hy ↦ by
    obtain ⟨h0, hp', hm', hsum⟩ := hdecomp (a * y)
    set z₀ := a * y - p.val * (p.val * (a * y))
    have hz₀_0 : z₀ = 0 := (hB.self_eq_zero_iff z₀).mp (by
      calc B z₀ z₀ = B z₀ (a * y) := by
            rw [← hsum, B.add_right, B.add_right, (horth z₀ h0 _ hp' 0 Em.zero_mem).1,
              (horth z₀ h0 0 Ep.zero_mem _ hm').2.1, add_zero, add_zero]
        _ = B (a * z₀) y := (hI.mul_left_comm a z₀ y).symm
        _ = 0 := by rw [hA₀_mul a ha z₀ h0, B.zero_left])
    rw [← hsum, hz₀_0, zero_add]; exact Submodule.add_mem_sup hp' hm'
  have hquad_ortho : ∀ x ∈ A₀, B p.val x = 0 → ∀ y ∈ A₁,
      p.val * (x * y) = -(x * (p.val * y)) ∧ x * (x * y) = B x x • y := by
    intro x hx hBpx
    have hpoly : ∀ (y : A),
        (p.val * (p.val * (x * y)) + p.val * (x * (p.val * y)) + x * (p.val * (p.val * y)) -
            x * y = 0) ∧
        (p.val * (x * (x * y)) + x * (p.val * (x * y)) + x * (x * (p.val * y)) -
            B x x • (p.val * y) = 0) := fun y ↦ by
      have ht : ∀ t : ℝ,
          t • (p.val * (p.val * (x * y)) + p.val * (x * (p.val * y)) +
              x * (p.val * (p.val * y)) - x * y) +
          (t ^ 2) • (p.val * (x * (x * y)) + x * (p.val * (x * y)) +
              x * (x * (p.val * y)) - B x x • (p.val * y)) +
          (t ^ 3) • (x * (x * (x * y)) - B x x • (x * y)) = 0 := fun t ↦ by
        have hsq := hA₀_mul_self _ (A₀.add_mem hp_mem0 (A₀.smul_mem t hx))
        have hcub := sub_eq_zero.mpr (mulLeft_cube_eq_smul_of_sq_zero h hsq y)
        have hBpxt : B (p.val + t • x) (p.val + t • x) = 1 + t ^ 2 * B x x := by
          simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hp_norm, hBpx,
            hB.symm x p.val]; ring
        rw [hBpxt] at hcub; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at hcub
        linear_combination (norm := module) hcub - mulLeft_cube_eq_of_sq_zero h hp2 hp_norm y
      exact ⟨(poly3_coeffs_zero ht).1, (poly3_coeffs_zero ht).2.1⟩
    have hanti : ∀ y ∈ A₁, p.val * (x * y) = -(x * (p.val * y)) := fun y hy ↦ by
      have h1 := (hpoly y).1
      rw [hA₁_pp (x * y) (hA₀_mul_A₁ x hx y hy), hA₁_pp y hy] at h1
      have h3 := congrArg (p.val * ·)
        (show p.val * (x * (p.val * y)) = -(x * y) by linear_combination (norm := module) h1)
      rw [hA₁_pp (x * (p.val * y)) (hA₀_mul_A₁ x hx (p.val * y) (hA₁_mul_p y hy)), mul_neg] at h3
      exact neg_eq_iff_eq_neg.mp h3.symm
    intro y hy; refine ⟨hanti y hy, ?_⟩
    have h2 := (hpoly (p.val * y)).2
    have hpy := hA₁_mul_p y hy; have hxpy := hA₀_mul_A₁ x hx (p.val * y) hpy
    rw [hA₁_pp y hy, hanti (x * (p.val * y)) hxpy, hanti (p.val * y) hpy, hA₁_pp y hy,
      mul_neg, neg_neg] at h2
    linear_combination (norm := module) h2
  have hquad_A₀ : ∀ a ∈ A₀, ∀ y ∈ A₁, a * (a * y) = B a a • y := fun a ha y hy ↦ by
    set r := B a p.val; set x := a - r • p.val
    have hBpx : B p.val x = 0 := by
      simp only [x, B.sub_right, B.smul_right, hp_norm, hB.symm p.val a, r]; ring
    have ha_eq : a = r • p.val + x := by simp [x]
    have hBaa : B a a = r ^ 2 + B x x := by
      conv_lhs => rw [ha_eq]
      simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hp_norm, hBpx,
        hB.symm x p.val]; ring
    obtain ⟨hanti, hxx⟩ := hquad_ortho x (A₀.sub_mem ha (A₀.smul_mem r hp_mem0)) hBpx y hy
    conv_lhs => rw [ha_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hA₁_pp y hy, hanti, hxx, hBaa]
    module
  refine ⟨fun hbot ↦ hp_ne0 ((Submodule.mem_bot ℝ).mp (hbot ▸ hp_mem0)),
    fun hbot ↦ hq_ne0 ((Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.mem_sup_left hq_Ep)),
    hA₀_A₁_orth, ?_, hA₀_mul, hA₁_mul, hquad_A₀, fun _ x _ ↦ hEx.trace_eq_zero x⟩
  rw [eq_top_iff]; intro x _; obtain ⟨h0, hp', hm', hsum⟩ := hdecomp x
  rw [← hsum, add_assoc]
  exact Submodule.add_mem_sup h0 (Submodule.add_mem_sup hp' hm')

/-- Corollary of `isPolarDecomposition_of_central_rankOne`: existence of a central rank-1
idempotent in `HiddenJordanAlg h hc hcc` forces `(A, B)` to be a polar algebra. -/
theorem isPolarAlg_of_central_rankOne [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {h : IsNormalizedRadialHsiang B}
    {c : A} {hc : c ≠ 0} {hcc : c * c = c}
    {p : HiddenJordanAlg h hc hcc}
    (hp_cent : CommJordan.IsCentralIdempotent p) (hp_norm : B p.val p.val = 1) :
    IsPolarAlg B := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  exact ⟨hB, hI, _, _, isPolarDecomposition_of_central_rankOne hp_cent hp_norm⟩

end CentralRankOneToPolar

section HiddenJordanEquiv

/-- **Hidden Jordan simplicity versus exceptionality**: for a finite-dimensional normalized radial
Hsiang algebra `(A, B)` with nonzero idempotent `c`, the hidden Euclidean Jordan algebra
`HiddenJordanAlg h hc hcc` is simple if and only if `(A, B)` is an exceptional Hsiang algebra. -/
theorem isSimple_hiddenJordan_iff_isExceptional.{u}
    {A : Type u} [NonUnitalNonAssocCommRing A] [Module ℝ A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc hcc) ↔
      IsExceptionalHsiangAlg B := by
  constructor
  · intro hS
    refine ⟨h, ⟨c, c, by rwa [hcc]⟩, fun hIso ↦ ?_⟩
    obtain ⟨hB, hI, A₀, A₁, hPD⟩ := h.isPolarAlg_iff_isAlgebraIsoToPolar.mpr hIso
    obtain ⟨c₀, hc₀, c₁, hc₁, hsum⟩ := hPD.exists_add_mem c
    obtain ⟨hp_mem, hp_ne0, hp_ne2c, hp_idem, hhm_px, hhm_char⟩ :=
      hPD.hiddenMul_central_idempotent hB hI hc hcc hc₀ hc₁ hsum
    let pJ : HiddenJordanAlg h hc hcc := ⟨(2 : ℝ) • c₀, hp_mem⟩
    have hpJ_cent : CommJordan.IsCentralIdempotent pJ :=
      CommJordan.isCentralIdempotent_of_mul_mul_eq (HiddenJordanAlg.ext hp_idem) fun x y ↦ by
        apply HiddenJordanAlg.ext
        change hiddenMul B c ((2 : ℝ) • c₀) (hiddenMul B c x.val y.val) =
          hiddenMul B c (hiddenMul B c ((2 : ℝ) • c₀) x.val) y.val
        rw [hhm_px _ (hiddenMul_mem_hidden h hc hcc x.mem y.mem),
          hhm_char x.val x.mem y.val y.mem, hhm_px x.val x.mem, hiddenMul_smul_left,
          hhm_px y.val y.mem]
        simp only [smul_smul, mul_assoc]
    rcases hS.2 pJ hpJ_cent with h0 | h1
    · exact hp_ne0 (congrArg HiddenJordanAlg.val h0)
    · exact hp_ne2c (congrArg HiddenJordanAlg.val h1)
  · intro hExc
    refine ⟨inferInstance, fun z hz ↦ ?_⟩
    by_contra hne; push Not at hne
    have hnotPolar : ¬ IsPolarAlg B := mt h.isPolarAlg_iff_isAlgebraIsoToPolar.mp hExc.2.2
    rcases HiddenJordanAlg.inner_self_eq_one_or_two_of_isIdempotentElem hz.1 hne.1 hne.2 with
      h1 | h2
    · exact hnotPolar (isPolarAlg_of_central_rankOne hz h1)
    · have h1z_norm : B (1 - z).val (1 - z).val = 1 := by
        change ⟪1 - z, 1 - z⟫_ℝ = 1
        have h1z_inner : ⟪(1 : HiddenJordanAlg h hc hcc), z⟫_ℝ = 2 := by
          rw [← hz.1.eq, ← CommJordan.EuclideanJordanAlgebra.inner_mul_assoc 1 z z, one_mul]
          exact h2
        rw [inner_sub_left, inner_sub_right, inner_sub_right, HiddenJordanAlg.inner_one_one,
          real_inner_comm 1 z, h1z_inner]
        change 3 - 2 - (2 - B z.val z.val) = 1; linarith
      exact hnotPolar (isPolarAlg_of_central_rankOne hz.one_sub h1z_norm)

end HiddenJordanEquiv
end HiddenJordanSimplicity
end HsiangAlgebra
