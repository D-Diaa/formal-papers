/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.SpectralLandau

import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Sobolev Regularity, Smooth Algebra Closure, and Iterated Laplacian Binomial Expansion

Sobolev regularity `sobolevMem`, diagonal powers `absDiracPowApply`, canonical bounded derivations
`smoothDerivIter`, smoothness of `E.grading` and `InSmoothCMAlgebra`, and the exact binomial
expansion of `S.nablaIter k (B.toPMap ⊤)`.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
namespace ConnesMoscovici

/-! ### 4. Sobolev Spaces, Smoothness Algebra, and Iterated Laplacian Binomial Formula -/

section SobolevBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sobolev regularity `x ∈ H^m(D)` in an eigenbasis `(b, lam)` of `S.dirac`. -/
def sobolevMem {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ) (x : H) : Prop :=
  Summable (fun k ↦ (|lam k| ^ m * ‖⟪b k, x⟫_ℂ‖) ^ 2)

theorem sobolevMem_iff {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ) (x : H) :
    sobolevMem b lam m x ↔ Summable (fun k ↦ (|lam k| ^ m * ‖⟪b k, x⟫_ℂ‖) ^ 2) :=
  Iff.rfl

theorem sobolevMem_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (x : H) :
    sobolevMem b lam 0 x := by
  simpa [sobolevMem] using b.summable_norm_sq_inner x

theorem sobolevMem_mono {κ : Type*} {b : HilbertBasis κ ℂ H} {lam : κ → ℝ}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {x : H} (hx : sobolevMem b lam m₂ x) :
    sobolevMem b lam m₁ x := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((b.summable_norm_sq_inner x).add hx)
  by_cases h1 : |lam k| ≤ 1
  · have hp : |lam k| ^ m₁ ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    have hsq : (|lam k| ^ m₁ * ‖⟪b k, x⟫_ℂ‖) ^ 2 ≤ ‖⟪b k, x⟫_ℂ‖ ^ 2 := by
      rw [mul_pow]
      nlinarith [pow_le_one₀ (n := 2) (pow_nonneg (abs_nonneg _) m₁) hp, sq_nonneg ‖⟪b k, x⟫_ℂ‖]
    linarith [sq_nonneg (|lam k| ^ m₂ * ‖⟪b k, x⟫_ℂ‖)]
  · have h1' : 1 < |lam k| := lt_of_not_ge h1
    have hp : |lam k| ^ m₁ ≤ |lam k| ^ m₂ := pow_le_pow_right₀ h1'.le hle
    have hsq : (|lam k| ^ m₁ * ‖⟪b k, x⟫_ℂ‖) ^ 2 ≤ (|lam k| ^ m₂ * ‖⟪b k, x⟫_ℂ‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) 2
    linarith [sq_nonneg ‖⟪b k, x⟫_ℂ‖]

theorem sobolevMem_add {κ : Type*} {b : HilbertBasis κ ℂ H} {lam : κ → ℝ} {m : ℕ}
    {x y : H} (hx : sobolevMem b lam m x) (hy : sobolevMem b lam m y) :
    sobolevMem b lam m (x + y) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((hx.add hy).mul_left 2)
  rw [inner_add_right]
  have htri := norm_add_le ⟪b k, x⟫_ℂ ⟪b k, y⟫_ℂ
  have h1 : |lam k| ^ m * ‖⟪b k, x⟫_ℂ + ⟪b k, y⟫_ℂ‖ ≤
      |lam k| ^ m * ‖⟪b k, x⟫_ℂ‖ + |lam k| ^ m * ‖⟪b k, y⟫_ℂ‖ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (by positivity)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [sq_nonneg (|lam k| ^ m * ‖⟪b k, x⟫_ℂ‖ - |lam k| ^ m * ‖⟪b k, y⟫_ℂ‖)]

theorem sobolevMem_smul {κ : Type*} {b : HilbertBasis κ ℂ H} {lam : κ → ℝ} {m : ℕ}
    (c : ℂ) {x : H} (hx : sobolevMem b lam m x) :
    sobolevMem b lam m (c • x) := by
  refine (hx.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
  rw [inner_smul_right, norm_mul]; ring

theorem sobolevMem_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ) (k : κ) :
    sobolevMem b lam m (b k) := by
  classical
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  have hjk : j ≠ k := Finset.notMem_singleton.mp hj
  simp [b.orthonormal.inner_eq_zero hjk]

private lemma pmap_eq_apply {T₁ T₂ : H →ₗ.[ℂ] H} (hT : T₁ = T₂)
    {x : T₁.domain} {y : T₂.domain} (hxy : (x : H) = (y : H)) : T₁ x = T₂ y := by
  subst hT; congr 1; exact Subtype.ext hxy

/-- Diagonal application of `|D|^m` on `sobolevMem b lam m x`. -/
def absDiracPowApply {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ)
    (x : H) (hx : sobolevMem b lam m x) : H :=
  b.repr.symm ⟨fun k ↦ ((|lam k| ^ m : ℝ) : ℂ) * ⟪b k, x⟫_ℂ, by
    refine _root_.memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
    exact hx⟩

@[simp] theorem inner_basis_absDiracPowApply {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) (x : H) (hx : sobolevMem b lam m x) (k : κ) :
    ⟪b k, absDiracPowApply b lam m x hx⟫_ℂ = ((|lam k| ^ m : ℝ) : ℂ) * ⟪b k, x⟫_ℂ := by
  rw [absDiracPowApply, ← b.repr_apply_apply, b.repr.apply_symm_apply]

theorem absDiracPowApply_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (x : H) (hx : sobolevMem b lam 0 x) : absDiracPowApply b lam 0 x hx = x :=
  b.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_absDiracPowApply]; simp

theorem absDiracPowApply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) (k : κ) (hx : sobolevMem b lam m (b k)) :
    absDiracPowApply b lam m (b k) hx = ((|lam k| ^ m : ℝ) : ℂ) • b k := by
  refine b.repr.injective <| lp.ext <| funext fun j ↦ ?_
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_absDiracPowApply, inner_smul_right]
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [b.orthonormal.inner_eq_zero hjk]

theorem sobolevMem_absDiracPowApply {κ : Type*} {b : HilbertBasis κ ℂ H} {lam : κ → ℝ}
    {m₁ m₂ : ℕ} {x : H} (hx : sobolevMem b lam (m₁ + m₂) x) :
    sobolevMem b lam m₁
      (absDiracPowApply b lam m₂ x (sobolevMem_mono (Nat.le_add_left _ _) hx)) := by
  refine hx.congr fun k ↦ ?_
  rw [inner_basis_absDiracPowApply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m₂), ← mul_assoc, ← pow_add]

theorem absDiracPowApply_add {κ : Type*} {b : HilbertBasis κ ℂ H} {lam : κ → ℝ}
    {m₁ m₂ : ℕ} {x : H} (hx : sobolevMem b lam (m₁ + m₂) x) :
    absDiracPowApply b lam m₁
        (absDiracPowApply b lam m₂ x (sobolevMem_mono (Nat.le_add_left _ _) hx))
        (sobolevMem_absDiracPowApply hx) =
      absDiracPowApply b lam (m₁ + m₂) x hx := by
  refine b.repr.injective <| lp.ext <| funext fun k ↦ ?_
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_absDiracPowApply,
    inner_basis_absDiracPowApply, inner_basis_absDiracPowApply, ← mul_assoc,
    ← Complex.ofReal_mul, ← pow_add]

end SobolevBasic

section SobolevAndNabla

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Characterization of `S.dirac.domain` via `sobolevMem b lam 1`. -/
theorem mem_dirac_domain_iff_sobolevMem_one {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (x : H) : x ∈ S.dirac.domain ↔ sobolevMem b lam 1 x := by
  constructor
  · intro hx
    have hcoeff : ∀ k : κ, ⟪b k, S.dirac ⟨x, hx⟩⟫_ℂ = (lam k : ℂ) * ⟪b k, x⟫_ℂ := by
      intro k
      obtain ⟨hkd, hke⟩ := heig k
      rw [← S.isSelfAdjoint_dirac.isFormalAdjoint ⟨b k, hkd⟩ ⟨x, hx⟩, hke,
        inner_smul_left, Complex.conj_ofReal]
    refine (b.summable_norm_sq_inner (S.dirac ⟨x, hx⟩)).congr fun k ↦ ?_
    rw [hcoeff k, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]
  · intro hx
    let y : H := b.repr.symm ⟨fun k ↦ (lam k : ℂ) * ⟪b k, x⟫_ℂ, by
      refine _root_.memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      simpa [sobolevMem] using hx⟩
    have hyk : ∀ k : κ, ⟪b k, y⟫_ℂ = (lam k : ℂ) * ⟪b k, x⟫_ℂ := fun k ↦ by
      rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
    have hadj : x ∈ S.dirac.adjoint.domain := by
      refine LinearPMap.mem_adjoint_domain_of_exists x ⟨y, fun u ↦ ?_⟩
      rw [← inner_conj_symm y (u : H), ← inner_conj_symm x (S.dirac u)]
      congr 1
      have h1 := (b.hasSum_inner_mul_inner (S.dirac u) x).tsum_eq.symm
      have h2 := (b.hasSum_inner_mul_inner (u : H) y).tsum_eq.symm
      rw [h1, h2]
      refine tsum_congr fun k ↦ ?_
      obtain ⟨hkd, hke⟩ := heig k
      have hDu : ⟪S.dirac u, b k⟫_ℂ = (lam k : ℂ) * ⟪(u : H), b k⟫_ℂ := by
        rw [S.isSelfAdjoint_dirac.isFormalAdjoint u ⟨b k, hkd⟩, hke, inner_smul_right]
      rw [hDu, hyk k]; ring
    rwa [LinearPMap.isSelfAdjoint_def.mp S.isSelfAdjoint_dirac] at hadj

/-- Characterization of `S.absDirac.domain` via `sobolevMem b lam 1`. -/
theorem mem_absDirac_domain_iff_sobolevMem_one {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (x : H) : x ∈ (PaperLib.SpectralTriple.absDirac S).domain ↔ sobolevMem b lam 1 x :=
  mem_dirac_domain_iff_sobolevMem_one S b lam heig x

/-- Action of `S.dirac` and `S.absDirac` in eigenbasis coordinates. -/
theorem inner_basis_dirac {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (x : S.dirac.domain) (k : κ) :
    ⟪b k, S.dirac x⟫_ℂ = (lam k : ℂ) * ⟪b k, (x : H)⟫_ℂ := by
  obtain ⟨hkd, hke⟩ := heig k
  rw [← S.isSelfAdjoint_dirac.isFormalAdjoint ⟨b k, hkd⟩ x, hke,
    inner_smul_left, Complex.conj_ofReal]

theorem absDirac_eq_absDiracPowApply_one {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (x : (PaperLib.SpectralTriple.absDirac S).domain) :
    PaperLib.SpectralTriple.absDirac S x = absDiracPowApply b lam 1 (x : H)
      ((mem_absDirac_domain_iff_sobolevMem_one S b lam heig x).mp x.2) := by
  rcases x with ⟨x, hx⟩
  refine b.repr.injective <| lp.ext <| funext fun k ↦ ?_
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_absDiracPowApply, pow_one]
  obtain ⟨hkd, hke⟩ := heig k
  have h1sub_sa :
      (CFC.sqrt (1 - S.resolventWeight)).adjoint = CFC.sqrt (1 - S.resolventWeight) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hQ_sa : (PaperLib.SpectralTriple.invSqrtOneAddSq S).adjoint =
      PaperLib.SpectralTriple.invSqrtOneAddSq S := by
    rw [PaperLib.SpectralTriple.invSqrtOneAddSq_def, ← ContinuousLinearMap.star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hF_sa : (PaperLib.SpectralTriple.boundedTransform S).adjoint =
      PaperLib.SpectralTriple.boundedTransform S := by
    refine ContinuousLinearMap.ext fun u ↦ b.repr.injective <| lp.ext <| funext fun j ↦ ?_
    rw [b.repr_apply_apply, b.repr_apply_apply, adjoint_inner_right]
    obtain ⟨hjd, hje⟩ := heig j
    rw [boundedTransform_apply_eigenvector S (b.orthonormal.1 j) hjd hje,
      inner_smul_left, Complex.conj_ofReal]
    have hu_eq : ⟪b j, PaperLib.SpectralTriple.boundedTransform S u⟫_ℂ =
        ((lam j * Real.sqrt (1 + lam j ^ 2)⁻¹ : ℝ) : ℂ) * ⟪b j, u⟫_ℂ := by
      have hcont : Continuous fun v : H ↦
          ⟪b j, PaperLib.SpectralTriple.boundedTransform S v⟫_ℂ -
            ((lam j * Real.sqrt (1 + lam j ^ 2)⁻¹ : ℝ) : ℂ) * ⟪b j, v⟫_ℂ :=
        ((innerSL ℂ (b j)).continuous.comp
          (PaperLib.SpectralTriple.boundedTransform S).continuous).sub
          (continuous_const.mul (innerSL ℂ (b j)).continuous)
      have h0 : ∀ v : H, v ∈ (S.dirac.domain : Set H) →
          ⟪b j, PaperLib.SpectralTriple.boundedTransform S v⟫_ℂ -
            ((lam j * Real.sqrt (1 + lam j ^ 2)⁻¹ : ℝ) : ℂ) * ⟪b j, v⟫_ℂ = 0 := by
        intro v hv
        rw [PaperLib.SpectralTriple.boundedTransform_apply_domain S ⟨v, hv⟩, ← adjoint_inner_left,
          hQ_sa, invSqrtOneAddSq_apply_eigenvector S (b.orthonormal.1 j) hjd hje, inner_smul_left,
          Complex.conj_ofReal, inner_basis_dirac S b lam heig ⟨v, hv⟩ j]
        push_cast; ring
      exact sub_eq_zero.mp
        ((isClosed_eq hcont continuous_const).closure_subset_iff.mpr h0 (S.dense_domain u))
    exact hu_eq.symm
  have hAbs_app : PaperLib.SpectralTriple.absDirac S ⟨x, hx⟩ =
      CFC.sqrt (1 - S.resolventWeight)
        (PaperLib.SpectralTriple.invSqrtOneAddSq S x +
          PaperLib.SpectralTriple.boundedTransform S (S.dirac ⟨x, hx⟩)) :=
    PaperLib.SpectralTriple.absDirac_apply S ⟨x, hx⟩
  rw [hAbs_app, ← adjoint_inner_left, h1sub_sa]
  have h1sub_pos : 0 ≤ (1 : H →L[ℂ] H) - S.resolventWeight := by
    rw [sub_nonneg]
    have hRI : ‖S.dirac.resolvent I‖ ≤ 1 := by
      simpa using S.isSelfAdjoint_dirac.norm_resolvent_le (z := I) (by simp)
    have hnorm : ‖S.resolventWeight‖ ≤ 1 := by
      rw [SpectralTriple.resolventWeight_def, S.isSelfAdjoint_dirac.invOneAddSq_eq_adjoint_comp]
      calc ‖(S.dirac.resolvent I).adjoint ∘L S.dirac.resolvent I‖
          ≤ ‖(S.dirac.resolvent I).adjoint‖ * ‖S.dirac.resolvent I‖ := opNorm_comp_le _ _
        _ = ‖S.dirac.resolvent I‖ * ‖S.dirac.resolvent I‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * 1 := mul_le_mul hRI hRI (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      S.isPositive_resolventWeight).isSelfAdjoint.le_algebraMap_norm_self.trans
      (by
        rw [Algebra.algebraMap_eq_smul_one]
        simpa using smul_le_smul_of_nonneg_right hnorm (zero_le_one : (0 : H →L[ℂ] H) ≤ 1))
  have heig1 : ((1 : H →L[ℂ] H) - S.resolventWeight) (b k) =
      ((1 - (1 + lam k ^ 2)⁻¹ : ℝ) : ℂ) • b k := by
    rw [sub_apply, one_apply_eq_self, resolventWeight_apply_eigenvector S hkd hke,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hnn : 0 ≤ 1 - (1 + lam k ^ 2)⁻¹ := by
    rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (lam k)])
  rw [cfc_sqrt_apply_of_apply_eq_smul h1sub_pos (b.orthonormal.1 k) hnn heig1,
    inner_smul_left, Complex.conj_ofReal, inner_add_right,
    ← adjoint_inner_left, hQ_sa, invSqrtOneAddSq_apply_eigenvector S (b.orthonormal.1 k) hkd hke,
    inner_smul_left, Complex.conj_ofReal,
    ← adjoint_inner_left, hF_sa, boundedTransform_apply_eigenvector S (b.orthonormal.1 k) hkd hke,
    inner_smul_left, Complex.conj_ofReal, inner_basis_dirac S b lam heig ⟨x, hx⟩ k]
  have hpos : 0 < 1 + lam k ^ 2 := by positivity
  have hsub_eq : 1 - (1 + lam k ^ 2)⁻¹ = lam k ^ 2 * (1 + lam k ^ 2)⁻¹ := by
    field_simp [hpos.ne']; ring
  rw [hsub_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hsq : (Real.sqrt (1 + lam k ^ 2)⁻¹ : ℂ) * (Real.sqrt (1 + lam k ^ 2)⁻¹ : ℂ) =
      ((1 + lam k ^ 2)⁻¹ : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (by positivity)
  push_cast
  calc ((|lam k| : ℝ) : ℂ) * (Real.sqrt (1 + lam k ^ 2)⁻¹ : ℂ) *
        ((Real.sqrt (1 + lam k ^ 2)⁻¹ : ℂ) * ⟪b k, (x : H)⟫_ℂ +
          (lam k : ℂ) * (Real.sqrt (1 + lam k ^ 2)⁻¹ : ℂ) * ((lam k : ℂ) * ⟪b k, (x : H)⟫_ℂ))
      = ((|lam k| : ℝ) : ℂ) * ((1 + (lam k : ℂ) ^ 2) *
          ((Real.sqrt (1 + lam k ^ 2)⁻¹ : ℂ) * (Real.sqrt (1 + lam k ^ 2)⁻¹ : ℂ))) *
          ⟪b k, (x : H)⟫_ℂ := by ring
    _ = ((|lam k| : ℝ) : ℂ) * ((1 + (lam k : ℂ) ^ 2) * ((1 + lam k ^ 2)⁻¹ : ℂ)) *
          ⟪b k, (x : H)⟫_ℂ := by rw [hsq]
    _ = ((|lam k| : ℝ) : ℂ) * ⟪b k, (x : H)⟫_ℂ := by
          have : (1 + (lam k : ℂ) ^ 2) * ((1 + lam k ^ 2)⁻¹ : ℂ) = 1 := by
            norm_cast; exact mul_inv_cancel₀ hpos.ne'
          rw [this, mul_one]

/-- Characterization of `S.laplacian.domain` via `sobolevMem b lam 2`. -/
theorem mem_laplacian_domain_iff_sobolevMem_two {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (x : H) : x ∈ (PaperLib.SpectralTriple.laplacian S).domain ↔ sobolevMem b lam 2 x := by
  rw [PaperLib.SpectralTriple.laplacian_def, LinearPMap.mem_adjointComp_domain,
    LinearPMap.isSelfAdjoint_def.mp S.isSelfAdjoint_dirac]
  constructor
  · rintro ⟨hx, hDx⟩
    have h1 := (mem_dirac_domain_iff_sobolevMem_one S b lam heig _).mp hDx
    refine h1.congr fun k ↦ ?_
    rw [inner_basis_dirac S b lam heig ⟨x, hx⟩ k, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  · intro hx2
    have hx1 : sobolevMem b lam 1 x := sobolevMem_mono (by norm_num : 1 ≤ 2) hx2
    have hx : x ∈ S.dirac.domain :=
      (mem_dirac_domain_iff_sobolevMem_one S b lam heig x).mpr hx1
    refine ⟨hx, (mem_dirac_domain_iff_sobolevMem_one S b lam heig _).mpr ?_⟩
    refine hx2.congr fun k ↦ ?_
    rw [inner_basis_dirac S b lam heig ⟨x, hx⟩ k, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring

/-- `S.laplacian` equals `absDiracPowApply b lam 2` on `S.laplacian.domain`. -/
theorem laplacian_eq_absDiracPowApply_two {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (x : (PaperLib.SpectralTriple.laplacian S).domain) :
    PaperLib.SpectralTriple.laplacian S x = absDiracPowApply b lam 2 (x : H)
      ((mem_laplacian_domain_iff_sobolevMem_two S b lam heig x).mp x.2) := by
  refine b.repr.injective <| lp.ext <| funext fun k ↦ ?_
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_absDiracPowApply, sq_abs]
  obtain ⟨hkd, hke⟩ := heig k
  obtain ⟨hkl, hkle⟩ := laplacian_apply_eigenvector S hkd hke
  have hsym : (PaperLib.SpectralTriple.laplacian S).IsFormalAdjoint
      (PaperLib.SpectralTriple.laplacian S) := by
    rw [PaperLib.SpectralTriple.laplacian_def]
    exact (LinearPMap.isSelfAdjoint_adjointComp S.dirac
      (LinearPMap.isClosed_of_mem_resolventSet S.isSelfAdjoint_dirac.I_mem_resolventSet)
      S.dense_domain).isFormalAdjoint
  rw [← hsym ⟨b k, hkl⟩ x, hkle, inner_smul_left, Complex.conj_ofReal]

/-- Canonical `k`-th bounded derivation `δ_{|D|}^k(B)` of a smooth operator `B`. -/
def smoothDerivIter (S : SpectralTriple A H) (B : H →L[ℂ] H) (k : ℕ) : H →L[ℂ] H := by
  classical
  exact if h : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B then
    ((isSmoothFor_iff _ _).mp h).choose k
  else 0

omit [CompleteSpace H] in
/-- Uniqueness of the `IsSmoothFor` sequence when the operator domain is dense. -/
theorem isSmoothFor_seq_unique {L : H →ₗ.[ℂ] H} (hd : Dense (L.domain : Set H))
    {T : H →L[ℂ] H} {s₁ s₂ : ℕ → H →L[ℂ] H}
    (h10 : s₁ 0 = T) (h20 : s₂ 0 = T)
    (h1 : ∀ k, ∃ h : L.IsOperatorLipschitz (s₁ k),
      ∀ x : L.domain, L ⟨s₁ k x, h.map_mem_domain x⟩ - s₁ k (L x) = s₁ (k + 1) x)
    (h2 : ∀ k, ∃ h : L.IsOperatorLipschitz (s₂ k),
      ∀ x : L.domain, L ⟨s₂ k x, h.map_mem_domain x⟩ - s₂ k (L x) = s₂ (k + 1) x) :
    ∀ k, s₁ k = s₂ k := by
  intro k
  induction k with
  | zero => rw [h10, h20]
  | succ k ih =>
      obtain ⟨hl1, hc1⟩ := h1 k
      obtain ⟨hl2, hc2⟩ := h2 k
      refine ContinuousLinearMap.ext fun y ↦ ?_
      refine (isClosed_eq (s₁ (k + 1)).continuous (s₂ (k + 1)).continuous).closure_subset_iff.mpr
        (fun x hx ↦ ?_) (hd y)
      change s₁ (k + 1) x = s₂ (k + 1) x
      have h1x := hc1 ⟨x, hx⟩
      have h2x := hc2 ⟨x, hx⟩
      rw [← h1x, ← h2x]
      have harg : (⟨s₁ k x, hl1.map_mem_domain ⟨x, hx⟩⟩ : L.domain) =
          ⟨s₂ k x, hl2.map_mem_domain ⟨x, hx⟩⟩ :=
        Subtype.ext (congrFun (congrArg DFunLike.coe ih) x)
      rw [harg, ih]

theorem smoothDerivIter_zero (S : SpectralTriple A H) {B : H →L[ℂ] H}
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) : smoothDerivIter S B 0 = B := by
  classical
  simp only [smoothDerivIter, dite_eq_left hB]
  exact ((isSmoothFor_iff _ _).mp hB).choose_spec.1

theorem smoothDerivIter_isOperatorLipschitz (S : SpectralTriple A H) {B : H →L[ℂ] H}
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (k : ℕ) :
    (PaperLib.SpectralTriple.absDirac S).IsOperatorLipschitz (smoothDerivIter S B k) := by
  classical
  simp only [smoothDerivIter, dite_eq_left hB]
  exact (((isSmoothFor_iff _ _).mp hB).choose_spec.2 k).choose

theorem smoothDerivIter_commutator (S : SpectralTriple A H) {B : H →L[ℂ] H}
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (k : ℕ)
    (x : (PaperLib.SpectralTriple.absDirac S).domain) :
    PaperLib.SpectralTriple.absDirac S ⟨smoothDerivIter S B k x,
        (smoothDerivIter_isOperatorLipschitz S hB k).map_mem_domain x⟩ -
      smoothDerivIter S B k (PaperLib.SpectralTriple.absDirac S x) =
        smoothDerivIter S B (k + 1) x := by
  classical
  simp only [smoothDerivIter, dite_eq_left hB]
  exact (((isSmoothFor_iff _ _).mp hB).choose_spec.2 k).choose_spec x

theorem isSmoothFor_smoothDerivIter (S : SpectralTriple A H) {B : H →L[ℂ] H}
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (m : ℕ) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (smoothDerivIter S B m) :=
  (isSmoothFor_iff _ _).mpr ⟨fun k ↦ smoothDerivIter S B (m + k), by simp, fun k ↦
    ⟨smoothDerivIter_isOperatorLipschitz S hB (m + k), fun x ↦ by
      simpa [Nat.add_assoc] using smoothDerivIter_commutator S hB (m + k) x⟩⟩

theorem smoothDerivIter_smoothDerivIter (S : SpectralTriple A H) {B : H →L[ℂ] H}
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (m k : ℕ) :
    smoothDerivIter S (smoothDerivIter S B m) k = smoothDerivIter S B (m + k) :=
  isSmoothFor_seq_unique (L := PaperLib.SpectralTriple.absDirac S) S.dense_domain
    (smoothDerivIter_zero S (isSmoothFor_smoothDerivIter S hB m)) (by simp)
    (fun j ↦ ⟨smoothDerivIter_isOperatorLipschitz S (isSmoothFor_smoothDerivIter S hB m) j,
      smoothDerivIter_commutator S (isSmoothFor_smoothDerivIter S hB m) j⟩)
    (fun j ↦ ⟨smoothDerivIter_isOperatorLipschitz S hB (m + j), fun x ↦ by
      simpa [Nat.add_assoc] using smoothDerivIter_commutator S hB (m + j) x⟩) k

omit [CompleteSpace H] in
/-- `IsSmoothFor` is closed under scalar multiplication, addition, multiplication, and `δ`. -/
theorem isSmoothFor_smul {L : H →ₗ.[ℂ] H} (c : ℂ) {B : H →L[ℂ] H} (hB : IsSmoothFor L B) :
    IsSmoothFor L (c • B) := by
  rw [isSmoothFor_iff] at hB ⊢
  obtain ⟨s, hs0, hs⟩ := hB
  refine ⟨fun k ↦ c • s k, by simp [hs0], fun k ↦ ?_⟩
  obtain ⟨hl, hc⟩ := hs k
  refine ⟨hl.smul c, fun x ↦ ?_⟩
  have harg : (⟨(c • s k) x, (hl.smul c).map_mem_domain x⟩ : L.domain) =
      c • ⟨s k x, hl.map_mem_domain x⟩ := Subtype.ext rfl
  rw [harg, LinearPMap.map_smul, smul_apply, smul_apply, ← smul_sub, hc x]

omit [CompleteSpace H] in
theorem isSmoothFor_add {L : H →ₗ.[ℂ] H} {B₁ B₂ : H →L[ℂ] H}
    (h₁ : IsSmoothFor L B₁) (h₂ : IsSmoothFor L B₂) : IsSmoothFor L (B₁ + B₂) := by
  rw [isSmoothFor_iff] at h₁ h₂ ⊢
  obtain ⟨s₁, h10, h1⟩ := h₁
  obtain ⟨s₂, h20, h2⟩ := h₂
  refine ⟨fun k ↦ s₁ k + s₂ k, by simp [h10, h20], fun k ↦ ?_⟩
  obtain ⟨hl1, hc1⟩ := h1 k
  obtain ⟨hl2, hc2⟩ := h2 k
  refine ⟨hl1.add hl2, fun x ↦ ?_⟩
  have harg : (⟨(s₁ k + s₂ k) x, (hl1.add hl2).map_mem_domain x⟩ : L.domain) =
      ⟨s₁ k x, hl1.map_mem_domain x⟩ + ⟨s₂ k x, hl2.map_mem_domain x⟩ := Subtype.ext rfl
  rw [harg, LinearPMap.map_add, add_apply, add_apply, add_sub_add_comm, hc1 x, hc2 x]

omit [CompleteSpace H] in
theorem isSmoothFor_mul {L : H →ₗ.[ℂ] H} {B₁ B₂ : H →L[ℂ] H}
    (h₁ : IsSmoothFor L B₁) (h₂ : IsSmoothFor L B₂) : IsSmoothFor L (B₁ * B₂) := by
  rw [isSmoothFor_iff] at h₁ h₂ ⊢
  obtain ⟨s₁, h10, h1⟩ := h₁
  obtain ⟨s₂, h20, h2⟩ := h₂
  let prod_seq : ℕ → H →L[ℂ] H := fun n ↦
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) • (s₁ j * s₂ (n - j))
  refine ⟨prod_seq, by simp [prod_seq, h10, h20], fun n ↦ ?_⟩
  have hterm_lip : ∀ j : ℕ, L.IsOperatorLipschitz (s₁ j * s₂ (n - j)) := fun j ↦
    (h1 j).choose.mul (h2 (n - j)).choose
  have hlip : L.IsOperatorLipschitz (prod_seq n) := by
    have haux : ∀ t : Finset ℕ,
        L.IsOperatorLipschitz (∑ j ∈ t, (n.choose j : ℂ) • (s₁ j * s₂ (n - j))) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simpa using LinearPMap.IsOperatorLipschitz.zero L
      | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact ((hterm_lip a).smul _).add ih
    exact haux (Finset.range (n + 1))
  refine ⟨hlip, fun x ↦ ?_⟩
  have hsingle : ∀ j : ℕ,
      L ⟨(s₁ j * s₂ (n - j)) x, (hterm_lip j).map_mem_domain x⟩ -
        (s₁ j * s₂ (n - j)) (L x) =
        (s₁ (j + 1) * s₂ (n - j)) x + (s₁ j * s₂ (n - j + 1)) x := by
    intro j
    obtain ⟨hl1j, hc1j⟩ := h1 j
    obtain ⟨hl2j, hc2j⟩ := h2 (n - j)
    let y : L.domain := ⟨s₂ (n - j) x, hl2j.map_mem_domain x⟩
    have harg : (⟨(s₁ j * s₂ (n - j)) x, (hterm_lip j).map_mem_domain x⟩ : L.domain) =
        ⟨s₁ j y, hl1j.map_mem_domain y⟩ := Subtype.ext rfl
    rw [harg]
    have hA := hc1j y
    have hB := congrArg (s₁ j) (hc2j x)
    rw [map_sub] at hB
    change L ⟨s₁ j y, hl1j.map_mem_domain y⟩ - s₁ j (s₂ (n - j) (L x)) =
      s₁ (j + 1) (s₂ (n - j) x) + s₁ j (s₂ (n - j + 1) x)
    rw [← hA, ← hB]
    abel
  have hsum_comm : ∀ t : Finset ℕ, ∀ ht : L.IsOperatorLipschitz
      (∑ j ∈ t, (n.choose j : ℂ) • (s₁ j * s₂ (n - j))),
      L ⟨(∑ j ∈ t, (n.choose j : ℂ) • (s₁ j * s₂ (n - j))) x, ht.map_mem_domain x⟩ -
        (∑ j ∈ t, (n.choose j : ℂ) • (s₁ j * s₂ (n - j))) (L x) =
      ∑ j ∈ t, (n.choose j : ℂ) •
        ((s₁ (j + 1) * s₂ (n - j)) x + (s₁ j * s₂ (n - j + 1)) x) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
        intro ht
        have h0 : (⟨(∑ j ∈ (∅ : Finset ℕ), (n.choose j : ℂ) • (s₁ j * s₂ (n - j))) x,
            ht.map_mem_domain x⟩ : L.domain) = 0 := Subtype.ext (by simp)
        rw [h0, LinearPMap.map_zero]; simp
    | insert a t ha ih =>
        intro ht
        have hlip_a := (hterm_lip a).smul (n.choose a : ℂ)
        have hlip_t : L.IsOperatorLipschitz
            (∑ j ∈ t, (n.choose j : ℂ) • (s₁ j * s₂ (n - j))) := by
          clear ih ht ha
          induction t using Finset.induction_on with
          | empty => simpa using LinearPMap.IsOperatorLipschitz.zero L
          | insert b s hb ihs =>
              rw [Finset.sum_insert hb]; exact ((hterm_lip b).smul _).add ihs
        have harg : (⟨(∑ j ∈ insert a t, (n.choose j : ℂ) • (s₁ j * s₂ (n - j))) x,
            ht.map_mem_domain x⟩ : L.domain) =
            (n.choose a : ℂ) • ⟨(s₁ a * s₂ (n - a)) x, (hterm_lip a).map_mem_domain x⟩ +
            ⟨(∑ j ∈ t, (n.choose j : ℂ) • (s₁ j * s₂ (n - j))) x, hlip_t.map_mem_domain x⟩ :=
          Subtype.ext (by simp [Finset.sum_insert ha])
        rw [harg, LinearPMap.map_add, LinearPMap.map_smul, Finset.sum_insert ha, add_apply,
          smul_apply, add_sub_add_comm, ← smul_sub, hsingle a, ih hlip_t, Finset.sum_insert ha]
  rw [hsum_comm (Finset.range (n + 1)) hlip]
  simp only [smul_add, Finset.sum_add_distrib]
  -- Binomial reindexing:
  -- `∑ C(n,j) (s₁(j+1) s₂(n-j) + s₁(j) s₂(n+1-j)) = ∑ C(n+1,j) s₁(j) s₂(n+1-j)`.
  have hrew : ∀ j ∈ Finset.range (n + 1),
      (n.choose j : ℂ) • (s₁ j * s₂ (n - j + 1)) x =
        (n.choose j : ℂ) • (s₁ j * s₂ (n + 1 - j)) x := fun j hj ↦ by
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.sub_add_comm hjle]
  rw [Finset.sum_congr rfl hrew]
  -- Expand `prod_seq (n + 1) x` with Pascal's identity.
  dsimp only [prod_seq]
  rw [sum_apply]
  simp only [smul_apply]
  rw [Finset.sum_range_succ' (f := fun j ↦
    ((n + 1).choose j : ℂ) • (s₁ j * s₂ (n + 1 - j)) x)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
  have hpascal : ∑ j ∈ Finset.range (n + 1),
        (((n + 1).choose (j + 1) : ℂ) • (s₁ (j + 1) * s₂ (n + 1 - (j + 1))) x) =
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) • (s₁ (j + 1) * s₂ (n - j)) x) +
      ∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ℂ) • (s₁ (j + 1) * s₂ (n - j)) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, Nat.succ_sub_succ]
  rw [hpascal]
  have htail : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) • (s₁ j * s₂ (n + 1 - j)) x =
      (s₁ 0 * s₂ (n + 1)) x +
        ∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ℂ) • (s₁ (j + 1) * s₂ (n - j)) x := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (f := fun j ↦
      (n.choose (j + 1) : ℂ) • (s₁ (j + 1) * s₂ (n - j)) x)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero, Nat.succ_sub_succ]
    abel
  rw [htail]; abel

/-- For an even spectral triple with compact resolvent, `E.grading` commutes with `|D|` and
hence is smooth for `|D|`. -/
theorem isSmoothFor_grading {κ : Type*} (E : EvenSpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple) E.grading := by
  have hcomm : ∀ x : (PaperLib.SpectralTriple.absDirac E.toSpectralTriple).domain,
      PaperLib.SpectralTriple.absDirac E.toSpectralTriple
          ⟨E.grading x, E.grading_mem_domain x⟩ =
        E.grading (PaperLib.SpectralTriple.absDirac E.toSpectralTriple x) := by
    intro x
    refine b.repr.injective <| lp.ext <| funext fun k ↦ ?_
    rw [b.repr_apply_apply, b.repr_apply_apply]
    obtain ⟨hkd, hke⟩ := heig k
    have hγ_sa : E.grading.adjoint = E.grading := by
      rw [← ContinuousLinearMap.star_eq_adjoint, E.star_grading]
    have hγ_eig : E.dirac ⟨E.grading (b k), E.grading_mem_domain ⟨b k, hkd⟩⟩ =
        ((-lam k : ℝ) : ℂ) • E.grading (b k) := by
      rw [E.dirac_grading ⟨b k, hkd⟩, hke, map_smul, ← neg_smul]; simp
    have hγ_norm : ‖E.grading (b k)‖ = 1 := by
      have h1 : ⟪E.grading (b k), E.grading (b k)⟫_ℂ = ⟪b k, b k⟫_ℂ := by
        rw [← adjoint_inner_left, hγ_sa, ← mul_apply_eq_comp, E.grading_mul_grading,
          one_apply_eq_self]
      have h2 := congrArg Complex.re h1
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re, b.orthonormal.1 k, one_pow] at h2
      nlinarith [norm_nonneg (E.grading (b k))]
    have hγ_abs := absDirac_apply_eigenvector E.toSpectralTriple hγ_norm
      (E.grading_mem_domain ⟨b k, hkd⟩) hγ_eig
    rw [abs_neg] at hγ_abs
    have hlhs : ⟪b k, PaperLib.SpectralTriple.absDirac E.toSpectralTriple
          ⟨E.grading x, E.grading_mem_domain x⟩⟫_ℂ =
        ((|lam k| : ℝ) : ℂ) * ⟪E.grading (b k), (x : H)⟫_ℂ := by
      rw [absDirac_eq_absDiracPowApply_one E.toSpectralTriple b lam heig,
        inner_basis_absDiracPowApply, pow_one, ← adjoint_inner_left, hγ_sa]
    have hrhs : ⟪b k, E.grading (PaperLib.SpectralTriple.absDirac E.toSpectralTriple x)⟫_ℂ =
        ((|lam k| : ℝ) : ℂ) * ⟪E.grading (b k), (x : H)⟫_ℂ := by
      rw [← adjoint_inner_left, hγ_sa]
      have hsym : ∀ u v : (PaperLib.SpectralTriple.absDirac E.toSpectralTriple).domain,
          ⟪(u : H), PaperLib.SpectralTriple.absDirac E.toSpectralTriple v⟫_ℂ =
            ⟪PaperLib.SpectralTriple.absDirac E.toSpectralTriple u, (v : H)⟫_ℂ := by
        intro u v
        rw [absDirac_eq_absDiracPowApply_one E.toSpectralTriple b lam heig v,
          absDirac_eq_absDiracPowApply_one E.toSpectralTriple b lam heig u,
          ← (b.hasSum_inner_mul_inner (u : H) _).tsum_eq,
          ← (b.hasSum_inner_mul_inner _ (v : H)).tsum_eq]
        refine tsum_congr fun j ↦ ?_
        rw [inner_basis_absDiracPowApply,
          ← inner_conj_symm (absDiracPowApply b lam 1 (u : H) _) (b j),
          inner_basis_absDiracPowApply, map_mul, Complex.conj_ofReal,
          inner_conj_symm (u : H) (b j)]
        ring
      rw [hsym ⟨E.grading (b k), E.grading_mem_domain ⟨b k, hkd⟩⟩ x, hγ_abs,
        inner_smul_left, Complex.conj_ofReal]
    rw [hlhs, hrhs]
  have hlip :
      (PaperLib.SpectralTriple.absDirac E.toSpectralTriple).IsOperatorLipschitz E.grading :=
    LinearPMap.isOperatorLipschitz_iff.mpr ⟨E.grading_mem_domain, 0, le_rfl, fun x ↦ by
      rw [hcomm x, sub_self, norm_zero, zero_mul]⟩
  rw [isSmoothFor_iff]
  refine ⟨Nat.rec E.grading (fun _ _ ↦ 0), rfl, fun k ↦ ?_⟩
  rcases k with _ | k
  · refine ⟨hlip, fun x ↦ ?_⟩
    change PaperLib.SpectralTriple.absDirac E.toSpectralTriple
        ⟨E.grading x, E.grading_mem_domain x⟩ -
      E.grading (PaperLib.SpectralTriple.absDirac E.toSpectralTriple x) = 0
    rw [hcomm x, sub_self]
  · refine ⟨LinearPMap.IsOperatorLipschitz.zero _, fun x ↦ ?_⟩
    have h0 : (⟨(0 : H →L[ℂ] H) x,
        (LinearPMap.IsOperatorLipschitz.zero _).map_mem_domain x⟩ :
          (PaperLib.SpectralTriple.absDirac E.toSpectralTriple).domain) = 0 :=
      Subtype.ext (by simp)
    dsimp only; rw [h0]; simp

/-- Every operator in `S.InSmoothCMAlgebra extra` is smooth for `|D|` when `S` is regular and
every operator in `extra` is smooth for `|D|`. -/
theorem isSmoothFor_of_inSmoothCMAlgebra (S : SpectralTriple A H) {extra : Set (H →L[ℂ] H)}
    (hreg : PaperLib.SpectralTriple.IsRegular S)
    (hex : ∀ B ∈ extra, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B)
    {B : H →L[ℂ] H} (hB : PaperLib.SpectralTriple.InSmoothCMAlgebra S extra B) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B := by
  induction hB with
  | one => exact isSmoothFor_one _
  | ofExtra h => exact hex _ h
  | ofRep a => exact ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg a).1
  | ofCommutator a => exact ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg a).2
  | @ofSmoothDeriv B₀ B₁ _ hLip hcomm ih =>
      have h1 : smoothDerivIter S B₀ 1 = B₁ := by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        refine (isClosed_eq (smoothDerivIter S B₀ 1).continuous
          B₁.continuous).closure_subset_iff.mpr (fun x hx ↦ ?_)
            (S.dense_domain y)
        change smoothDerivIter S B₀ 1 x = B₁ x
        have ha := smoothDerivIter_commutator S ih 0 ⟨x, hx⟩
        have h0 := smoothDerivIter_zero S ih
        have harg : (⟨smoothDerivIter S B₀ 0 x,
            (smoothDerivIter_isOperatorLipschitz S ih 0).map_mem_domain ⟨x, hx⟩⟩ :
              (PaperLib.SpectralTriple.absDirac S).domain) =
            ⟨B₀ x, hLip.map_mem_domain ⟨x, hx⟩⟩ :=
          Subtype.ext (congrFun (congrArg DFunLike.coe h0) x)
        rw [← ha, harg, h0, hcomm ⟨x, hx⟩]
      rw [← h1]
      exact isSmoothFor_smoothDerivIter S ih 1
  | smul c _ ih => exact isSmoothFor_smul c ih
  | add _ _ ih₁ ih₂ => exact isSmoothFor_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact isSmoothFor_mul ih₁ ih₂

/-- Iterated `δ_{|D|}^k` preserves `S.InSmoothCMAlgebra extra`. -/
theorem inSmoothCMAlgebra_smoothDerivIter (S : SpectralTriple A H) {extra : Set (H →L[ℂ] H)}
    {B : H →L[ℂ] H} (hBin : PaperLib.SpectralTriple.InSmoothCMAlgebra S extra B)
    (hBs : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) :
    ∀ k : ℕ, PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (smoothDerivIter S B k) := by
  intro k
  induction k with
  | zero => rwa [smoothDerivIter_zero S hBs]
  | succ k ih =>
      exact PaperLib.SpectralTriple.InSmoothCMAlgebra.ofSmoothDeriv ih
        (smoothDerivIter_isOperatorLipschitz S hBs k)
        (smoothDerivIter_commutator S hBs k)

/-- Smooth operators preserve every Sobolev space `H^m(D)`. -/
theorem sobolevMem_apply_of_isSmoothFor {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (m : ℕ) :
    ∀ {B : H →L[ℂ] H}, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B → ∀ {x : H},
      sobolevMem b lam m x → sobolevMem b lam m (B x) := by
  induction m with
  | zero => intro _ _ x _; exact sobolevMem_zero b lam _
  | succ m ih =>
      intro B hB x hx
      have hx1 : x ∈ (PaperLib.SpectralTriple.absDirac S).domain :=
        (mem_dirac_domain_iff_sobolevMem_one S b lam heig x).mpr
          (sobolevMem_mono (Nat.succ_le_succ (Nat.zero_le m)) hx)
      have hlip := smoothDerivIter_isOperatorLipschitz S hB 0
      have hB0 := smoothDerivIter_zero S hB
      have hBx1 : B x ∈ (PaperLib.SpectralTriple.absDirac S).domain := by
        simpa [hB0] using hlip.map_mem_domain ⟨x, hx1⟩
      have hcomm := smoothDerivIter_commutator S hB 0 ⟨x, hx1⟩
      have harg : (⟨smoothDerivIter S B 0 x, hlip.map_mem_domain ⟨x, hx1⟩⟩ :
          (PaperLib.SpectralTriple.absDirac S).domain) =
          ⟨B x, hBx1⟩ := Subtype.ext (congrFun (congrArg DFunLike.coe hB0) x)
      rw [harg, hB0] at hcomm
      have hEq : PaperLib.SpectralTriple.absDirac S ⟨B x, hBx1⟩ =
          B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) + smoothDerivIter S B 1 x :=
        eq_add_of_sub_eq' hcomm
      have hDx_m : sobolevMem b lam m (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) := by
        rw [absDirac_eq_absDiracPowApply_one S b lam heig ⟨x, hx1⟩]
        exact sobolevMem_absDiracPowApply (m₁ := m) (m₂ := 1) hx
      have h1 : sobolevMem b lam m (B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩)) :=
        ih hB hDx_m
      have h2 : sobolevMem b lam m (smoothDerivIter S B 1 x) :=
        ih (isSmoothFor_smoothDerivIter S hB 1) (sobolevMem_mono (Nat.le_succ m) hx)
      have hAbs_m : sobolevMem b lam m (PaperLib.SpectralTriple.absDirac S ⟨B x, hBx1⟩) := by
        rw [hEq]; exact sobolevMem_add h1 h2
      refine hAbs_m.congr fun k ↦ ?_
      rw [absDirac_eq_absDiracPowApply_one S b lam heig ⟨B x, hBx1⟩, inner_basis_absDiracPowApply,
        pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _),
        ← mul_assoc, ← pow_succ]

/-- Single Laplacian commutator `[D², B] x = 2 δ(B)(|D| x) + δ²(B) x` on `H²(D)`. -/
theorem laplacian_commutator_eq {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B)
    {x : H} (hx2 : sobolevMem b lam 2 x) :
    ∃ (hxL : x ∈ (PaperLib.SpectralTriple.laplacian S).domain)
      (hBxL : B x ∈ (PaperLib.SpectralTriple.laplacian S).domain),
      PaperLib.SpectralTriple.laplacian S ⟨B x, hBxL⟩ -
          B (PaperLib.SpectralTriple.laplacian S ⟨x, hxL⟩) =
        (2 : ℂ) • smoothDerivIter S B 1
            (absDiracPowApply b lam 1 x (sobolevMem_mono (by norm_num) hx2)) +
          smoothDerivIter S B 2 x := by
  have hxL : x ∈ (PaperLib.SpectralTriple.laplacian S).domain :=
    (mem_laplacian_domain_iff_sobolevMem_two S b lam heig x).mpr hx2
  have hBx2 : sobolevMem b lam 2 (B x) := sobolevMem_apply_of_isSmoothFor S b lam heig 2 hB hx2
  have hBxL : B x ∈ (PaperLib.SpectralTriple.laplacian S).domain :=
    (mem_laplacian_domain_iff_sobolevMem_two S b lam heig (B x)).mpr hBx2
  refine ⟨hxL, hBxL, ?_⟩
  have hx1 : x ∈ (PaperLib.SpectralTriple.absDirac S).domain :=
    (mem_dirac_domain_iff_sobolevMem_one S b lam heig x).mpr (sobolevMem_mono (by norm_num) hx2)
  have hBx1 : B x ∈ (PaperLib.SpectralTriple.absDirac S).domain :=
    (mem_dirac_domain_iff_sobolevMem_one S b lam heig (B x)).mpr
      (sobolevMem_mono (by norm_num) hBx2)
  have hAbs_x : PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩ =
      absDiracPowApply b lam 1 x (sobolevMem_mono (by norm_num) hx2) :=
    absDirac_eq_absDiracPowApply_one S b lam heig ⟨x, hx1⟩
  have hAbs_x1 : PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩ ∈
      (PaperLib.SpectralTriple.absDirac S).domain := by
    rw [hAbs_x, mem_absDirac_domain_iff_sobolevMem_one S b lam heig]
    exact sobolevMem_absDiracPowApply (m₁ := 1) (m₂ := 1) hx2
  have hAbs_Bx1 : PaperLib.SpectralTriple.absDirac S ⟨B x, hBx1⟩ ∈
      (PaperLib.SpectralTriple.absDirac S).domain := by
    rw [absDirac_eq_absDiracPowApply_one S b lam heig ⟨B x, hBx1⟩,
      mem_absDirac_domain_iff_sobolevMem_one S b lam heig]
    exact sobolevMem_absDiracPowApply (m₁ := 1) (m₂ := 1) hBx2
  have hL_eq_abs2 : ∀ (u : H) (hu2 : sobolevMem b lam 2 u)
      (hu1 : u ∈ (PaperLib.SpectralTriple.absDirac S).domain)
      (hAu1 : PaperLib.SpectralTriple.absDirac S ⟨u, hu1⟩ ∈
        (PaperLib.SpectralTriple.absDirac S).domain),
      PaperLib.SpectralTriple.laplacian S
          ⟨u, (mem_laplacian_domain_iff_sobolevMem_two S b lam heig u).mpr hu2⟩ =
        PaperLib.SpectralTriple.absDirac S
          ⟨PaperLib.SpectralTriple.absDirac S ⟨u, hu1⟩, hAu1⟩ := by
    intro u hu2 hu1 hAu1
    rw [laplacian_eq_absDiracPowApply_two S b lam heig,
      absDirac_eq_absDiracPowApply_one S b lam heig
        ⟨PaperLib.SpectralTriple.absDirac S ⟨u, hu1⟩, hAu1⟩]
    refine b.repr.injective <| lp.ext <| funext fun k ↦ ?_
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_absDiracPowApply,
      inner_basis_absDiracPowApply]
    have hinner : ⟪b k, PaperLib.SpectralTriple.absDirac S ⟨u, hu1⟩⟫_ℂ =
        ((|lam k| ^ 1 : ℝ) : ℂ) * ⟪b k, u⟫_ℂ := by
      rw [absDirac_eq_absDiracPowApply_one S b lam heig ⟨u, hu1⟩, inner_basis_absDiracPowApply]
    rw [hinner, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; ring
  rw [hL_eq_abs2 (B x) hBx2 hBx1 hAbs_Bx1, hL_eq_abs2 x hx2 hx1 hAbs_x1]
  have hc0 : PaperLib.SpectralTriple.absDirac S ⟨B x, hBx1⟩ =
      B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) + smoothDerivIter S B 1 x := by
    have h := smoothDerivIter_commutator S hB 0 ⟨x, hx1⟩
    have h0 := smoothDerivIter_zero S hB
    have harg : (⟨smoothDerivIter S B 0 x,
        (smoothDerivIter_isOperatorLipschitz S hB 0).map_mem_domain ⟨x, hx1⟩⟩ :
          (PaperLib.SpectralTriple.absDirac S).domain) = ⟨B x, hBx1⟩ :=
      Subtype.ext (congrFun (congrArg DFunLike.coe h0) x)
    rw [harg, h0] at h
    exact eq_add_of_sub_eq' h
  have hB_Ax1 : B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) ∈
      (PaperLib.SpectralTriple.absDirac S).domain := by
    have h0 := smoothDerivIter_zero S hB
    simpa [h0] using (smoothDerivIter_isOperatorLipschitz S hB 0).map_mem_domain
      ⟨PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩, hAbs_x1⟩
  have hd1_x1 : smoothDerivIter S B 1 x ∈ (PaperLib.SpectralTriple.absDirac S).domain :=
    (smoothDerivIter_isOperatorLipschitz S hB 1).map_mem_domain ⟨x, hx1⟩
  have hsub_add : (⟨PaperLib.SpectralTriple.absDirac S ⟨B x, hBx1⟩, hAbs_Bx1⟩ :
      (PaperLib.SpectralTriple.absDirac S).domain) =
      ⟨B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩), hB_Ax1⟩ +
        ⟨smoothDerivIter S B 1 x, hd1_x1⟩ :=
    Subtype.ext hc0
  rw [hsub_add, LinearPMap.map_add]
  have hc0_Ax : PaperLib.SpectralTriple.absDirac S
        ⟨B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩), hB_Ax1⟩ -
      B (PaperLib.SpectralTriple.absDirac S
        ⟨PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩, hAbs_x1⟩) =
      smoothDerivIter S B 1 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) := by
    have h := smoothDerivIter_commutator S hB 0
      ⟨PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩, hAbs_x1⟩
    have h0 := smoothDerivIter_zero S hB
    have harg : (⟨smoothDerivIter S B 0 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩),
        (smoothDerivIter_isOperatorLipschitz S hB 0).map_mem_domain
          ⟨PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩, hAbs_x1⟩⟩ :
          (PaperLib.SpectralTriple.absDirac S).domain) =
        ⟨B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩), hB_Ax1⟩ :=
      Subtype.ext (congrFun (congrArg DFunLike.coe h0)
        (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩))
    rwa [harg, h0] at h
  have hc1_x : PaperLib.SpectralTriple.absDirac S ⟨smoothDerivIter S B 1 x, hd1_x1⟩ =
      smoothDerivIter S B 1 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) +
        smoothDerivIter S B 2 x :=
    eq_add_of_sub_eq' (smoothDerivIter_commutator S hB 1 ⟨x, hx1⟩)
  rw [hc1_x, ← hAbs_x]
  calc PaperLib.SpectralTriple.absDirac S
          ⟨B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩), hB_Ax1⟩ +
        (smoothDerivIter S B 1 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) +
          smoothDerivIter S B 2 x) -
        B (PaperLib.SpectralTriple.absDirac S
          ⟨PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩, hAbs_x1⟩)
      = (PaperLib.SpectralTriple.absDirac S
            ⟨B (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩), hB_Ax1⟩ -
          B (PaperLib.SpectralTriple.absDirac S
            ⟨PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩, hAbs_x1⟩)) +
        smoothDerivIter S B 1 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) +
        smoothDerivIter S B 2 x := by abel
    _ = smoothDerivIter S B 1 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) +
        smoothDerivIter S B 1 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) +
        smoothDerivIter S B 2 x := by rw [hc0_Ax]
    _ = (2 : ℂ) • smoothDerivIter S B 1 (PaperLib.SpectralTriple.absDirac S ⟨x, hx1⟩) +
        smoothDerivIter S B 2 x := by
        rw [two_smul]

/-- **Exact binomial expansion of `∇^k(B)`**: for `B` smooth for `|D|` and `x ∈ H^{2k}(D)`,
`x ∈ dom(∇^k(B))` and `∇^k(B) x = ∑_{j=0}^k C(k, j) 2^j δ^{2k - j}(B) (|D|^j x)`. -/
theorem nablaIter_apply_eq_sum {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) :
    ∀ (k : ℕ) {x : H} (hx : sobolevMem b lam (2 * k) x),
      ∃ hxd : x ∈ (PaperLib.SpectralTriple.nablaIter S k (((B : H →ₗ[ℂ] H).toPMap ⊤))).domain,
        PaperLib.SpectralTriple.nablaIter S k (((B : H →ₗ[ℂ] H).toPMap ⊤)) ⟨x, hxd⟩ =
          ∑ j : Fin (k + 1),
            ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) •
              smoothDerivIter S B (2 * k - j.1)
                (absDiracPowApply b lam j.1 x
                  (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hx)) := by
  intro k
  induction k with
  | zero =>
      intro x hx
      have h0 : PaperLib.SpectralTriple.nablaIter S 0 ((B : H →ₗ[ℂ] H).toPMap ⊤) =
          (B : H →ₗ[ℂ] H).toPMap ⊤ :=
        PaperLib.SpectralTriple.nablaIter_zero S _
      have hxd : x ∈
          (PaperLib.SpectralTriple.nablaIter S 0 ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain := by
        rw [h0]; exact Submodule.mem_top
      refine ⟨hxd, ?_⟩
      rw [pmap_eq_apply h0 (y := ⟨x, Submodule.mem_top⟩) rfl]
      change B x = _
      simp [smoothDerivIter_zero S hB, absDiracPowApply_zero]
  | succ k ih =>
      intro x hx
      have hx2k : sobolevMem b lam (2 * k) x := sobolevMem_mono (by omega) hx
      have hx2 : sobolevMem b lam 2 x := sobolevMem_mono (by omega) hx
      have hxL : x ∈ (PaperLib.SpectralTriple.laplacian S).domain :=
        (mem_laplacian_domain_iff_sobolevMem_two S b lam heig x).mpr hx2
      have hLx2k : sobolevMem b lam (2 * k) (PaperLib.SpectralTriple.laplacian S ⟨x, hxL⟩) := by
        rw [laplacian_eq_absDiracPowApply_two S b lam heig]
        exact sobolevMem_absDiracPowApply (m₁ := 2 * k) (m₂ := 2) hx
      obtain ⟨hxd1, hval1⟩ := ih hx2k
      obtain ⟨hxd2, hval2⟩ := ih hLx2k
      have hterm_sob2 : ∀ j : Fin (k + 1),
          sobolevMem b lam 2 (smoothDerivIter S B (2 * k - j.1)
            (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hx2k))) := by
        intro j
        have hxj2 : sobolevMem b lam (2 + j.1) x := sobolevMem_mono (by omega) hx
        exact sobolevMem_apply_of_isSmoothFor S b lam heig 2
          (isSmoothFor_smoothDerivIter S hB (2 * k - j.1))
          (sobolevMem_absDiracPowApply (m₁ := 2) (m₂ := j.1) hxj2)
      have hval1_L : PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)
          ⟨x, hxd1⟩ ∈ (PaperLib.SpectralTriple.laplacian S).domain := by
        rw [hval1, mem_laplacian_domain_iff_sobolevMem_two S b lam heig]
        have haux : ∀ t : Finset (Fin (k + 1)),
            sobolevMem b lam 2 (∑ j ∈ t, ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) •
              smoothDerivIter S B (2 * k - j.1)
                (absDiracPowApply b lam j.1 x
                  (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hx2k))) := by
          intro t
          classical
          induction t using Finset.induction_on with
          | empty => simp [sobolevMem]
          | insert a s ha ihs =>
              rw [Finset.sum_insert ha]
              exact sobolevMem_add (sobolevMem_smul _ (hterm_sob2 a)) ihs
        exact haux Finset.univ
      have heq_succ : PaperLib.SpectralTriple.nablaIter S (k + 1) ((B : H →ₗ[ℂ] H).toPMap ⊤) =
          pmapMaxComp (PaperLib.SpectralTriple.laplacian S)
              (PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)) -
            pmapMaxComp (PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤))
              (PaperLib.SpectralTriple.laplacian S) := by
        rw [PaperLib.SpectralTriple.nablaIter_succ, PaperLib.SpectralTriple.nablaOp_def]
      have hdom1 : x ∈ (pmapMaxComp (PaperLib.SpectralTriple.laplacian S)
          (PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤))).domain :=
        mem_pmapMaxComp_domain.mpr ⟨hxd1, hval1_L⟩
      have hdom2 : x ∈ (pmapMaxComp
          (PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤))
          (PaperLib.SpectralTriple.laplacian S)).domain :=
        mem_pmapMaxComp_domain.mpr ⟨hxL, hxd2⟩
      have hdom : x ∈
          (PaperLib.SpectralTriple.nablaIter S (k + 1) ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain := by
        rw [heq_succ, LinearPMap.sub_domain]; exact ⟨hdom1, hdom2⟩
      refine ⟨hdom, ?_⟩
      have hstep :
          PaperLib.SpectralTriple.nablaIter S (k + 1) ((B : H →ₗ[ℂ] H).toPMap ⊤) ⟨x, hdom⟩ =
            PaperLib.SpectralTriple.laplacian S
                ⟨PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)
                  ⟨x, hxd1⟩, hval1_L⟩ -
              PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)
                ⟨PaperLib.SpectralTriple.laplacian S ⟨x, hxL⟩, hxd2⟩ := by
        rw [pmap_eq_apply heq_succ (y := ⟨x, ⟨hdom1, hdom2⟩⟩) rfl, LinearPMap.sub_apply]
        exact congrArg₂ (· - ·) (pmapMaxComp_apply hxd1 hval1_L) (pmapMaxComp_apply hxL hxd2)
      rw [hstep]
      have hL_sum :
          PaperLib.SpectralTriple.laplacian S
              ⟨PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)
                ⟨x, hxd1⟩, hval1_L⟩ -
            PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)
              ⟨PaperLib.SpectralTriple.laplacian S ⟨x, hxL⟩, hxd2⟩ =
          ∑ j : Fin (k + 1),
            ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) •
              ((2 : ℂ) • smoothDerivIter S B (2 * k - j.1 + 1)
                  (absDiracPowApply b lam (j.1 + 1) x (sobolevMem_mono (by omega) hx)) +
                smoothDerivIter S B (2 * k - j.1 + 2)
                  (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega) hx))) := by
        have h1 : ∀ j : Fin (k + 1),
            ∃ hmem : smoothDerivIter S B (2 * k - j.1)
              (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hx2k)) ∈
                (PaperLib.SpectralTriple.laplacian S).domain,
            PaperLib.SpectralTriple.laplacian S ⟨_, hmem⟩ -
              smoothDerivIter S B (2 * k - j.1)
                (absDiracPowApply b lam j.1 (PaperLib.SpectralTriple.laplacian S ⟨x, hxL⟩)
                  (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hLx2k)) =
              (2 : ℂ) • smoothDerivIter S B (2 * k - j.1 + 1)
                  (absDiracPowApply b lam (j.1 + 1) x (sobolevMem_mono (by omega) hx)) +
                smoothDerivIter S B (2 * k - j.1 + 2)
                  (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega) hx)) := by
          intro j
          have hxj2 : sobolevMem b lam (2 + j.1) x := sobolevMem_mono (by omega) hx
          let yj := absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hx2k)
          have hyj2 : sobolevMem b lam 2 yj :=
            sobolevMem_absDiracPowApply (m₁ := 2) (m₂ := j.1) hxj2
          obtain ⟨hyjL, hByjL, hcomm⟩ := laplacian_commutator_eq S b lam heig
            (isSmoothFor_smoothDerivIter S hB (2 * k - j.1)) hyj2
          refine ⟨hByjL, ?_⟩
          have hLyj : PaperLib.SpectralTriple.laplacian S ⟨yj, hyjL⟩ =
              absDiracPowApply b lam j.1 (PaperLib.SpectralTriple.laplacian S ⟨x, hxL⟩)
                (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hLx2k) := by
            refine b.repr.injective <| lp.ext <| funext fun n ↦ ?_
            rw [b.repr_apply_apply, b.repr_apply_apply,
              laplacian_eq_absDiracPowApply_two S b lam heig ⟨yj, hyjL⟩,
              inner_basis_absDiracPowApply, inner_basis_absDiracPowApply,
              inner_basis_absDiracPowApply,
              laplacian_eq_absDiracPowApply_two S b lam heig ⟨x, hxL⟩,
              inner_basis_absDiracPowApply]
            ring
          have hAbs1 : absDiracPowApply b lam 1 yj (sobolevMem_mono (by norm_num) hyj2) =
              absDiracPowApply b lam (j.1 + 1) x (sobolevMem_mono (by omega) hx) := by
            refine b.repr.injective <| lp.ext <| funext fun n ↦ ?_
            rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_absDiracPowApply,
              inner_basis_absDiracPowApply, inner_basis_absDiracPowApply, ← mul_assoc,
              ← Complex.ofReal_mul, pow_one, ← pow_succ']
          rw [← hLyj, hcomm, hAbs1,
            smoothDerivIter_smoothDerivIter S hB (2 * k - j.1) 1,
            smoothDerivIter_smoothDerivIter S hB (2 * k - j.1) 2]
        have hdom_el : ∀ j : Fin (k + 1),
            smoothDerivIter S B (2 * k - j.1)
              (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hx2k)) ∈
                (PaperLib.SpectralTriple.laplacian S).domain := fun j ↦ (h1 j).choose
        let f_el : Fin (k + 1) → H := fun j ↦
          ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) •
            smoothDerivIter S B (2 * k - j.1)
              (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega : j.1 ≤ 2 * k) hx2k))
        have hsum_L : PaperLib.SpectralTriple.laplacian S
              ⟨PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)
                ⟨x, hxd1⟩, hval1_L⟩ =
            ∑ j : Fin (k + 1),
              ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) •
                PaperLib.SpectralTriple.laplacian S ⟨_, hdom_el j⟩ := by
          have hsum_dom : ∀ t : Finset (Fin (k + 1)),
              ∃ htm : (∑ j ∈ t, f_el j) ∈ (PaperLib.SpectralTriple.laplacian S).domain,
              PaperLib.SpectralTriple.laplacian S ⟨_, htm⟩ =
                ∑ j ∈ t, ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) •
                  PaperLib.SpectralTriple.laplacian S ⟨_, hdom_el j⟩ := by
            intro t
            classical
            induction t using Finset.induction_on with
            | empty =>
                refine ⟨by simp, ?_⟩
                have hz : (⟨∑ j ∈ (∅ : Finset (Fin (k + 1))), f_el j,
                    by simp⟩ : (PaperLib.SpectralTriple.laplacian S).domain) = 0 :=
                  Subtype.ext (by simp)
                rw [hz, LinearPMap.map_zero, Finset.sum_empty]
            | insert a s ha ihs =>
                obtain ⟨hsm, hsval⟩ := ihs
                have ham : f_el a ∈ (PaperLib.SpectralTriple.laplacian S).domain :=
                  (PaperLib.SpectralTriple.laplacian S).domain.smul_mem
                    ((k.choose a.1 : ℂ) * (2 : ℂ) ^ a.1) (hdom_el a)
                have hmem : (∑ j ∈ insert a s, f_el j) ∈
                    (PaperLib.SpectralTriple.laplacian S).domain := by
                  rw [Finset.sum_insert ha]
                  exact (PaperLib.SpectralTriple.laplacian S).domain.add_mem ham hsm
                refine ⟨hmem, ?_⟩
                have harg : (⟨∑ j ∈ insert a s, f_el j, hmem⟩ :
                    (PaperLib.SpectralTriple.laplacian S).domain) =
                    ((k.choose a.1 : ℂ) * (2 : ℂ) ^ a.1) • ⟨_, hdom_el a⟩ + ⟨_, hsm⟩ :=
                  Subtype.ext (by simp [Finset.sum_insert ha, f_el])
                rw [harg, LinearPMap.map_add, LinearPMap.map_smul, hsval, Finset.sum_insert ha]
          obtain ⟨htm, htval⟩ := hsum_dom Finset.univ
          have harg : (⟨PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)
                ⟨x, hxd1⟩, hval1_L⟩ :
              (PaperLib.SpectralTriple.laplacian S).domain) = ⟨_, htm⟩ := Subtype.ext hval1
          rw [harg, htval]
        rw [hsum_L, hval2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_sub, (h1 j).choose_spec]
      rw [hL_sum]
      simp only [smul_add, Finset.sum_add_distrib, smul_smul]
      let term : Fin (k + 2) → H := fun j ↦
        smoothDerivIter S B (2 * (k + 1) - j.1)
          (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega : j.1 ≤ 2 * (k + 1)) hx))
      have hrew1 : ∑ j : Fin (k + 1),
            ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1 * (2 : ℂ)) •
              smoothDerivIter S B (2 * k - j.1 + 1)
                (absDiracPowApply b lam (j.1 + 1) x (sobolevMem_mono (by omega) hx)) =
          ∑ j : Fin (k + 1), ((k.choose j.1 : ℂ) * (2 : ℂ) ^ (j.1 + 1)) • term j.succ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term, Fin.val_succ]
        rw [show 2 * (k + 1) - (j.1 + 1) = 2 * k - j.1 + 1 by omega, pow_succ]
        congr 1; ring
      have hrew2 : ∑ j : Fin (k + 1),
            ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) •
              smoothDerivIter S B (2 * k - j.1 + 2)
                (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega) hx)) =
          ∑ j : Fin (k + 1), ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) • term j.castSucc := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term, Fin.val_castSucc]
        rw [show 2 * (k + 1) - j.1 = 2 * k - j.1 + 2 by omega]
      rw [hrew1, hrew2]
      change _ = ∑ j : Fin (k + 2), (((k + 1).choose j.1 : ℂ) * (2 : ℂ) ^ j.1) • term j
      rw [Fin.sum_univ_succ (f := fun j : Fin (k + 2) ↦
        (((k + 1).choose j.1 : ℂ) * (2 : ℂ) ^ j.1) • term j)]
      have hpascal : ∑ j : Fin (k + 1),
            (((k + 1).choose j.succ.1 : ℂ) * (2 : ℂ) ^ j.succ.1) • term j.succ =
          (∑ j : Fin (k + 1), ((k.choose j.1 : ℂ) * (2 : ℂ) ^ (j.1 + 1)) • term j.succ) +
          ∑ j : Fin (k + 1), ((k.choose (j.1 + 1) : ℂ) * (2 : ℂ) ^ (j.1 + 1)) • term j.succ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ, Nat.choose_succ_succ, Nat.cast_add, add_mul, add_smul]
      rw [hpascal]
      have htail : ∑ j : Fin (k + 1), ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) • term j.castSucc =
          (((k + 1).choose 0 : ℂ) * (2 : ℂ) ^ 0) • term 0 +
          ∑ j : Fin (k + 1), ((k.choose (j.1 + 1) : ℂ) * (2 : ℂ) ^ (j.1 + 1)) • term j.succ := by
        rw [Fin.sum_univ_succ (f := fun j : Fin (k + 1) ↦
            ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) • term j.castSucc),
          Fin.sum_univ_castSucc (f := fun j : Fin (k + 1) ↦
            ((k.choose (j.1 + 1) : ℂ) * (2 : ℂ) ^ (j.1 + 1)) • term j.succ)]
        simp only [Fin.val_zero, Fin.castSucc_zero, Fin.val_last, Nat.choose_zero_right,
          Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
        congr 1
      rw [htail]; simp only [Fin.val_zero]; abel

end SobolevAndNabla

end ConnesMoscovici
end TauCeti
