module

public import PaperLib.Analysis.VonNeumannAlgebra.Gleason
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom

import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The Bunce–Wright Theorem on Finite-Dimensional Complex Hilbert Spaces

This module formalizes projection orthomorphisms between complex Hilbert spaces `H` and `K` and
establishes the **Bunce–Wright theorem** (Bunce–Wright 1993, 1994) for finite-dimensional
complex Hilbert spaces `H` with `3 ≤ Module.finrank ℂ H`, deduced from
`VonNeumannAlgebra.gleason_theorem`. It also establishes the one-dimensional base case
(`dim H = 1`), the identity example on `EuclideanSpace ℂ (Fin 3)`, and a dimension-sharpness
counterexample on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `VonNeumannAlgebra.IsProjOrthomorphism`: projection orthomorphism predicate on
  `{p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)`, with API lemmas
  `isProjOrthomorphism_def`, `isProjOrthomorphism_iff`, `IsProjOrthomorphism.isStarProjection`,
  `IsProjOrthomorphism.map_mul_eq_zero`, `IsProjOrthomorphism.map_add`,
  `IsProjOrthomorphism.map_zero`, `IsProjOrthomorphism.map_one_sub_eq`,
  `IsProjOrthomorphism.map_one_sub`, and `IsJordanStarHom.isProjOrthomorphism`.
* `VonNeumannAlgebra.existsUnique_isJordanStarHom_of_isProjOrthomorphism`: every projection
  orthomorphism from a finite-dimensional complex Hilbert space of dimension `≥ 3` into `K →L[ℂ] K`
  extends uniquely to a Jordan $*$-homomorphism `(H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)`.
* `VonNeumannAlgebra.existsUnique_unital_isJordanStarHom_of_isProjOrthomorphism`: unital corollary
  when `φ 1 = 1`.
* `VonNeumannAlgebra.existsUnique_isJordanStarHom_of_finrank_eq_one`,
  `VonNeumannAlgebra.existsUnique_isJordanStarHom_id_fin_three`,
  `VonNeumannAlgebra.exists_isProjOrthomorphism_not_linear_fin_two`: one-dimensional base case,
  three-dimensional identity example, and `dim = 2` sharpness counterexample.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

universe u v

section ProjOrthomorphism

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A map `φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)` is a **projection
orthomorphism** if it maps $*$-projections to $*$-projections and sends orthogonal pairs
(`p * q = 0`) to orthogonal pairs (`φ p * φ q = 0`) with `φ (p + q) = φ p + φ q`. -/
@[expose] def IsProjOrthomorphism
    (φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)) : Prop :=
  (∀ p, IsStarProjection (φ p)) ∧
  ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
    φ p * φ q = 0 ∧ φ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = φ p + φ q

/-- Definitional unfolding of `VonNeumannAlgebra.IsProjOrthomorphism`. -/
theorem isProjOrthomorphism_def
    (φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)) :
    IsProjOrthomorphism φ =
      ((∀ p, IsStarProjection (φ p)) ∧
        ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
          φ p * φ q = 0 ∧ φ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = φ p + φ q) := rfl

/-- Characterization of `VonNeumannAlgebra.IsProjOrthomorphism`. -/
theorem isProjOrthomorphism_iff
    (φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)) :
    IsProjOrthomorphism φ ↔
      (∀ p, IsStarProjection (φ p)) ∧
      ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
        φ p * φ q = 0 ∧ φ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = φ p + φ q := Iff.rfl

/-- Every value of a projection orthomorphism is a $*$-projection. -/
theorem IsProjOrthomorphism.isStarProjection
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    IsStarProjection (φ p) := hφ.1 p

/-- A projection orthomorphism preserves orthogonality of $*$-projections. -/
theorem IsProjOrthomorphism.map_mul_eq_zero
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) {p q : {p : H →L[ℂ] H // IsStarProjection p}}
    (hpq : p.1 * q.1 = 0) : φ p * φ q = 0 := (hφ.2 p q hpq).1

/-- A projection orthomorphism is additive on orthogonal $*$-projections. -/
theorem IsProjOrthomorphism.map_add
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) {p q : {p : H →L[ℂ] H // IsStarProjection p}}
    (hpq : p.1 * q.1 = 0) :
    φ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = φ p + φ q := (hφ.2 p q hpq).2

/-- A projection orthomorphism vanishes on the zero projection. -/
theorem IsProjOrthomorphism.map_zero
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) :
    φ ⟨0, IsStarProjection.zero _⟩ = 0 := by
  have h := hφ.map_add (p := ⟨0, IsStarProjection.zero _⟩)
    (q := ⟨0, IsStarProjection.zero _⟩) (mul_zero 0)
  have hz : (⟨(0 : H →L[ℂ] H) + 0,
      (IsStarProjection.zero _).add (IsStarProjection.zero _) (mul_zero 0)⟩ :
      {p : H →L[ℂ] H // IsStarProjection p}) = ⟨0, IsStarProjection.zero _⟩ := by
    apply Subtype.ext; exact add_zero 0
  rw [hz] at h
  exact left_eq_add.mp h

/-- Complementarity identity `φ (1 - p) = φ 1 - φ p` for a projection orthomorphism. -/
theorem IsProjOrthomorphism.map_one_sub_eq
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    φ ⟨1 - p.1, p.2.one_sub⟩ = φ ⟨1, IsStarProjection.one _⟩ - φ p := by
  have h := hφ.map_add (p := p) (q := ⟨1 - p.1, p.2.one_sub⟩) p.2.mul_one_sub_self
  have h1 : (⟨p.1 + (1 - p.1), p.2.add p.2.one_sub p.2.mul_one_sub_self⟩ :
      {p : H →L[ℂ] H // IsStarProjection p}) = ⟨1, IsStarProjection.one _⟩ := by
    apply Subtype.ext; exact add_sub_cancel p.1 1
  rw [h1] at h
  exact eq_sub_iff_add_eq'.mpr h.symm

/-- Unital complementarity identity `φ (1 - p) = 1 - φ p` when `φ 1 = 1`. -/
theorem IsProjOrthomorphism.map_one_sub
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) (h1 : φ ⟨1, IsStarProjection.one _⟩ = 1)
    (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    φ ⟨1 - p.1, p.2.one_sub⟩ = 1 - φ p := by
  rw [hφ.map_one_sub_eq p, h1]

/-- Every Jordan $*$-homomorphism restricts on $*$-projections to a projection orthomorphism. -/
theorem IsJordanStarHom.isProjOrthomorphism
    {Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)} (hΦ : IsJordanStarHom Φ) :
    IsProjOrthomorphism (fun p : {p : H →L[ℂ] H // IsStarProjection p} ↦ Φ p.1) := by
  refine ⟨fun p ↦ hΦ.map_isStarProjection p.2, fun p q hpq ↦ ⟨?_, map_add Φ p.1 q.1⟩⟩
  have hqp : q.1 * p.1 = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection p.2 q.2 hpq
  have hanti : Φ p.1 * Φ q.1 + Φ q.1 * Φ p.1 = 0 := by
    rw [← hΦ.map_anticommutator p.1 q.1, hpq, hqp, add_zero, map_zero]
  have haba : Φ p.1 * Φ q.1 * Φ p.1 = 0 := by
    rw [← hΦ.map_aba p.1 q.1, hpq, zero_mul, map_zero]
  have hp_sq : Φ p.1 * Φ p.1 = Φ p.1 := (hΦ.map_isStarProjection p.2).isIdempotentElem.eq
  calc Φ p.1 * Φ q.1
      = Φ p.1 * (Φ p.1 * Φ q.1 + Φ q.1 * Φ p.1) := by
        rw [mul_add, ← mul_assoc, hp_sq, ← mul_assoc, haba, add_zero]
    _ = 0 := by rw [hanti, mul_zero]

end ProjOrthomorphism

section BunceWrightTheorem

private lemma isFiniteProjMeasure_inner_of_isProjOrthomorphism
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) (x : K) :
    IsFiniteProjMeasure (fun p : {p : H →L[ℂ] H // IsStarProjection p} ↦
      (⟪x, φ p x⟫_ℂ).re) ∧
    ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
      ((⟪x, φ p x⟫_ℂ).re : ℂ) = ⟪x, φ p x⟫_ℂ := by
  have hnonneg : ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, 0 ≤ ⟪x, φ p x⟫_ℂ := fun p ↦
    (ContinuousLinearMap.IsPositive.of_isStarProjection (hφ.isStarProjection p)).inner_nonneg_right
      x
  refine ⟨⟨fun p ↦ (Complex.nonneg_iff.mp (hnonneg p)).1, fun p q hpq ↦ ?_⟩, fun p ↦ ?_⟩
  · change (⟪x, φ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ x⟫_ℂ).re =
      (⟪x, φ p x⟫_ℂ).re + (⟪x, φ q x⟫_ℂ).re
    rw [hφ.map_add hpq, add_apply, inner_add_right, Complex.add_re]
  · have him := (Complex.nonneg_iff.mp (hnonneg p)).2
    apply Complex.ext <;> simp [him]

/-- **Bunce–Wright Theorem** (Bunce–Wright 1993, 1994): if `H` is a finite-dimensional complex
Hilbert space with `3 ≤ Module.finrank ℂ H`, `K` is an arbitrary complex Hilbert space, and
`φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)` is a projection orthomorphism, then `φ`
extends uniquely to a Jordan $*$-homomorphism `Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)`. -/
theorem existsUnique_isJordanStarHom_of_isProjOrthomorphism
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) :
    ∃! Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K),
      IsJordanStarHom Φ ∧
      ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, Φ p.1 = φ p := by
  classical
  have hμ : ∀ z : K,
      IsFiniteProjMeasure (fun p : {p : H →L[ℂ] H // IsStarProjection p} ↦
        (⟪z, φ p z⟫_ℂ).re) ∧
      ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
        ((⟪z, φ p z⟫_ℂ).re : ℂ) = ⟪z, φ p z⟫_ℂ :=
    fun z ↦ isFiniteProjMeasure_inner_of_isProjOrthomorphism hφ z
  let f : K → (H →L[ℂ] H) →ₗ[ℂ] ℂ := fun z ↦
    Classical.choose (existsUnique_linearMap_of_isFiniteProjMeasure hdim (hμ z).1).exists
  have hf_proj : ∀ (z : K) (p : {p : H →L[ℂ] H // IsStarProjection p}),
      (f z) p.1 = ⟪z, φ p z⟫_ℂ := fun z p ↦ by
    have hspec := Classical.choose_spec
      (existsUnique_linearMap_of_isFiniteProjMeasure hdim (hμ z).1).exists
    exact (hspec.2 p).trans ((hμ z).2 p)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent ℂ {p : H →L[ℂ] H | IsStarProjection p}
  have hb_top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : b → H →L[ℂ] H)) := by
    rw [Subtype.range_coe, hb_span, span_starProjection_eq_top]
  let B : Module.Basis b ℂ (H →L[ℂ] H) := Module.Basis.mk hb_li hb_top
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K) := B.constr ℂ (fun i : b ↦ φ ⟨i.1, hb_sub i.2⟩)
  have hΦ_basis : ∀ i : b, Φ (B i) = φ ⟨i.1, hb_sub i.2⟩ := fun i ↦ B.constr_basis ℂ _ i
  let Q : K → K → (H →L[ℂ] H) →ₗ[ℂ] ℂ := fun x y ↦
    (4⁻¹ : ℂ) • (f (x + y) - f (x - y) -
      Complex.I • f (x + Complex.I • y) + Complex.I • f (x - Complex.I • y))
  have hQ_proj : ∀ (x y : K) (p : {p : H →L[ℂ] H // IsStarProjection p}),
      Q x y p.1 = ⟪x, φ p y⟫_ℂ := fun x y p ↦ by
    dsimp only [Q]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      smul_eq_mul, hf_proj]
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    ring
  let L : K → K → (H →L[ℂ] H) →ₗ[ℂ] ℂ := fun x y ↦
    { toFun := fun a ↦ ⟪x, Φ a y⟫_ℂ
      map_add' := fun a₁ a₂ ↦ by
        rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c a ↦ by
        rw [map_smul, smul_apply, inner_smul_right]; rfl }
  have hLQ : ∀ x y : K, L x y = Q x y := fun x y ↦ B.ext fun i ↦ by
    change ⟪x, Φ (B i) y⟫_ℂ = Q x y (B i)
    rw [hΦ_basis i]
    have hBi : B i = (⟨i.1, hb_sub i.2⟩ : {p : H →L[ℂ] H // IsStarProjection p}).1 := by
      change (Module.Basis.mk hb_li hb_top) i = i.1
      rw [Module.Basis.coe_mk]
    rw [hBi, hQ_proj x y ⟨i.1, hb_sub i.2⟩]
  have hΦ_proj : ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, Φ p.1 = φ p := fun p ↦ by
    ext y
    apply ext_inner_left ℂ
    intro x
    have hxy := LinearMap.congr_fun (hLQ x y) p.1
    change ⟪x, Φ p.1 y⟫_ℂ = Q x y p.1 at hxy
    rwa [hQ_proj x y p] at hxy
  have hΦ_star : ∀ a : H →L[ℂ] H, Φ (star a) = star (Φ a) := fun a ↦ by
    have hmem : a ∈ Submodule.span ℂ {p : H →L[ℂ] H | IsStarProjection p} := by
      rw [span_starProjection_eq_top]; trivial
    refine Submodule.span_induction (fun p hp ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [star_add, map_add, hx, hy, map_add, star_add])
      (fun c x _ hx ↦ by rw [star_smul, map_smul, hx, map_smul, star_smul]) hmem
    have hp_sa : star p = p := hp.isSelfAdjoint.star_eq
    have hΦp_sa : star (Φ p) = Φ p := by
      change star (Φ (⟨p, hp⟩ : {q : H →L[ℂ] H // IsStarProjection q}).1) = _
      rw [hΦ_proj ⟨p, hp⟩]
      exact (hφ.isStarProjection ⟨p, hp⟩).isSelfAdjoint.star_eq
    rw [hp_sa, hΦp_sa]
  have hΦ_sq : ∀ a : H →L[ℂ] H, IsSelfAdjoint a → Φ (a * a) = Φ a * Φ a := fun a ha ↦ by
    let topAlg : VonNeumannAlgebra H := ⊤
    have hfd : FiniteDimensional ℂ topAlg :=
      FiniteDimensional.of_injective
        topAlg.toStarSubalgebra.toSubalgebra.toSubmodule.subtype Subtype.val_injective
    obtain ⟨S, e, _, he_proj, he_orth, _, ha_sum, _⟩ :=
      exists_spectral_decomp_of_finiteDimensional (M := topAlg)
        (VonNeumannAlgebra.mem_top (x := a)) ha
    have haa : a * a = ∑ μ ∈ S, ((μ : ℂ) * (μ : ℂ)) • e μ := by
      conv_lhs => rw [← ha_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single μ
        (fun ν hν hne ↦ by
          rw [smul_mul_smul_comm, he_orth μ hμ ν hν hne.symm, smul_zero])
        (fun h ↦ (h hμ).elim)]
      rw [smul_mul_smul_comm, (he_proj μ hμ).2.1.isIdempotentElem.eq]
    have hΦ_sq_sum : Φ a * Φ a = ∑ μ ∈ S, ((μ : ℂ) * (μ : ℂ)) • Φ (e μ) := by
      have hΦa : Φ a = ∑ μ ∈ S, (μ : ℂ) • Φ (e μ) := by
        conv_lhs => rw [← ha_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ map_smul Φ (μ : ℂ) (e μ)
      rw [hΦa, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single μ
        (fun ν hν hne ↦ by
          have hμ_eq : Φ (e μ) = φ ⟨e μ, (he_proj μ hμ).2.1⟩ :=
            hΦ_proj ⟨e μ, (he_proj μ hμ).2.1⟩
          have hν_eq : Φ (e ν) = φ ⟨e ν, (he_proj ν hν).2.1⟩ :=
            hΦ_proj ⟨e ν, (he_proj ν hν).2.1⟩
          rw [smul_mul_smul_comm, hμ_eq, hν_eq,
            hφ.map_mul_eq_zero (he_orth μ hμ ν hν hne.symm), smul_zero])
        (fun h ↦ (h hμ).elim)]
      have hμ_eq : Φ (e μ) = φ ⟨e μ, (he_proj μ hμ).2.1⟩ :=
        hΦ_proj ⟨e μ, (he_proj μ hμ).2.1⟩
      rw [smul_mul_smul_comm, hμ_eq,
        (hφ.isStarProjection ⟨e μ, (he_proj μ hμ).2.1⟩).isIdempotentElem.eq]
    rw [haa, map_sum, hΦ_sq_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ map_smul Φ ((μ : ℂ) * (μ : ℂ)) (e μ)
  refine ⟨Φ, ⟨⟨hΦ_star, hΦ_sq⟩, hΦ_proj⟩, fun Ψ ⟨_, hΨ_proj⟩ ↦ ?_⟩
  ext1 a
  have hmem : a ∈ Submodule.span ℂ {p : H →L[ℂ] H | IsStarProjection p} := by
    rw [span_starProjection_eq_top]; trivial
  exact Submodule.span_induction
    (fun p hp ↦ by
      change Ψ p = Φ p
      rw [hΨ_proj ⟨p, hp⟩, hΦ_proj ⟨p, hp⟩])
    (by rw [map_zero, map_zero])
    (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy])
    (fun c x _ hx ↦ by simp only [map_smul, hx]) hmem

/-- **Unital Bunce–Wright Theorem**: if `φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)`
is a projection orthomorphism satisfying `φ 1 = 1` on a finite-dimensional complex Hilbert space
`H` with `3 ≤ Module.finrank ℂ H`, then `φ` extends uniquely to a unital Jordan $*$-homomorphism
`Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K)`. -/
theorem existsUnique_unital_isJordanStarHom_of_isProjOrthomorphism
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ)
    (h1 : φ ⟨1, IsStarProjection.one _⟩ = 1) :
    ∃! Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K),
      IsJordanStarHom Φ ∧
      Φ 1 = 1 ∧
      ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, Φ p.1 = φ p := by
  obtain ⟨Φ, ⟨hΦ_j, hΦ_eq⟩, huniq⟩ :=
    existsUnique_isJordanStarHom_of_isProjOrthomorphism hdim hφ
  refine ⟨Φ, ⟨hΦ_j, ?_, hΦ_eq⟩, fun Ψ ⟨hΨ_j, _, hΨ_eq⟩ ↦ huniq Ψ ⟨hΨ_j, hΨ_eq⟩⟩
  change Φ (⟨1, IsStarProjection.one _⟩ : {p : H →L[ℂ] H // IsStarProjection p}).1 = 1
  rw [hΦ_eq, h1]

end BunceWrightTheorem

section BaseCaseAndSharpness

private lemma eq_zero_or_one_of_isStarProjection_of_finrank_eq_one
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (hdim : Module.finrank ℂ H = 1)
    {p : H →L[ℂ] H} (hp : IsStarProjection p) : p = 0 ∨ p = 1 := by
  have hpos : 0 < Module.finrank ℂ H := by omega
  have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hspan : Submodule.span ℂ {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hdim.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : p v ∈ _)
  have hpv : p v = c • v := hc.symm
  have hidem : p (p v) = p v := by
    change (p * p) v = p v; rw [hp.isIdempotentElem.eq]
  rw [hpv, map_smul, hpv, smul_smul] at hidem
  have hc2 : (c * c - c) • v = 0 := by rw [sub_smul, hidem, sub_self]
  have hc01 : c = 0 ∨ c = 1 := by
    have hmul : c * c - c = 0 := (smul_eq_zero.mp hc2).resolve_right hv
    have hfac : c * (c - 1) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc01 with rfl | rfl
  · left
    ext x
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    simp [hpv]
  · right
    ext x
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    simp [hpv]

/-- **One-dimensional base case**: when `Module.finrank ℂ H = 1`, the only $*$-projections on `H`
are `0` and `1`, so every projection orthomorphism into `K →L[ℂ] K` extends uniquely to a
Jordan $*$-homomorphism. -/
theorem existsUnique_isJordanStarHom_of_finrank_eq_one
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (hdim : Module.finrank ℂ H = 1)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {φ : {p : H →L[ℂ] H // IsStarProjection p} → (K →L[ℂ] K)}
    (hφ : IsProjOrthomorphism φ) :
    ∃! Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K),
      IsJordanStarHom Φ ∧
      ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, Φ p.1 = φ p := by
  have hpos : 0 < Module.finrank ℂ H := by omega
  have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hspan : Submodule.span ℂ {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hdim.symm)
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  let c : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ (⟪v, v⟫_ℂ)⁻¹ * ⟪v, a v⟫_ℂ
      map_add' := fun a b ↦ by
        simp only [add_apply, inner_add_right, mul_add]
      map_smul' := fun r a ↦ by
        simp only [smul_apply, inner_smul_right, smul_eq_mul, RingHom.id_apply]
        ring }
  have ha_eq : ∀ a : H →L[ℂ] H, a = c a • (1 : H →L[ℂ] H) := fun a ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : a v ∈ _)
    have har : a v = r • v := hr.symm
    have hcr : c a = r := by
      dsimp only [c]
      rw [LinearMap.coe_mk, AddHom.coe_mk, har, inner_smul_right, mul_comm r _, ← mul_assoc,
        inv_mul_cancel₀ hvv, one_mul]
    rw [hcr]
    ext x
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    simp only [smul_apply, one_apply_eq_self, map_smul, har, smul_smul, mul_comm t r]
  let P₁ : K →L[ℂ] K := φ ⟨1, IsStarProjection.one _⟩
  have hP₁ : IsStarProjection P₁ := hφ.isStarProjection ⟨1, IsStarProjection.one _⟩
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K) := c.smulRight P₁
  have hc1 : c (1 : H →L[ℂ] H) = 1 := by
    dsimp only [c]
    rw [LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, inv_mul_cancel₀ hvv]
  have hΦ_one : Φ 1 = P₁ := by
    change c (1 : H →L[ℂ] H) • P₁ = P₁
    rw [hc1, one_smul]
  have hΦ_star : ∀ a : H →L[ℂ] H, Φ (star a) = star (Φ a) := fun a ↦ by
    have ha : a = c a • (1 : H →L[ℂ] H) := ha_eq a
    conv_lhs => rw [ha]
    rw [star_smul, star_one, map_smul, hΦ_one]
    conv_rhs => rw [ha]
    rw [map_smul, hΦ_one, star_smul, hP₁.isSelfAdjoint.star_eq]
  have hΦ_sq : ∀ a : H →L[ℂ] H, IsSelfAdjoint a → Φ (a * a) = Φ a * Φ a := fun a _ ↦ by
    have ha : a = c a • (1 : H →L[ℂ] H) := ha_eq a
    conv_lhs => rw [ha]
    rw [smul_mul_smul_comm, mul_one, map_smul, hΦ_one]
    conv_rhs => rw [ha]
    rw [map_smul, hΦ_one, smul_mul_smul_comm, hP₁.isIdempotentElem.eq]
  have hΦ_proj : ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, Φ p.1 = φ p := fun p ↦ by
    rcases eq_zero_or_one_of_isStarProjection_of_finrank_eq_one hdim p.2 with hp0 | hp1
    · have hp_eq : p = ⟨0, IsStarProjection.zero _⟩ := Subtype.ext hp0
      rw [hp_eq, map_zero, hφ.map_zero]
    · have hp_eq : p = ⟨1, IsStarProjection.one _⟩ := Subtype.ext hp1
      rw [hp_eq, hΦ_one]
  refine ⟨Φ, ⟨⟨hΦ_star, hΦ_sq⟩, hΦ_proj⟩, fun Ψ ⟨_, hΨ_proj⟩ ↦ ?_⟩
  ext1 a
  have ha : a = c a • (1 : H →L[ℂ] H) := ha_eq a
  conv_lhs => rw [ha]
  conv_rhs => rw [ha]
  rw [map_smul, map_smul, hΦ_one]
  exact congrArg (c a • ·) (hΨ_proj ⟨1, IsStarProjection.one _⟩)

/-- On `EuclideanSpace ℂ (Fin 3)`, the inclusion `φ p = p.1` is a projection orthomorphism
extending uniquely to `LinearMap.id`. -/
theorem existsUnique_isJordanStarHom_id_fin_three :
    ∃ (φ : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
        IsStarProjection p} →
        (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))),
      3 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) ∧
      IsProjOrthomorphism φ ∧
      ∃! Φ : (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
          (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
        IsJordanStarHom Φ ∧
        ∀ p : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
            IsStarProjection p},
          Φ p.1 = φ p := by
  let H3 := EuclideanSpace ℂ (Fin 3)
  let φ : {p : H3 →L[ℂ] H3 // IsStarProjection p} → (H3 →L[ℂ] H3) := fun p ↦ p.1
  have hφ : IsProjOrthomorphism φ := ⟨fun p ↦ p.2, fun _ _ hpq ↦ ⟨hpq, rfl⟩⟩
  refine ⟨φ, by rw [finrank_euclideanSpace_fin], hφ, LinearMap.id,
    ⟨⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩, fun Ψ ⟨_, hΨ⟩ ↦ ?_⟩
  ext1 a
  have hmem : a ∈ Submodule.span ℂ {p : H3 →L[ℂ] H3 | IsStarProjection p} := by
    rw [span_starProjection_eq_top]; trivial
  exact Submodule.span_induction
    (fun p hp ↦ by simpa [φ] using hΨ ⟨p, hp⟩)
    (by simp)
    (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy])
    (fun c x _ hx ↦ by simp only [map_smul, hx]) hmem

private lemma isStarProjection_rankOne_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : H} (hv : ‖v‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ v v) := by
  refine ⟨?_, (InnerProductSpace.isSymmetric_rankOne_self v).isSelfAdjoint⟩
  change InnerProductSpace.rankOne ℂ v v * InnerProductSpace.rankOne ℂ v v =
    InnerProductSpace.rankOne ℂ v v
  ext x
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  change InnerProductSpace.rankOne ℂ v v (InnerProductSpace.rankOne ℂ v v x) =
    InnerProductSpace.rankOne ℂ v v x
  rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, hvv,
    mul_one]

/-- **Dimension sharpness (`dim = 2`)**: on `EuclideanSpace ℂ (Fin 2)` (`finrank = 2 < 3`), there
exists a projection orthomorphism `φ` into
`(EuclideanSpace ℂ (Fin 2)) →L[ℂ] (EuclideanSpace ℂ (Fin 2))` that does not extend to any
`ℂ`-linear map (and in particular not to any Jordan $*$-homomorphism). -/
theorem exists_isProjOrthomorphism_not_linear_fin_two :
    ∃ (φ : {p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) //
        IsStarProjection p} →
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      IsProjOrthomorphism φ ∧
      ¬ ∃ Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        ∀ p : {p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) //
            IsStarProjection p},
          Φ p.1 = φ p := by
  classical
  let H2 := EuclideanSpace ℂ (Fin 2)
  let e0 : H2 := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : H2 := EuclideanSpace.single 1 (1 : ℂ)
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have he1_norm : ‖e1‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
  have he01 : ⟪e0, e1⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e1, e0⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (1 : Fin 2) ≠ 0)
  have h00 : ⟪e0, e0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he0_norm]; norm_num
  have h11 : ⟪e1, e1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he1_norm]; norm_num
  let q0 : H2 →L[ℂ] H2 := InnerProductSpace.rankOne ℂ e0 e0
  let q1 : H2 →L[ℂ] H2 := 1 - q0
  have hq0_proj : IsStarProjection q0 := isStarProjection_rankOne_unit he0_norm
  have hq1_proj : IsStarProjection q1 := hq0_proj.one_sub
  have hq01 : q0 * q1 = 0 := hq0_proj.mul_one_sub_self
  have hq10 : q1 * q0 = 0 := hq0_proj.one_sub_mul_self
  have hq_sum01 : q0 + q1 = 1 := add_sub_cancel q0 1
  have hq_sum10 : q1 + q0 = 1 := by rw [add_comm, hq_sum01]
  let S : (H2 →L[ℂ] H2) → Prop := fun p ↦
    1 / 2 < (⟪e0, p e0⟫_ℂ).re ∨
      ((⟪e0, p e0⟫_ℂ).re = 1 / 2 ∧ WellOrderingRel p (1 - p))
  have hS_comp : ∀ p : H2 →L[ℂ] H2, IsStarProjection p → p ≠ 0 →
      (S (1 - p) ↔ ¬ S p) := fun p hp hp0 ↦ by
    have hne : p ≠ 1 - p := fun h ↦ by
      have hp0' : p = 0 := by
        calc p = p * p := hp.isIdempotentElem.eq.symm
          _ = p * (1 - p) := by nth_rw 2 [h]
          _ = 0 := hp.mul_one_sub_self
      exact hp0 hp0'
    have hre_comp : (⟪e0, (1 - p) e0⟫_ℂ).re = 1 - (⟪e0, p e0⟫_ℂ).re := by
      rw [sub_apply, one_apply_eq_self, inner_sub_right,
        Complex.sub_re, h00, Complex.one_re]
    have hwo : WellOrderingRel (1 - p) p ↔ ¬ WellOrderingRel p (1 - p) := by
      constructor
      · intro h1 h2
        exact (asymm_of WellOrderingRel h1) h2
      · intro hnot
        rcases trichotomous_of WellOrderingRel p (1 - p) with h | h | h
        · exact (hnot h).elim
        · exact (hne h).elim
        · exact h
    dsimp only [S]
    rw [hre_comp, show (1 : H2 →L[ℂ] H2) - (1 - p) = p from sub_sub_cancel 1 p]
    rcases lt_trichotomy (⟪e0, p e0⟫_ℂ).re (1 / 2) with hlt | heq | hgt
    · constructor
      · intro _ h; rcases h with h1 | ⟨h2, _⟩ <;> linarith
      · intro _; left; linarith
    · rw [heq]
      constructor
      · rintro (h1 | ⟨_, h2⟩)
        · linarith
        · rintro (h3 | ⟨_, h4⟩)
          · linarith
          · exact (hwo.mp h2) h4
      · intro hnot
        right
        refine ⟨by ring, hwo.mpr fun h4 ↦ hnot (Or.inr ⟨rfl, h4⟩)⟩
    · constructor
      · rintro (h1 | ⟨h2, _⟩) <;> linarith
      · intro hnot; exact (hnot (Or.inl hgt)).elim
  let φ : {p : H2 →L[ℂ] H2 // IsStarProjection p} → (H2 →L[ℂ] H2) := fun p ↦
    if p.1 = 0 then 0
    else if p.1 = 1 then 1
    else if S p.1 then q0
    else q1
  have hdim2_sum_one : ∀ p q : {p : H2 →L[ℂ] H2 // IsStarProjection p},
      p.1 ≠ 0 → q.1 ≠ 0 → p.1 * q.1 = 0 → p.1 + q.1 = 1 := by
    intro p q hpne hqne hpq
    have hqp : q.1 * p.1 = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection p.2 q.2 hpq
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H2, p.1 x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hpne (ContinuousLinearMap.ext h)
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : H2, q.1 y₀ ≠ 0 := by
      by_contra h; push Not at h; exact hqne (ContinuousLinearMap.ext h)
    let u : H2 := p.1 x₀
    let v : H2 := q.1 y₀
    have huv : ⟪u, v⟫_ℂ = 0 := by
      calc ⟪u, v⟫_ℂ = ⟪p.1 x₀, q.1 y₀⟫_ℂ := rfl
        _ = ⟪x₀, p.1.adjoint (q.1 y₀)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪x₀, (p.1 * q.1) y₀⟫_ℂ := by
              rw [show p.1.adjoint = star p.1 from rfl, p.2.isSelfAdjoint.star_eq]; rfl
        _ = 0 := by rw [hpq]; simp
    have hli : LinearIndependent ℂ ![u, v] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have ha0 : a 0 • u + a 1 • v = 0 := by simpa [Fin.sum_univ_two] using ha
      have h0 : ⟪u, a 0 • u + a 1 • v⟫_ℂ = 0 := by rw [ha0, inner_zero_right]
      have h1 : ⟪v, a 0 • u + a 1 • v⟫_ℂ = 0 := by rw [ha0, inner_zero_right]
      have huv' : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
      simp only [inner_add_right, inner_smul_right, huv, huv', mul_zero, add_zero, zero_add]
        at h0 h1
      intro i
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr hx₀)
      · exact (mul_eq_zero.mp h1).resolve_right (inner_self_ne_zero.mpr hy₀)
    have hspan : Submodule.span ℂ (Set.range ![u, v]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp [H2]))
    have hpu : (p.1 + q.1) u = u := by
      have hp1 : p.1 (p.1 x₀) = p.1 x₀ :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T x₀) p.2.isIdempotentElem.eq
      have hq1 : q.1 (p.1 x₀) = 0 :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T x₀) hqp
      simp [u, hp1, hq1]
    have hqv : (p.1 + q.1) v = v := by
      have hp1 : p.1 (q.1 y₀) = 0 :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T y₀) hpq
      have hq1 : q.1 (q.1 y₀) = q.1 y₀ :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T y₀) q.2.isIdempotentElem.eq
      simp [v, hp1, hq1]
    apply ContinuousLinearMap.ext
    intro z
    have hz : z ∈ Submodule.span ℂ (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        change (p.1 + q.1) (a + b) = a + b
        rw [map_add]
        exact congrArg₂ (· + ·) ha hb)
      (fun c a _ ha ↦ by
        change (p.1 + q.1) (c • a) = c • a
        rw [map_smul]
        exact congrArg (c • ·) ha) hz
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> [exact hpu; exact hqv]
  have h1ne0 : (1 : H2 →L[ℂ] H2) ≠ 0 := fun h ↦ by
    have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
    rw [one_apply_eq_self, zero_apply, inner_zero_right, h00] at this
    norm_num at this
  have hφ_zero : φ ⟨0, IsStarProjection.zero _⟩ = 0 := by
    dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hφ_one : φ ⟨1, IsStarProjection.one _⟩ = 1 := by
    dsimp only [φ]
    rw [ite_eq_right_iff.mpr fun h ↦ (h1ne0 h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hφ : IsProjOrthomorphism φ := by
    refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · dsimp only [φ]
      split_ifs
      · exact IsStarProjection.zero _
      · exact IsStarProjection.one _
      · exact hq0_proj
      · exact hq1_proj
    · by_cases hp0 : p.1 = 0
      · have hp_eq : p = ⟨0, IsStarProjection.zero _⟩ := Subtype.ext hp0
        have hφp : φ p = 0 := by rw [hp_eq, hφ_zero]
        have hsum_eq : (⟨p.1 + q.1, p.2.add q.2 hpq⟩ :
            {p : H2 →L[ℂ] H2 // IsStarProjection p}) = q := Subtype.ext (by simp [hp0])
        rw [hφp, hsum_eq, zero_mul, zero_add]; exact ⟨rfl, rfl⟩
      · by_cases hq0_eq : q.1 = 0
        · have hq_eq : q = ⟨0, IsStarProjection.zero _⟩ := Subtype.ext hq0_eq
          have hφq : φ q = 0 := by rw [hq_eq, hφ_zero]
          have hsum_eq : (⟨p.1 + q.1, p.2.add q.2 hpq⟩ :
              {p : H2 →L[ℂ] H2 // IsStarProjection p}) = p := Subtype.ext (by simp [hq0_eq])
          rw [hφq, hsum_eq, mul_zero, add_zero]; exact ⟨rfl, rfl⟩
        · have hsum1 := hdim2_sum_one p q hp0 hq0_eq hpq
          have hsum_eq : (⟨p.1 + q.1, p.2.add q.2 hpq⟩ :
              {p : H2 →L[ℂ] H2 // IsStarProjection p}) = ⟨1, IsStarProjection.one _⟩ :=
            Subtype.ext hsum1
          have hq_eq : q.1 = 1 - p.1 := eq_sub_of_add_eq' hsum1
          have hp1 : p.1 ≠ 1 := fun h ↦ hq0_eq (by rw [hq_eq, h, sub_self])
          have hq1_ne : q.1 ≠ 1 := fun h ↦ hp0 (by
            rw [h] at hsum1; simpa using eq_sub_of_add_eq hsum1)
          have hcomp := hS_comp p.1 p.2 hp0
          rw [← hq_eq] at hcomp
          rw [hsum_eq, hφ_one]
          by_cases hSp : S p.1
          · have hnSq : ¬ S q.1 := fun hq ↦ (hcomp.mp hq) hSp
            have hφp : φ p = q0 := by
              dsimp only [φ]
              rw [ite_eq_right_iff.mpr fun h ↦ (hp0 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim,
                ite_eq_left_iff.mpr fun h ↦ (h hSp).elim]
            have hφq : φ q = q1 := by
              dsimp only [φ]
              rw [ite_eq_right_iff.mpr fun h ↦ (hq0_eq h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hq1_ne h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hnSq h).elim]
            rw [hφp, hφq]
            exact ⟨hq01, hq_sum01.symm⟩
          · have hSq : S q.1 := hcomp.mpr hSp
            have hφp : φ p = q1 := by
              dsimp only [φ]
              rw [ite_eq_right_iff.mpr fun h ↦ (hp0 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hSp h).elim]
            have hφq : φ q = q0 := by
              dsimp only [φ]
              rw [ite_eq_right_iff.mpr fun h ↦ (hq0_eq h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hq1_ne h).elim,
                ite_eq_left_iff.mpr fun h ↦ (h hSq).elim]
            rw [hφp, hφq]
            exact ⟨hq10, hq_sum10.symm⟩
  refine ⟨φ, hφ, fun ⟨Φ, hΦ⟩ ↦ ?_⟩
  let c2 : ℝ := 1 / 2
  let c3 : ℝ := Real.sqrt 3 / 2
  have hc2sq : (c2 : ℂ) * (c2 : ℂ) = (1 / 4 : ℂ) := by dsimp [c2]; norm_num
  have hc3sq : (c3 : ℂ) * (c3 : ℂ) = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : c3 * c3 = (3 / 4 : ℝ) := by
      dsimp [c3]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [hr]; norm_num
  let wp : H2 := (c3 : ℂ) • e0 + (c2 : ℂ) • e1
  let wm : H2 := (c3 : ℂ) • e0 - (c2 : ℂ) • e1
  have hwp_norm : ‖wp‖ = 1 := by
    have hsq : ‖wp‖ ^ 2 = (1 : ℝ) := by
      have hre : ⟪wp, wp⟫_ℂ = 1 := by
        simp only [wp, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          h00, h11, he01, he10, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
        rw [mul_one, mul_one, hc3sq, hc2sq]; norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) wp, hre]; norm_num
    nlinarith [norm_nonneg wp]
  have hwm_norm : ‖wm‖ = 1 := by
    have hsq : ‖wm‖ ^ 2 = (1 : ℝ) := by
      have hre : ⟪wm, wm⟫_ℂ = 1 := by
        simp only [wm, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          h00, h11, he01, he10, mul_zero, sub_zero, zero_sub, Complex.conj_ofReal]
        rw [mul_one, mul_one, mul_neg, sub_neg_eq_add, hc3sq, hc2sq]; norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) wm, hre]; norm_num
    nlinarith [norm_nonneg wm]
  let pe0 : {p : H2 →L[ℂ] H2 // IsStarProjection p} :=
    ⟨InnerProductSpace.rankOne ℂ e0 e0, isStarProjection_rankOne_unit he0_norm⟩
  let pe1 : {p : H2 →L[ℂ] H2 // IsStarProjection p} :=
    ⟨InnerProductSpace.rankOne ℂ e1 e1, isStarProjection_rankOne_unit he1_norm⟩
  let pwp : {p : H2 →L[ℂ] H2 // IsStarProjection p} :=
    ⟨InnerProductSpace.rankOne ℂ wp wp, isStarProjection_rankOne_unit hwp_norm⟩
  let pwm : {p : H2 →L[ℂ] H2 // IsStarProjection p} :=
    ⟨InnerProductSpace.rankOne ℂ wm wm, isStarProjection_rankOne_unit hwm_norm⟩
  have hpe0_00 : ⟪e0, pe0.1 e0⟫_ℂ = 1 := by
    simp [pe0, InnerProductSpace.rankOne_apply, he0_norm]
  have hpe0_11 : ⟪e1, pe0.1 e1⟫_ℂ = 0 := by
    simp [pe0, InnerProductSpace.rankOne_apply, he01]
  have hpe1_00 : ⟪e0, pe1.1 e0⟫_ℂ = 0 := by
    simp [pe1, InnerProductSpace.rankOne_apply, he10]
  have hpe1_11 : ⟪e1, pe1.1 e1⟫_ℂ = 1 := by
    simp [pe1, InnerProductSpace.rankOne_apply, he1_norm]
  have hpwp_00 : ⟪e0, pwp.1 e0⟫_ℂ = (3 / 4 : ℂ) := by
    simp only [pwp, wp, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
      inner_add_right, inner_smul_right, h00, he10, he01, mul_zero, mul_one, add_zero,
      Complex.conj_ofReal]
    rw [hc3sq]
  have hpwm_00 : ⟪e0, pwm.1 e0⟫_ℂ = (3 / 4 : ℂ) := by
    simp only [pwm, wm, InnerProductSpace.rankOne_apply, inner_sub_left, inner_smul_left,
      inner_sub_right, inner_smul_right, h00, he10, he01, mul_zero, mul_one, sub_zero,
      Complex.conj_ofReal]
    rw [hc3sq]
  have hpe0_val : φ pe0 = q0 := by
    have hne0 : pe0.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
      rw [hpe0_00, zero_apply, inner_zero_right] at this; norm_num at this
    have hne1 : pe0.1 ≠ 1 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e1, T e1⟫_ℂ) h
      rw [hpe0_11, one_apply_eq_self, h11] at this; norm_num at this
    have hS : S pe0.1 := Or.inl (by rw [hpe0_00, Complex.one_re]; norm_num)
    dsimp only [φ]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hS).elim]
  have hpe1_val : φ pe1 = q1 := by
    have hne0 : pe1.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e1, T e1⟫_ℂ) h
      rw [hpe1_11, zero_apply, inner_zero_right] at this; norm_num at this
    have hne1 : pe1.1 ≠ 1 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
      rw [hpe1_00, one_apply_eq_self, h00] at this; norm_num at this
    have hnS : ¬ S pe1.1 := by
      rintro (h1 | ⟨h2, _⟩) <;>
        · rw [hpe1_00, Complex.zero_re] at *; norm_num at *
    dsimp only [φ]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnS h).elim]
  have hpwp_val : φ pwp = q0 := by
    have hne0 : pwp.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
      rw [hpwp_00, zero_apply, inner_zero_right] at this; norm_num at this
    have hne1 : pwp.1 ≠ 1 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
      rw [hpwp_00, one_apply_eq_self, h00] at this; norm_num at this
    have hS : S pwp.1 := Or.inl (by rw [hpwp_00]; norm_num)
    dsimp only [φ]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hS).elim]
  have hpwm_val : φ pwm = q0 := by
    have hne0 : pwm.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
      rw [hpwm_00, zero_apply, inner_zero_right] at this; norm_num at this
    have hne1 : pwm.1 ≠ 1 := fun h ↦ by
      have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
      rw [hpwm_00, one_apply_eq_self, h00] at this; norm_num at this
    have hS : S pwm.1 := Or.inl (by rw [hpwm_00]; norm_num)
    dsimp only [φ]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hS).elim]
  have hlin_rel : (2 : ℂ) • pwp.1 + (2 : ℂ) • pwm.1 = (3 : ℂ) • pe0.1 + pe1.1 := by
    apply ContinuousLinearMap.ext
    intro z
    have hwp_z : pwp.1 z =
        ((c3 : ℂ) * ⟪e0, z⟫_ℂ + (c2 : ℂ) * ⟪e1, z⟫_ℂ) • ((c3 : ℂ) • e0 + (c2 : ℂ) • e1) := by
      simp only [pwp, wp, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
        Complex.conj_ofReal]
    have hwm_z : pwm.1 z =
        ((c3 : ℂ) * ⟪e0, z⟫_ℂ - (c2 : ℂ) * ⟪e1, z⟫_ℂ) • ((c3 : ℂ) • e0 - (c2 : ℂ) • e1) := by
      simp only [pwm, wm, InnerProductSpace.rankOne_apply, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal]
    have hcomb : ∀ (α β : ℂ) (u v : H2),
        (2 : ℂ) • ((α + β) • (u + v)) + (2 : ℂ) • ((α - β) • (u - v)) =
          (4 : ℂ) • (α • u + β • v) := fun α β u v ↦ by
      simp only [smul_add, smul_sub, add_smul, sub_smul, smul_smul]
      module
    have hc3_z : ((c3 : ℂ) * ⟪e0, z⟫_ℂ) • ((c3 : ℂ) • e0) = ((3 / 4 : ℂ) * ⟪e0, z⟫_ℂ) • e0 := by
      rw [smul_smul]; congr 1
      calc (c3 : ℂ) * ⟪e0, z⟫_ℂ * (c3 : ℂ) = ((c3 : ℂ) * (c3 : ℂ)) * ⟪e0, z⟫_ℂ := by ring
        _ = (3 / 4 : ℂ) * ⟪e0, z⟫_ℂ := by rw [hc3sq]
    have hc2_z : ((c2 : ℂ) * ⟪e1, z⟫_ℂ) • ((c2 : ℂ) • e1) = ((1 / 4 : ℂ) * ⟪e1, z⟫_ℂ) • e1 := by
      rw [smul_smul]; congr 1
      calc (c2 : ℂ) * ⟪e1, z⟫_ℂ * (c2 : ℂ) = ((c2 : ℂ) * (c2 : ℂ)) * ⟪e1, z⟫_ℂ := by ring
        _ = (1 / 4 : ℂ) * ⟪e1, z⟫_ℂ := by rw [hc2sq]
    change (2 : ℂ) • pwp.1 z + (2 : ℂ) • pwm.1 z = (3 : ℂ) • pe0.1 z + pe1.1 z
    rw [hwp_z, hwm_z, hcomb, hc3_z, hc2_z]
    have hpe0_z : pe0.1 z = ⟪e0, z⟫_ℂ • e0 := InnerProductSpace.rankOne_apply e0 e0 z
    have hpe1_z : pe1.1 z = ⟪e1, z⟫_ℂ • e1 := InnerProductSpace.rankOne_apply e1 e1 z
    rw [hpe0_z, hpe1_z]
    module
  have hΦ_rel := congrArg Φ hlin_rel
  rw [map_add, map_add, map_smul, map_smul, map_smul, hΦ pwp, hΦ pwm, hΦ pe0, hΦ pe1,
    hpwp_val, hpwm_val, hpe0_val, hpe1_val] at hΦ_rel
  have hcontra := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) hΦ_rel
  have hq0_00 : ⟪e0, q0 e0⟫_ℂ = 1 := by
    simp [q0, InnerProductSpace.rankOne_apply, he0_norm]
  have hq1_00 : ⟪e0, q1 e0⟫_ℂ = 0 := by
    rw [sub_apply, one_apply_eq_self, inner_sub_right, h00, hq0_00, sub_self]
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, hq0_00, hq1_00] at hcontra
  norm_num at hcontra

end BaseCaseAndSharpness

end VonNeumannAlgebra
