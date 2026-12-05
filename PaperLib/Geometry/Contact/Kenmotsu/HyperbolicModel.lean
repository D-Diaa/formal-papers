/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.Kenmotsu.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic

/-!
# Hyperbolic Upper Half-Space Model of Kenmotsu Space Forms

Constructs the canonical Kenmotsu almost contact metric structure on the odd-dimensional
hyperbolic upper half-space `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n)))` (`ℍ²ⁿ⁺¹`)
with `ξ = -t ∂_t`, `η = -t⁻¹ dt`, and `φ` given by the standard complex structure on `ℝ²ⁿ`.
Proves that it is Kenmotsu and a Kenmotsu space form of constant `φ`-sectional curvature `c = -1`,
together with a negative witness showing flat `ℝ³` with its standard cosymplectic structure is not
Kenmotsu.

## Main declarations
- `Contact.Kenmotsu.upperHalfSpaceKenmotsuStructure`: canonical Kenmotsu structure on `ℍ²ⁿ⁺¹`.
- `Contact.Kenmotsu.upperHalfSpaceKenmotsuStructure_ξ`,
  `Contact.Kenmotsu.upperHalfSpaceKenmotsuStructure_η_apply`,
  `Contact.Kenmotsu.upperHalfSpaceKenmotsuStructure_φ_snd`,
  `Contact.Kenmotsu.upperHalfSpaceKenmotsuStructure_φ_fst`: `@[simp]` evaluation API.
- `Contact.Kenmotsu.isKenmotsu_upperHalfSpaceKenmotsuStructure`: positive Kenmotsu witness.
- `Contact.Kenmotsu.isKenmotsuSpaceForm_upperHalfSpaceKenmotsuStructure`: Kenmotsu space form
  witness with `c = -1`.
- `Contact.Kenmotsu.not_isKenmotsu_standardCosymplecticR3`: negative cosymplectic witness on `ℝ³`.
-/

public section

open Bundle CovariantDerivative FiberBundle Module TauCeti.Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Contact.Kenmotsu

private def uhsSwapEvenOdd (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun i := if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  invFun i := if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.1 % 2 = 0
    · simp [h, show ¬ (i.1 + 1) % 2 = 0 by omega]
    · simp [h, show (i.1 - 1) % 2 = 0 by omega]; omega
  right_inv i := by
    ext; dsimp only
    by_cases h : i.1 % 2 = 0
    · simp [h, show ¬ (i.1 + 1) % 2 = 0 by omega]
    · simp [h, show (i.1 - 1) % 2 = 0 by omega]; omega

private theorem uhsSwapEvenOdd_mod (n : ℕ) (i : Fin (2 * n)) :
    (uhsSwapEvenOdd n i).1 % 2 = 0 ↔ i.1 % 2 ≠ 0 := by
  simp only [uhsSwapEvenOdd, Equiv.coe_fn_mk]
  by_cases h : i.1 % 2 = 0 <;> simp [h] <;> omega

private def uhsJ0 (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) where
  toLinearMap :=
    { toFun v := WithLp.toLp 2 fun i : Fin (2 * n) ↦
        if i.1 % 2 = 0 then -v (uhsSwapEvenOdd n i) else v (uhsSwapEvenOdd n i)
      map_add' u v := by
        ext i; dsimp only [WithLp.ofLp_toLp, PiLp.add_apply]; split_ifs <;> ring
      map_smul' c v := by
        ext i; dsimp only [WithLp.ofLp_toLp, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hterm : ∀ i : Fin (2 * n),
        ‖(if i.1 % 2 = 0 then -v (uhsSwapEvenOdd n i) else v (uhsSwapEvenOdd n i))‖ ^ 2 =
          ‖v (uhsSwapEvenOdd n i)‖ ^ 2 := by
      intro i; split_ifs <;> simp
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hterm] using
      Equiv.sum_comp (uhsSwapEvenOdd n) (fun j : Fin (2 * n) ↦ ‖v j‖ ^ 2)

private theorem uhsJ0_sq (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    uhsJ0 n (uhsJ0 n v) = -v := by
  ext i
  have hinv : uhsSwapEvenOdd n (uhsSwapEvenOdd n i) = i := (uhsSwapEvenOdd n).left_inv i
  change (if i.1 % 2 = 0 then
      -(if (uhsSwapEvenOdd n i).1 % 2 = 0 then
          -v (uhsSwapEvenOdd n (uhsSwapEvenOdd n i))
        else v (uhsSwapEvenOdd n (uhsSwapEvenOdd n i)))
    else
      if (uhsSwapEvenOdd n i).1 % 2 = 0 then
        -v (uhsSwapEvenOdd n (uhsSwapEvenOdd n i))
      else v (uhsSwapEvenOdd n (uhsSwapEvenOdd n i))) = -v i
  rw [hinv]
  by_cases hi : i.1 % 2 = 0
  · have hmod : (uhsSwapEvenOdd n i).1 % 2 ≠ 0 := mt (uhsSwapEvenOdd_mod n i).mp (not_not.mpr hi)
    simp [hi, hmod]
  · have hmod : (uhsSwapEvenOdd n i).1 % 2 = 0 := (uhsSwapEvenOdd_mod n i).mpr hi
    simp [hi, hmod]

private abbrev UHSHoriz (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

private abbrev UHSModel (n : ℕ) := WithLp 2 (UHSHoriz n × ℝ)

private def uhsPhiModel (n : ℕ) : UHSModel n →L[ℝ] UHSModel n :=
  { toFun := fun p ↦ WithLp.toLp 2 (uhsJ0 n p.fst, 0)
    map_add' := fun u v ↦ by
      apply (WithLp.ext_iff 2).2
      exact Prod.ext (by simp [map_add]) (by simp)
    map_smul' := fun c v ↦ by
      apply (WithLp.ext_iff 2).2
      exact Prod.ext (by simp [map_smul]) (by simp)
    cont := by
      have h1 : Continuous (fun p : UHSModel n ↦ (uhsJ0 n p.fst, (0 : ℝ))) :=
        ((uhsJ0 n).continuous.comp (WithLp.continuous_fst 2 _ _)).prodMk continuous_const
      exact (WithLp.prod_continuous_toLp 2 (UHSHoriz n) ℝ).comp h1 }

@[simp]
private theorem uhsPhiModel_apply (n : ℕ) (p : UHSModel n) :
    uhsPhiModel n p = WithLp.toLp 2 (uhsJ0 n p.fst, 0) := rfl

private theorem uhsPhiModel_sq (n : ℕ) (p : UHSModel n) :
    uhsPhiModel n (uhsPhiModel n p) = -p + p.snd • WithLp.toLp 2 (0, 1) := by
  apply (WithLp.ext_iff 2).2
  ext
  · simp [uhsJ0_sq]
  · simp

private theorem inner_uhsPhiModel (n : ℕ) (u v : UHSModel n) :
    inner ℝ (uhsPhiModel n u) (uhsPhiModel n v) = inner ℝ u v - u.snd * v.snd := by
  rw [uhsPhiModel_apply, uhsPhiModel_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply u v]
  simp only [LinearIsometry.inner_map_map, RCLike.inner_apply, conj_trivial]
  change inner ℝ u.fst v.fst + 0 * 0 = inner ℝ u.fst v.fst + v.snd * u.snd - u.snd * v.snd
  ring

private def uhsPhi (n : ℕ) (x : TauCeti.UpperHalfSpace (UHSHoriz n)) :
    TangentSpace 𝓘(ℝ, UHSModel n) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, UHSModel n) x where
  toFun u := (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x).symm
    (uhsPhiModel n (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x u))
  map_add' u v := by simp [map_add]
  map_smul' c u := by simp [map_smul]

@[simp]
private theorem uhsPhi_apply (n : ℕ) (x : TauCeti.UpperHalfSpace (UHSHoriz n))
    (u : TangentSpace 𝓘(ℝ, UHSModel n) x) :
    uhsPhi n x u = (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x).symm
      (uhsPhiModel n (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x u)) := rfl

private def uhsXi (n : ℕ) (x : TauCeti.UpperHalfSpace (UHSHoriz n)) :
    TangentSpace 𝓘(ℝ, UHSModel n) x :=
  -TauCeti.UpperHalfSpace.height x •
    TauCeti.UpperHalfSpace.constantField (WithLp.toLp 2 (0, (1 : ℝ))) x

private def uhsEta (n : ℕ) (x : TauCeti.UpperHalfSpace (UHSHoriz n)) :
    Module.Dual ℝ (TangentSpace 𝓘(ℝ, UHSModel n) x) where
  toFun u :=
    -(TauCeti.UpperHalfSpace.height x)⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x u).snd
  map_add' u v := by simp only [map_add, WithLp.add_snd]; ring
  map_smul' c u := by simp only [map_smul, WithLp.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
private theorem uhsEta_apply (n : ℕ) (x : TauCeti.UpperHalfSpace (UHSHoriz n))
    (u : TangentSpace 𝓘(ℝ, UHSModel n) x) :
    uhsEta n x u =
      -(TauCeti.UpperHalfSpace.height x)⁻¹ *
        (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x u).snd := rfl

private theorem contMDiff_uhsHeight (n : ℕ) :
    ContMDiff 𝓘(ℝ, UHSModel n) 𝓘(ℝ) ∞
      (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦ TauCeti.UpperHalfSpace.height x) := by
  have heq : (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦ TauCeti.UpperHalfSpace.height x) =
      (WithLp.sndL 2 ℝ (UHSHoriz n) ℝ) ∘ TauCeti.UpperHalfSpace.coe := by
    funext x; simp
  rw [heq]
  exact (WithLp.sndL 2 ℝ (UHSHoriz n) ℝ).contDiff.contMDiff.comp
    (TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top)

private theorem uhsPhi_constantField (n : ℕ) (v : UHSModel n)
    (x : TauCeti.UpperHalfSpace (UHSHoriz n)) :
    uhsPhi n x (TauCeti.UpperHalfSpace.constantField v x) =
      TauCeti.UpperHalfSpace.constantField (uhsPhiModel n v) x := by
  simp [uhsPhi_apply]

/-- The canonical Kenmotsu almost contact metric structure on the hyperbolic upper half-space
`TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n)))` (`ℍ²ⁿ⁺¹`), with
`ξ = -t ∂_t`, `η = -t⁻¹ dt`, and `φ` given by the standard complex structure on `ℝ²ⁿ`. -/
def upperHalfSpaceKenmotsuStructure (n : ℕ) :
    AlmostContactMetricStructure 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n)))) where
  toAlmostContact x :=
    { φ := uhsPhi n x
      ξ := uhsXi n x
      η := uhsEta n x
      η_ξ := by
        simp only [uhsEta_apply, uhsXi, map_smul,
          TauCeti.UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
          WithLp.toLp_snd, smul_eq_mul, mul_one]
        field_simp [(TauCeti.UpperHalfSpace.height_pos x).ne']
      φ_apply_φ u := by
        apply (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x).injective
        simp only [uhsPhi_apply, uhsEta_apply, uhsXi, map_add, map_neg,
          map_smul, ContinuousLinearEquiv.apply_symm_apply, uhsPhiModel_sq,
          TauCeti.UpperHalfSpace.constantField_apply]
        have hmul : (-(TauCeti.UpperHalfSpace.height x)⁻¹ *
            (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x u).snd) *
              -TauCeti.UpperHalfSpace.height x =
            (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x u).snd := by
          field_simp [(TauCeti.UpperHalfSpace.height_pos x).ne']
        rw [smul_smul, hmul] }
  contMDiff_ξ := by
    have heq : (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦
        (⟨x, uhsXi n x⟩ :
          TangentBundle 𝓘(ℝ, UHSModel n) (TauCeti.UpperHalfSpace (UHSHoriz n)))) =
        fun x ↦ ⟨x, (-TauCeti.UpperHalfSpace.height x) •
          TauCeti.UpperHalfSpace.constantField (WithLp.toLp 2 (0, (1 : ℝ))) x⟩ := rfl
    rw [heq]
    exact (contMDiff_uhsHeight n).neg.smul_section
      (TauCeti.UpperHalfSpace.contMDiff_constantField _)
  contMDiff_φ_apply X hX := by
    let b := stdOrthonormalBasis ℝ (UHSModel n)
    have hcoeff : ∀ i, ContMDiff 𝓘(ℝ, UHSModel n) 𝓘(ℝ) ∞
        (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦
          inner ℝ (b i) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x))) := by
      intro i
      have heq : (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦
            inner ℝ (b i) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x))) =
          fun x ↦ TauCeti.UpperHalfSpace.height x ^ 2 *
            inner ℝ (TauCeti.UpperHalfSpace.constantField (b i) x) (X x) := by
        funext x
        rw [TauCeti.UpperHalfSpace.inner_def]
        simp only [TauCeti.UpperHalfSpace.constantField_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        field_simp [(TauCeti.UpperHalfSpace.height_pos x).ne']
      rw [heq]
      exact ((contMDiff_uhsHeight n).pow 2).mul
        (ContMDiff.inner_bundle (IB := 𝓘(ℝ, UHSModel n)) (F := UHSModel n)
          (E := fun q : TauCeti.UpperHalfSpace (UHSHoriz n) ↦ TangentSpace 𝓘(ℝ, UHSModel n) q)
          (TauCeti.UpperHalfSpace.contMDiff_constantField (b i)) hX)
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ (UHSModel n))),
        ContMDiff 𝓘(ℝ, UHSModel n) 𝓘(ℝ, UHSModel n).tangent ∞
          (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦
            (⟨x, ∑ i ∈ s, inner ℝ (b i) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x)) •
              TauCeti.UpperHalfSpace.constantField (uhsPhiModel n (b i)) x⟩ :
              TangentBundle 𝓘(ℝ, UHSModel n) (TauCeti.UpperHalfSpace (UHSHoriz n)))) := by
      intro s
      classical
      refine Finset.induction_on s ?_ ?_
      · simpa using contMDiff_tangentBundle_mk_zero (I := 𝓘(ℝ, UHSModel n)) (n := ∞)
          (contMDiff_id (I := 𝓘(ℝ, UHSModel n))
            (M := TauCeti.UpperHalfSpace (UHSHoriz n)))
      · intro a s ha ih
        have heq : (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦
            (⟨x, ∑ i ∈ insert a s,
              inner ℝ (b i) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x)) •
                TauCeti.UpperHalfSpace.constantField (uhsPhiModel n (b i)) x⟩ :
              TangentBundle 𝓘(ℝ, UHSModel n) (TauCeti.UpperHalfSpace (UHSHoriz n)))) =
            fun x ↦ ⟨x, inner ℝ (b a) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x)) •
                TauCeti.UpperHalfSpace.constantField (uhsPhiModel n (b a)) x +
              ∑ i ∈ s, inner ℝ (b i) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x)) •
                TauCeti.UpperHalfSpace.constantField (uhsPhiModel n (b i)) x⟩ :=
          funext fun x ↦ by rw [Finset.sum_insert ha]
        rw [heq]
        exact ((hcoeff a).smul_section
          (TauCeti.UpperHalfSpace.contMDiff_constantField _)).add_section ih
    have hX_eq : ∀ x : TauCeti.UpperHalfSpace (UHSHoriz n), uhsPhi n x (X x) =
        ∑ i : Fin (Module.finrank ℝ (UHSModel n)),
          inner ℝ (b i) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x)) •
            TauCeti.UpperHalfSpace.constantField (uhsPhiModel n (b i)) x := by
      intro x
      apply (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x).injective
      rw [uhsPhi_apply, ContinuousLinearEquiv.apply_symm_apply]
      conv_lhs => rw [← b.sum_repr' (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x))]
      rw [map_sum, map_sum]
      simp_rw [ContinuousLinearMap.map_smul, map_smul, TauCeti.UpperHalfSpace.constantField_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    change ContMDiff 𝓘(ℝ, UHSModel n) 𝓘(ℝ, UHSModel n).tangent ∞
      (fun x : TauCeti.UpperHalfSpace (UHSHoriz n) ↦
        (⟨x, uhsPhi n x (X x)⟩ :
          TangentBundle 𝓘(ℝ, UHSModel n) (TauCeti.UpperHalfSpace (UHSHoriz n))))
    simp_rw [hX_eq]
    exact hsum Finset.univ
  inner_φ_φ x u v := by
    dsimp only
    rw [TauCeti.UpperHalfSpace.inner_def, TauCeti.UpperHalfSpace.inner_def, uhsPhi_apply,
      uhsPhi_apply, uhsEta_apply, uhsEta_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, inner_uhsPhiModel]
    field_simp [(TauCeti.UpperHalfSpace.height_pos x).ne']

/-- Evaluation of the Reeb vector field `ξ` on `upperHalfSpaceKenmotsuStructure n`. -/
@[simp]
theorem upperHalfSpaceKenmotsuStructure_ξ (n : ℕ)
    (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n)))) :
    (upperHalfSpaceKenmotsuStructure n).ξ x =
      -TauCeti.UpperHalfSpace.height x •
        TauCeti.UpperHalfSpace.constantField (WithLp.toLp 2 (0, (1 : ℝ))) x := by
  rw [AlmostContactMetricStructure.ξ_def]
  rfl

/-- Evaluation of the contact form `η` on `upperHalfSpaceKenmotsuStructure n`. -/
@[simp]
theorem upperHalfSpaceKenmotsuStructure_η_apply (n : ℕ)
    (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n))))
    (u : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x) :
    (upperHalfSpaceKenmotsuStructure n).η x u =
      -(TauCeti.UpperHalfSpace.height x)⁻¹ *
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x u).snd := by
  rw [AlmostContactMetricStructure.η_def]
  rfl

/-- Vanishing of the vertical component of `φ` on `upperHalfSpaceKenmotsuStructure n`. -/
@[simp]
theorem upperHalfSpaceKenmotsuStructure_φ_snd (n : ℕ)
    (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n))))
    (u : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x) :
    (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x
        ((upperHalfSpaceKenmotsuStructure n).φ x u)).snd = 0 := by
  simp [AlmostContactMetricStructure.φ_def, upperHalfSpaceKenmotsuStructure]

/-- Coordinate evaluation of the horizontal component of `φ` on `upperHalfSpaceKenmotsuStructure n`.
-/
@[simp]
theorem upperHalfSpaceKenmotsuStructure_φ_fst (n : ℕ)
    (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n))))
    (u : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x) (i : Fin (2 * n)) :
    (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x
        ((upperHalfSpaceKenmotsuStructure n).φ x u)).fst i =
      if h : i.1 % 2 = 0 then
        -(tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x u).fst
          ⟨i.1 + 1, by omega⟩
      else
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)) x u).fst
          ⟨i.1 - 1, by omega⟩ := by
  simp only [AlmostContactMetricStructure.φ_def, upperHalfSpaceKenmotsuStructure, uhsPhi_apply,
    ContinuousLinearEquiv.apply_symm_apply, uhsPhiModel_apply, WithLp.toLp_fst]
  by_cases h : i.1 % 2 = 0
  · simp [uhsJ0, uhsSwapEvenOdd, h]
  · simp [uhsJ0, uhsSwapEvenOdd, h]

private theorem uhs_covDerivPhi_constantField (n : ℕ) (u v : UHSModel n)
    (x : TauCeti.UpperHalfSpace (UHSHoriz n)) :
    (upperHalfSpaceKenmotsuStructure n).covDerivPhi
        (TauCeti.UpperHalfSpace.constantField u) (TauCeti.UpperHalfSpace.constantField v) x =
      -inner ℝ (TauCeti.UpperHalfSpace.constantField u x)
          ((upperHalfSpaceKenmotsuStructure n).φ x (TauCeti.UpperHalfSpace.constantField v x)) •
          (upperHalfSpaceKenmotsuStructure n).ξ x -
        (upperHalfSpaceKenmotsuStructure n).η x (TauCeti.UpperHalfSpace.constantField v x) •
          (upperHalfSpaceKenmotsuStructure n).φ x (TauCeti.UpperHalfSpace.constantField u x) := by
  have hφv : (fun y ↦ (upperHalfSpaceKenmotsuStructure n).φ y
      (TauCeti.UpperHalfSpace.constantField v y)) =
      TauCeti.UpperHalfSpace.constantField (uhsPhiModel n v) :=
    funext fun y ↦ uhsPhi_constantField n v y
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφv]
  apply (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x).injective
  simp only [map_sub, map_smul, upperHalfSpaceKenmotsuStructure,
    AlmostContactMetricStructure.φ_def, AlmostContactMetricStructure.ξ_def,
    AlmostContactMetricStructure.η_def, uhsPhi_constantField, uhsEta_apply, uhsXi,
    TauCeti.UpperHalfSpace.inner_def]
  simp only [TauCeti.UpperHalfSpace.constantField_apply,
    TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply,
    uhsPhi_apply, ContinuousLinearEquiv.apply_symm_apply,
    uhsPhiModel_apply, WithLp.toLp_snd, zero_smul, sub_zero, WithLp.prod_inner_apply,
    WithLp.toLp_fst, inner_zero_right, add_zero, smul_sub, smul_smul, map_smul, map_sub]
  have hh : TauCeti.UpperHalfSpace.height x ≠ 0 := (TauCeti.UpperHalfSpace.height_pos x).ne'
  apply (WithLp.ext_iff 2).2
  ext
  · simp
  · simp
    field_simp [hh]

/-- The canonical almost contact metric structure on the hyperbolic upper half-space `ℍ²ⁿ⁺¹` is
Kenmotsu. -/
theorem isKenmotsu_upperHalfSpaceKenmotsuStructure (n : ℕ) :
    IsKenmotsu (upperHalfSpaceKenmotsuStructure n) := by
  rw [isKenmotsu_iff]
  intro X Y _ hY x
  let b := stdOrthonormalBasis ℝ (UHSModel n)
  let f : Fin (Module.finrank ℝ (UHSModel n)) →
      TauCeti.UpperHalfSpace (UHSHoriz n) → ℝ :=
    fun i q ↦ inner ℝ (b i) (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) q (Y q))
  have hf : ∀ i, ContMDiff 𝓘(ℝ, UHSModel n) 𝓘(ℝ) ∞ (f i) := fun i ↦ by
    have heq : f i = fun q ↦ TauCeti.UpperHalfSpace.height q ^ 2 *
        inner ℝ (TauCeti.UpperHalfSpace.constantField (b i) q) (Y q) := by
      funext q
      simp only [f, TauCeti.UpperHalfSpace.inner_def, TauCeti.UpperHalfSpace.constantField_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      field_simp [(TauCeti.UpperHalfSpace.height_pos q).ne']
    rw [heq]
    exact ((contMDiff_uhsHeight n).pow 2).mul
      (ContMDiff.inner_bundle (IB := 𝓘(ℝ, UHSModel n)) (F := UHSModel n)
        (E := fun q : TauCeti.UpperHalfSpace (UHSHoriz n) ↦ TangentSpace 𝓘(ℝ, UHSModel n) q)
        (TauCeti.UpperHalfSpace.contMDiff_constantField (b i)) hY)
  have hY_eq : Y = ∑ i : Fin (Module.finrank ℝ (UHSModel n)),
      f i • TauCeti.UpperHalfSpace.constantField (b i) := by
    funext q
    apply (tangentSpaceCastModel 𝓘(ℝ, UHSModel n) q).injective
    simp only [Finset.sum_apply, Pi.smul_apply', map_sum, map_smul,
      TauCeti.UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply, f,
      b.sum_repr']
  let u₀ : UHSModel n := tangentSpaceCastModel 𝓘(ℝ, UHSModel n) x (X x)
  have hXu₀ : X x = TauCeti.UpperHalfSpace.constantField u₀ x := by simp [u₀]
  have hcov_eq : ∀ Z : Π q : TauCeti.UpperHalfSpace (UHSHoriz n), TangentSpace 𝓘(ℝ, UHSModel n) q,
      (upperHalfSpaceKenmotsuStructure n).covDerivPhi X Z x =
        (upperHalfSpaceKenmotsuStructure n).covDerivPhi
          (TauCeti.UpperHalfSpace.constantField u₀) Z x :=
    fun Z ↦ by simp only [AlmostContactMetricStructure.covDerivPhi_def, hXu₀]
  have hs_cmd_all : ∀ t : Finset (Fin (Module.finrank ℝ (UHSModel n))),
      ContMDiff 𝓘(ℝ, UHSModel n) 𝓘(ℝ, UHSModel n).tangent ∞
        (fun q ↦ (⟨q, (∑ i ∈ t, f i • TauCeti.UpperHalfSpace.constantField (b i)) q⟩ :
          TangentBundle 𝓘(ℝ, UHSModel n) (TauCeti.UpperHalfSpace (UHSHoriz n)))) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      simpa using contMDiff_tangentBundle_mk_zero (I := 𝓘(ℝ, UHSModel n)) (n := ∞)
        (contMDiff_id (I := 𝓘(ℝ, UHSModel n)) (M := TauCeti.UpperHalfSpace (UHSHoriz n)))
    | @insert j t' hj iht =>
      have heq : (fun q ↦ (⟨q, (∑ i ∈ insert j t',
            f i • TauCeti.UpperHalfSpace.constantField (b i)) q⟩ :
            TangentBundle 𝓘(ℝ, UHSModel n) (TauCeti.UpperHalfSpace (UHSHoriz n)))) =
          fun q ↦ ⟨q, (f j • TauCeti.UpperHalfSpace.constantField (b j)) q +
            (∑ i ∈ t', f i • TauCeti.UpperHalfSpace.constantField (b i)) q⟩ :=
        funext fun q ↦ by simp [Finset.sum_insert hj]
      rw [heq]
      exact ((hf j).smul_section
        (TauCeti.UpperHalfSpace.contMDiff_constantField (b j))).add_section iht
  have hcov_sum : ∀ s : Finset (Fin (Module.finrank ℝ (UHSModel n))),
      (upperHalfSpaceKenmotsuStructure n).covDerivPhi (TauCeti.UpperHalfSpace.constantField u₀)
          (∑ i ∈ s, f i • TauCeti.UpperHalfSpace.constantField (b i)) x =
        ∑ i ∈ s, f i x • (upperHalfSpaceKenmotsuStructure n).covDerivPhi
          (TauCeti.UpperHalfSpace.constantField u₀)
          (TauCeti.UpperHalfSpace.constantField (b i)) x := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · have h0 : (∑ i ∈ (∅ : Finset (Fin (Module.finrank ℝ (UHSModel n)))),
          f i • TauCeti.UpperHalfSpace.constantField (b i)) = 0 := by simp
      rw [h0, Finset.sum_empty, AlmostContactMetricStructure.covDerivPhi_def]
      have hφ0 : (fun y ↦ (upperHalfSpaceKenmotsuStructure n).φ y
          ((0 : Π q, TangentSpace 𝓘(ℝ, UHSModel n) q) y)) = 0 := by
        funext y; simp
      rw [hφ0, ((leviCivitaConnection 𝓘(ℝ, UHSModel n)
        (TauCeti.UpperHalfSpace (UHSHoriz n))).isCovariantDerivativeOnUniv).zero
        (Set.mem_univ x)]
      simp
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [(upperHalfSpaceKenmotsuStructure n).covDerivPhi_add_right _
        ((hf a).smul_section (TauCeti.UpperHalfSpace.contMDiff_constantField (b a)))
        (hs_cmd_all s) x,
        (upperHalfSpaceKenmotsuStructure n).covDerivPhi_smul_right _ (hf a)
          (TauCeti.UpperHalfSpace.contMDiff_constantField (b a)) x, ih]
  rw [hcov_eq Y, hY_eq, hcov_sum Finset.univ]
  simp_rw [uhs_covDerivPhi_constantField]
  rw [hXu₀]
  simp only [Finset.sum_apply, Pi.smul_apply', map_sum, map_smul, inner_sum,
    real_inner_smul_right, smul_sub, Finset.sum_sub_distrib, smul_smul, smul_eq_mul,
    mul_neg, Finset.sum_neg_distrib, ← Finset.sum_smul]

/-- The canonical Kenmotsu structure on the hyperbolic upper half-space `ℍ²ⁿ⁺¹` is a Kenmotsu
space form of constant `φ`-sectional curvature `c = -1`. -/
theorem isKenmotsuSpaceForm_upperHalfSpaceKenmotsuStructure (n : ℕ) :
    IsKenmotsuSpaceForm (upperHalfSpaceKenmotsuStructure n) (-1) := by
  refine ⟨isKenmotsu_upperHalfSpaceKenmotsuStructure n, fun x u v w ↦ ?_⟩
  rw [TauCeti.UpperHalfSpace.curvatureTensor_eq, kenmotsuSpaceFormTensor_neg_one]

/-- Negative witness: the flat cosymplectic structure on `ℝ³` is not Kenmotsu. -/
theorem not_isKenmotsu_standardCosymplecticR3 : ¬ IsKenmotsu standardCosymplecticR3 := by
  intro h
  let x : EuclideanSpace ℝ (Fin 3) := 0
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker (standardCosymplecticR3.η x)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (standardCosymplecticR3.η x)
    have hrange : LinearMap.range (standardCosymplecticR3.η x) = ⊤ :=
      eq_top_iff.mpr fun a _ ↦ ⟨a • standardCosymplecticR3.ξ x, by simp⟩
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 3) x) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (tangentSpaceCastModel (𝓡 3) x).toLinearEquiv.finrank_eq
    rw [hrange, finrank_top, Module.finrank_self, hfin, finrank_euclideanSpace_fin] at hsum
    omega
  have : Nontrivial (LinearMap.ker (standardCosymplecticR3.η x)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u, hu⟩, hu_ne⟩ := exists_ne (0 : LinearMap.ker (standardCosymplecticR3.η x))
  have h1 := h.covDeriv_ξ x u
  have h2 := isCosymplectic_standardCosymplecticR3.covDeriv_ξ x u
  rw [h2] at h1
  simp only [Pi.zero_apply, neg_zero, zero_smul, add_zero, LinearMap.mem_ker.mp hu,
    zero_smul, sub_zero] at h1
  exact hu_ne (Subtype.ext h1.symm)

end Contact.Kenmotsu

end
