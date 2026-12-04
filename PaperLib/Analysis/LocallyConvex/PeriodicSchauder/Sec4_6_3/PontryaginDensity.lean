/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.CompactCharacter

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Irreducible

/-!
# Point Separation, Stone–Weierstrass Density, and Countability for Compact Abelian Duals

This module establishes the three structural properties of the Pontryagin dual `PontryaginDual H`
of a compact Hausdorff abelian topological group `H`:

1. **Point separation**: `PontryaginDual H` separates the points of `H`, deduced from
   Peter–Weyl finite-dimensional faithful representations, complete reducibility, and Schur's lemma
   for commutative groups over `ℂ`.
2. **Stone–Weierstrass density and Fourier uniqueness**: the complex linear span of continuous
   characters is a dense `*`-subalgebra of `C(H, ℂ)`, so any `f : C(H, ℂ)` all of whose Haar
   Fourier coefficients vanish is identically zero.
3. **Countability in the second-countable case**: when `H` is second countable, `PontryaginDual H`
   is countable (since characters are pairwise separated by uniform norm `≥ √2` in the separable
   metric space `C(H, ℂ)`).

## Main declarations

- `ModulatedBruhat.exists_pontryaginDual_apply_ne`: continuous characters separate points of a
  compact Hausdorff abelian topological group.
- `ModulatedBruhat.charStarSubalgebra`: the `*`-subalgebra of `C(H, ℂ)` spanned by continuous
  characters.
- `ModulatedBruhat.charStarSubalgebra_eq_span`: identification of `charStarSubalgebra H` with the
  `ℂ`-linear span of continuous characters.
- `ModulatedBruhat.charStarSubalgebra_topologicalClosure`: uniform density of trigonometric
  polynomials in `C(H, ℂ)`.
- `ModulatedBruhat.dense_span_charContinuousMap`: density of `Submodule.span ℂ` of characters.
- `ModulatedBruhat.compactHaarIntegral_norm_sq_pos_of_ne_zero`: positivity of `∫ |f|²` for
  nonzero `f ∈ C(H, ℂ)`.
- `ModulatedBruhat.eq_zero_of_forall_compactHaarIntegral_star_char_mul_eq_zero`: Fourier
  uniqueness in `C(H, ℂ)`.
- `ModulatedBruhat.one_lt_norm_charContinuousMap_sub_of_ne`: distinct characters have uniform
  distance `> 1`.
- `ModulatedBruhat.countable_pontryaginDual`: countability of `PontryaginDual H` when `H` is
  compact Hausdorff second-countable abelian.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace ModulatedBruhat

section PointSeparation

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H]

private lemma norm_eq_one_of_continuous_hom_unit {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] (χ : A →* ℂˣ)
    (hcont : Continuous fun a : A ↦ (χ a : ℂ)) (a : A) :
    ‖(χ a : ℂ)‖ = 1 := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hpow_le : ∀ n : ℕ, ‖(χ a : ℂ)‖ ^ n ≤ M := fun n ↦ by
    simpa only [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow] using hM (a ^ n) (mem_univ _)
  have hle1 : ‖(χ a : ℂ)‖ ≤ 1 := by
    by_contra! hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt
    exact absurd (hpow_le n) (not_le.mpr hn)
  have hinv_cont : Continuous fun x : A ↦ ((χ x)⁻¹ : ℂˣ).val := by
    have heq : (fun x : A ↦ ((χ x)⁻¹ : ℂˣ).val) = fun x : A ↦ (χ x⁻¹ : ℂ) := by
      funext x; simp
    rw [heq]
    exact hcont.comp continuous_inv
  obtain ⟨M', hM'⟩ := isCompact_univ.exists_bound_of_continuousOn hinv_cont.continuousOn
  have hinv_pow : ∀ n : ℕ, ‖((χ a)⁻¹ : ℂˣ).val‖ ^ n ≤ M' := fun n ↦ by
    simpa only [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, inv_pow] using
      hM' (a ^ n) (mem_univ _)
  have hinv_le1 : ‖((χ a)⁻¹ : ℂˣ).val‖ ≤ 1 := by
    by_contra! hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M' hgt
    exact absurd (hinv_pow n) (not_le.mpr hn)
  have hpos : 0 < ‖(χ a : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hinv_eq : ‖((χ a)⁻¹ : ℂˣ).val‖ = ‖(χ a : ℂ)‖⁻¹ := by
    simp [Units.val_inv_eq_inv_val]
  rw [hinv_eq, inv_le_one₀ hpos] at hinv_le1
  exact le_antisymm hle1 hinv_le1

/-- Continuous characters `PontryaginDual H` separate the points of any compact Hausdorff abelian
topological group `H`. -/
theorem exists_pontryaginDual_apply_ne {x y : H} (hxy : x ≠ y) :
    ∃ χ : PontryaginDual H, χ x ≠ χ y := by
  classical
  obtain ⟨n, π, hπ, hne⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) x y hxy
  have hcoeff : ∀ (f : Module.Dual ℂ (EuclideanSpace ℂ (Fin n)))
      (v : EuclideanSpace ℂ (Fin n)), Continuous fun g : H ↦ f (π g v) :=
    fun f v ↦ (LinearMap.continuous_of_finiteDimensional f).comp (hπ.clm_apply continuous_const)
  let ρ := π.toRepresentation
  have _ : ρ.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous ρ hcoeff
  let K : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker ((π x - π y : _ →L[ℂ] _).toLinearMap)
      apply_mem_toSubmodule g v hv := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply,
          sub_eq_zero] at hv ⊢
        have h1 : ρ g (ρ x v) = ρ x (ρ g v) := by
          simpa only [mul_apply_eq_comp] using
            congrArg (fun f : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) ↦ f v)
              (by rw [← map_mul, ← map_mul, mul_comm g x] : ρ g * ρ x = ρ x * ρ g)
        have h2 : ρ g (ρ y v) = ρ y (ρ g v) := by
          simpa only [mul_apply_eq_comp] using
            congrArg (fun f : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) ↦ f v)
              (by rw [← map_mul, ← map_mul, mul_comm g y] : ρ g * ρ y = ρ y * ρ g)
        change ρ x (ρ g v) = ρ y (ρ g v)
        rw [← h1, ← h2]
        exact congrArg (ρ g) hv }
  obtain ⟨W, hKW⟩ := exists_isCompl K
  have hWne : W ≠ ⊥ := by
    intro hWbot
    have hKtop : K = ⊤ := by
      simpa [hWbot] using hKW.sup_eq_top
    apply hne
    ext1 v
    have hv : v ∈ K.toSubmodule := by
      rw [hKtop]
      exact Submodule.mem_top
    dsimp [K] at hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
    exact hv
  obtain ⟨τ, hτW, hτatom⟩ := Representation.exists_isAtom_le hWne
  have hirr : τ.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_toRepresentation_of_isAtom hτatom
  have _ : Nontrivial τ.toSubmodule := hirr.nontrivial
  have hscalar : ∀ g : H, ∃ c : ℂ, ∀ v : τ.toSubmodule, τ.toRepresentation g v = c • v := by
    intro g
    refine hirr.exists_forall_apply_eq_smul (τ.toRepresentation g) fun h v ↦ ?_
    ext1
    change ρ g (ρ h v.1) = ρ h (ρ g v.1)
    simpa only [mul_apply_eq_comp] using
      congrArg (fun f : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) ↦ f v.1)
        (by rw [← map_mul, ← map_mul, mul_comm g h] : ρ g * ρ h = ρ h * ρ g)
  choose c hc using hscalar
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : τ.toSubmodule)
  have hcmul : ∀ g h : H, c (g * h) = c g * c h := fun g h ↦ by
    refine smul_left_injective ℂ hv₀ ?_
    calc c (g * h) • v₀ = τ.toRepresentation (g * h) v₀ := (hc (g * h) v₀).symm
      _ = τ.toRepresentation g (τ.toRepresentation h v₀) := by rw [map_mul, mul_apply_eq_comp]
      _ = c g • (c h • v₀) := by rw [hc h v₀, hc g (c h • v₀)]
      _ = (c g * c h) • v₀ := by rw [smul_smul]
  have hcone : c 1 = 1 := smul_left_injective ℂ hv₀ (by simp [← hc 1 v₀])
  let cHom : H →* ℂ := { toFun := c, map_one' := hcone, map_mul' := hcmul }
  let cUnits : H →* ℂˣ := cHom.toHomUnits
  have hc_cont : Continuous c := by
    have hnormsq : (‖(v₀ : EuclideanSpace ℂ (Fin n))‖ ^ 2 : ℂ) ≠ 0 := by
      have hv0_coe : (v₀ : EuclideanSpace ℂ (Fin n)) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hv0_coe)).ne'
    have hEq : c = fun g : H ↦
        (‖(v₀ : EuclideanSpace ℂ (Fin n))‖ ^ 2 : ℂ)⁻¹ *
          ⟪(v₀ : EuclideanSpace ℂ (Fin n)), π g (v₀ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
      funext g
      have hinner :
          ⟪(v₀ : EuclideanSpace ℂ (Fin n)), π g (v₀ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
            c g * (‖(v₀ : EuclideanSpace ℂ (Fin n))‖ ^ 2 : ℂ) := by
        have hv_eq : π g (v₀ : EuclideanSpace ℂ (Fin n)) =
            c g • (v₀ : EuclideanSpace ℂ (Fin n)) :=
          congrArg Subtype.val (hc g v₀)
        rw [hv_eq, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp
      rw [hinner, mul_comm (c g), ← mul_assoc, inv_mul_cancel₀ hnormsq, one_mul]
    rw [hEq]
    refine continuous_const.mul ?_
    exact (innerSL ℂ (v₀ : EuclideanSpace ℂ (Fin n))).continuous.comp
      (hπ.clm_apply continuous_const)
  have hc_norm : ∀ g : H, ‖c g‖ = 1 := fun g ↦
    norm_eq_one_of_continuous_hom_unit cUnits hc_cont g
  let χ : PontryaginDual H :=
    { toFun := fun g ↦ ⟨c g, mem_sphere_zero_iff_norm.mpr (hc_norm g)⟩
      map_one' := Subtype.ext hcone
      map_mul' := fun g h ↦ Subtype.ext (hcmul g h)
      continuous_toFun := hc_cont.subtype_mk _ }
  refine ⟨χ, fun hχ ↦ hv₀ ?_⟩
  have hcv : c x = c y := congrArg (fun z : Circle ↦ (z : ℂ)) hχ
  have hv_mem_K : (v₀ : EuclideanSpace ℂ (Fin n)) ∈ K.toSubmodule := by
    dsimp [K]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have hx_eq : π x (v₀ : EuclideanSpace ℂ (Fin n)) = c x • (v₀ : EuclideanSpace ℂ (Fin n)) :=
      congrArg Subtype.val (hc x v₀)
    have hy_eq : π y (v₀ : EuclideanSpace ℂ (Fin n)) = c y • (v₀ : EuclideanSpace ℂ (Fin n)) :=
      congrArg Subtype.val (hc y v₀)
    change π x (v₀ : EuclideanSpace ℂ (Fin n)) = π y (v₀ : EuclideanSpace ℂ (Fin n))
    rw [hx_eq, hy_eq, hcv]
  have hv_mem : (v₀ : EuclideanSpace ℂ (Fin n)) ∈ (K ⊓ W).toSubmodule :=
    ⟨hv_mem_K, hτW v₀.2⟩
  have hKW_bot : K ⊓ W = ⊥ := hKW.inf_eq_bot
  rw [hKW_bot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv_mem
  exact Subtype.ext hv_mem

end PointSeparation

section StoneWeierstrassAndFourierUniqueness

variable {H : Type*} [CommGroup H] [TopologicalSpace H]

variable (H) in
/-- The complex `*`-subalgebra of `C(H, ℂ)` formed by trigonometric polynomials (finite linear
combinations of continuous characters `PontryaginDual H`). -/
def charStarSubalgebra : StarSubalgebra ℂ C(H, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (charContinuousMap (H := H)))
  star_mem' {f} hf := by
    induction hf using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨χ, rfl⟩
      refine Algebra.subset_adjoin ⟨χ⁻¹, ?_⟩
      ext h
      simp only [charContinuousMap_apply, ContinuousMap.star_apply, PontryaginDual.inv_apply,
        Circle.coe_inv_eq_conj, Complex.star_def]
    | algebraMap c =>
      change star (algebraMap ℂ C(H, ℂ) c) ∈
        Algebra.adjoin ℂ (Set.range (charContinuousMap (H := H)))
      have hstar : star (algebraMap ℂ C(H, ℂ) c) = algebraMap ℂ C(H, ℂ) (star c) := by
        ext h; simp
      rw [hstar]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb =>
      change star (a + b) ∈ Algebra.adjoin ℂ (Set.range (charContinuousMap (H := H)))
      rw [star_add]
      exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb =>
      change star (a * b) ∈ Algebra.adjoin ℂ (Set.range (charContinuousMap (H := H)))
      rw [star_mul']
      exact Subalgebra.mul_mem _ ha hb

private lemma mul_charContinuousMap (χ ψ : PontryaginDual H) :
    charContinuousMap χ * charContinuousMap ψ = charContinuousMap (χ * ψ) := by
  ext h
  simp [charContinuousMap_apply, Circle.coe_mul]

/-- Every element of `charStarSubalgebra H` belongs to the `ℂ`-linear span of continuous
characters. -/
theorem charStarSubalgebra_eq_span :
    (charStarSubalgebra H).toSubmodule =
      Submodule.span ℂ (Set.range (charContinuousMap (H := H))) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    change f ∈ Algebra.adjoin ℂ (Set.range (charContinuousMap (H := H))) at hf
    induction hf using Algebra.adjoin_induction with
    | mem g hg => exact Submodule.subset_span hg
    | algebraMap c =>
      have h1 : (algebraMap ℂ C(H, ℂ)) c = c • charContinuousMap (1 : PontryaginDual H) := by
        ext h
        simp [charContinuousMap_apply]
      rw [h1]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩)
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb =>
      have hmul : ∀ u ∈ Submodule.span ℂ (Set.range (charContinuousMap (H := H))),
          ∀ v ∈ Submodule.span ℂ (Set.range (charContinuousMap (H := H))),
            u * v ∈ Submodule.span ℂ (Set.range (charContinuousMap (H := H))) := by
        intro u hu v hv
        induction hu using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨χ, rfl⟩
          induction hv using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨ψ, rfl⟩
            rw [mul_charContinuousMap]
            exact Submodule.subset_span ⟨χ * ψ, rfl⟩
          | zero => simp
          | add v₁ v₂ _ _ hv₁ hv₂ => simpa [mul_add] using add_mem hv₁ hv₂
          | smul r v₁ _ hv₁ => simpa [mul_smul_comm] using Submodule.smul_mem _ r hv₁
        | zero => simp
        | add u₁ u₂ _ _ hu₁ hu₂ => simpa [add_mul] using add_mem hu₁ hu₂
        | smul r u₁ _ hu₁ => simpa [smul_mul_assoc] using Submodule.smul_mem _ r hu₁
      exact hmul a ha b hb
  · exact Submodule.span_le.mpr fun _ h ↦ Algebra.subset_adjoin h

variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H]

/-- The `*`-subalgebra of finite linear combinations of continuous characters is uniformly dense in
`C(H, ℂ)` for every compact Hausdorff abelian topological group `H`. -/
theorem charStarSubalgebra_topologicalClosure :
    (charStarSubalgebra H).topologicalClosure = ⊤ := by
  have hsep : (charStarSubalgebra H).SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hχ⟩ := exists_pontryaginDual_apply_ne hxy
    refine ⟨charContinuousMap χ, ⟨charContinuousMap χ, Algebra.subset_adjoin ⟨χ, rfl⟩, rfl⟩, ?_⟩
    simpa [charContinuousMap_apply] using fun heq ↦ hχ (Circle.coe_injective heq)
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (charStarSubalgebra H) hsep
  exact SetLike.ext fun f ↦ iff_true_intro (StarSubalgebra.eq_top_iff.mp h f)

variable (H) in
/-- The `ℂ`-linear span of continuous characters is uniformly dense in `C(H, ℂ)`. -/
theorem dense_span_charContinuousMap :
    Dense (Submodule.span ℂ (Set.range (charContinuousMap (H := H))) : Set C(H, ℂ)) := by
  rw [← charStarSubalgebra_eq_span]
  have hsep : (charStarSubalgebra H).SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hχ⟩ := exists_pontryaginDual_apply_ne hxy
    refine ⟨charContinuousMap χ, ⟨charContinuousMap χ, Algebra.subset_adjoin ⟨χ, rfl⟩, rfl⟩, ?_⟩
    simpa [charContinuousMap_apply] using fun heq ↦ hχ (Circle.coe_injective heq)
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (charStarSubalgebra H) hsep
  intro f
  exact StarSubalgebra.eq_top_iff.mp h f

/-- For any nonzero continuous function `f : C(H, ℂ)` on a compact Hausdorff topological group,
the normalized Haar integral of `|f|²` is strictly positive. -/
theorem compactHaarIntegral_norm_sq_pos_of_ne_zero {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {f : C(K, ℂ)} (hf : f ≠ 0) :
    0 < (compactHaarIntegral K
      ⟨fun h ↦ star (f h) * f h,
        (continuous_star.comp f.continuous).mul f.continuous⟩).re := by
  classical
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hne : ∃ h₀ : K, f h₀ ≠ 0 := by
    by_contra! hall
    exact hf (ContinuousMap.ext hall)
  obtain ⟨h₀, hh₀⟩ := hne
  let φ : K → ℝ := fun h ↦ ‖f h‖ ^ 2
  have hφ_cont : Continuous φ := (continuous_norm.comp f.continuous).pow 2
  let δ : ℝ := φ h₀ / 2
  have hδ : 0 < δ := half_pos (sq_pos_of_pos (norm_pos_iff.mpr hh₀))
  let V : Set K := {h : K | δ < φ h}
  have hV_open : IsOpen V := isOpen_lt continuous_const hφ_cont
  have hV_ne : V.Nonempty := ⟨h₀, by dsimp [V, δ]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hh₀)]⟩
  have hV_pos : 0 < (TauCeti.haarProb K) V := hV_open.measure_pos (TauCeti.haarProb K) hV_ne
  have hφ_int : Integrable φ (TauCeti.haarProb K) :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (V.indicator fun _ ↦ δ) (TauCeti.haarProb K) :=
    (integrable_const δ).indicator hV_open.measurableSet
  have hind_le : (V.indicator fun _ ↦ δ) ≤ φ := fun h ↦ by
    by_cases hv : h ∈ V
    · simpa [hv] using (show δ < φ h from hv).le
    · simp [hv, φ]
  have hint_pos : 0 < ∫ h : K, φ h ∂TauCeti.haarProb K := by
    have h1 : 0 < ∫ h : K, (V.indicator fun _ ↦ δ) h ∂TauCeti.haarProb K := by
      rw [integral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos hV_pos.ne' (measure_ne_top _ _)) hδ
    exact lt_of_lt_of_le h1 (integral_mono hind_int hφ_int hind_le)
  have hEq : (compactHaarIntegral K
      ⟨fun h ↦ star (f h) * f h,
        (continuous_star.comp f.continuous).mul f.continuous⟩) =
      ((∫ h : K, φ h ∂TauCeti.haarProb K : ℝ) : ℂ) := by
    rw [compactHaarIntegral_eq_integral]
    have hfun : (fun h : K ↦ (⟨fun x ↦ star (f x) * f x,
        (continuous_star.comp f.continuous).mul f.continuous⟩ : C(K, ℂ)) h) =
        fun h : K ↦ Complex.ofRealCLM (φ h) := by
      funext h
      change star (f h) * f h = ((‖f h‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_congr_ae (Eventually.of_forall fun h ↦ congrFun hfun h),
      Complex.ofRealCLM.integral_comp_comm hφ_int]
    rfl
  rw [hEq, Complex.ofReal_re]
  exact hint_pos

/-- **Fourier uniqueness on `C(H, ℂ)`**: if all Haar Fourier coefficients of a continuous
function `f : C(H, ℂ)` vanish, then `f = 0`. -/
theorem eq_zero_of_forall_compactHaarIntegral_star_char_mul_eq_zero (f : C(H, ℂ))
    (hf : ∀ χ : PontryaginDual H,
      compactHaarIntegral H
        ⟨fun h ↦ star (χ h : ℂ) * f h,
          (continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul f.continuous⟩ = 0) :
    f = 0 := by
  by_contra hf0
  have hpos := compactHaarIntegral_norm_sq_pos_of_ne_zero hf0
  let ff : C(H, ℂ) :=
    ⟨fun h ↦ star (f h) * f h, (continuous_star.comp f.continuous).mul f.continuous⟩
  have hzero_span : ∀ g ∈ Submodule.span ℂ (Set.range (charContinuousMap (H := H))),
      compactHaarIntegral H
        ⟨fun h ↦ star (g h) * f h, (continuous_star.comp g.continuous).mul f.continuous⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨χ, rfl⟩
      simpa only [charContinuousMap_apply] using hf χ
    | zero =>
      have hz : (⟨fun h ↦ star ((0 : C(H, ℂ)) h) * f h,
          (continuous_star.comp (0 : C(H, ℂ)).continuous).mul f.continuous⟩ : C(H, ℂ)) = 0 :=
        ContinuousMap.ext fun h ↦ by simp
      rw [hz, map_zero]
    | add u v _ _ hu hv =>
      have hadd : (⟨fun h ↦ star ((u + v) h) * f h,
          (continuous_star.comp (u + v).continuous).mul f.continuous⟩ : C(H, ℂ)) =
          ⟨fun h ↦ star (u h) * f h, (continuous_star.comp u.continuous).mul f.continuous⟩ +
          ⟨fun h ↦ star (v h) * f h, (continuous_star.comp v.continuous).mul f.continuous⟩ :=
        ContinuousMap.ext fun h ↦ by simp [star_add, add_mul]
      rw [hadd, map_add, hu, hv, add_zero]
    | smul c u _ hu =>
      have hsm : (⟨fun h ↦ star ((c • u) h) * f h,
          (continuous_star.comp (c • u).continuous).mul f.continuous⟩ : C(H, ℂ)) =
          star c • ⟨fun h ↦ star (u h) * f h,
            (continuous_star.comp u.continuous).mul f.continuous⟩ :=
        ContinuousMap.ext fun h ↦ by simp [mul_assoc]
      rw [hsm, map_smul, hu, smul_zero]
  let ε : ℝ := (compactHaarIntegral H ff).re / (2 * (‖f‖ + 1))
  have hε : 0 < ε := div_pos hpos (by positivity)
  obtain ⟨g, hg_span, hdist⟩ :=
    Metric.mem_closure_iff.1 ((dense_span_charContinuousMap H) f) ε hε
  rw [dist_eq_norm] at hdist
  have hsub_eq : ff =
      ⟨fun h ↦ star (f h - g h) * f h,
        (continuous_star.comp (f - g).continuous).mul f.continuous⟩ +
      ⟨fun h ↦ star (g h) * f h, (continuous_star.comp g.continuous).mul f.continuous⟩ :=
    ContinuousMap.ext fun h ↦ by simp [ff, star_sub, sub_mul]
  have hI_eq : compactHaarIntegral H ff =
      compactHaarIntegral H ⟨fun h ↦ star (f h - g h) * f h,
        (continuous_star.comp (f - g).continuous).mul f.continuous⟩ := by
    rw [hsub_eq, map_add, hzero_span g hg_span, add_zero]
  have hbound : ‖compactHaarIntegral H ff‖ ≤ ‖f - g‖ * ‖f‖ := by
    rw [hI_eq]
    refine norm_compactHaarIntegral_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun h ↦ ?_
    calc ‖star (f h - g h) * f h‖ = ‖f h - g h‖ * ‖f h‖ := by
          rw [norm_mul, norm_star]
      _ ≤ ‖f - g‖ * ‖f‖ := mul_le_mul ((f - g).norm_coe_le_norm h) (f.norm_coe_le_norm h)
          (norm_nonneg _) (norm_nonneg _)
  have hre_le : (compactHaarIntegral H ff).re ≤ ‖compactHaarIntegral H ff‖ :=
    Complex.re_le_norm _
  have hlt : ‖f - g‖ * ‖f‖ < (compactHaarIntegral H ff).re := by
    have hnorm_fg : ‖f - g‖ ≤ ε := by
      simpa only [norm_sub_rev] using hdist.le
    calc ‖f - g‖ * ‖f‖ ≤ ε * (‖f‖ + 1) := by
          gcongr
          linarith
      _ = (compactHaarIntegral H ff).re / 2 := by
          dsimp [ε]
          field_simp
      _ < (compactHaarIntegral H ff).re := half_lt_self hpos
  linarith

end StoneWeierstrassAndFourierUniqueness

section DualCountability

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

/-- Distinct continuous characters of a compact group are separated by uniform norm at least
`√2` (in fact strictly greater than `1`). -/
theorem one_lt_norm_charContinuousMap_sub_of_ne {χ ψ : PontryaginDual H} (h : χ ≠ ψ) :
    1 < ‖charContinuousMap χ - charContinuousMap ψ‖ := by
  let diffSq : C(H, ℂ) :=
    ⟨fun x ↦ star ((charContinuousMap χ - charContinuousMap ψ) x) *
      (charContinuousMap χ - charContinuousMap ψ) x,
      (continuous_star.comp (charContinuousMap χ - charContinuousMap ψ).continuous).mul
        (charContinuousMap χ - charContinuousMap ψ).continuous⟩
  have h1 : compactHaarIntegral H diffSq = 2 := by
    have hfun : diffSq =
        (ContinuousMap.const H 2) -
          ⟨fun x ↦ star (χ x : ℂ) * (ψ x : ℂ),
            (continuous_star.comp (continuous_subtype_val.comp χ.continuous)).mul
              (continuous_subtype_val.comp ψ.continuous)⟩ -
          ⟨fun x ↦ star (ψ x : ℂ) * (χ x : ℂ),
            (continuous_star.comp (continuous_subtype_val.comp ψ.continuous)).mul
              (continuous_subtype_val.comp χ.continuous)⟩ := by
      ext x
      have hcc : star (χ x : ℂ) * (χ x : ℂ) = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Circle.norm_coe, one_pow, Complex.ofReal_one]
      have hdd : star (ψ x : ℂ) * (ψ x : ℂ) = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Circle.norm_coe, one_pow, Complex.ofReal_one]
      change star (charContinuousMap χ x - charContinuousMap ψ x) *
          (charContinuousMap χ x - charContinuousMap ψ x) =
        2 - star (χ x : ℂ) * (ψ x : ℂ) - star (ψ x : ℂ) * (χ x : ℂ)
      rw [charContinuousMap_apply, charContinuousMap_apply, star_sub, sub_mul, mul_sub, mul_sub]
      linear_combination hcc + hdd
    rw [hfun, map_sub, map_sub, compactHaarIntegral_const]
    classical
    rw [compactHaarIntegral_star_char_mul_char χ ψ, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      compactHaarIntegral_star_char_mul_char ψ χ,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h.symm)]
    norm_num
  have hle := norm_compactHaarIntegral_le diffSq
    (sq_nonneg ‖charContinuousMap χ - charContinuousMap ψ‖) fun x ↦ by
      have hx := (charContinuousMap χ - charContinuousMap ψ).norm_coe_le_norm x
      change ‖star ((charContinuousMap χ - charContinuousMap ψ) x) *
          (charContinuousMap χ - charContinuousMap ψ) x‖ ≤ _
      calc ‖star ((charContinuousMap χ - charContinuousMap ψ) x) *
              (charContinuousMap χ - charContinuousMap ψ) x‖
          = ‖(charContinuousMap χ - charContinuousMap ψ) x‖ *
              ‖(charContinuousMap χ - charContinuousMap ψ) x‖ := by rw [norm_mul, norm_star]
        _ ≤ ‖charContinuousMap χ - charContinuousMap ψ‖ *
              ‖charContinuousMap χ - charContinuousMap ψ‖ :=
            mul_le_mul hx hx (norm_nonneg _) (norm_nonneg _)
        _ = ‖charContinuousMap χ - charContinuousMap ψ‖ ^ 2 := (sq _).symm
  rw [h1] at hle
  have h2 : (2 : ℝ) ≤ ‖charContinuousMap χ - charContinuousMap ψ‖ ^ 2 := by
    simpa using hle
  nlinarith [norm_nonneg (charContinuousMap χ - charContinuousMap ψ)]

/-- When `H` is compact Hausdorff second-countable abelian, its Pontryagin dual `PontryaginDual H`
is countable. -/
theorem countable_pontryaginDual [T2Space H] [SecondCountableTopology H] :
    Countable (PontryaginDual H) := by
  let _ : TopologicalSpace.SeparableSpace C(H, ℂ) := inferInstance
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(H, ℂ)
  have _ : Countable D := hDc.to_subtype
  have hmap : ∀ χ : PontryaginDual H, ∃ d ∈ D, dist (charContinuousMap χ) d < 1 / 2 := fun χ ↦
    Metric.mem_closure_iff.mp (hDd (charContinuousMap χ)) (1 / 2) (by norm_num)
  choose φ hφD hφd using hmap
  refine Function.Injective.countable (f := fun χ ↦ (⟨φ χ, hφD χ⟩ : D)) fun χ ψ heq ↦ ?_
  by_contra hne
  have hdist_gt := one_lt_norm_charContinuousMap_sub_of_ne hne
  have hφeq : φ χ = φ ψ := congrArg Subtype.val heq
  have htri : dist (charContinuousMap χ) (charContinuousMap ψ) ≤
      dist (charContinuousMap χ) (φ χ) + dist (φ ψ) (charContinuousMap ψ) := by
    rw [← hφeq]
    exact dist_triangle (charContinuousMap χ) (φ χ) (charContinuousMap ψ)
  rw [dist_comm (φ ψ) (charContinuousMap ψ), dist_eq_norm] at htri
  linarith [hφd χ, hφd ψ]

end DualCountability

end ModulatedBruhat
