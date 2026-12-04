module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Geometry.Manifold.Submersion.Split

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Infinite-Dimensional Lagrange Multipliers on Banach Spaces, Banach Manifolds, and Hilbert Spaces

This module develops the infinite-dimensional Lagrange multiplier theorem on real Banach spaces,
`C¹` Banach manifolds, finite-dimensional embedded submanifolds, and real Hilbert constraint spaces:

1. **Banach open-mapping dual factorization**: Using `ContinuousLinearMap.exists_preimage_norm_le`,
   `ℓ : X →L[ℝ] ℝ` vanishes on `ker T` for surjective `T : X →L[ℝ] E` between real Banach spaces
   iff there exists a (unique) `Λ : StrongDual ℝ E` with `ℓ + Λ.comp T = 0`.
2. **Banach-space Fréchet derivative Lagrange multipliers**: Kernel-vanishing equivalences for
   `HasFDerivAt` and `fderiv ℝ`, plus constrained local extremum attainment under
   `HasStrictFDerivAt` via `IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt`.
3. **Banach-manifold and embedded-submanifold Lagrange multipliers**: Manifold differential
   equivalences under surjective `mfderiv`, `TauCeti.IsRegularPoint`, and split
   `TauCeti.IsDiffSubmersionAt`, constrained local extrema on boundaryless `C¹` Banach manifolds,
   and `Manifold.submanifoldTangentSubspace` stationarity on regular zero fibers `g ⁻¹' {0}`.
4. **Hilbert-space Riesz Lagrange multipliers**: Inner-product multipliers `x ↦ f x + ⟪μ, g x⟫_ℝ`
   for `μ : E` via `InnerProductSpace.toDual ℝ E` when `E` is a real Hilbert space.
5. **Non-vacuity and sharpness witnesses**: Active infinite-dimensional Hilbert witnesses on
   `lp (fun _ : ℕ ↦ ℝ) 2` and failure of multiplier existence without surjectivity (`g x = x ^ 2`,
   `f x = x` at `0`).

## Main declarations

* `ContinuousLinearMap.exists_dual_comp_add_eq_zero_of_surjective`,
  `ContinuousLinearMap.existsUnique_dual_comp_add_eq_zero_of_surjective`.
* `Variational.hasFDerivAt_add_dual_comp_eq_zero_iff`,
  `Variational.fderiv_add_dual_comp_eq_zero_iff_of_surjective`,
  `Variational.isLocalExtrOn_exists_dual_multiplier_of_hasStrictFDerivAt`.
* `Variational.mfderiv_add_dual_comp_eq_zero_iff_of_surjective`,
  `Variational.mfderiv_add_dual_comp_eq_zero_iff_of_isRegularPoint`,
  `Variational.mfderiv_add_dual_comp_eq_zero_iff_of_isDiffSubmersionAt`,
  `Variational.isLocalExtrOn_exists_dual_mfderiv_eq_zero_of_surjective`,
  `Variational.submanifoldTangentSubspace_mfderiv_eq_zero_iff_exists_dual`,
  `Variational.submanifoldTangentSubspace_mfderiv_eq_zero_iff_exists_dual_of_isRegularValue`.
* `Variational.hasFDerivAt_add_inner_eq_zero_iff_of_surjective`,
  `Variational.fderiv_add_inner_eq_zero_iff_of_surjective`,
  `Variational.isLocalExtrOn_exists_inner_multiplier_of_hasStrictFDerivAt`,
  `Variational.mfderiv_add_inner_eq_zero_iff_of_surjective`,
  `Variational.mfderiv_add_inner_eq_zero_iff_of_isRegularPoint`,
  `Variational.isLocalExtrOn_exists_inner_mfderiv_eq_zero_of_surjective`.
* `Variational.exists_active_hilbert_multiplier_lp_two`,
  `Variational.exists_active_infinite_codomain_multiplier_lp_two`,
  `Variational.isLocalExtrOn_and_not_exists_dual_multiplier_sq`.
-/

public section

open Filter Function Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

/-! ### 1. Banach open-mapping dual factorization for continuous linear maps -/

namespace ContinuousLinearMap

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach open-mapping dual factorization.** Given a surjective continuous linear map
`T : X →L[ℝ] E` between real Banach spaces and a continuous linear functional `ℓ : X →L[ℝ] ℝ`,
`ℓ` vanishes on `ker T` if and only if there exists `Λ : StrongDual ℝ E` such that
`ℓ + Λ.comp T = 0`. -/
theorem exists_dual_comp_add_eq_zero_of_surjective
    (T : X →L[ℝ] E) (hT : Surjective T) (ℓ : X →L[ℝ] ℝ) :
    (∀ v : X, T v = 0 → ℓ v = 0) ↔ ∃ Λ : StrongDual ℝ E, ℓ + Λ.comp T = 0 := by
  constructor
  · intro hker
    obtain ⟨C, _, hpre⟩ := T.exists_preimage_norm_le hT
    choose s hs_eq hs_norm using hpre
    have h_wellDef (x : X) (y : E) (hxy : T x = y) : ℓ (s y) = ℓ x := by
      have h0 : T (s y - x) = 0 := by rw [map_sub, hs_eq y, hxy, sub_self]
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hker _ h0)
    let Λ₀ : E →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ -ℓ (s y)
        map_add' := fun y₁ y₂ ↦ by
          have h12 : ℓ (s (y₁ + y₂)) = ℓ (s y₁ + s y₂) :=
            h_wellDef (s y₁ + s y₂) (y₁ + y₂) (by rw [map_add, hs_eq, hs_eq])
          rw [h12, map_add, neg_add]
        map_smul' := fun c y ↦ by
          have hc : ℓ (s (c • y)) = ℓ (c • s y) :=
            h_wellDef (c • s y) (c • y) (by rw [map_smul, hs_eq])
          simp only [hc, map_smul, RingHom.id_apply, smul_eq_mul, mul_neg] }
    let Λ : StrongDual ℝ E :=
      Λ₀.mkContinuous (‖ℓ‖ * C) fun y ↦ by
        calc
          ‖Λ₀ y‖ = ‖ℓ (s y)‖ := norm_neg (ℓ (s y))
          _ ≤ ‖ℓ‖ * ‖s y‖ := ℓ.le_opNorm (s y)
          _ ≤ ‖ℓ‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left (hs_norm y) (norm_nonneg ℓ)
          _ = ‖ℓ‖ * C * ‖y‖ := (mul_assoc ‖ℓ‖ C ‖y‖).symm
    refine ⟨Λ, ?_⟩
    ext x
    change ℓ x + -ℓ (s (T x)) = 0
    rw [h_wellDef x (T x) rfl, add_neg_cancel]
  · rintro ⟨Λ, hΛ⟩ v hv
    have happ : ℓ v + Λ (T v) = 0 := DFunLike.congr_fun hΛ v
    simpa only [hv, map_zero, add_zero] using happ

/-- When `T : X →L[ℝ] E` is a surjective continuous linear map between real Banach spaces and
`ℓ : X →L[ℝ] ℝ` vanishes on `ker T`, there is a unique `Λ : StrongDual ℝ E` satisfying
`ℓ + Λ.comp T = 0`. -/
theorem existsUnique_dual_comp_add_eq_zero_of_surjective
    (T : X →L[ℝ] E) (hT : Surjective T) (ℓ : X →L[ℝ] ℝ)
    (hker : ∀ v : X, T v = 0 → ℓ v = 0) :
    ∃! Λ : StrongDual ℝ E, ℓ + Λ.comp T = 0 := by
  obtain ⟨Λ, hΛ⟩ := (T.exists_dual_comp_add_eq_zero_of_surjective hT ℓ).mp hker
  refine ⟨Λ, hΛ, fun Λ' hΛ' ↦ ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hT y
  have h1 : ℓ x + Λ (T x) = 0 := DFunLike.congr_fun hΛ x
  have h2 : ℓ x + Λ' (T x) = 0 := DFunLike.congr_fun hΛ' x
  linarith

end ContinuousLinearMap

namespace Variational

/-! ### 2. Banach-space Fréchet derivative Lagrange multiplier theorem -/

section BanachFDeriv

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-space Fréchet derivative Lagrange multiplier equivalence (`HasFDerivAt` form).**
For `g : X → E` with surjective Fréchet derivative `g'` at `p` and `f : X → ℝ` with Fréchet
derivative `f'` at `p`, `f'` vanishes on `ker g'` if and only if there exists
`Λ : StrongDual ℝ E` such that `x ↦ f x + Λ (g x)` has Fréchet derivative `0` at `p`. -/
theorem hasFDerivAt_add_dual_comp_eq_zero_iff
    {g : X → E} {g' : X →L[ℝ] E} {f : X → ℝ} {f' : X →L[ℝ] ℝ} {p : X}
    (hg' : HasFDerivAt g g' p) (hsurj : Surjective g') (hf' : HasFDerivAt f f' p) :
    (∀ v : X, g' v = 0 → f' v = 0) ↔
      ∃ Λ : StrongDual ℝ E, HasFDerivAt (fun x ↦ f x + Λ (g x)) (0 : X →L[ℝ] ℝ) p := by
  rw [g'.exists_dual_comp_add_eq_zero_of_surjective hsurj f']
  refine exists_congr fun Λ ↦ ?_
  have hsum : HasFDerivAt (fun x ↦ f x + Λ (g x)) (f' + Λ.comp g') p :=
    hf'.add (Λ.hasFDerivAt.comp p hg')
  exact ⟨fun h0 ↦ h0 ▸ hsum, fun h0 ↦ hsum.unique h0⟩

/-- **Banach-space Fréchet derivative Lagrange multiplier equivalence (`fderiv` form).**
If `g : X → E` and `f : X → ℝ` are Fréchet differentiable at `p` and `fderiv ℝ g p` is surjective,
then `fderiv ℝ f p` vanishes on `ker (fderiv ℝ g p)` if and only if there exists
`Λ : StrongDual ℝ E` with `fderiv ℝ (fun x ↦ f x + Λ (g x)) p = 0`. -/
theorem fderiv_add_dual_comp_eq_zero_iff_of_surjective
    {g : X → E} {f : X → ℝ} {p : X}
    (hg : DifferentiableAt ℝ g p) (hsurj : Surjective (fderiv ℝ g p))
    (hf : DifferentiableAt ℝ f p) :
    (∀ v : X, fderiv ℝ g p v = 0 → fderiv ℝ f p v = 0) ↔
      ∃ Λ : StrongDual ℝ E, fderiv ℝ (fun x ↦ f x + Λ (g x)) p = 0 := by
  rw [hasFDerivAt_add_dual_comp_eq_zero_iff hg.hasFDerivAt hsurj hf.hasFDerivAt]
  refine exists_congr fun Λ ↦ ?_
  have hd : DifferentiableAt ℝ (fun x ↦ f x + Λ (g x)) p :=
    hf.add (Λ.differentiableAt.comp p hg)
  exact ⟨HasFDerivAt.fderiv, fun h0 ↦ h0 ▸ hd.hasFDerivAt⟩

/-- **Banach-space constrained local extremum Lagrange multiplier theorem.**
If `f : X → ℝ` has a local extremum on `{x | g x = g p}` at `p`, `g : X → E` has a surjective
strict Fréchet derivative `g'` at `p`, and `f` has a strict Fréchet derivative `f'` at `p`, then
there exists `Λ : StrongDual ℝ E` such that `HasFDerivAt (fun x ↦ f x + Λ (g x)) 0 p`. -/
theorem isLocalExtrOn_exists_dual_multiplier_of_hasStrictFDerivAt
    {g : X → E} {g' : X →L[ℝ] E} {f : X → ℝ} {f' : StrongDual ℝ X} {p : X}
    (hextr : IsLocalExtrOn f {x | g x = g p} p)
    (hg' : HasStrictFDerivAt g g' p) (hsurj : Surjective g')
    (hf' : HasStrictFDerivAt f f' p) :
    ∃ Λ : StrongDual ℝ E, HasFDerivAt (fun x ↦ f x + Λ (g x)) (0 : X →L[ℝ] ℝ) p := by
  obtain ⟨Λ_alg, Λ₀, hne, hrel⟩ := hextr.exists_linear_map_of_hasStrictFDerivAt hg' hf'
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    apply hne
    refine Prod.mk_eq_zero.mpr ⟨LinearMap.ext fun y ↦ ?_, h0⟩
    obtain ⟨v, rfl⟩ := hsurj y
    simpa only [h0, zero_smul, add_zero, LinearMap.zero_apply] using hrel v
  rw [← hasFDerivAt_add_dual_comp_eq_zero_iff hg'.hasFDerivAt hsurj hf'.hasFDerivAt]
  intro v hv
  have h1 : Λ₀ * f' v = 0 := by
    simpa only [hv, map_zero, zero_add, smul_eq_mul] using hrel v
  exact (mul_eq_zero.mp h1).resolve_left hΛ₀

end BanachFDeriv

/-! ### 3. Banach-manifold and embedded-submanifold Lagrange multiplier theorems -/

section SplitManifold

variable {EM HM M E : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasMFDerivAt_add_dual_comp
    {g : M → E} {f : M → ℝ} {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, E) g p) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (Λ : StrongDual ℝ E) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p
      ((by exact mfderiv I 𝓘(ℝ, ℝ) f p : TangentSpace I p →L[ℝ] ℝ) +
        Λ.comp (mfderiv I 𝓘(ℝ, E) g p)) :=
  HasMFDerivAt.add (by exact hf.hasMFDerivAt) (Λ.hasMFDerivAt.comp p hg.hasMFDerivAt)

private lemma mfderiv_add_dual_comp_eq_zero_iff_aux
    {g : M → E} {f : M → ℝ} {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, E) g p) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (Λ : StrongDual ℝ E) :
    mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0 ↔
      ∀ v : TangentSpace I p,
        (by exact mfderiv I 𝓘(ℝ, ℝ) f p : TangentSpace I p →L[ℝ] ℝ) v +
          Λ (mfderiv I 𝓘(ℝ, E) g p v) = 0 := by
  let f' : TangentSpace I p →L[ℝ] ℝ := by exact mfderiv I 𝓘(ℝ, ℝ) f p
  let h' : TangentSpace I p →L[ℝ] ℝ := by
    exact mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p
  have hmf : h' = f' + Λ.comp (mfderiv I 𝓘(ℝ, E) g p) :=
    (hasMFDerivAt_add_dual_comp hg hf Λ).mfderiv
  constructor
  · intro h0 v
    have hv : h' v = 0 := DFunLike.congr_fun h0 v
    rw [hmf] at hv
    exact hv
  · intro hv
    ext v
    have h1 : h' v = 0 := by
      rw [hmf]
      exact hv v
    exact h1

/-- **Split-submersion Lagrange multiplier theorem on normed manifolds.**
If `g : M → E` is a differential submersion at `p` (`TauCeti.IsDiffSubmersionAt`, meaning
`mfderiv I 𝓘(ℝ, E) g p` admits a continuous linear right inverse) and `f : M → ℝ` is differentiable
at `p`, then `mfderiv I 𝓘(ℝ, ℝ) f p` vanishes on `ker (mfderiv I 𝓘(ℝ, E) g p)` if and only if
there exists `Λ : StrongDual ℝ E` such that `mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0`. -/
theorem mfderiv_add_dual_comp_eq_zero_iff_of_isDiffSubmersionAt
    {g : M → E} {f : M → ℝ} {p : M}
    (hsub : IsDiffSubmersionAt I 𝓘(ℝ, E) g p) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    (∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ, E) g p v = 0 → mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ Λ : StrongDual ℝ E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0 := by
  have hright : (mfderiv I 𝓘(ℝ, E) g p).HasRightInverse := isDiffSubmersionAt_iff.mp hsub
  have hg : MDifferentiableAt I 𝓘(ℝ, E) g p :=
    (isRegularPoint_iff.mpr hright.surjective).mdifferentiableAt
  let f' : TangentSpace I p →L[ℝ] ℝ := by exact mfderiv I 𝓘(ℝ, ℝ) f p
  constructor
  · intro hker
    obtain ⟨R, hR⟩ := hright
    refine ⟨-f'.comp R, (mfderiv_add_dual_comp_eq_zero_iff_aux hg hf (-f'.comp R)).mpr fun v ↦ ?_⟩
    have hv_ker : mfderiv I 𝓘(ℝ, E) g p (v - R (mfderiv I 𝓘(ℝ, E) g p v)) = 0 := by
      rw [map_sub, hR (mfderiv I 𝓘(ℝ, E) g p v), sub_self]
    have hfv : f' v = f' (R (mfderiv I 𝓘(ℝ, E) g p v)) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact hker _ hv_ker)
    change f' v + -f' (R (mfderiv I 𝓘(ℝ, E) g p v)) = 0
    rw [hfv, add_neg_cancel]
  · rintro ⟨Λ, hΛ⟩ v hv
    let g' : TangentSpace I p →L[ℝ] E := by exact mfderiv I 𝓘(ℝ, E) g p
    have hv' : g' v = 0 := hv
    have happ : f' v + Λ (g' v) = 0 :=
      (mfderiv_add_dual_comp_eq_zero_iff_aux hg hf Λ).mp hΛ v
    rw [hv', map_zero, add_zero] at happ
    exact happ

end SplitManifold

section BanachManifold

variable {EM HM M E : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-manifold Lagrange multiplier theorem (surjective differential form).**
For a manifold `M` modeled on a real Banach space `EM` and a real Banach space `E`, if `g : M → E`
and `f : M → ℝ` are differentiable at `p` with `mfderiv I 𝓘(ℝ, E) g p` surjective, then
`mfderiv I 𝓘(ℝ, ℝ) f p` vanishes on `ker (mfderiv I 𝓘(ℝ, E) g p)` if and only if there exists
`Λ : StrongDual ℝ E` with `mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0`. -/
theorem mfderiv_add_dual_comp_eq_zero_iff_of_surjective
    {g : M → E} {f : M → ℝ} {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, E) g p)
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, E) g p))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    (∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ, E) g p v = 0 → mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ Λ : StrongDual ℝ E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0 := by
  let T : EM →L[ℝ] E := mfderiv I 𝓘(ℝ, E) g p
  let ℓ : EM →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f p
  have hfact := T.exists_dual_comp_add_eq_zero_of_surjective hsurj ℓ
  have hker_eq : (∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ, E) g p v = 0 →
      mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔ (∀ v : EM, T v = 0 → ℓ v = 0) := Iff.rfl
  rw [hker_eq, hfact]
  refine exists_congr fun Λ ↦ ?_
  rw [mfderiv_add_dual_comp_eq_zero_iff_aux hg hf Λ]
  exact ⟨fun h v ↦ DFunLike.congr_fun h v, fun h ↦ ContinuousLinearMap.ext h⟩

/-- **Banach-manifold Lagrange multiplier theorem (`TauCeti.IsRegularPoint` form).**
At a regular point `p` of `g : M → E`, `mfderiv I 𝓘(ℝ, ℝ) f p` vanishes on
`ker (mfderiv I 𝓘(ℝ, E) g p)` if and only if there exists `Λ : StrongDual ℝ E` with
`mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0`. -/
theorem mfderiv_add_dual_comp_eq_zero_iff_of_isRegularPoint
    {g : M → E} {f : M → ℝ} {p : M}
    (hreg : IsRegularPoint I 𝓘(ℝ, E) g p)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    (∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ, E) g p v = 0 → mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ Λ : StrongDual ℝ E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0 :=
  mfderiv_add_dual_comp_eq_zero_iff_of_surjective hreg.mdifferentiableAt
    (isRegularPoint_iff.mp hreg) hf

/-- **Banach-manifold constrained local extremum Lagrange multiplier theorem.**
On a boundaryless `C¹` Banach manifold `M`, if `f : M → ℝ` has a local extremum on
`{x | g x = g p}` at `p`, `g : M → E` and `f : M → ℝ` are `C¹` at `p`, and `mfderiv I 𝓘(ℝ, E) g p`
is surjective, then there exists `Λ : StrongDual ℝ E` such that
`mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0`. -/
theorem isLocalExtrOn_exists_dual_mfderiv_eq_zero_of_surjective
    [I.Boundaryless] [IsManifold I 1 M]
    {g : M → E} {f : M → ℝ} {p : M}
    (hextr : IsLocalExtrOn f {x | g x = g p} p)
    (hg : ContMDiffAt I 𝓘(ℝ, E) 1 g p)
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, E) g p))
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p) :
    ∃ Λ : StrongDual ℝ E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0 := by
  let e := extChartAt I p
  let w₀ : EM := e p
  have hw₀_tgt : w₀ ∈ e.target := mem_extChartAt_target p
  have hp_left : e.symm w₀ = p := e.left_inv (mem_extChartAt_source p)
  have he_symm_cd : ContMDiffAt 𝓘(ℝ, EM) I 1 e.symm w₀ :=
    (contMDiffOn_extChartAt_symm (I := I) (x := p)).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hw₀_tgt)
  have hG_cd : ContDiffAt ℝ 1 (g ∘ e.symm) w₀ :=
    contMDiffAt_iff_contDiffAt.mp ((hp_left.symm ▸ hg).comp w₀ he_symm_cd)
  have hF_cd : ContDiffAt ℝ 1 (f ∘ e.symm) w₀ :=
    contMDiffAt_iff_contDiffAt.mp ((hp_left.symm ▸ hf).comp w₀ he_symm_cd)
  have hgd : MDifferentiableAt I 𝓘(ℝ, E) g p := hg.mdifferentiableAt one_ne_zero
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f p := hf.mdifferentiableAt one_ne_zero
  let g' : EM →L[ℝ] E := mfderiv I 𝓘(ℝ, E) g p
  let f' : EM →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f p
  have hg_chart : HasFDerivAt (g ∘ e.symm) g' w₀ := by
    have hw := hgd.hasMFDerivAt.2
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at hw
  have hf_chart : HasFDerivAt (f ∘ e.symm) f' w₀ := by
    have hw := hfd.hasMFDerivAt.2
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at hw
  have hg_strict : HasStrictFDerivAt (g ∘ e.symm) g' w₀ :=
    hG_cd.hasStrictFDerivAt hg_chart one_ne_zero
  have hf_strict : HasStrictFDerivAt (f ∘ e.symm) f' w₀ :=
    hF_cd.hasStrictFDerivAt hf_chart one_ne_zero
  have hextr_chart :
      IsLocalExtrOn (f ∘ e.symm) {w : EM | (g ∘ e.symm) w = (g ∘ e.symm) w₀} w₀ := by
    -- Pull back the local extremum inside the open extended-chart target `e.target`.
    have htend : Tendsto e.symm
        (𝓝[{w : EM | (g ∘ e.symm) w = (g ∘ e.symm) w₀}] w₀) (𝓝[{x | g x = g p}] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [← hp_left]
        exact (continuousAt_extChartAt_symm (I := I) p).continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa only [Function.comp_apply, hp_left] using hw
    refine hextr.elim (fun hmin ↦ Or.inl ?_) (fun hmax ↦ Or.inr ?_)
    · filter_upwards [htend hmin] with w hw
      change (f ∘ e.symm) w₀ ≤ (f ∘ e.symm) w
      have hw' : f p ≤ f (e.symm w) := hw
      simpa only [Function.comp_apply, hp_left] using hw'
    · filter_upwards [htend hmax] with w hw
      change (f ∘ e.symm) w ≤ (f ∘ e.symm) w₀
      have hw' : f (e.symm w) ≤ f p := hw
      simpa only [Function.comp_apply, hp_left] using hw'
  obtain ⟨Λ, hΛ_fderiv⟩ :=
    isLocalExtrOn_exists_dual_multiplier_of_hasStrictFDerivAt hextr_chart hg_strict hsurj hf_strict
  have hker := (hasFDerivAt_add_dual_comp_eq_zero_iff hg_chart hsurj hf_chart).mpr ⟨Λ, hΛ_fderiv⟩
  exact (mfderiv_add_dual_comp_eq_zero_iff_of_surjective hgd hsurj hfd).mp hker

end BanachManifold

section EmbeddedSubmanifold

variable {EM HM M E : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Embedded-submanifold Lagrange multiplier theorem (local submersion form).**
On a finite-dimensional boundaryless `C^r` manifold (`1 ≤ r`), if `g : M → E` is `C^r` on an open
neighborhood `U` of `p ∈ g ⁻¹' {0}` with `mfderiv I 𝓘(ℝ, E) g p` surjective and `f : M → ℝ` is
differentiable at `p`, then `mfderiv I 𝓘(ℝ, ℝ) f p` vanishes on the intrinsic tangent subspace
`Manifold.submanifoldTangentSubspace I (g ⁻¹' {0}) p` if and only if there exists
`Λ : StrongDual ℝ E` with `mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0`. -/
theorem submanifoldTangentSubspace_mfderiv_eq_zero_iff_exists_dual
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {U : Set M} {g : M → E} {f : M → ℝ} {p : M}
    (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ g ⁻¹' {0})
    (hg : ContMDiffOn I 𝓘(ℝ, E) r g U)
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, E) g p))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    (∀ v ∈ Manifold.submanifoldTangentSubspace I (g ⁻¹' {0}) p, mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ Λ : StrongDual ℝ E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0 := by
  have := FiniteDimensional.completeSpace ℝ EM
  have := FiniteDimensional.completeSpace ℝ E
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hgd : MDifferentiableAt I 𝓘(ℝ, E) g p :=
    (hg.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt hr0
  have hZU : (g ⁻¹' {0}) ∩ U = {z ∈ U | g z = 0} := by
    ext z; simp [and_comm]
  have htan : Manifold.submanifoldTangentSubspace I (g ⁻¹' {0}) p =
      LinearMap.ker (mfderiv I 𝓘(ℝ, E) g p).toLinearMap :=
    Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion hr hU hpU hp hg hZU
      hsurj
  rw [htan, ← mfderiv_add_dual_comp_eq_zero_iff_of_surjective hgd hsurj hf]
  rfl

/-- **Embedded-submanifold Lagrange multiplier theorem (regular-value form).**
On a finite-dimensional boundaryless `C^r` manifold (`1 ≤ r`), if `g : M → E` is `C^r` with `0` as
a regular value (`TauCeti.IsRegularValue I 𝓘(ℝ, E) g 0`), `p ∈ g ⁻¹' {0}`, and `f : M → ℝ` is
differentiable at `p`, then `mfderiv I 𝓘(ℝ, ℝ) f p` vanishes on
`Manifold.submanifoldTangentSubspace I (g ⁻¹' {0}) p` if and only if there exists
`Λ : StrongDual ℝ E` with `mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0`. -/
theorem submanifoldTangentSubspace_mfderiv_eq_zero_iff_exists_dual_of_isRegularValue
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {g : M → E} {f : M → ℝ} {p : M}
    (hg : ContMDiff I 𝓘(ℝ, E) r g)
    (hreg : IsRegularValue I 𝓘(ℝ, E) g 0)
    (hp : p ∈ g ⁻¹' {0})
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    (∀ v ∈ Manifold.submanifoldTangentSubspace I (g ⁻¹' {0}) p, mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ Λ : StrongDual ℝ E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + Λ (g x)) p = 0 :=
  submanifoldTangentSubspace_mfderiv_eq_zero_iff_exists_dual hr isOpen_univ (mem_univ p) hp
    hg.contMDiffOn (isRegularPoint_iff.mp (hreg.isRegularPoint hp)) hf

end EmbeddedSubmanifold

/-! ### 4. Hilbert-space Riesz Lagrange multiplier theorem -/

section HilbertRiesz

variable {X EM HM M E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma fun_add_toDual_apply {α : Type*} (f : α → ℝ) (g : α → E) (μ : E) :
    (fun x ↦ f x + InnerProductSpace.toDual ℝ E μ (g x)) = fun x ↦ f x + ⟪μ, g x⟫_ℝ :=
  funext fun x ↦ congrArg (f x + ·) InnerProductSpace.toDual_apply_apply

private lemma fun_add_toDual_symm_apply {α : Type*} (f : α → ℝ) (g : α → E)
    (Λ : StrongDual ℝ E) :
    (fun x ↦ f x + ⟪(InnerProductSpace.toDual ℝ E).symm Λ, g x⟫_ℝ) =
      fun x ↦ f x + Λ (g x) :=
  funext fun x ↦ congrArg (f x + ·) InnerProductSpace.toDual_symm_apply

/-- **Hilbert-space Riesz Lagrange multiplier equivalence (`HasFDerivAt` form).**
When the constraint target `E` is a real Hilbert space, `f'` vanishes on `ker g'` for surjective
`g' : X →L[ℝ] E` if and only if there exists a Riesz multiplier `μ : E` such that
`HasFDerivAt (fun x ↦ f x + ⟪μ, g x⟫_ℝ) 0 p`. -/
theorem hasFDerivAt_add_inner_eq_zero_iff_of_surjective
    {g : X → E} {g' : X →L[ℝ] E} {f : X → ℝ} {f' : X →L[ℝ] ℝ} {p : X}
    (hg' : HasFDerivAt g g' p) (hsurj : Surjective g') (hf' : HasFDerivAt f f' p) :
    (∀ v : X, g' v = 0 → f' v = 0) ↔
      ∃ μ : E, HasFDerivAt (fun x ↦ f x + ⟪μ, g x⟫_ℝ) (0 : X →L[ℝ] ℝ) p := by
  rw [hasFDerivAt_add_dual_comp_eq_zero_iff hg' hsurj hf']
  exact ⟨fun ⟨Λ, hΛ⟩ ↦ ⟨(InnerProductSpace.toDual ℝ E).symm Λ,
      (fun_add_toDual_symm_apply f g Λ).symm ▸ hΛ⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨InnerProductSpace.toDual ℝ E μ, (fun_add_toDual_apply f g μ).symm ▸ hμ⟩⟩

/-- **Hilbert-space Riesz Lagrange multiplier equivalence (`fderiv` form).**
If `g : X → E` into a real Hilbert space `E` and `f : X → ℝ` are Fréchet differentiable at `p` with
`fderiv ℝ g p` surjective, then `fderiv ℝ f p` vanishes on `ker (fderiv ℝ g p)` if and only if
there exists `μ : E` with `fderiv ℝ (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0`. -/
theorem fderiv_add_inner_eq_zero_iff_of_surjective
    {g : X → E} {f : X → ℝ} {p : X}
    (hg : DifferentiableAt ℝ g p) (hsurj : Surjective (fderiv ℝ g p))
    (hf : DifferentiableAt ℝ f p) :
    (∀ v : X, fderiv ℝ g p v = 0 → fderiv ℝ f p v = 0) ↔
      ∃ μ : E, fderiv ℝ (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0 := by
  rw [fderiv_add_dual_comp_eq_zero_iff_of_surjective hg hsurj hf]
  exact ⟨fun ⟨Λ, hΛ⟩ ↦ ⟨(InnerProductSpace.toDual ℝ E).symm Λ,
      (fun_add_toDual_symm_apply f g Λ).symm ▸ hΛ⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨InnerProductSpace.toDual ℝ E μ, (fun_add_toDual_apply f g μ).symm ▸ hμ⟩⟩

/-- **Hilbert-space Riesz constrained local extremum multiplier theorem.**
If `f : X → ℝ` has a local extremum on `{x | g x = g p}` at `p`, `g : X → E` into a real Hilbert
space `E` has a surjective strict Fréchet derivative `g'` at `p`, and `f` has a strict Fréchet
derivative `f'` at `p`, then there exists `μ : E` with
`HasFDerivAt (fun x ↦ f x + ⟪μ, g x⟫_ℝ) 0 p`. -/
theorem isLocalExtrOn_exists_inner_multiplier_of_hasStrictFDerivAt
    {g : X → E} {g' : X →L[ℝ] E} {f : X → ℝ} {f' : StrongDual ℝ X} {p : X}
    (hextr : IsLocalExtrOn f {x | g x = g p} p)
    (hg' : HasStrictFDerivAt g g' p) (hsurj : Surjective g')
    (hf' : HasStrictFDerivAt f f' p) :
    ∃ μ : E, HasFDerivAt (fun x ↦ f x + ⟪μ, g x⟫_ℝ) (0 : X →L[ℝ] ℝ) p := by
  obtain ⟨Λ, hΛ⟩ := isLocalExtrOn_exists_dual_multiplier_of_hasStrictFDerivAt hextr hg' hsurj hf'
  exact ⟨(InnerProductSpace.toDual ℝ E).symm Λ, (fun_add_toDual_symm_apply f g Λ).symm ▸ hΛ⟩

/-- **Banach-manifold Hilbert-Riesz Lagrange multiplier equivalence (surjective `mfderiv` form).**
For a manifold `M` modeled on a real Banach space `EM` and a real Hilbert space `E`, if
`g : M → E` and `f : M → ℝ` are differentiable at `p` with `mfderiv I 𝓘(ℝ, E) g p` surjective,
then `mfderiv I 𝓘(ℝ, ℝ) f p` vanishes on `ker (mfderiv I 𝓘(ℝ, E) g p)` if and only if there exists
`μ : E` such that `mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0`. -/
theorem mfderiv_add_inner_eq_zero_iff_of_surjective
    {g : M → E} {f : M → ℝ} {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, E) g p)
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, E) g p))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    (∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ, E) g p v = 0 → mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ μ : E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0 := by
  rw [mfderiv_add_dual_comp_eq_zero_iff_of_surjective hg hsurj hf]
  exact ⟨fun ⟨Λ, hΛ⟩ ↦ ⟨(InnerProductSpace.toDual ℝ E).symm Λ,
      (fun_add_toDual_symm_apply f g Λ).symm ▸ hΛ⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨InnerProductSpace.toDual ℝ E μ, (fun_add_toDual_apply f g μ).symm ▸ hμ⟩⟩

/-- **Banach-manifold Hilbert-Riesz Lagrange multiplier equivalence (`IsRegularPoint` form).**
At a regular point `p` of `g : M → E` into a real Hilbert space `E`, `mfderiv I 𝓘(ℝ, ℝ) f p`
vanishes on `ker (mfderiv I 𝓘(ℝ, E) g p)` if and only if there exists `μ : E` such that
`mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0`. -/
theorem mfderiv_add_inner_eq_zero_iff_of_isRegularPoint
    {g : M → E} {f : M → ℝ} {p : M}
    (hreg : IsRegularPoint I 𝓘(ℝ, E) g p)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    (∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ, E) g p v = 0 → mfderiv I 𝓘(ℝ, ℝ) f p v = 0) ↔
      ∃ μ : E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0 :=
  mfderiv_add_inner_eq_zero_iff_of_surjective hreg.mdifferentiableAt
    (isRegularPoint_iff.mp hreg) hf

/-- **Banach-manifold Hilbert-Riesz constrained local extremum theorem.**
On a boundaryless `C¹` Banach manifold `M`, if `f : M → ℝ` has a local extremum on
`{x | g x = g p}` at `p`, `g : M → E` into a real Hilbert space `E` and `f : M → ℝ` are `C¹` at
`p`, and `mfderiv I 𝓘(ℝ, E) g p` is surjective, then there exists `μ : E` with
`mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0`. -/
theorem isLocalExtrOn_exists_inner_mfderiv_eq_zero_of_surjective
    [I.Boundaryless] [IsManifold I 1 M]
    {g : M → E} {f : M → ℝ} {p : M}
    (hextr : IsLocalExtrOn f {x | g x = g p} p)
    (hg : ContMDiffAt I 𝓘(ℝ, E) 1 g p)
    (hsurj : Surjective (mfderiv I 𝓘(ℝ, E) g p))
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p) :
    ∃ μ : E, mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x + ⟪μ, g x⟫_ℝ) p = 0 := by
  obtain ⟨Λ, hΛ⟩ := isLocalExtrOn_exists_dual_mfderiv_eq_zero_of_surjective hextr hg hsurj hf
  exact ⟨(InnerProductSpace.toDual ℝ E).symm Λ, (fun_add_toDual_symm_apply f g Λ).symm ▸ hΛ⟩

end HilbertRiesz

/-! ### 5. Infinite-dimensional Hilbert witnesses and surjectivity sharpness -/

section Witnesses

private lemma not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (x : ℕ → ℝ) i) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, e] at hval
    have hsingle (j : ℕ) : (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) i =
        if j = i then 1 else 0 := by
      simpa only [Pi.single_apply, eq_comm] using
        congrFun (lp.coeFn_single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) i
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, ↓reduceIte] at hval
    exact hval
  exact hli.aleph0_le_rank.not_gt (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- **Active infinite-dimensional `ℓ²(ℕ)` Lagrange multiplier witness.**
On the infinite-dimensional real Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2`, there exist a surjective
bounded linear functional `T : H →L[ℝ] ℝ` and a unit vector `p : H` such that `x ↦ ‖x‖ ^ 2` attains
a global (hence local) minimum on `{x | T x = T p}` at `p` while `fderiv ℝ (fun x ↦ ‖x‖ ^ 2) p ≠ 0`,
and there exists a nonzero multiplier `Λ : StrongDual ℝ ℝ` satisfying
`HasFDerivAt (fun x ↦ ‖x‖ ^ 2 + Λ (T x)) 0 p`. -/
theorem exists_active_hilbert_multiplier_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) (p : lp (fun _ : ℕ ↦ ℝ) 2),
        Surjective T ∧
        IsMinOn (fun x ↦ ‖x‖ ^ 2) {x | T x = T p} p ∧
        fderiv ℝ (fun x ↦ ‖x‖ ^ 2) p ≠ 0 ∧
        ∃ Λ : StrongDual ℝ ℝ, Λ ≠ 0 ∧
          HasFDerivAt (fun x ↦ ‖x‖ ^ 2 + Λ (T x)) (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) p := by
  refine ⟨not_finiteDimensional_lp_two, ?_⟩
  let p : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  have hp_norm : ‖p‖ = 1 := by simp [p]
  have hp_inner : ⟪p, p⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
  let T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ p
  have hTp : T p = 1 := by simpa [T] using hp_inner
  have hT_surj : Surjective T := fun r ↦ ⟨r • p, by
    change ⟪p, r • p⟫_ℝ = r
    rw [real_inner_smul_right, hp_inner, mul_one]⟩
  have hmin : IsMinOn (fun x ↦ ‖x‖ ^ 2) {x | T x = T p} p := by
    intro x hx
    change ‖p‖ ^ 2 ≤ ‖x‖ ^ 2
    have hxT : ⟪p, x⟫_ℝ = 1 := by simpa [T, hTp] using hx
    have h1 : (1 : ℝ) ≤ ‖x‖ := by
      calc
        (1 : ℝ) = |⟪p, x⟫_ℝ| := by rw [hxT, abs_one]
        _ ≤ ‖p‖ * ‖x‖ := abs_real_inner_le_norm p x
        _ = ‖x‖ := by rw [hp_norm, one_mul]
    calc
      ‖p‖ ^ 2 = 1 := by rw [hp_norm, one_pow]
      _ ≤ ‖x‖ ^ 2 := by nlinarith
  have hfderiv_ne : fderiv ℝ (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖ ^ 2) p ≠ 0 := by
    rw [fderiv_norm_sq_apply]
    intro h0
    have happ := DFunLike.congr_fun h0 p
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, hp_inner,
      FunLike.coe_zero, Pi.zero_apply, nsmul_eq_mul] at happ
    norm_num at happ
  obtain ⟨Λ, hΛ⟩ := isLocalExtrOn_exists_dual_multiplier_of_hasStrictFDerivAt
    (Or.inl hmin.isLocalMinOn) T.hasStrictFDerivAt hT_surj (hasStrictFDerivAt_norm_sq p)
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    subst h0
    have hzero : HasFDerivAt (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖ ^ 2)
        (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) p := by
      simpa using hΛ
    exact hfderiv_ne hzero.fderiv
  exact ⟨T, p, hT_surj, hmin, hfderiv_ne, Λ, hΛ_ne, hΛ⟩

/-- **Infinite-dimensional Hilbert-codomain Riesz multiplier witness.**
For `X = lp (fun _ : ℕ ↦ ℝ) 2 × ℝ` and infinite-dimensional constraint Hilbert space
`E = lp (fun _ : ℕ ↦ ℝ) 2`, there exist a surjective continuous linear constraint
`g : X →L[ℝ] E`, a smooth objective `f : X → ℝ`, and `p ∈ g ⁻¹' {0}` such that `f` attains a
global minimum on `{x | g x = 0}` at `p` with `fderiv ℝ f p ≠ 0`, and there exists a nonzero Riesz
multiplier `μ : E` satisfying `HasFDerivAt (fun x ↦ f x + ⟪μ, g x⟫_ℝ) 0 p`. -/
theorem exists_active_infinite_codomain_multiplier_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (g : (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
        (f : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ → ℝ) (p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ),
        Surjective g ∧ g p = 0 ∧
        IsMinOn f {x | g x = 0} p ∧
        fderiv ℝ f p ≠ 0 ∧
        ∃ μ : lp (fun _ : ℕ ↦ ℝ) 2, μ ≠ 0 ∧
          HasFDerivAt (fun x ↦ f x + ⟪μ, g x⟫_ℝ)
            (0 : (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) →L[ℝ] ℝ) p := by
  refine ⟨not_finiteDimensional_lp_two, ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let g : (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    ContinuousLinearMap.fst ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ -
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀).comp
        (ContinuousLinearMap.snd ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)
  have hg_apply (x : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) : g x = x.1 - x.2 • e₀ := rfl
  have hg_surj : Surjective g := fun y ↦ ⟨(y, 0), by simp [hg_apply]⟩
  let f : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ → ℝ := fun x ↦ ‖x.1‖ ^ 2 + (x.2 - 1) ^ 2
  let p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ := ((2⁻¹ : ℝ) • e₀, 2⁻¹)
  have hgp : g p = 0 := by simp [hg_apply, p]
  have hmin : IsMinOn f {x | g x = 0} p := by
    intro x hx
    change f p ≤ f x
    have hx1 : x.1 = x.2 • e₀ := sub_eq_zero.mp (by simpa [hg_apply] using hx)
    have hfx : f x = x.2 ^ 2 + (x.2 - 1) ^ 2 := by
      simp only [f, hx1, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
    have hfp : f p = 2⁻¹ := by
      simp only [f, p, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
      norm_num
    rw [hfp, hfx]
    nlinarith [sq_nonneg (x.2 - 2⁻¹)]
  let f' : (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) →L[ℝ] ℝ :=
    (2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ) +
      (2 • innerSL ℝ (p.2 - 1)).comp (ContinuousLinearMap.snd ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)
  have hf_strict : HasStrictFDerivAt f f' p := by
    have h1 : HasStrictFDerivAt (fun x : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ ↦ ‖x.1‖ ^ 2)
        ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)) p :=
      (hasStrictFDerivAt_norm_sq p.1).comp p
        (ContinuousLinearMap.fst ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ).hasStrictFDerivAt
    have hsq_eq : (fun x : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ ↦ ‖x.2 - 1‖ ^ 2) =
        fun x ↦ (x.2 - 1) ^ 2 := funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
    have h2 : HasStrictFDerivAt (fun x : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ ↦ (x.2 - 1) ^ 2)
        ((2 • innerSL ℝ (p.2 - 1)).comp
          (ContinuousLinearMap.snd ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)) p :=
      hsq_eq ▸ ((hasStrictFDerivAt_norm_sq (p.2 - 1)).comp p
        ((ContinuousLinearMap.snd ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ).hasStrictFDerivAt.sub_const
          (1 : ℝ)))
    exact h1.add h2
  have hfderiv_ne : fderiv ℝ f p ≠ 0 := by
    rw [hf_strict.hasFDerivAt.fderiv]
    intro h0
    have happ := DFunLike.congr_fun h0 (0, 1)
    have hval : f' (0, 1) = -1 := by
      simp [f', p]
      norm_num
    rw [hval] at happ
    norm_num at happ
  have hextr : IsLocalExtrOn f {x | g x = g p} p := by
    rw [hgp]; exact Or.inl hmin.isLocalMinOn
  obtain ⟨μ, hμ⟩ := isLocalExtrOn_exists_inner_multiplier_of_hasStrictFDerivAt
    hextr g.hasStrictFDerivAt hg_surj hf_strict
  have hμ_ne : μ ≠ 0 := by
    intro h0
    subst h0
    have hzero : HasFDerivAt f (0 : (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) →L[ℝ] ℝ) p := by simpa using hμ
    exact hfderiv_ne hzero.fderiv
  exact ⟨g, f, p, hg_surj, hgp, hmin, hfderiv_ne, μ, hμ_ne, hμ⟩

/-- **Sharpness of surjectivity in the Lagrange multiplier theorem.**
For the smooth constraint `g : ℝ → ℝ` given by `g x = x ^ 2` (whose derivative at `0` is `0`, hence
not surjective) and `f : ℝ → ℝ` given by `f x = x`, `f` attains a local (in fact global) extremum
on `{x | g x = g 0} = {0}` at `0`, yet there exists no multiplier `Λ : StrongDual ℝ ℝ` such that
`HasFDerivAt (fun x ↦ x + Λ (x ^ 2)) 0 0` (nor
`mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x ↦ x + Λ (x ^ 2)) 0 = 0`). -/
theorem isLocalExtrOn_and_not_exists_dual_multiplier_sq :
    IsLocalExtrOn (fun x : ℝ ↦ x) {x : ℝ | x ^ 2 = (0 : ℝ) ^ 2} 0 ∧
      HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 ∧
      HasStrictFDerivAt (fun x : ℝ ↦ x) (ContinuousLinearMap.id ℝ ℝ) 0 ∧
      ¬ Surjective (fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0) ∧
      (¬ ∃ Λ : StrongDual ℝ ℝ,
        HasFDerivAt (fun x : ℝ ↦ x + Λ (x ^ 2)) (0 : ℝ →L[ℝ] ℝ) 0) ∧
      (¬ ∃ Λ : StrongDual ℝ ℝ,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x + Λ (x ^ 2)) 0 = 0) := by
  have hg_strict : HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa! using (hasStrictDerivAt_pow 2 (0 : ℝ)).hasStrictFDerivAt
  have hf_strict : HasStrictFDerivAt (fun x : ℝ ↦ x) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    hasStrictFDerivAt_id 0
  have hextr : IsLocalExtrOn (fun x : ℝ ↦ x) {x : ℝ | x ^ 2 = (0 : ℝ) ^ 2} 0 := by
    have hmin : IsMinOn (fun x : ℝ ↦ x) {x : ℝ | x ^ 2 = (0 : ℝ) ^ 2} 0 := by
      intro x hx
      change (0 : ℝ) ≤ x
      have hx0 : x = 0 := sq_eq_zero_iff.mp (by simpa using hx)
      simp [hx0]
    exact Or.inl hmin.isLocalMinOn
  have hnot_surj : ¬ Surjective (fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0) := by
    rw [hg_strict.hasFDerivAt.fderiv]
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj 1
    simp at hx
  have hsum_fderiv (Λ : StrongDual ℝ ℝ) :
      HasFDerivAt (fun x : ℝ ↦ x + Λ (x ^ 2)) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hf_strict.hasFDerivAt.add (Λ.hasFDerivAt.comp (0 : ℝ) hg_strict.hasFDerivAt)).congr_fderiv
      (by simp)
  have hno_fderiv : ¬ ∃ Λ : StrongDual ℝ ℝ,
      HasFDerivAt (fun x : ℝ ↦ x + Λ (x ^ 2)) (0 : ℝ →L[ℝ] ℝ) 0 := by
    rintro ⟨Λ, hΛ⟩
    have hid0 : ContinuousLinearMap.id ℝ ℝ = 0 := (hsum_fderiv Λ).unique hΛ
    have h10 : (1 : ℝ) = 0 := DFunLike.congr_fun hid0 1
    exact one_ne_zero h10
  have hno_mfderiv : ¬ ∃ Λ : StrongDual ℝ ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x + Λ (x ^ 2)) 0 = 0 := by
    rintro ⟨Λ, hΛ⟩
    have hid0 : ContinuousLinearMap.id ℝ ℝ = 0 := by
      have hmf := (hsum_fderiv Λ).hasMFDerivAt.mfderiv
      exact hmf.symm.trans hΛ
    have h10 : (1 : ℝ) = 0 := DFunLike.congr_fun hid0 1
    exact one_ne_zero h10
  exact ⟨hextr, hg_strict, hf_strict, hnot_surj, hno_fderiv, hno_mfderiv⟩

end Witnesses

end Variational
