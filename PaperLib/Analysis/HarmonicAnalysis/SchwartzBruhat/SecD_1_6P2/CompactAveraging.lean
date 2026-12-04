/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.TorusSplit

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.GrothendieckSeries
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Compact Subgroup Averaging on Elementary Abelian Schwartz–Bruhat Spaces

This module establishes the two compact-subgroup averaging and quotient-identification results for
elementary abelian Schwartz–Bruhat spaces `ElemAbelianSchwartz m n r F`:

1. **Connected compact (torus) averaging**: using the completed projective tensor splitting
   `ElemAbelianSchwartz.completedTensorTorusCLE` and Grothendieck's Fréchet series representation
   (`LocallyConvex.CompletedProjectiveTensor.exists_hasSum_bilinear_of_frechet`), every function
   `f : ElemAbelianSchwartz m (n + b) r F` expands as a Fréchet-convergent series
   `∑' k, c k • tensorMul b (fn k) (Fn k)` with `∑ ‖c k‖ < ∞` and `fn k → 0`, `Fn k → 0`,
   admitting pointwise expansion and term-by-term Haar integration along `UnitAddTorus (Fin b)`
   (`exists_grothendieck_series_torusSplit`). The resulting torus-averaging operator
   `torusAverageCLM b` is a continuous linear surjection onto `ElemAbelianSchwartz m n r F`, with
   right inverse `torusPullbackCLM b` inducing a Fréchet isomorphism `torusInvariantCLE b` onto the
   closed `UnitAddTorus (Fin b)`-invariant submodule `torusInvariantSubmodule b`.
2. **Finite subgroup averaging and quotient identifications**:
   - For any finite subgroup `K ≤ ElemAbelianModel m n r F`, `finiteAverageCLM K` is the continuous
     idempotent projection onto `K`-invariant Schwartz–Bruhat functions.
   - For any subgroup `K ≤ F` of the finite factor, `quotientFiniteAverageCLM K` and
     `quotientFinitePullbackCLM K` identify `ElemAbelianSchwartz m n r (F ⧸ K)` with the closed
     `K`-invariant submodule `quotientFiniteInvariantSubmodule K` via
     `quotientFiniteInvariantCLE K`.
   - For any finite subgroup `K ≤ UnitAddTorus (Fin n)`, `exists_torus_quotient_covering` constructs
     a linear covering equivalence `A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)` realizing the torus quotient
     `torusQuotientHom A hA : UnitAddTorus (Fin n) →ₜ+ UnitAddTorus (Fin n)` with kernel `K`, and
     `torusFinitePullbackCLM A hA` / `torusFiniteAverageCLM A hA` yield a Fréchet isomorphism
     `torusFiniteInvariantCLE A hA` onto the closed `K`-invariant submodule
     `torusFiniteInvariantSubmodule K`.

## Main declarations

- `ElemAbelianSchwartz.torusAverageCLM`, `ElemAbelianSchwartz.torusAverageCLM_apply`,
  `ElemAbelianSchwartz.torusAverageCLM_apply_add`, `ElemAbelianSchwartz.torusAverageCLM_tensorMul`.
- `ElemAbelianSchwartz.exists_grothendieck_series_torusSplit`.
- `ElemAbelianSchwartz.torusPullbackCLM`, `ElemAbelianSchwartz.torusAverageCLM_surjective`,
  `ElemAbelianSchwartz.torusInvariantSubmodule`,
  `ElemAbelianSchwartz.isClosed_torusInvariantSubmodule`,
  `ElemAbelianSchwartz.torusInvariantCLE`.
- `ElemAbelianSchwartz.finiteAverageCLM`, `ElemAbelianSchwartz.finiteAverageCLM_invariant`,
  `ElemAbelianSchwartz.finiteAverageCLM_eq_self_iff`,
  `ElemAbelianSchwartz.finiteAverageCLM_idempotent`.
- `ElemAbelianSchwartz.quotientFinitePullbackCLM`, `ElemAbelianSchwartz.quotientFiniteAverageCLM`,
  `ElemAbelianSchwartz.quotientFiniteInvariantSubmodule`,
  `ElemAbelianSchwartz.quotientFiniteInvariantCLE`.
- `ElemAbelianSchwartz.exists_torus_quotient_covering`, `ElemAbelianSchwartz.torusQuotientHom`,
  `ElemAbelianSchwartz.torusFinitePullbackCLM`, `ElemAbelianSchwartz.torusFiniteAverageCLM`,
  `ElemAbelianSchwartz.torusFiniteInvariantSubmodule`,
  `ElemAbelianSchwartz.torusFiniteInvariantCLE`.
- `ElemAbelianSchwartz.torusAverageCLM_gaussianWitness_mFourier_zero`,
  `ElemAbelianSchwartz.torusAverageCLM_gaussianWitness_mFourier_ne_zero`,
  `ElemAbelianSchwartz.finiteAverageCLM_witness`,
  `ElemAbelianSchwartz.torusFiniteAverageCLM_witness`.

## Source correspondence

- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France 89 (1961), 43–75;
  M. S. Osborne, *On the Schwartz–Bruhat space and the Paley–Wiener theorem for locally compact
  abelian groups*, J. Funct. Anal. 19 (1975), 40–49.
-/

public section

open Filter LocallyConvex MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal

namespace SchwartzBruhat

namespace ElemAbelianSchwartz

/-! ### Torus Haar averaging and Grothendieck series representation -/

section TorusAveraging

variable {m n r : ℕ} {F : Type*} [Fintype F]

@[grind =]
theorem tensorMul_splitModelEquiv [Add F] [TopologicalSpace F] {b : ℕ}
    (f : ElemAbelianSchwartz m n r F) (g : SmoothTorus (Fin b))
    (a' : ElemAbelianModel m n r F) (θ : UnitAddTorus (Fin b)) :
    tensorMul b f g (splitModelEquiv m n b r F (a', θ)) = f a' * g θ := by
  rcases a' with ⟨x, θ₁, ν, a⟩
  simp [splitModelEquiv_apply, tensorMul_apply]

/-- Continuous torus-averaging operator along the factor `UnitAddTorus (Fin b)`, defined as the
`0`-th torus Fourier slice `torusFourierSliceCLM 0`. -/
noncomputable def torusAverageCLM (b : ℕ) :
    ElemAbelianSchwartz m (n + b) r F →L[ℂ] ElemAbelianSchwartz m n r F :=
  torusFourierSliceCLM 0

theorem torusAverageCLM_def (b : ℕ) :
    torusAverageCLM (m := m) (n := n) (r := r) (F := F) b = torusFourierSliceCLM 0 := by
  rfl

private theorem torusAverageCLM_apply_raw {b : ℕ} (h : ElemAbelianSchwartz m (n + b) r F)
    (a' : ElemAbelianModel m n r F) :
    torusAverageCLM b h a' =
      ∫ g : UnitAddTorus (Fin b),
        h (a'.1, splitTorusEquiv n b (a'.2.1, g), a'.2.2.1, a'.2.2.2) := by
  rw [torusAverageCLM_def, torusFourierSliceCLM_apply,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp [UnitAddTorus.mFourier_zero]

@[simp]
theorem torusAverageCLM_apply [Add F] [TopologicalSpace F] {b : ℕ}
    (h : ElemAbelianSchwartz m (n + b) r F) (a' : ElemAbelianModel m n r F) :
    torusAverageCLM b h a' =
      ∫ g : UnitAddTorus (Fin b), h (splitModelEquiv m n b r F (a', g)) := by
  rcases a' with ⟨x, θ₁, ν, a⟩
  simpa [splitModelEquiv_apply] using torusAverageCLM_apply_raw h (x, θ₁, ν, a)

/-- Translation invariance of the Haar average along `UnitAddTorus (Fin b)`. -/
theorem torusAverageCLM_apply_add [Add F] [TopologicalSpace F] {b : ℕ}
    (h : ElemAbelianSchwartz m (n + b) r F) (a' : ElemAbelianModel m n r F)
    (g' : UnitAddTorus (Fin b)) :
    torusAverageCLM b h a' =
      ∫ g : UnitAddTorus (Fin b), h (splitModelEquiv m n b r F (a', g' + g)) := by
  rw [torusAverageCLM_apply]
  exact (integral_add_left_eq_self
    (f := fun g : UnitAddTorus (Fin b) ↦ h (splitModelEquiv m n b r F (a', g))) g').symm

@[simp]
theorem torusAverageCLM_tensorMul {b : ℕ} (f : ElemAbelianSchwartz m n r F)
    (g : SmoothTorus (Fin b)) :
    torusAverageCLM b (tensorMul b f g) = SmoothTorus.integralCLM g • f := by
  rw [torusAverageCLM_def, torusFourierSliceCLM_tensorMul,
    SmoothTorus.mFourierCoeffCLM_zero_eq_integralCLM]

/-- **Grothendieck series representation and term-by-term Haar averaging on `A = A' × 𝕋^b`**:
every `f : ElemAbelianSchwartz m (n + b) r F` admits an absolutely summable scalar sequence
`c : ℕ → ℂ` and null sequences `fn : ℕ → ElemAbelianSchwartz m n r F`,
`Fn : ℕ → SmoothTorus (Fin b)` such that `∑' k, c k • tensorMul b (fn k) (Fn k) = f` in the
Fréchet topology, with uniform sup-norm bounds, pointwise absolute expansion, and term-by-term
Haar integration along `UnitAddTorus (Fin b)`. -/
theorem exists_grothendieck_series_torusSplit [Add F] [TopologicalSpace F] {b : ℕ}
    (f : ElemAbelianSchwartz m (n + b) r F) :
    ∃ (c : ℕ → ℂ) (fn : ℕ → ElemAbelianSchwartz m n r F) (Fn : ℕ → SmoothTorus (Fin b)),
      Summable (fun k ↦ ‖c k‖) ∧ Tendsto fn atTop (𝓝 0) ∧ Tendsto Fn atTop (𝓝 0) ∧
      HasSum (fun k ↦ c k • tensorMul b (fn k) (Fn k)) f ∧
      (∃ M₁ : ℝ, ∀ k a', ‖fn k a'‖ ≤ M₁) ∧ (∃ M₂ : ℝ, ∀ k g, ‖Fn k g‖ ≤ M₂) ∧
      (∀ (a' : ElemAbelianModel m n r F) (g : UnitAddTorus (Fin b)),
        HasSum (fun k ↦ c k * fn k a' * Fn k g) (f (splitModelEquiv m n b r F (a', g)))) ∧
      (∀ (a' : ElemAbelianModel m n r F) (g' : UnitAddTorus (Fin b)),
        HasSum (fun k ↦ c k * fn k a' * SmoothTorus.integralCLM (Fn k))
          (∫ g : UnitAddTorus (Fin b), f (splitModelEquiv m n b r F (a', g' + g)))) := by
  have : IsFrechetSpace ℂ (ElemAbelianSchwartz m n r F) := ElemAbelianSchwartz.isFrechetSpace
  have : IsFrechetSpace ℂ (SmoothTorus (Fin b)) := SmoothTorus.isFrechetSpace
  obtain ⟨c, fn, Fn, hc, hfn, hFn, hsum⟩ :=
    CompletedProjectiveTensor.exists_hasSum_bilinear_of_frechet
      (tensorTorusToElem (m := m) (n := n) (r := r) (F := F) b)
      (fun u v ↦ tensorMul b u v)
      (fun u v ↦ tensorTorusToElem_tmul u v)
      ((completedTensorTorusCLE b).symm f)
  have hf_eq : tensorTorusToElem b ((completedTensorTorusCLE b).symm f) = f := by
    rw [completedTensorTorusCLE_symm_apply]
    exact tensorTorusToElem_elemToTensorTorus f
  rw [hf_eq] at hsum
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := CompletedProjectiveTensor.exists_seminorm_le_of_tendsto_zero
    (withSeminorms.continuous_seminorm (0, 0)) hfn
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := CompletedProjectiveTensor.exists_seminorm_le_of_tendsto_zero
    (SmoothTorus.withSeminorms.continuous_seminorm 0) hFn
  have hbd₁ : ∀ k a', ‖fn k a'‖ ≤ M₁ := fun k a' ↦
    (norm_apply_le_seminorm 0 0 (fn k) a').trans (by
      simpa only [seminormFamily_apply] using hM₁ k)
  have hbd₂ : ∀ k g, ‖Fn k g‖ ≤ M₂ := fun k g ↦
    (SmoothTorus.norm_apply_le_derivSeminorm 0 (Fn k) g).trans (hM₂ k)
  have hpt : ∀ (a' : ElemAbelianModel m n r F) (g : UnitAddTorus (Fin b)),
      HasSum (fun k ↦ c k * fn k a' * Fn k g)
        (f (splitModelEquiv m n b r F (a', g))) := fun a' g ↦ by
    let p := splitModelEquiv m n b r F (a', g)
    have hmap := hsum.map (evalCLM p).toLinearMap.toAddMonoidHom (evalCLM p).continuous
    have hmap' : HasSum (fun k ↦ (evalCLM p) (c k • tensorMul b (fn k) (Fn k))) (evalCLM p f) :=
      hmap
    rw [evalCLM_apply] at hmap'
    refine hmap'.congr_fun fun k ↦ ?_
    rw [evalCLM_apply, coe_smul, Pi.smul_apply, smul_eq_mul, tensorMul_splitModelEquiv, mul_assoc]
  refine ⟨c, fn, Fn, hc, hfn, hFn, hsum, ⟨M₁, hbd₁⟩, ⟨M₂, hbd₂⟩, hpt, fun a' g' ↦ ?_⟩
  let term : ℕ → UnitAddTorus (Fin b) → ℂ := fun k g ↦ c k * fn k a' * Fn k (g' + g)
  have hterm_int : ∀ k, Integrable (term k) := fun k ↦ by
    have hcont : Continuous (term k) :=
      continuous_const.mul ((Fn k).continuous.comp (continuous_const.add continuous_id))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm_norm : Summable (fun k ↦ ∫ g : UnitAddTorus (Fin b), ‖term k g‖) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hc.mul_right (M₁ * M₂))
    have hle : ∀ g : UnitAddTorus (Fin b), ‖term k g‖ ≤ ‖c k‖ * (M₁ * M₂) := fun g ↦ by
      simp only [term, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hbd₁ k a') (hbd₂ k (g' + g)) (norm_nonneg _) hM₁_nn) (norm_nonneg _)
    calc ∫ g : UnitAddTorus (Fin b), ‖term k g‖
        ≤ ∫ _ : UnitAddTorus (Fin b), ‖c k‖ * (M₁ * M₂) :=
          integral_mono (hterm_int k).norm (integrable_const _) hle
      _ = ‖c k‖ * (M₁ * M₂) := by simp
  have hint_sum := MeasureTheory.hasSum_integral_of_summable_integral_norm hterm_int hterm_norm
  have hrhs : (fun g : UnitAddTorus (Fin b) ↦ ∑' k, term k g) =
      fun g ↦ f (splitModelEquiv m n b r F (a', g' + g)) :=
    funext fun g ↦ (hpt a' (g' + g)).tsum_eq
  rw [hrhs] at hint_sum
  refine hint_sum.congr_fun fun k ↦ ?_
  calc c k * fn k a' * SmoothTorus.integralCLM (Fn k)
      = c k * fn k a' * SmoothTorus.integralCLM (SmoothTorus.translateCLM g' (Fn k)) := by
        rw [SmoothTorus.integralCLM_translateCLM]
    _ = ∫ g : UnitAddTorus (Fin b), c k * fn k a' * Fn k (g' + g) := by
        rw [SmoothTorus.integralCLM_apply, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun g ↦ by
          dsimp only
          rw [SmoothTorus.translateCLM_apply])

/-- Pullback continuous linear map `f ↦ ((a', g) ↦ f a')` along the projection
`A' × 𝕋^b → A'`, defined as `f ↦ tensorMul b f (SmoothTorus.mFourier 0)`. -/
noncomputable def torusPullbackCLM (b : ℕ) :
    ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m (n + b) r F :=
  let toLM : ElemAbelianSchwartz m n r F →ₗ[ℂ] ElemAbelianSchwartz m (n + b) r F :=
    { toFun := fun f ↦ tensorMul b f (SmoothTorus.mFourier 0)
      map_add' := fun f₁ f₂ ↦ by simp [map_add]
      map_smul' := fun c f ↦ by simp [map_smul] }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
      fun ⟨k, N⟩ ↦
        let C : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ N * SmoothTorus.derivSeminorm N
          (SmoothTorus.mFourier (0 : Fin b → ℤ)))
        ⟨{(k, N)}, C, fun f ↦ by
          rw [Finset.sup_singleton]
          simp only [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
            seminormFamily_apply]
          rw [Real.coe_toNNReal _ (mul_nonneg (by positivity) (apply_nonneg _ _))]
          calc seminorm k N (tensorMul b f (SmoothTorus.mFourier 0))
              ≤ (2 : ℝ) ^ N * seminorm k N f *
                  SmoothTorus.derivSeminorm N (SmoothTorus.mFourier 0) :=
                seminorm_tensorMul_le k N f (SmoothTorus.mFourier 0)
            _ = (2 : ℝ) ^ N * SmoothTorus.derivSeminorm N (SmoothTorus.mFourier 0) *
                  seminorm k N f := by ring⟩ }

theorem torusPullbackCLM_def {b : ℕ} (f : ElemAbelianSchwartz m n r F) :
    torusPullbackCLM b f = tensorMul b f (SmoothTorus.mFourier 0) := by
  rfl

@[simp, grind =]
theorem torusPullbackCLM_apply [Add F] [TopologicalSpace F] {b : ℕ}
    (f : ElemAbelianSchwartz m n r F) (a' : ElemAbelianModel m n r F)
    (g : UnitAddTorus (Fin b)) :
    torusPullbackCLM b f (splitModelEquiv m n b r F (a', g)) = f a' := by
  rw [torusPullbackCLM_def, tensorMul_splitModelEquiv, SmoothTorus.mFourier_zero,
    SmoothTorus.coe_one, Pi.one_apply, mul_one]

@[simp]
theorem torusAverageCLM_comp_torusPullbackCLM {b : ℕ} (f : ElemAbelianSchwartz m n r F) :
    torusAverageCLM b (torusPullbackCLM b f) = f := by
  rw [torusPullbackCLM_def, torusAverageCLM_tensorMul, SmoothTorus.integralCLM_mFourier_zero,
    one_smul]

/-- The torus-averaging map `torusAverageCLM b` is surjective. -/
theorem torusAverageCLM_surjective (b : ℕ) :
    Function.Surjective (torusAverageCLM (m := m) (n := n) (r := r) (F := F) b) :=
  Function.RightInverse.surjective (torusAverageCLM_comp_torusPullbackCLM (b := b))

/-- The submodule of `ElemAbelianSchwartz m (n + b) r F` consisting of functions invariant under
translation in the `UnitAddTorus (Fin b)` factor. -/
def torusInvariantSubmodule (b : ℕ) : Submodule ℂ (ElemAbelianSchwartz m (n + b) r F) where
  carrier := {h | ∀ (a' : ElemAbelianModel m n r F) (g' g : UnitAddTorus (Fin b)),
    h (a'.1, splitTorusEquiv n b (a'.2.1, g' + g), a'.2.2.1, a'.2.2.2) =
      h (a'.1, splitTorusEquiv n b (a'.2.1, g'), a'.2.2.1, a'.2.2.2)}
  zero_mem' _ _ _ := rfl
  add_mem' {h₁ h₂} hh₁ hh₂ a' g' g := by simp only [coe_add, Pi.add_apply, hh₁ a' g' g, hh₂ a' g' g]
  smul_mem' c {h} hh a' g' g := by simp only [coe_smul, Pi.smul_apply, hh a' g' g]

theorem mem_torusInvariantSubmodule [Add F] [TopologicalSpace F] {b : ℕ}
    {h : ElemAbelianSchwartz m (n + b) r F} :
    h ∈ torusInvariantSubmodule b ↔
      ∀ (a' : ElemAbelianModel m n r F) (g' g : UnitAddTorus (Fin b)),
        h (splitModelEquiv m n b r F (a', g' + g)) =
          h (splitModelEquiv m n b r F (a', g')) := by
  change (∀ (a' : ElemAbelianModel m n r F) (g' g : UnitAddTorus (Fin b)),
    h (a'.1, splitTorusEquiv n b (a'.2.1, g' + g), a'.2.2.1, a'.2.2.2) =
      h (a'.1, splitTorusEquiv n b (a'.2.1, g'), a'.2.2.1, a'.2.2.2)) ↔ _
  constructor <;> intro hyp ⟨x, θ₁, ν, a⟩ g' g <;>
    simpa [splitModelEquiv_apply] using hyp (x, θ₁, ν, a) g' g

/-- The `UnitAddTorus (Fin b)`-invariant submodule is closed in
`ElemAbelianSchwartz m (n + b) r F`. -/
theorem isClosed_torusInvariantSubmodule (b : ℕ) :
    IsClosed (torusInvariantSubmodule (m := m) (n := n) (r := r) (F := F) b :
      Set (ElemAbelianSchwartz m (n + b) r F)) := by
  have heq : (torusInvariantSubmodule (m := m) (n := n) (r := r) (F := F) b :
      Set (ElemAbelianSchwartz m (n + b) r F)) =
      ⋂ a' : ElemAbelianModel m n r F, ⋂ g' : UnitAddTorus (Fin b),
        ⋂ g : UnitAddTorus (Fin b),
          {h | evalCLM (a'.1, splitTorusEquiv n b (a'.2.1, g' + g), a'.2.2.1, a'.2.2.2) h =
            evalCLM (a'.1, splitTorusEquiv n b (a'.2.1, g'), a'.2.2.1, a'.2.2.2) h} := by
    ext h; simp [torusInvariantSubmodule]
  rw [heq]
  exact isClosed_iInter fun a' ↦ isClosed_iInter fun g' ↦ isClosed_iInter fun g ↦
    isClosed_eq (evalCLM _).continuous (evalCLM _).continuous

/-- Pullbacks from `ElemAbelianSchwartz m n r F` lie in `torusInvariantSubmodule b`. -/
theorem torusPullbackCLM_mem_torusInvariantSubmodule {b : ℕ}
    (f : ElemAbelianSchwartz m n r F) :
    torusPullbackCLM b f ∈ torusInvariantSubmodule b := by
  intro a' g' g; rw [torusPullbackCLM_def]; simp [tensorMul_apply, SmoothTorus.mFourier_zero]

/-- On `UnitAddTorus (Fin b)`-invariant functions, averaging followed by pullback is the
identity. -/
theorem torusPullbackCLM_torusAverageCLM_of_mem {b : ℕ}
    {h : ElemAbelianSchwartz m (n + b) r F} (hh : h ∈ torusInvariantSubmodule b) :
    torusPullbackCLM b (torusAverageCLM b h) = h := by
  ext ⟨x, θ, ν, a⟩
  set θ₁ := ((splitTorusEquiv n b).symm θ).1; set θ₂ := ((splitTorusEquiv n b).symm θ).2
  have hθ : splitTorusEquiv n b (θ₁, θ₂) = θ := (splitTorusEquiv n b).apply_symm_apply θ
  have hconst : ∀ g : UnitAddTorus (Fin b),
      h (x, splitTorusEquiv n b (θ₁, g), ν, a) = h (x, θ, ν, a) := fun g ↦ by
    have h1 := hh (x, θ₁, ν, a) 0 g; have h2 := hh (x, θ₁, ν, a) 0 θ₂
    simp only [zero_add] at h1 h2; rw [h1, ← h2, hθ]
  rw [torusPullbackCLM_def, tensorMul_apply, SmoothTorus.mFourier_zero, SmoothTorus.coe_one,
    Pi.one_apply, mul_one, torusAverageCLM_apply_raw]
  change (∫ g : UnitAddTorus (Fin b), h (x, splitTorusEquiv n b (θ₁, g), ν, a)) = h (x, θ, ν, a)
  rw [integral_congr_ae (Eventually.of_forall hconst)]; simp

/-- Fréchet isomorphism identifying `ElemAbelianSchwartz m n r F` with the closed
`UnitAddTorus (Fin b)`-invariant submodule `torusInvariantSubmodule b` of
`ElemAbelianSchwartz m (n + b) r F`. -/
noncomputable def torusInvariantCLE (b : ℕ) :
    ElemAbelianSchwartz m n r F ≃L[ℂ]
      torusInvariantSubmodule (m := m) (n := n) (r := r) (F := F) b where
  toFun f := ⟨torusPullbackCLM b f, torusPullbackCLM_mem_torusInvariantSubmodule f⟩
  invFun h := torusAverageCLM b h.1
  map_add' f₁ f₂ := Subtype.ext (map_add (torusPullbackCLM b) f₁ f₂)
  map_smul' c f := Subtype.ext (map_smul (torusPullbackCLM b) c f)
  left_inv f := torusAverageCLM_comp_torusPullbackCLM f
  right_inv h := Subtype.ext (torusPullbackCLM_torusAverageCLM_of_mem h.2)
  continuous_toFun := (torusPullbackCLM b).continuous.subtype_mk _
  continuous_invFun := (torusAverageCLM b).continuous.comp continuous_subtype_val

@[simp, grind =]
theorem torusInvariantCLE_apply {b : ℕ} (f : ElemAbelianSchwartz m n r F) :
    (torusInvariantCLE b f : ElemAbelianSchwartz m (n + b) r F) = torusPullbackCLM b f := by rfl

@[simp, grind =]
theorem torusInvariantCLE_symm_apply {b : ℕ}
    (h : torusInvariantSubmodule (m := m) (n := n) (r := r) (F := F) b) :
    (torusInvariantCLE b).symm h = torusAverageCLM b h.1 := by rfl

end TorusAveraging

/-! ### Finite subgroup averaging on `ElemAbelianSchwartz` -/

section FiniteSubgroupAveraging

variable {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]

/-- Continuous finite-subgroup averaging operator
`f ↦ (x ↦ (|K| : ℂ)⁻¹ * ∑ k : K, f (x + k))` on `ElemAbelianSchwartz m n r F`. -/
noncomputable def finiteAverageCLM (K : AddSubgroup (ElemAbelianModel m n r F)) [Fintype K] :
    ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m n r F :=
  ((Fintype.card K : ℂ)⁻¹) • ∑ k : K, translateCLM k.1

@[simp, grind =]
theorem finiteAverageCLM_apply (K : AddSubgroup (ElemAbelianModel m n r F)) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) (x : ElemAbelianModel m n r F) :
    finiteAverageCLM K f x = (Fintype.card K : ℂ)⁻¹ * ∑ k : K, f (x + k.1) := by
  simp only [finiteAverageCLM, smul_apply, sum_apply,
    coe_smul, Pi.smul_apply, smul_eq_mul, coe_sum, Finset.sum_apply, translateCLM_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [add_comm]

/-- Averaging over a finite subgroup `K` produces a `K`-invariant function. -/
theorem finiteAverageCLM_invariant (K : AddSubgroup (ElemAbelianModel m n r F)) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) (x : ElemAbelianModel m n r F)
    {k : ElemAbelianModel m n r F} (hk : k ∈ K) :
    finiteAverageCLM K f (x + k) = finiteAverageCLM K f x := by
  rw [finiteAverageCLM_apply, finiteAverageCLM_apply]; congr 1
  refine Fintype.sum_equiv (Equiv.addLeft (⟨k, hk⟩ : K)) _ _ fun k' ↦ ?_
  change f (x + k + k'.1) = f (x + (k + k'.1)); rw [add_assoc]

/-- A function is fixed by `finiteAverageCLM K` if and only if it is `K`-invariant. -/
theorem finiteAverageCLM_eq_self_iff (K : AddSubgroup (ElemAbelianModel m n r F)) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) :
    finiteAverageCLM K f = f ↔ ∀ x, ∀ k ∈ K, f (x + k) = f x := by
  refine ⟨fun h x k hk ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]; exact finiteAverageCLM_invariant K f x hk
  · ext x; rw [finiteAverageCLM_apply]
    have hsum : ∑ k : K, f (x + k.1) = (Fintype.card K : ℂ) * f x := by
      simp [fun k : K ↦ h x k.1 k.2]
    have hcard : (Fintype.card K : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨⟨0, K.zero_mem⟩⟩).ne'
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

@[simp]
theorem finiteAverageCLM_idempotent (K : AddSubgroup (ElemAbelianModel m n r F)) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) :
    finiteAverageCLM K (finiteAverageCLM K f) = finiteAverageCLM K f :=
  (finiteAverageCLM_eq_self_iff K (finiteAverageCLM K f)).2 fun x _ hk ↦
    finiteAverageCLM_invariant K f x hk

/-! ### Quotient by a finite subgroup `K ≤ F` -/

/-- Pullback continuous linear map along the quotient `F → F ⧸ K`. -/
noncomputable def quotientFinitePullbackCLM (K : AddSubgroup F) [Fintype (F ⧸ K)] :
    ElemAbelianSchwartz m n r (F ⧸ K) →L[ℂ] ElemAbelianSchwartz m n r F :=
  let toLM : ElemAbelianSchwartz m n r (F ⧸ K) →ₗ[ℂ] ElemAbelianSchwartz m n r F :=
    { toFun := fun g ↦
        ⟨fun p ↦ g (p.1, p.2.1, p.2.2.1, QuotientAddGroup.mk p.2.2.2),
          fun ν a ↦ g.contDiff_lift ν (QuotientAddGroup.mk a),
          fun k N ↦ ⟨seminorm k N g, fun x θ ν a j hj ↦
            weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj g x θ ν
              (QuotientAddGroup.mk a)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
      fun ⟨k, N⟩ ↦ ⟨{(k, N)}, 1, fun g ↦ by
        rw [Finset.sup_singleton, one_smul]
        change seminormFamily (k, N) (toLM g) ≤ seminormFamily (k, N) g
        rw [seminormFamily_apply, seminormFamily_apply, seminorm_le_iff, decayBound_iff]
        refine ⟨apply_nonneg _ _, fun x θ ν a j hj ↦
          weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj g x θ ν
            (QuotientAddGroup.mk a)⟩⟩ }

@[simp, grind =]
theorem quotientFinitePullbackCLM_apply (K : AddSubgroup F) [Fintype (F ⧸ K)]
    (g : ElemAbelianSchwartz m n r (F ⧸ K)) (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n))
    (ν : Fin r → ℤ) (a : F) :
    quotientFinitePullbackCLM K g (x, θ, ν, a) = g (x, θ, ν, QuotientAddGroup.mk a) := by
  rfl

private noncomputable def quotientFiniteAverageFun (K : AddSubgroup F) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) (p : ElemAbelianModel m n r (F ⧸ K)) : ℂ :=
  Quotient.liftOn' p.2.2.2
    (fun a : F ↦ (Nat.card K : ℂ)⁻¹ * ∑ k : K, f (p.1, p.2.1, p.2.2.1, a + k.1))
    fun a₁ a₂ h ↦ by
      have hmem : -a₁ + a₂ ∈ K := QuotientAddGroup.leftRel_apply.1 h
      congr 1
      refine (Fintype.sum_equiv (Equiv.addLeft (⟨-a₁ + a₂, hmem⟩ : K)) _ _ fun k ↦ ?_).symm
      change f (p.1, p.2.1, p.2.2.1, a₂ + k.1) = f (p.1, p.2.1, p.2.2.1, a₁ + ((-a₁ + a₂) + k.1))
      have ha : a₂ + k.1 = a₁ + ((-a₁ + a₂) + k.1) := by abel
      rw [ha]

private lemma quotientFiniteAverageFun_mk (K : AddSubgroup F) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n))
    (ν : Fin r → ℤ) (a : F) :
    quotientFiniteAverageFun K f (x, θ, ν, QuotientAddGroup.mk a) =
      (Nat.card K : ℂ)⁻¹ * ∑ k : K, f (x, θ, ν, a + k.1) :=
  rfl

private lemma liftFun_quotientFiniteAverageFun (K : AddSubgroup F) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) (ν : Fin r → ℤ) (q : F ⧸ K) :
    liftFun (quotientFiniteAverageFun K f) ν q =
      (Nat.card K : ℂ)⁻¹ • fun p ↦ ∑ k : K, f.lift ν (q.out + k.1) p := by
  funext ⟨x, θ⟩
  have hq : QuotientAddGroup.mk q.out = q := Quotient.out_eq q
  change quotientFiniteAverageFun K f (x, fun i ↦ (θ i : UnitAddCircle), ν, q) = _
  rw [← hq, quotientFiniteAverageFun_mk]
  simp [lift_apply]

private lemma decayBound_quotientFiniteAverageFun (K : AddSubgroup F) [Fintype K]
    (f : ElemAbelianSchwartz m n r F) (k N : ℕ) :
    DecayBound k N (seminorm k N f) (quotientFiniteAverageFun K f) := by
  rw [decayBound_iff]
  refine ⟨apply_nonneg _ _, fun x θ ν q j hj ↦ ?_⟩
  rw [liftFun_quotientFiniteAverageFun]
  have hsmooth : ∀ u : K, ContDiff ℝ ∞ (f.lift ν (q.out + u.1)) :=
    fun u ↦ f.contDiff_lift ν (q.out + u.1)
  have hsum_sm : ContDiff ℝ ∞ (fun p ↦ ∑ u : K, f.lift ν (q.out + u.1) p) :=
    ContDiff.sum fun u _ ↦ hsmooth u
  rw [iteratedFDeriv_const_smul_apply (hsum_sm.contDiffAt.of_le (mod_cast le_top)),
    iteratedFDeriv_fun_sum_apply (fun u _ ↦ (hsmooth u).contDiffAt.of_le (mod_cast le_top)),
    norm_smul, norm_inv, Complex.norm_natCast]
  have hcard_pos : (0 : ℝ) < Nat.card K :=
    Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨⟨0, K.zero_mem⟩⟩, Finite.of_fintype K⟩)
  have hsum_le :
      (weight x ν) ^ k * ‖∑ u : K, iteratedFDeriv ℝ j (f.lift ν (q.out + u.1)) (x, θ)‖ ≤
        (Nat.card K : ℝ) * seminorm k N f := by
    calc (weight x ν) ^ k * ‖∑ u : K, iteratedFDeriv ℝ j (f.lift ν (q.out + u.1)) (x, θ)‖
        ≤ (weight x ν) ^ k * ∑ u : K, ‖iteratedFDeriv ℝ j (f.lift ν (q.out + u.1)) (x, θ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (weight_nonneg x ν) k)
      _ = ∑ u : K, (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (f.lift ν (q.out + u.1)) (x, θ)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _u : K, seminorm k N f :=
          Finset.sum_le_sum fun u _ ↦
            weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj f x θ ν (q.out + u.1)
      _ = (Nat.card K : ℝ) * seminorm k N f := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  calc (weight x ν) ^ k * ((Nat.card K : ℝ)⁻¹ *
          ‖∑ u : K, iteratedFDeriv ℝ j (f.lift ν (q.out + u.1)) (x, θ)‖)
      = (Nat.card K : ℝ)⁻¹ * ((weight x ν) ^ k *
          ‖∑ u : K, iteratedFDeriv ℝ j (f.lift ν (q.out + u.1)) (x, θ)‖) := by ring
    _ ≤ (Nat.card K : ℝ)⁻¹ * ((Nat.card K : ℝ) * seminorm k N f) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hcard_pos.le)
    _ = seminorm k N f := inv_mul_cancel_left₀ hcard_pos.ne' _

/-- Continuous averaging operator
`ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m n r (F ⧸ K)` along a finite subgroup
`K ≤ F`. -/
noncomputable def quotientFiniteAverageCLM (K : AddSubgroup F) [Fintype K] [Fintype (F ⧸ K)] :
    ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m n r (F ⧸ K) :=
  let toLM : ElemAbelianSchwartz m n r F →ₗ[ℂ] ElemAbelianSchwartz m n r (F ⧸ K) :=
    { toFun := fun f ↦
        ⟨quotientFiniteAverageFun K f,
          fun ν q ↦ by
            rw [liftFun_quotientFiniteAverageFun]
            exact (ContDiff.sum fun (u : K) _ ↦
              f.contDiff_lift ν (q.out + u.1)).const_smul (Nat.card K : ℂ)⁻¹,
          fun k N ↦ ⟨seminorm k N f, fun x θ ν q _ hj ↦
            (decayBound_quotientFiniteAverageFun K f k N).bound x θ ν q hj⟩⟩
      map_add' := fun f₁ f₂ ↦ by
        ext ⟨x, θ, ν, q⟩
        refine Quotient.inductionOn' q fun a ↦ ?_
        change quotientFiniteAverageFun K (f₁ + f₂) (x, θ, ν, QuotientAddGroup.mk a) =
          quotientFiniteAverageFun K f₁ (x, θ, ν, QuotientAddGroup.mk a) +
            quotientFiniteAverageFun K f₂ (x, θ, ν, QuotientAddGroup.mk a)
        simp only [quotientFiniteAverageFun_mk, coe_add, Pi.add_apply, Finset.sum_add_distrib,
          mul_add]
      map_smul' := fun c f ↦ by
        ext ⟨x, θ, ν, q⟩
        refine Quotient.inductionOn' q fun a ↦ ?_
        change quotientFiniteAverageFun K (c • f) (x, θ, ν, QuotientAddGroup.mk a) =
          c * quotientFiniteAverageFun K f (x, θ, ν, QuotientAddGroup.mk a)
        simp only [quotientFiniteAverageFun_mk, coe_smul, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum]
        ring }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
      fun ⟨k, N⟩ ↦ ⟨{(k, N)}, 1, fun f ↦ by
        rw [Finset.sup_singleton, one_smul]
        change seminormFamily (k, N) (toLM f) ≤ seminormFamily (k, N) f
        rw [seminormFamily_apply, seminormFamily_apply, seminorm_le_iff]
        exact decayBound_quotientFiniteAverageFun K f k N⟩ }

@[simp, grind =]
theorem quotientFiniteAverageCLM_apply (K : AddSubgroup F) [Fintype K] [Fintype (F ⧸ K)]
    (f : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n))
    (ν : Fin r → ℤ) (a : F) :
    quotientFiniteAverageCLM K f (x, θ, ν, QuotientAddGroup.mk a) =
      (Nat.card K : ℂ)⁻¹ * ∑ k : K, f (x, θ, ν, a + k.1) := by
  rfl

@[simp]
theorem quotientFiniteAverageCLM_comp_pullback (K : AddSubgroup F) [Fintype K] [Fintype (F ⧸ K)]
    (g : ElemAbelianSchwartz m n r (F ⧸ K)) :
    quotientFiniteAverageCLM K (quotientFinitePullbackCLM K g) = g := by
  ext ⟨x, θ, ν, q⟩
  refine Quotient.inductionOn' q fun a ↦ ?_
  rw [quotientFiniteAverageCLM_apply]
  have hmk : ∀ k : K, (QuotientAddGroup.mk (a + k.1) : F ⧸ K) = QuotientAddGroup.mk a := fun k ↦ by
    rw [QuotientAddGroup.eq]
    simp
  have hcard : (Nat.card K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_pos_iff.2 ⟨⟨⟨0, K.zero_mem⟩⟩, Finite.of_fintype K⟩).ne'
  simp only [quotientFinitePullbackCLM_apply, hmk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- The quotient averaging operator `quotientFiniteAverageCLM K` is surjective. -/
theorem quotientFiniteAverageCLM_surjective (K : AddSubgroup F) [Fintype K] [Fintype (F ⧸ K)] :
    Function.Surjective (quotientFiniteAverageCLM (m := m) (n := n) (r := r) K) :=
  Function.RightInverse.surjective (quotientFiniteAverageCLM_comp_pullback K)

/-- The submodule of `ElemAbelianSchwartz m n r F` of functions invariant under translation in the
finite factor by `K ≤ F`. -/
def quotientFiniteInvariantSubmodule (K : AddSubgroup F) :
    Submodule ℂ (ElemAbelianSchwartz m n r F) where
  carrier := {f | ∀ (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F),
    ∀ k ∈ K, f (x, θ, ν, a + k) = f (x, θ, ν, a)}
  zero_mem' _ _ _ _ _ _ := rfl
  add_mem' {f₁ f₂} hf₁ hf₂ x θ ν a k hk := by
    simp only [coe_add, Pi.add_apply, hf₁ x θ ν a k hk, hf₂ x θ ν a k hk]
  smul_mem' c {f} hf x θ ν a k hk := by
    simp only [coe_smul, Pi.smul_apply, hf x θ ν a k hk]

theorem mem_quotientFiniteInvariantSubmodule (K : AddSubgroup F)
    {f : ElemAbelianSchwartz m n r F} :
    f ∈ quotientFiniteInvariantSubmodule K ↔
      ∀ (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F),
        ∀ k ∈ K, f (x, θ, ν, a + k) = f (x, θ, ν, a) :=
  Iff.rfl

/-- The `K`-invariant submodule `quotientFiniteInvariantSubmodule K` is closed. -/
theorem isClosed_quotientFiniteInvariantSubmodule (K : AddSubgroup F) :
    IsClosed (quotientFiniteInvariantSubmodule (m := m) (n := n) (r := r) K :
      Set (ElemAbelianSchwartz m n r F)) := by
  have heq : (quotientFiniteInvariantSubmodule (m := m) (n := n) (r := r) K :
      Set (ElemAbelianSchwartz m n r F)) =
      ⋂ x : Fin m → ℝ, ⋂ θ : UnitAddTorus (Fin n), ⋂ ν : Fin r → ℤ, ⋂ a : F,
        ⋂ k : K, {f | evalCLM (x, θ, ν, a + k.1) f = evalCLM (x, θ, ν, a) f} := by
    ext f; simp [quotientFiniteInvariantSubmodule]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (evalCLM _).continuous (evalCLM _).continuous

/-- Fréchet isomorphism identifying `ElemAbelianSchwartz m n r (F ⧸ K)` with the closed
`K`-invariant submodule `quotientFiniteInvariantSubmodule K` of `ElemAbelianSchwartz m n r F`. -/
noncomputable def quotientFiniteInvariantCLE (K : AddSubgroup F) [Fintype K] [Fintype (F ⧸ K)] :
    ElemAbelianSchwartz m n r (F ⧸ K) ≃L[ℂ]
      quotientFiniteInvariantSubmodule (m := m) (n := n) (r := r) K where
  toFun g := ⟨quotientFinitePullbackCLM K g, fun x θ ν a k hk ↦ by
    simp only [quotientFinitePullbackCLM_apply]
    have hmk : (QuotientAddGroup.mk (a + k) : F ⧸ K) = QuotientAddGroup.mk a := by
      rw [QuotientAddGroup.eq]
      simpa [neg_add_cancel_left] using hk
    rw [hmk]⟩
  invFun f := quotientFiniteAverageCLM K f.1
  map_add' g₁ g₂ := Subtype.ext (map_add (quotientFinitePullbackCLM K) g₁ g₂)
  map_smul' c g := Subtype.ext (map_smul (quotientFinitePullbackCLM K) c g)
  left_inv g := quotientFiniteAverageCLM_comp_pullback K g
  right_inv f := Subtype.ext <| by
    ext ⟨x, θ, ν, a⟩
    rw [quotientFinitePullbackCLM_apply, quotientFiniteAverageCLM_apply]
    have hcard : (Nat.card K : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.card_pos_iff.2 ⟨⟨⟨0, K.zero_mem⟩⟩, Finite.of_fintype K⟩).ne'
    have hsum : ∑ k : K, f.1 (x, θ, ν, a + k.1) = (Nat.card K : ℂ) * f.1 (x, θ, ν, a) := by
      simp [fun k : K ↦ f.2 x θ ν a k.1 k.2, Nat.card_eq_fintype_card]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  continuous_toFun := (quotientFinitePullbackCLM K).continuous.subtype_mk _
  continuous_invFun := (quotientFiniteAverageCLM K).continuous.comp continuous_subtype_val

@[simp, grind =]
theorem quotientFiniteInvariantCLE_apply (K : AddSubgroup F) [Fintype K] [Fintype (F ⧸ K)]
    (g : ElemAbelianSchwartz m n r (F ⧸ K)) :
    (quotientFiniteInvariantCLE K g : ElemAbelianSchwartz m n r F) =
      quotientFinitePullbackCLM K g := by
  rfl

@[simp, grind =]
theorem quotientFiniteInvariantCLE_symm_apply (K : AddSubgroup F) [Fintype K] [Fintype (F ⧸ K)]
    (f : quotientFiniteInvariantSubmodule (m := m) (n := n) (r := r) K) :
    (quotientFiniteInvariantCLE K).symm f = quotientFiniteAverageCLM K f.1 := by
  rfl

end FiniteSubgroupAveraging

/-! ### Quotient by a finite subgroup `K ≤ UnitAddTorus (Fin n)` -/

section TorusFiniteQuotient

private lemma exists_int_of_coe_eq_zero {r : ℝ} (hr : (r : UnitAddCircle) = 0) :
    ∃ z : ℤ, r = z := by
  have hmem : r ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    (QuotientAddGroup.eq_zero_iff r).1 hr
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  exact ⟨z, by simpa using hz.symm⟩

private lemma coe_eq_zero_iff_exists_int {n : ℕ} (x : Fin n → ℝ) :
    (fun i ↦ (x i : UnitAddCircle)) = (0 : UnitAddTorus (Fin n)) ↔ ∀ i, ∃ z : ℤ, x i = z := by
  constructor
  · intro h i
    exact exists_int_of_coe_eq_zero (congr_fun h i)
  · intro h
    ext i
    obtain ⟨z, hz⟩ := h i
    rw [hz]
    simp

/-- **Linear covering theorem for finite subgroups of a torus**: for any finite additive subgroup
`K ≤ UnitAddTorus (Fin n)`, there exists a continuous `ℝ`-linear automorphism
`A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)` whose preimage of `ℤ^n` equals the lattice preimage of `K`
under the canonical projection `(Fin n → ℝ) → UnitAddTorus (Fin n)`. -/
theorem exists_torus_quotient_covering {n : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin n))) [Finite K] :
    ∃ A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z := by
  classical
  let d : ℕ := Nat.card K
  have hd_pos : 0 < d := Nat.card_pos_iff.2 ⟨⟨⟨0, K.zero_mem⟩⟩, inferInstance⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
  have hK_tors : ∀ θ ∈ K, d • θ = 0 := fun θ hθ ↦ by
    have h0 : d • (⟨θ, hθ⟩ : K) = 0 := card_nsmul_eq_zero' (x := (⟨θ, hθ⟩ : K))
    exact congrArg Subtype.val h0
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {w | (fun i ↦ ((w i : ℝ) / (d : ℝ) : UnitAddCircle)) ∈ K}
      zero_mem' := by
        have h0 : (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℝ) / (d : ℝ) : UnitAddCircle)) = 0 := by
          ext i; simp
        change (fun i ↦ (((0 : Fin n → ℤ) i : ℝ) / (d : ℝ) : UnitAddCircle)) ∈ K
        rw [h0]; exact K.zero_mem
      add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
        have hcoe : (fun i ↦ ((((w₁ + w₂) i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle)) =
            (fun i ↦ ((w₁ i : ℝ) / (d : ℝ) : UnitAddCircle)) +
              (fun i ↦ ((w₂ i : ℝ) / (d : ℝ) : UnitAddCircle)) := by
          ext i
          change (((w₁ i + w₂ i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle) =
            ((w₁ i : ℝ) / (d : ℝ) : UnitAddCircle) + ((w₂ i : ℝ) / (d : ℝ) : UnitAddCircle)
          rw [Int.cast_add, add_div, AddCircle.coe_add]
        change (fun i ↦ ((((w₁ + w₂) i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle)) ∈ K
        rw [hcoe]; exact K.add_mem hw₁ hw₂
      smul_mem' := fun c {w} hw ↦ by
        have hcoe : (fun i ↦ ((((c • w) i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle)) =
            c • (fun i ↦ ((w i : ℝ) / (d : ℝ) : UnitAddCircle)) := by
          ext i
          change (((c * w i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle) =
            c • ((w i : ℝ) / (d : ℝ) : UnitAddCircle)
          rw [Int.cast_mul, mul_div_assoc, ← zsmul_eq_mul, AddCircle.coe_zsmul]
        change (fun i ↦ ((((c • w) i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle)) ∈ K
        rw [hcoe]; exact K.zsmul_mem hw c }
  have hd_mem : ∀ w : Fin n → ℤ, (d : ℤ) • w ∈ S := fun w ↦ by
    change (fun i ↦ ((((d : ℤ) • w) i : ℤ) : ℝ) / (d : ℝ) : Fin n → UnitAddCircle) ∈ K
    have h0 : (fun i ↦ ((((d : ℤ) • w) i : ℤ) : ℝ) / (d : ℝ) : Fin n → UnitAddCircle) = 0 := by
      ext i
      have h1 : (((((d : ℤ) • w) i : ℤ) : ℝ) / (d : ℝ)) = (w i : ℝ) := by
        change ((d : ℤ) * w i : ℤ) / (d : ℝ) = (w i : ℝ)
        rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hd_ne]
      change (((((d : ℤ) • w) i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle) = 0
      rw [h1]
      simp
    exact h0 ▸ K.zero_mem
  obtain ⟨m, -, bS, fEmb, -, -⟩ := S.smithNormalForm (Pi.basisFun ℤ (Fin n))
  have hm_le : m ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective fEmb fEmb.injective
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (Pi.basisFun ℝ (Fin m)).constr ℝ fun j i ↦ ((bS j).1 i : ℝ) / (d : ℝ)
  have hT_apply : ∀ (y : Fin m → ℝ) (i : Fin n),
      T y i = ∑ j : Fin m, y j * (((bS j).1 i : ℝ) / (d : ℝ)) := fun y i ↦ by
    simp [T, Module.Basis.constr_apply_fintype, Finset.sum_apply, smul_eq_mul]
  have hT_int : ∀ (z : Fin m → ℤ) (i : Fin n),
      T (fun j ↦ (z j : ℝ)) i = (((∑ j : Fin m, z j • (bS j).1) i : ℤ) : ℝ) / (d : ℝ) := by
    intro z i; rw [hT_apply, Finset.sum_apply, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, mul_div_assoc]
    rfl
  have hT_surj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let ei : Fin n → ℤ := Pi.single i 1
    let u : S := ⟨(d : ℤ) • ei, hd_mem ei⟩
    let c : Fin m → ℤ := fun j ↦ bS.repr u j
    have hcu : ∑ j : Fin m, c j • (bS j).1 = (d : ℤ) • ei := by
      have hsum := congrArg Subtype.val (bS.sum_repr u)
      rwa [Submodule.coe_sum] at hsum
    refine ⟨fun j ↦ (c j : ℝ), funext fun l ↦ ?_⟩
    rw [hT_int c l, hcu]
    change ((((d : ℤ) * ei l : ℤ) : ℝ) / (d : ℝ)) = Pi.basisFun ℝ (Fin n) i l
    rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hd_ne, Pi.basisFun_apply]
    by_cases hli : l = i
    · subst hli; simp [ei]
    · simp [ei, Pi.single_eq_of_ne hli]
  have hn_le : n ≤ m := by
    have hle := LinearMap.finrank_le_finrank_of_surjective hT_surj
    simpa [Module.finrank_fin_fun] using hle
  have hmn : m = n := le_antisymm hm_le hn_le
  subst hmn
  have hT_bij : Function.Bijective T :=
    ⟨LinearMap.injective_iff_surjective.2 hT_surj, hT_surj⟩
  let Teq : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective T hT_bij
  let A : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := Teq.symm.toContinuousLinearEquiv
  refine ⟨A, fun x ↦ ?_⟩
  set y : Fin m → ℝ := A x
  have hx : x = T y := (Teq.apply_symm_apply x).symm
  rw [hx]
  constructor
  · intro hmem
    have hzero : (fun i ↦ (((d : ℝ) * T y i : ℝ) : UnitAddCircle)) = 0 := by
      have ht := hK_tors _ hmem; ext i
      simpa [nsmul_eq_mul, map_nsmul] using congr_fun ht i
    obtain ⟨w, hw⟩ : ∃ w : Fin m → ℤ, ∀ i, (d : ℝ) * T y i = w i := by
      choose w hw using (coe_eq_zero_iff_exists_int _).1 hzero; exact ⟨w, hw⟩
    have hTy_w : ∀ i, T y i = (w i : ℝ) / (d : ℝ) := fun i ↦ by
      rw [← hw i, mul_div_cancel_left₀ _ hd_ne]
    have hwS : w ∈ S := by
      change (fun i ↦ ((w i : ℝ) / (d : ℝ) : UnitAddCircle)) ∈ K
      simpa only [← hTy_w] using hmem
    let z : Fin m → ℤ := fun j ↦ bS.repr ⟨w, hwS⟩ j
    have hzw : ∑ j : Fin m, z j • (bS j).1 = w := by
      have hsum := congrArg Subtype.val (bS.sum_repr ⟨w, hwS⟩)
      rwa [Submodule.coe_sum] at hsum
    have hTeq : T (fun j ↦ (z j : ℝ)) = T y := funext fun i ↦ by
      rw [hT_int z i, hzw, hTy_w i]
    have hy_eq : (fun j ↦ (z j : ℝ)) = y := hT_bij.1 hTeq
    exact fun j ↦ ⟨z j, (congr_fun hy_eq j).symm⟩
  · intro hz
    choose z hz using hz
    have hy : y = fun j ↦ (z j : ℝ) := funext hz
    rw [hy]
    have hmemS : ∑ j : Fin m, z j • (bS j).1 ∈ S := by
      have hsum : (∑ j : Fin m, z j • bS j : S).1 = ∑ j : Fin m, z j • (bS j).1 := by
        rw [Submodule.coe_sum]; rfl
      rw [← hsum]; exact (∑ j : Fin m, z j • bS j).2
    have hcoe : (fun i ↦ (T (fun j ↦ (z j : ℝ)) i : UnitAddCircle)) =
        fun i ↦ ((((∑ j : Fin m, z j • (bS j).1) i : ℤ) : ℝ) / (d : ℝ) : UnitAddCircle) :=
      funext fun i ↦ congrArg (fun r : ℝ ↦ (r : UnitAddCircle)) (hT_int z i)
    rw [hcoe]; exact hmemS

section CoveringOperators

variable {m n r : ℕ} {F : Type*} [Fintype F]
variable {K : AddSubgroup (UnitAddTorus (Fin n))}
variable (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))

private lemma torusQuotient_int_image
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (k : Fin n → ℤ) :
    ∀ i, ∃ z : ℤ, A (fun j ↦ (k j : ℝ)) i = z :=
  (hA (fun j ↦ (k j : ℝ))).1 (by
    have h0 : (fun j : Fin n ↦ ((k j : ℝ) : UnitAddCircle)) = 0 := by ext j; simp
    exact h0 ▸ K.zero_mem)

private lemma torusQuotient_periodic
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (k : Fin n → ℤ) :
    Function.Periodic
      (fun x : Fin n → ℝ ↦ (fun i ↦ (A x i : UnitAddCircle) : UnitAddTorus (Fin n)))
      (fun j ↦ (k j : ℝ)) := fun x ↦ by
  ext i
  change ((A (x + fun j ↦ (k j : ℝ)) i : ℝ) : UnitAddCircle) = ((A x i : ℝ) : UnitAddCircle)
  rw [map_add, Pi.add_apply]
  obtain ⟨z, hz⟩ := torusQuotient_int_image A hA k i
  rw [hz]
  simp

/-- Surjective continuous additive group quotient map
`UnitAddTorus (Fin n) →ₜ+ UnitAddTorus (Fin n)` with kernel `K`, induced by a covering linear
automorphism `A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)`. -/
noncomputable def torusQuotientHom
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    UnitAddTorus (Fin n) →ₜ+ UnitAddTorus (Fin n) :=
  let hcont : Continuous (fun x : Fin n → ℝ ↦
      (fun i ↦ (A x i : UnitAddCircle) : UnitAddTorus (Fin n))) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous.comp A.continuous
  let hex :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hcont (torusQuotient_periodic A hA)
  let q : UnitAddTorus (Fin n) → UnitAddTorus (Fin n) := hex.choose
  have hq_cont : Continuous q := hex.choose_spec.1
  have hq_coe :
      ∀ x : Fin n → ℝ, q (fun i ↦ (x i : UnitAddCircle)) = fun i ↦ (A x i : UnitAddCircle) :=
    hex.choose_spec.2
  { toFun := q
    map_zero' := by
      have h0 : (0 : UnitAddTorus (Fin n)) = fun i ↦ ((0 : Fin n → ℝ) i : UnitAddCircle) := by
        ext i; simp
      rw [h0, hq_coe, map_zero]
    map_add' := fun θ₁ θ₂ ↦ by
      obtain ⟨x₁, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ₁
      obtain ⟨x₂, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ₂
      have hadd : (fun i ↦ (x₁ i : UnitAddCircle)) + (fun i ↦ (x₂ i : UnitAddCircle)) =
          fun i ↦ ((x₁ + x₂) i : UnitAddCircle) := by ext i; simp
      rw [hadd, hq_coe, hq_coe, hq_coe, map_add]
      ext i; simp
    continuous_toFun := hq_cont }

@[simp]
theorem torusQuotientHom_coe
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (x : Fin n → ℝ) :
    torusQuotientHom A hA (fun i ↦ (x i : UnitAddCircle)) = fun i ↦ (A x i : UnitAddCircle) := by
  let hcont : Continuous (fun y : Fin n → ℝ ↦
      (fun i ↦ (A y i : UnitAddCircle) : UnitAddTorus (Fin n))) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous.comp A.continuous
  exact (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hcont
    (torusQuotient_periodic A hA)).choose_spec.2 x

/-- The torus quotient map `torusQuotientHom A hA` is surjective. -/
theorem torusQuotientHom_surjective
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    Function.Surjective (torusQuotientHom A hA) := fun φ ↦ by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe φ
  refine ⟨fun i ↦ (A.symm y i : UnitAddCircle), ?_⟩
  rw [torusQuotientHom_coe, A.apply_symm_apply]

/-- The kernel of `torusQuotientHom A hA` equals `K`. -/
theorem torusQuotientHom_eq_zero_iff
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (θ : UnitAddTorus (Fin n)) :
    torusQuotientHom A hA θ = 0 ↔ θ ∈ K := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ
  rw [torusQuotientHom_coe, coe_eq_zero_iff_exists_int, hA]

/-- The algebraic kernel of `torusQuotientHom A hA` is `K`. -/
theorem torusQuotientHom_ker
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    (torusQuotientHom A hA).toAddMonoidHom.ker = K := by
  ext θ
  exact torusQuotientHom_eq_zero_iff A hA θ

/-- `torusQuotientHom A hA` is an open quotient map. -/
theorem isOpenQuotientMap_torusQuotientHom
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    IsOpenQuotientMap (torusQuotientHom A hA) := by
  refine ⟨torusQuotientHom_surjective A hA, (torusQuotientHom A hA).continuous, fun U hU ↦ ?_⟩
  let π : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun x i ↦ (x i : UnitAddCircle)
  have hcomp : torusQuotientHom A hA ∘ π = π ∘ A := funext (torusQuotientHom_coe A hA)
  have himg : torusQuotientHom A hA '' U = (π ∘ A) '' (π ⁻¹' U) := by
    rw [← hcomp, Set.image_comp, Set.image_preimage_eq U TauCeti.UnitAddTorus.surjective_coe]
  rw [himg, Set.image_comp]
  exact TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap _
    (A.toHomeomorph.isOpenMap _ (hU.preimage TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous))

private noncomputable def prodCoveringCLE (m : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ)) A

private lemma norm_iteratedFDeriv_comp_right_pow {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E₁ →L[ℝ] E₂) {f : E₂ → G} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E₁) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖L‖ ^ j * ‖iteratedFDeriv ℝ j f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (mod_cast le_top)]
  calc ‖(iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap fun _ : Fin j ↦ L‖
      ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _ : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖L‖ ^ j * ‖iteratedFDeriv ℝ j f (L x)‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma decayBound_torusFinitePullback
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (g : ElemAbelianSchwartz m n r F) (k N : ℕ) :
    DecayBound k N
      ((max 1 ‖(prodCoveringCLE (m := m) A).toContinuousLinearMap‖) ^ N * seminorm k N g)
      (fun p : ElemAbelianModel m n r F ↦
        g (p.1, torusQuotientHom A hA p.2.1, p.2.2.1, p.2.2.2)) := by
  let L := (prodCoveringCLE (m := m) A).toContinuousLinearMap
  have h1 : (1 : ℝ) ≤ max 1 ‖L‖ := le_max_left _ _
  rw [decayBound_iff]
  refine ⟨mul_nonneg (pow_nonneg (zero_le_one.trans h1) N) (apply_nonneg _ _),
    fun x θ ν a j hj ↦ ?_⟩
  have hlift : liftFun (fun p : ElemAbelianModel m n r F ↦
        g (p.1, torusQuotientHom A hA p.2.1, p.2.2.1, p.2.2.2)) ν a = (g.lift ν a) ∘ L :=
    funext fun ⟨x', θ'⟩ ↦ by simp [liftFun_apply, L, prodCoveringCLE, torusQuotientHom_coe]
  rw [hlift]
  have hpow : ‖L‖ ^ j ≤ (max 1 ‖L‖) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 ‖L‖) j).trans (pow_le_pow_right₀ h1 hj)
  calc (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (g.lift ν a ∘ L) (x, θ)‖
      ≤ (weight x ν) ^ k * (‖L‖ ^ j * ‖iteratedFDeriv ℝ j (g.lift ν a) (L (x, θ))‖) :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_comp_right_pow L (g.contDiff_lift ν a) j (x, θ))
          (pow_nonneg (weight_nonneg x ν) k)
    _ = ‖L‖ ^ j * ((weight x ν) ^ k * ‖iteratedFDeriv ℝ j (g.lift ν a) (x, A θ)‖) := by
        simp [L, prodCoveringCLE]; ring
    _ ≤ (max 1 ‖L‖) ^ N * seminorm k N g :=
        mul_le_mul hpow (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj g x (A θ) ν a)
          (mul_nonneg (pow_nonneg (weight_nonneg x ν) k) (norm_nonneg _))
          (pow_nonneg (zero_le_one.trans h1) N)

/-- Continuous pullback operator along the finite-kernel torus covering `torusQuotientHom A hA`. -/
noncomputable def torusFinitePullbackCLM
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m n r F :=
  let L := (prodCoveringCLE (m := m) A).toContinuousLinearMap
  let toLM : ElemAbelianSchwartz m n r F →ₗ[ℂ] ElemAbelianSchwartz m n r F :=
    { toFun := fun g ↦
        ⟨fun p ↦ g (p.1, torusQuotientHom A hA p.2.1, p.2.2.1, p.2.2.2),
          fun ν a ↦ by
            have hlift : liftFun (fun p : ElemAbelianModel m n r F ↦
                  g (p.1, torusQuotientHom A hA p.2.1, p.2.2.1, p.2.2.2)) ν a =
                (g.lift ν a) ∘ L := funext fun ⟨_, _⟩ ↦ by
              simp [liftFun_apply, L, prodCoveringCLE, torusQuotientHom_coe]
            exact hlift ▸ (g.contDiff_lift ν a).comp L.contDiff,
          fun k N ↦ ⟨_, fun x θ ν a _ hj ↦
            (decayBound_torusFinitePullback A hA g k N).bound x θ ν a hj⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
      fun ⟨k, N⟩ ↦
        let C : ℝ≥0 := Real.toNNReal ((max 1 ‖L‖) ^ N)
        ⟨{(k, N)}, C, fun g ↦ by
          rw [Finset.sup_singleton]
          simp only [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
            seminormFamily_apply]
          rw [Real.coe_toNNReal _ (pow_nonneg (zero_le_one.trans (le_max_left _ _)) N)]
          exact seminorm_le_iff.2 (decayBound_torusFinitePullback A hA g k N)⟩ }

@[simp, grind =]
theorem torusFinitePullbackCLM_apply
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (g : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n))
    (ν : Fin r → ℤ) (a : F) :
    torusFinitePullbackCLM A hA g (x, θ, ν, a) = g (x, torusQuotientHom A hA θ, ν, a) := by
  rfl

private lemma torusFiniteAverage_indep [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (f : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (ν : Fin r → ℤ) (a : F)
    {y₁ y₂ : Fin n → ℝ}
    (hy : (fun i ↦ (y₁ i : UnitAddCircle)) = fun i ↦ (y₂ i : UnitAddCircle)) :
    ∑ k : K, f (x, (fun i ↦ (A.symm y₁ i : UnitAddCircle)) + k.1, ν, a) =
      ∑ k : K, f (x, (fun i ↦ (A.symm y₂ i : UnitAddCircle)) + k.1, ν, a) := by
  obtain ⟨z, hz⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 hy
  have hmem : (fun i ↦ (A.symm (fun j ↦ (z j : ℝ)) i : UnitAddCircle)) ∈ K := by
    rw [hA, A.apply_symm_apply]
    exact fun i ↦ ⟨z i, rfl⟩
  let k₀ : K := ⟨fun i ↦ (A.symm (fun j ↦ (z j : ℝ)) i : UnitAddCircle), hmem⟩
  refine (Fintype.sum_equiv (Equiv.addLeft k₀) _ _ fun k ↦ ?_).symm
  change f (x, (fun i ↦ (A.symm y₂ i : UnitAddCircle)) + k.1, ν, a) =
    f (x, (fun i ↦ (A.symm y₁ i : UnitAddCircle)) + (k₀.1 + k.1), ν, a)
  have hθ : (fun i ↦ (A.symm y₂ i : UnitAddCircle)) + k.1 =
      (fun i ↦ (A.symm y₁ i : UnitAddCircle)) + (k₀.1 + k.1) := by
    rw [hz, map_add]
    ext i
    simp [k₀, add_assoc]
  rw [hθ]

private noncomputable def torusFiniteAverageFun (K : AddSubgroup (UnitAddTorus (Fin n))) [Fintype K]
    (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (f : ElemAbelianSchwartz m n r F) (p : ElemAbelianModel m n r F) : ℂ :=
  (Fintype.card K : ℂ)⁻¹ *
    ∑ k : K, f (p.1, (fun i ↦ (A.symm (fun j ↦ (p.2.1 j).out) i : UnitAddCircle)) + k.1,
      p.2.2.1, p.2.2.2)

private lemma torusFiniteAverageFun_coe [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (f : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (y : Fin n → ℝ) (ν : Fin r → ℤ) (a : F) :
    torusFiniteAverageFun K A f (x, (fun i ↦ (y i : UnitAddCircle)), ν, a) =
      (Fintype.card K : ℂ)⁻¹ *
        ∑ k : K, f (x, (fun i ↦ (A.symm y i : UnitAddCircle)) + k.1, ν, a) := by
  unfold torusFiniteAverageFun
  congr 1
  refine torusFiniteAverage_indep A hA f x ν a ?_
  ext i
  simp

private lemma liftFun_torusFiniteAverageFun [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (f : ElemAbelianSchwartz m n r F) (ν : Fin r → ℤ) (a : F) :
    liftFun (torusFiniteAverageFun K A f) ν a =
      (Fintype.card K : ℂ)⁻¹ •
        fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          ∑ k : K, ((fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
            f.lift ν a (((0 : Fin m → ℝ), fun i ↦ (k.1 i).out) + q)) ∘
              (prodCoveringCLE (m := m) A).symm.toContinuousLinearMap) p := by
  funext ⟨x, y⟩
  rw [liftFun_apply, torusFiniteAverageFun_coe A hA]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    prodCoveringCLE, ContinuousLinearEquiv.prodCongr_symm,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
    Prod.mk_add_mk, zero_add, lift_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i
  simp [add_comm]

private lemma decayBound_torusFiniteAverageFun [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (f : ElemAbelianSchwartz m n r F) (k N : ℕ) :
    DecayBound k N
      ((max 1 ‖(prodCoveringCLE (m := m) A).symm.toContinuousLinearMap‖) ^ N * seminorm k N f)
      (torusFiniteAverageFun K A f) := by
  let L := (prodCoveringCLE (m := m) A).symm.toContinuousLinearMap
  have h1 : (1 : ℝ) ≤ max 1 ‖L‖ := le_max_left _ _
  have hcard_pos : (0 : ℝ) < Fintype.card K :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨⟨0, K.zero_mem⟩⟩)
  rw [decayBound_iff]
  refine ⟨mul_nonneg (pow_nonneg (zero_le_one.trans h1) N) (apply_nonneg _ _),
    fun x y ν a j hj ↦ ?_⟩
  rw [liftFun_torusFiniteAverageFun A hA]
  let g : K → ((Fin m → ℝ) × (Fin n → ℝ)) → ℂ := fun u p ↦
    f.lift ν a (((0 : Fin m → ℝ), fun i ↦ (u.1 i).out) + p)
  have hg_sm : ∀ u : K, ContDiff ℝ ∞ (g u ∘ L) := fun u ↦
    ((f.contDiff_lift ν a).comp (contDiff_const.add contDiff_id)).comp L.contDiff
  have hsum_sm : ContDiff ℝ ∞ (fun p ↦ ∑ u : K, (g u ∘ L) p) := ContDiff.sum fun u _ ↦ hg_sm u
  change (weight x ν) ^ k *
      ‖iteratedFDeriv ℝ j ((Fintype.card K : ℂ)⁻¹ • fun p ↦ ∑ u : K, (g u ∘ L) p) (x, y)‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hsum_sm.contDiffAt.of_le (mod_cast le_top)),
    iteratedFDeriv_fun_sum_apply (fun u _ ↦ (hg_sm u).contDiffAt.of_le (mod_cast le_top)),
    norm_smul, norm_inv, Complex.norm_natCast]
  have hpow : ‖L‖ ^ j ≤ (max 1 ‖L‖) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 ‖L‖) j).trans
      (pow_le_pow_right₀ h1 hj)
  have hterm : ∀ u : K,
      (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖ ≤
        (max 1 ‖L‖) ^ N * seminorm k N f := fun u ↦ by
    have hgu : ContDiff ℝ ∞ (g u) :=
      (f.contDiff_lift ν a).comp (contDiff_const.add contDiff_id)
    have hLxy : L (x, y) = (x, A.symm y) := rfl
    calc (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖
        ≤ (weight x ν) ^ k * (‖L‖ ^ j * ‖iteratedFDeriv ℝ j (g u) (L (x, y))‖) :=
          mul_le_mul_of_nonneg_left
            (norm_iteratedFDeriv_comp_right_pow L hgu j (x, y))
            (pow_nonneg (weight_nonneg x ν) k)
      _ = ‖L‖ ^ j * ((weight x ν) ^ k *
            ‖iteratedFDeriv ℝ j (f.lift ν a) (x, (fun i ↦ (u.1 i).out) + A.symm y)‖) := by
          rw [hLxy]
          have hder : iteratedFDeriv ℝ j (g u) (x, A.symm y) =
              iteratedFDeriv ℝ j (f.lift ν a) (x, (fun i ↦ (u.1 i).out) + A.symm y) := by
            simpa [g] using iteratedFDeriv_comp_add_left j
              ((0 : Fin m → ℝ), fun i ↦ (u.1 i).out) (x, A.symm y) (f := f.lift ν a)
          rw [hder]; ring
      _ ≤ (max 1 ‖L‖) ^ N * seminorm k N f :=
          mul_le_mul hpow
            (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj f x
              ((fun i ↦ (u.1 i).out) + A.symm y) ν a)
            (mul_nonneg (pow_nonneg (weight_nonneg x ν) k) (norm_nonneg _))
            (pow_nonneg (zero_le_one.trans h1) N)
  have hsum_le :
      (weight x ν) ^ k * ‖∑ u : K, iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖ ≤
        (Fintype.card K : ℝ) * ((max 1 ‖L‖) ^ N * seminorm k N f) := by
    calc (weight x ν) ^ k * ‖∑ u : K, iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖
        ≤ (weight x ν) ^ k * ∑ u : K, ‖iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (weight_nonneg x ν) k)
      _ = ∑ u : K, (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _u : K, (max 1 ‖L‖) ^ N * seminorm k N f := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (Fintype.card K : ℝ) * ((max 1 ‖L‖) ^ N * seminorm k N f) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (weight x ν) ^ k * ((Fintype.card K : ℝ)⁻¹ *
          ‖∑ u : K, iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖)
      = (Fintype.card K : ℝ)⁻¹ * ((weight x ν) ^ k *
          ‖∑ u : K, iteratedFDeriv ℝ j (g u ∘ L) (x, y)‖) := by ring
    _ ≤ (Fintype.card K : ℝ)⁻¹ *
          ((Fintype.card K : ℝ) * ((max 1 ‖L‖) ^ N * seminorm k N f)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hcard_pos.le)
    _ = (max 1 ‖L‖) ^ N * seminorm k N f := inv_mul_cancel_left₀ hcard_pos.ne' _

/-- Continuous averaging operator along a finite subgroup `K ≤ UnitAddTorus (Fin n)` with covering
automorphism `A`, descending `K`-averaged functions to the quotient torus via
`torusQuotientHom`. -/
noncomputable def torusFiniteAverageCLM [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m n r F :=
  let L := (prodCoveringCLE (m := m) A).symm.toContinuousLinearMap
  let toLM : ElemAbelianSchwartz m n r F →ₗ[ℂ] ElemAbelianSchwartz m n r F :=
    { toFun := fun f ↦
        ⟨torusFiniteAverageFun K A f,
          fun ν a ↦ by
            rw [liftFun_torusFiniteAverageFun A hA]
            exact (ContDiff.sum fun (u : K) _ ↦
              ((f.contDiff_lift ν a).comp (contDiff_const.add contDiff_id)).comp
                L.contDiff).const_smul (Fintype.card K : ℂ)⁻¹,
          fun k N ↦ ⟨_, fun x y ν a _ hj ↦
            (decayBound_torusFiniteAverageFun A hA f k N).bound x y ν a hj⟩⟩
      map_add' := fun f₁ f₂ ↦ by
        ext p
        change torusFiniteAverageFun K A (f₁ + f₂) p =
          torusFiniteAverageFun K A f₁ p + torusFiniteAverageFun K A f₂ p
        simp [torusFiniteAverageFun, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        ext p
        change torusFiniteAverageFun K A (c • f) p = c * torusFiniteAverageFun K A f p
        simp only [torusFiniteAverageFun, coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring }
  { toLinearMap := toLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
      fun ⟨k, N⟩ ↦
        let C : ℝ≥0 := Real.toNNReal ((max 1 ‖L‖) ^ N)
        ⟨{(k, N)}, C, fun f ↦ by
          rw [Finset.sup_singleton]
          simp only [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
            seminormFamily_apply]
          rw [Real.coe_toNNReal _ (pow_nonneg (zero_le_one.trans (le_max_left _ _)) N)]
          exact seminorm_le_iff.2 (decayBound_torusFiniteAverageFun A hA f k N)⟩ }

@[simp, grind =]
theorem torusFiniteAverageCLM_apply_quotient [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (f : ElemAbelianSchwartz m n r F) (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n))
    (ν : Fin r → ℤ) (a : F) :
    torusFiniteAverageCLM A hA f (x, torusQuotientHom A hA θ, ν, a) =
      (Fintype.card K : ℂ)⁻¹ * ∑ k : K, f (x, θ + k.1, ν, a) := by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ
  rw [torusQuotientHom_coe]
  change torusFiniteAverageFun K A f (x, fun i ↦ (A y i : UnitAddCircle), ν, a) = _
  rw [torusFiniteAverageFun_coe A hA, A.symm_apply_apply]

@[simp]
theorem torusFiniteAverageCLM_comp_pullback [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (g : ElemAbelianSchwartz m n r F) :
    torusFiniteAverageCLM A hA (torusFinitePullbackCLM A hA g) = g := by
  ext ⟨x, φ, ν, a⟩
  obtain ⟨θ, rfl⟩ := torusQuotientHom_surjective A hA φ
  rw [torusFiniteAverageCLM_apply_quotient]
  have hq : ∀ k : K, torusQuotientHom A hA (θ + k.1) = torusQuotientHom A hA θ := fun k ↦ by
    rw [map_add, (torusQuotientHom_eq_zero_iff A hA k.1).2 k.2, add_zero]
  have hcard : (Fintype.card K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨⟨0, K.zero_mem⟩⟩).ne'
  simp only [torusFinitePullbackCLM_apply, hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- The torus finite-subgroup averaging operator `torusFiniteAverageCLM A hA` is surjective. -/
theorem torusFiniteAverageCLM_surjective [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    Function.Surjective
      (torusFiniteAverageCLM (m := m) (n := n) (r := r) (F := F) (K := K) A hA) :=
  Function.RightInverse.surjective (torusFiniteAverageCLM_comp_pullback A hA)

/-- The submodule of `ElemAbelianSchwartz m n r F` consisting of functions invariant under
translation in the torus factor by `K ≤ UnitAddTorus (Fin n)`. -/
def torusFiniteInvariantSubmodule (K : AddSubgroup (UnitAddTorus (Fin n))) :
    Submodule ℂ (ElemAbelianSchwartz m n r F) where
  carrier := {f | ∀ (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F),
    ∀ k ∈ K, f (x, θ + k, ν, a) = f (x, θ, ν, a)}
  zero_mem' _ _ _ _ _ _ := rfl
  add_mem' {f₁ f₂} hf₁ hf₂ x θ ν a k hk := by
    simp only [coe_add, Pi.add_apply, hf₁ x θ ν a k hk, hf₂ x θ ν a k hk]
  smul_mem' c {f} hf x θ ν a k hk := by simp only [coe_smul, Pi.smul_apply, hf x θ ν a k hk]

@[simp, grind =]
theorem mem_torusFiniteInvariantSubmodule (K : AddSubgroup (UnitAddTorus (Fin n)))
    {f : ElemAbelianSchwartz m n r F} :
    f ∈ torusFiniteInvariantSubmodule K ↔
      ∀ (x : Fin m → ℝ) (θ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F),
        ∀ k ∈ K, f (x, θ + k, ν, a) = f (x, θ, ν, a) :=
  Iff.rfl

/-- The `K`-invariant submodule `torusFiniteInvariantSubmodule K` is closed. -/
theorem isClosed_torusFiniteInvariantSubmodule (K : AddSubgroup (UnitAddTorus (Fin n))) :
    IsClosed (torusFiniteInvariantSubmodule (m := m) (n := n) (r := r) (F := F) K :
      Set (ElemAbelianSchwartz m n r F)) := by
  have heq : (torusFiniteInvariantSubmodule (m := m) (n := n) (r := r) (F := F) K :
      Set (ElemAbelianSchwartz m n r F)) =
      ⋂ x : Fin m → ℝ, ⋂ θ : UnitAddTorus (Fin n), ⋂ ν : Fin r → ℤ, ⋂ a : F,
        ⋂ k : K, {f | evalCLM (x, θ + k.1, ν, a) f = evalCLM (x, θ, ν, a) f} := by
    ext f; simp [torusFiniteInvariantSubmodule]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (evalCLM _).continuous (evalCLM _).continuous

/-- Fréchet isomorphism identifying `ElemAbelianSchwartz m n r F` (viewed on the quotient torus
`𝕋^n / K ≃ 𝕋^n`) with the closed `K`-invariant submodule `torusFiniteInvariantSubmodule K`. -/
noncomputable def torusFiniteInvariantCLE [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z) :
    ElemAbelianSchwartz m n r F ≃L[ℂ]
      torusFiniteInvariantSubmodule (m := m) (n := n) (r := r) (F := F) K where
  toFun g := ⟨torusFinitePullbackCLM A hA g, fun x θ ν a k hk ↦ by
    simp only [torusFinitePullbackCLM_apply]
    rw [map_add, (torusQuotientHom_eq_zero_iff A hA k).2 hk, add_zero]⟩
  invFun f := torusFiniteAverageCLM A hA f.1
  map_add' g₁ g₂ := Subtype.ext (map_add (torusFinitePullbackCLM A hA) g₁ g₂)
  map_smul' c g := Subtype.ext (map_smul (torusFinitePullbackCLM A hA) c g)
  left_inv g := torusFiniteAverageCLM_comp_pullback A hA g
  right_inv f := Subtype.ext <| by
    ext ⟨x, θ, ν, a⟩
    rw [torusFinitePullbackCLM_apply, torusFiniteAverageCLM_apply_quotient]
    have hcard : (Fintype.card K : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨⟨0, K.zero_mem⟩⟩).ne'
    have hsum : ∑ k : K, f.1 (x, θ + k.1, ν, a) = (Fintype.card K : ℂ) * f.1 (x, θ, ν, a) := by
      simp [fun k : K ↦ f.2 x θ ν a k.1 k.2]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  continuous_toFun := (torusFinitePullbackCLM A hA).continuous.subtype_mk _
  continuous_invFun := (torusFiniteAverageCLM A hA).continuous.comp continuous_subtype_val

@[simp, grind =]
theorem torusFiniteInvariantCLE_apply [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (g : ElemAbelianSchwartz m n r F) :
    (torusFiniteInvariantCLE A hA g : ElemAbelianSchwartz m n r F) =
      torusFinitePullbackCLM A hA g := by rfl

@[simp, grind =]
theorem torusFiniteInvariantCLE_symm_apply [Fintype K]
    (hA : ∀ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
    (f : torusFiniteInvariantSubmodule (m := m) (n := n) (r := r) (F := F) K) :
    (torusFiniteInvariantCLE A hA).symm f = torusFiniteAverageCLM A hA f.1 := by rfl

end CoveringOperators

end TorusFiniteQuotient

/-! ### Concrete nontriviality witnesses -/

section Witnesses

variable {m n r : ℕ} {F : Type*} [Fintype F]

/-- Averaging `tensorMul b (gaussianWitness a₀) (mFourier 0)` recovers the nonzero Gaussian
witness `gaussianWitness a₀`. -/
theorem torusAverageCLM_gaussianWitness_mFourier_zero {b : ℕ} (a₀ : F) :
    torusAverageCLM (m := m) (n := n) (r := r) b
      (tensorMul b (gaussianWitness a₀) (SmoothTorus.mFourier (0 : Fin b → ℤ))) =
      gaussianWitness a₀ := by
  rw [torusAverageCLM_tensorMul, SmoothTorus.integralCLM_mFourier_zero, one_smul]

/-- The torus average of `tensorMul b (gaussianWitness a₀) (mFourier 0)` is nonzero. -/
theorem torusAverageCLM_gaussianWitness_mFourier_zero_ne_zero {b : ℕ} (a₀ : F) :
    torusAverageCLM (m := m) (n := n) (r := r) b
      (tensorMul b (gaussianWitness a₀) (SmoothTorus.mFourier (0 : Fin b → ℤ))) ≠ 0 := by
  rw [torusAverageCLM_gaussianWitness_mFourier_zero]
  exact gaussianWitness_ne_zero a₀

/-- Averaging `tensorMul b (gaussianWitness a₀) (mFourier l)` vanishes for every nonzero torus
frequency `l ≠ 0`. -/
theorem torusAverageCLM_gaussianWitness_mFourier_ne_zero {b : ℕ} (a₀ : F)
    {l : Fin b → ℤ} (hl : l ≠ 0) :
    torusAverageCLM (m := m) (n := n) (r := r) b
      (tensorMul b (gaussianWitness a₀) (SmoothTorus.mFourier l)) = 0 := by
  rw [torusAverageCLM_tensorMul, ← SmoothTorus.mFourierCoeffCLM_zero_eq_integralCLM,
    SmoothTorus.mFourierCoeffCLM_mFourier, Pi.single_eq_of_ne hl.symm, zero_smul]

/-- Concrete nontrivial witness for `finiteAverageCLM` on `ElemAbelianSchwartz 1 1 0 (ZMod 2)`:
averaging `gaussianWitness (0 : ZMod 2)` over the order-2 subgroup
`{(0, 0, 0, a) | a : ZMod 2}` yields a nonzero `K`-invariant function taking value `1 / 2` at both
`(0, 0, 0, 0)` and `(0, 0, 0, 1)`. -/
theorem finiteAverageCLM_witness :
    ∃ (K : AddSubgroup (ElemAbelianModel 1 1 0 (ZMod 2))) (_ : Fintype K)
      (f : ElemAbelianSchwartz 1 1 0 (ZMod 2)),
      Fintype.card K = 2 ∧
      finiteAverageCLM K f (0, 0, 0, (0 : ZMod 2)) = (2 : ℂ)⁻¹ ∧
      finiteAverageCLM K f (0, 0, 0, (1 : ZMod 2)) = (2 : ℂ)⁻¹ ∧
      finiteAverageCLM K f ≠ 0 := by
  let ψ : SchwartzMap (Fin 1 → ℝ) ℂ :=
    (schwartzEquivElem 1).symm (gaussianWitness (m := 1) (n := 0) (r := 0) (PUnit.unit : PUnit.{1}))
  let f : ElemAbelianSchwartz 1 1 0 (ZMod 2) := embedSchwartzCLM (0 : ZMod 2) ψ
  have hψ0 : ψ 0 = 1 := by
    rw [schwartzEquivElem_symm_apply]
    exact gaussianWitness_apply_zero (m := 1) (n := 0) (r := 0) (PUnit.unit : PUnit.{1})
  have h00 : f (0, 0, 0, (0 : ZMod 2)) = 1 := by
    change embedSchwartzCLM (n := 1) (r := 0) (0 : ZMod 2) ψ (0, 0, 0, (0 : ZMod 2)) = 1
    rw [embedSchwartzCLM_apply_zero_self, hψ0]
  have h10 : f (0, 0, 0, (1 : ZMod 2)) = 0 := by
    change embedSchwartzCLM (n := 1) (r := 0) (0 : ZMod 2) ψ (0, 0, 0, (1 : ZMod 2)) = 0
    rw [embedSchwartzCLM_apply]; simp
  let ι : ZMod 2 →+ ElemAbelianModel 1 1 0 (ZMod 2) :=
    { toFun := fun a ↦ (0, 0, 0, a), map_zero' := rfl, map_add' := fun a b ↦ by simp }
  let K : AddSubgroup (ElemAbelianModel 1 1 0 (ZMod 2)) := ι.range
  have hι_inj : Function.Injective ι := fun a b h ↦ by
    simpa [ι] using congrArg (fun p : ElemAbelianModel 1 1 0 (ZMod 2) ↦ p.2.2.2) h
  let eK : ZMod 2 ≃ K := Equiv.ofBijective (fun a ↦ ⟨ι a, ⟨a, rfl⟩⟩)
    ⟨fun a b h ↦ hι_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  let fK : Fintype K := Fintype.ofEquiv (ZMod 2) eK
  have hcard : Fintype.card K = 2 := by rw [Fintype.card_congr eK.symm, ZMod.card]
  have hval0 : finiteAverageCLM K f (0, 0, 0, (0 : ZMod 2)) = (2 : ℂ)⁻¹ := by
    rw [finiteAverageCLM_apply, hcard]
    have hsum : ∑ k : K, f ((0, 0, 0, (0 : ZMod 2)) + k.1) = 1 := by
      have heq : ∑ k : K, f ((0, 0, 0, (0 : ZMod 2)) + k.1) = ∑ a : ZMod 2, f (0, 0, 0, a) := by
        refine Fintype.sum_equiv eK.symm _ _ fun k ↦ ?_
        have hk : k = eK (eK.symm k) := (eK.apply_symm_apply k).symm
        conv_lhs => rw [hk]
        change f ((0, 0, 0, (0 : ZMod 2)) + ι (eK.symm k)) = f (0, 0, 0, eK.symm k)
        simp [ι]
      rw [heq]
      change (∑ a : Fin 2, f (0, 0, 0, (a : ZMod 2))) = 1
      rw [Fin.sum_univ_two]
      change f (0, 0, 0, (0 : ZMod 2)) + f (0, 0, 0, (1 : ZMod 2)) = 1
      rw [h00, h10, add_zero]
    rw [hsum, mul_one]; norm_num
  have hval1 : finiteAverageCLM K f (0, 0, 0, (1 : ZMod 2)) = (2 : ℂ)⁻¹ := by
    have hmem : (0, 0, 0, (1 : ZMod 2)) ∈ K := ⟨1, rfl⟩
    have hinv := finiteAverageCLM_invariant K f (0, 0, 0, (0 : ZMod 2)) hmem
    have hadd : (0, 0, 0, (0 : ZMod 2)) + (0, 0, 0, (1 : ZMod 2)) = (0, 0, 0, (1 : ZMod 2)) := by
      ext <;> simp
    have hinv' : finiteAverageCLM K f (0, 0, 0, (1 : ZMod 2)) =
        finiteAverageCLM K f (0, 0, 0, (0 : ZMod 2)) := by
      simpa [hadd] using hinv
    exact hinv'.trans hval0
  refine ⟨K, fK, f, hcard, hval0, hval1, fun h0 ↦ ?_⟩
  have hc := DFunLike.congr_fun h0 (0, 0, 0, (0 : ZMod 2))
  rw [hval0, coe_zero, Pi.zero_apply] at hc
  norm_num at hc

/-- Concrete nontrivial witness for `torusFiniteAverageCLM` on the order-2 subgroup
`K = {0, 1/2} ≤ UnitAddTorus (Fin 1)` with doubling covering `A x = 2 • x`. -/
theorem torusFiniteAverageCLM_witness :
    ∃ (K : AddSubgroup (UnitAddTorus (Fin 1))) (_ : Fintype K)
      (A : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ))
      (hA : ∀ x : Fin 1 → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z)
      (f : ElemAbelianSchwartz 1 1 0 PUnit.{1}),
      Fintype.card K = 2 ∧
      torusFiniteAverageCLM (m := 1) (n := 1) (r := 0) (F := PUnit.{1}) A hA f
        (0, 0, 0, PUnit.unit) = 1 := by
  let f : ElemAbelianSchwartz 1 1 0 PUnit.{1} :=
    torusPullbackCLM (m := 1) (n := 0) (r := 0) 1
      (gaussianWitness (m := 1) (n := 0) (r := 0) (PUnit.unit : PUnit.{1}))
  let half : UnitAddTorus (Fin 1) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  let A : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) (by norm_num))
  have hA_apply : ∀ (x : Fin 1 → ℝ) (i : Fin 1), A x i = 2 * x i := fun x i ↦ by
    change ((Units.mk0 (2 : ℝ) (by norm_num) : ℝˣ) • x) i = 2 * x i; rfl
  let K : AddSubgroup (UnitAddTorus (Fin 1)) :=
    { carrier := {θ | ∀ i, ∃ z : ℤ, 2 * (θ i).out = z}
      zero_mem' := fun i ↦ by
        obtain ⟨z, hz⟩ := exists_int_of_coe_eq_zero
          (by simp : (((0 : UnitAddCircle).out : ℝ) : UnitAddCircle) = 0)
        change ∃ z' : ℤ, 2 * ((0 : UnitAddTorus (Fin 1)) i).out = z'
        have hz' : ((0 : UnitAddTorus (Fin 1)) i).out = z := hz
        exact ⟨2 * z, by rw [hz']; push_cast; ring⟩
      add_mem' := fun {θ₁ θ₂} h₁ h₂ i ↦ by
        obtain ⟨z₁, hz₁⟩ := h₁ i; obtain ⟨z₂, hz₂⟩ := h₂ i
        obtain ⟨z₃, hz₃⟩ := exists_int_of_coe_eq_zero
          (show (((((θ₁ + θ₂) i).out - (θ₁ i).out - (θ₂ i).out : ℝ)) : UnitAddCircle) = 0 by simp)
        change ∃ z : ℤ, 2 * ((θ₁ + θ₂) i).out = z
        refine ⟨2 * z₃ + z₁ + z₂, ?_⟩; push_cast; linarith
      neg_mem' := fun {θ} h i ↦ by
        obtain ⟨z, hz⟩ := h i
        obtain ⟨z', hz'⟩ := exists_int_of_coe_eq_zero
          (show (((((-θ) i).out + (θ i).out : ℝ)) : UnitAddCircle) = 0 by simp)
        change ∃ z'' : ℤ, 2 * ((-θ) i).out = z''
        refine ⟨2 * z' - z, ?_⟩; push_cast; linarith }
  have hA : ∀ x : Fin 1 → ℝ, (fun i ↦ (x i : UnitAddCircle)) ∈ K ↔ ∀ i, ∃ z : ℤ, A x i = z := by
    intro x; constructor
    · intro hx i
      obtain ⟨z, hz⟩ := hx i
      obtain ⟨w, hw⟩ := exists_int_of_coe_eq_zero
        (show (((x i - (x i : UnitAddCircle).out : ℝ) : UnitAddCircle)) = 0 by simp)
      refine ⟨2 * w + z, ?_⟩; rw [hA_apply]; push_cast; linarith
    · intro hx i
      obtain ⟨z, hz⟩ := hx i
      obtain ⟨w, hw⟩ := exists_int_of_coe_eq_zero
        (show ((((x i : UnitAddCircle).out - x i : ℝ) : UnitAddCircle)) = 0 by simp)
      change ∃ z' : ℤ, 2 * ((x i : UnitAddCircle).out) = z'
      refine ⟨2 * w + z, ?_⟩
      have hAx : 2 * x i = z := by rwa [← hA_apply]
      push_cast; linarith
  have hhalf_ne : half ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := (coe_eq_zero_iff_exists_int (fun _ : Fin 1 ↦ (1 / 2 : ℝ))).1 h0 0
    have h2 : (2 : ℤ) * z = 1 := by
      have : ((2 * z : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hhalf_mem : half ∈ K :=
    (hA (fun _ ↦ 1 / 2)).2 fun i ↦ ⟨1, by rw [hA_apply]; norm_num⟩
  have hK_eq : ∀ θ : UnitAddTorus (Fin 1), θ ∈ K ↔ θ = 0 ∨ θ = half := fun θ ↦ by
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ
    rw [hA]; constructor
    · intro hx
      obtain ⟨z, hz⟩ := hx 0
      have h2x : 2 * x 0 = z := by rwa [← hA_apply]
      rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [coe_eq_zero_iff_exists_int]; intro i; rw [Fin.eq_zero i]
        have hzk : (z : ℝ) = 2 * k := by rw [hk]; push_cast; ring
        exact ⟨k, by linarith⟩
      · right; ext i; rw [Fin.eq_zero i]
        have hx0 : x 0 = (1 / 2 : ℝ) + (k : ℝ) := by
          have : (z : ℝ) = 2 * k + 1 := by rw [hk]; push_cast; ring
          linarith
        change (x 0 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle); rw [hx0]; simp
    · rintro (h0 | hh)
      · have h0' : (fun i ↦ (x i : UnitAddCircle)) = 0 := h0; exact (hA x).1 (h0' ▸ K.zero_mem)
      · have hh' : (fun i ↦ (x i : UnitAddCircle)) = half := hh; exact (hA x).1 (hh' ▸ hhalf_mem)
  let eK : Bool ≃ K :=
    { toFun := fun b ↦ if b then ⟨half, hhalf_mem⟩ else ⟨0, K.zero_mem⟩
      invFun := fun k ↦ decide (k.1 = half)
      left_inv := fun b ↦ by cases b <;> simp [hhalf_ne.symm]
      right_inv := fun k ↦ by
        rcases (hK_eq k.1).1 k.2 with h0 | hh
        · have hk0 : ¬ k.1 = half := by rw [h0]; exact hhalf_ne.symm
          change (if decide (k.1 = half) = true then ⟨half, hhalf_mem⟩ else ⟨0, K.zero_mem⟩) = k
          rw [decide_eq_false hk0, ite_eq_right (fun h ↦ False.elim (Bool.false_ne_true h))]
          exact Subtype.ext h0.symm
        · change (if decide (k.1 = half) = true then ⟨half, hhalf_mem⟩ else ⟨0, K.zero_mem⟩) = k
          rw [decide_eq_true hh]; exact Subtype.ext hh.symm }
  let fK : Fintype K := Fintype.ofEquiv Bool eK
  have hcard : Fintype.card K = 2 := by rw [Fintype.card_congr eK.symm, Fintype.card_bool]
  refine ⟨K, fK, A, hA, f, hcard, ?_⟩
  have hq0 : torusQuotientHom A hA 0 = 0 := map_zero _
  conv_lhs => rw [← hq0]
  rw [torusFiniteAverageCLM_apply_quotient]
  have hgw : ∀ θ : UnitAddTorus (Fin 1), f (0, θ, 0, PUnit.unit) = 1 := fun θ ↦ by
    have hsp : (0, θ, (0 : Fin 0 → ℤ), (PUnit.unit : PUnit.{1})) =
        splitModelEquiv 1 0 1 0 PUnit.{1} ((0, 0, 0, PUnit.unit), θ) := by
      rw [splitModelEquiv_apply]
      refine Prod.ext (by ext i; rfl) (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) rfl))
      ext i; have h0 : i = Fin.natAdd 0 i := by ext; simp
      change θ i = splitTorusEquiv 0 1 (0, θ) i
      conv_rhs => rw [h0, splitTorusEquiv_apply_natAdd]
    rw [hsp]
    change torusPullbackCLM 1 (gaussianWitness (m := 1) (n := 0) (r := 0) (PUnit.unit : PUnit.{1}))
      (splitModelEquiv 1 0 1 0 PUnit.{1} ((0, 0, 0, PUnit.unit), θ)) = 1
    rw [torusPullbackCLM_apply, gaussianWitness_apply_zero]
  have hcard_ne : (Fintype.card K : ℂ) ≠ 0 := by rw [hcard]; norm_num
  have hsum : ∑ k : K, f (0, (0 : UnitAddTorus (Fin 1)) + k.1, (0 : Fin 0 → ℤ), PUnit.unit) =
      (Fintype.card K : ℂ) := by
    have hterm : ∀ k : K,
        f (0, (0 : UnitAddTorus (Fin 1)) + k.1, (0 : Fin 0 → ℤ), PUnit.unit) = 1 := fun k ↦ by
      rw [zero_add]; exact hgw k.1
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  change (Fintype.card K : ℂ)⁻¹ *
    ∑ k : K, f (0, (0 : UnitAddTorus (Fin 1)) + k.1, (0 : Fin 0 → ℤ), PUnit.unit) = 1
  rw [hsum, inv_mul_cancel₀ hcard_ne]

end Witnesses

end ElemAbelianSchwartz

end SchwartzBruhat
