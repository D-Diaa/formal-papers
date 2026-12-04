/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Pointwise Spectral Algebra of Einstein Real Hypersurfaces

Pointwise inner-product linear algebra for the shape operator `A` and tangential Kähler operator
`P` of an Einstein real hypersurface in a nonflat complex space form, following Cecil–Ryan,
*Geometry of Hypersurfaces* (2015), Theorem 8.69:

1. From the traced Ricci–Einstein and hypersurface Ricci–Gauss equations, `A` satisfies the rank-one
   perturbed quadratic relation `A² X - m A X + β X + (3c / 4) ⟪X, ξ⟫ ξ = 0`.
2. Commuting with `A` forces the Reeb vector `ξ` to be a principal direction `A ξ = α ξ`, with
   `α² - m α + β + 3c / 4 = 0`.
3. Combining with the hypersurface Codazzi identity `2 A P A - α (A P + P A) = (c / 2) P` on `ξ^⊥`
   eliminates one-eigenvalue and asymmetric two-eigenvalue spectra, forcing `dim V = 2p + 1` with
   `p ≥ 2`, two distinct principal curvatures `λ₁ < λ₂` on `ξ^⊥` of equal multiplicity `p`,
   `P(E_{λ₁}) = E_{λ₂}`, `α = (1 - p)m`, `2β - α m = c / 2`, and `(p - 1)(2p - 1) m² + 2c = 0`.
4. The symmetric `PaperLib.KahlerSubmanifold.shiftedReflection` operator
   `T = A - ((λ₁ + λ₂) / 2) I + (λ₂ - α) ⟪·, ξ⟫ ξ` is injective and has negative spectral
   subspace `(Iio 0)` equal to `E_{λ₁}`, isolating smooth eigenspace frames in geometric
   applications.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.KahlerSubmanifold.shiftedReflection`,
  `PaperLib.KahlerSubmanifold.shiftedReflection_def`,
  `PaperLib.KahlerSubmanifold.shiftedReflection_apply`,
  `PaperLib.KahlerSubmanifold.isSymmetric_shiftedReflection`:
  the shifted reflection operator separating the `λ₁` eigenspace from `E_{λ₂} ⊕ ℝξ`.
- `PaperLib.KahlerSubmanifold.einsteinHypersurface_reeb_eigenvector`,
  `PaperLib.KahlerSubmanifold.einsteinHypersurface_reeb_quadratic`,
  `PaperLib.KahlerSubmanifold.einsteinHypersurface_quad_of_ricci`,
  `PaperLib.KahlerSubmanifold.einsteinHypersurface_eigenvalue_split`:
  pointwise principal-curvature splitting and numerical identities for an Einstein hypersurface.
- `PaperLib.KahlerSubmanifold.einsteinHypersurface_shiftedReflection_spectral`,
  `PaperLib.KahlerSubmanifold.einsteinHypersurface_P_maps_eigenspace`,
  `PaperLib.KahlerSubmanifold.einsteinHypersurface_eigenspace_finrank_eq`,
  `PaperLib.KahlerSubmanifold.einsteinHypersurface_mem_eigenspace_of_orth`:
  spectral separation, `P`-conjugation, equal-multiplicity, and orthogonal characterization.
-/

public section

open Module Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace PaperLib.KahlerSubmanifold

/-- The shifted reflection operator `T = A - ((lam1 + lam2) / 2) I + (lam2 - α) ⟪·, ξ⟫ ξ`,
sending `E_{lam1}` to `-δ I` and `E_{lam2} ⊕ ℝξ` to `+δ I` when `δ = (lam2 - lam1) / 2 > 0`. -/
@[expose] def shiftedReflection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] V) (ξ : V) (lam1 lam2 α : ℝ) : V →L[ℝ] V :=
  A - ((lam1 + lam2) / 2) • ContinuousLinearMap.id ℝ V +
    (lam2 - α) • ContinuousLinearMap.smulRight (innerSL ℝ ξ) ξ

/-- Defining formula for `PaperLib.KahlerSubmanifold.shiftedReflection`. -/
theorem shiftedReflection_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] V) (ξ : V) (lam1 lam2 α : ℝ) :
    shiftedReflection A ξ lam1 lam2 α =
      A - ((lam1 + lam2) / 2) • ContinuousLinearMap.id ℝ V +
        (lam2 - α) • ContinuousLinearMap.smulRight (innerSL ℝ ξ) ξ := rfl

@[simp]
theorem shiftedReflection_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] V) (ξ : V) (lam1 lam2 α : ℝ) (u : V) :
    shiftedReflection A ξ lam1 lam2 α u =
      A u - ((lam1 + lam2) / 2) • u + ((lam2 - α) * inner ℝ u ξ) • ξ := by
  simp only [shiftedReflection, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm ξ u, smul_smul]

/-- Symmetry of `shiftedReflection` whenever `A` is symmetric. -/
theorem isSymmetric_shiftedReflection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →L[ℝ] V} (hA : A.toLinearMap.IsSymmetric) (ξ : V) (lam1 lam2 α : ℝ) :
    (shiftedReflection A ξ lam1 lam2 α).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (shiftedReflection A ξ lam1 lam2 α u) v =
    inner ℝ u (shiftedReflection A ξ lam1 lam2 α v)
  simp only [shiftedReflection_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_add_right, inner_sub_right, real_inner_smul_right]
  have hAu : inner ℝ (A u) v = inner ℝ u (A v) := hA u v
  rw [hAu, real_inner_comm v ξ, real_inner_comm ξ u]
  ring

/-- Commuting `A` with the rank-one perturbed quadratic equation forces `ξ` to be an eigenvector
of `A` whenever `c ≠ 0`. -/
theorem einsteinHypersurface_reeb_eigenvector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} {ξ : V} {c m β : ℝ} (hc : c ≠ 0) (hξ : ‖ξ‖ = 1)
    (hquad : ∀ X : V, A (A X) - m • A X + β • X + (3 * c / 4 * inner ℝ X ξ) • ξ = 0) :
    A ξ = inner ℝ (A ξ) ξ • ξ := by
  have hdiff (X : V) :
      (3 * c / 4) • (inner ℝ X ξ • A ξ - inner ℝ (A X) ξ • ξ) = 0 := by
    have h1 := congrArg A (hquad X)
    have h2 := hquad (A X)
    simp only [map_add, map_sub, map_smul, map_zero] at h1
    have hsub := congrArg₂ (· - ·) h1 h2
    rw [sub_zero] at hsub
    have heq :
        (3 * c / 4) • (inner ℝ X ξ • A ξ - inner ℝ (A X) ξ • ξ) =
          (A (A (A X)) - m • A (A X) + β • A X + (3 * c / 4 * inner ℝ X ξ) • A ξ) -
            (A (A (A X)) - m • A (A X) + β • A X + (3 * c / 4 * inner ℝ (A X) ξ) • ξ) := by
      simp only [smul_sub, smul_smul]; module
    rw [heq, hsub]
  have h3c : (3 * c / 4 : ℝ) ≠ 0 := fun h ↦ hc (by linarith)
  have hξ_step := (smul_eq_zero.mp (hdiff ξ)).resolve_left h3c
  rw [real_inner_self_eq_norm_sq, hξ, one_pow, one_smul] at hξ_step
  exact sub_eq_zero.mp hξ_step

/-- The Reeb eigenvalue `α = ⟪A ξ, ξ⟫` satisfies `α² - m α + β + 3c / 4 = 0`. -/
theorem einsteinHypersurface_reeb_quadratic {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} {ξ : V} {c m β : ℝ} (hξ : ‖ξ‖ = 1)
    (hAξ : A ξ = inner ℝ (A ξ) ξ • ξ)
    (hquad : ∀ X : V, A (A X) - m • A X + β • X + (3 * c / 4 * inner ℝ X ξ) • ξ = 0) :
    (inner ℝ (A ξ) ξ) ^ 2 - m * inner ℝ (A ξ) ξ + β + 3 * c / 4 = 0 := by
  have h := hquad ξ
  have hAAξ : A (A ξ) = (inner ℝ (A ξ) ξ) ^ 2 • ξ := by
    calc A (A ξ) = A (inner ℝ (A ξ) ξ • ξ) := congrArg A hAξ
      _ = inner ℝ (A ξ) ξ • A ξ := A.map_smul _ _
      _ = inner ℝ (A ξ) ξ • (inner ℝ (A ξ) ξ • ξ) := congrArg (inner ℝ (A ξ) ξ • ·) hAξ
      _ = (inner ℝ (A ξ) ξ) ^ 2 • ξ := by rw [smul_smul, ← sq]
  generalize inner ℝ (A ξ) ξ = α at hAAξ hAξ ⊢
  rw [hAAξ, hAξ, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one, smul_smul] at h
  have hcomb : (α ^ 2 - m * α + β + 3 * c / 4) • ξ = 0 := by rw [← h]; module
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  exact (smul_eq_zero.mp hcomb).resolve_right hξ_ne

private lemma hypersurface_trace_decomp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →L[ℝ] V} {ξ : V} (hξ : ‖ξ‖ = 1)
    {K : Submodule ℝ V} (hK : K = (Submodule.span ℝ {ξ})ᗮ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K) :
    LinearMap.trace ℝ V A.toLinearMap =
      inner ℝ (A ξ) ξ + ∑ i, inner ℝ (b i : V) (A (b i)) := by
  let f : Option (Fin (Module.finrank ℝ K)) → V := fun o ↦
    match o with
    | none => ξ
    | some i => (b i : V)
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simp [f, hξ]
    · have hj : (b j : V) ∈ (Submodule.span ℝ {ξ})ᗮ := hK ▸ (b j).2
      have h0 : inner ℝ ξ (b j : V) = 0 :=
        (Submodule.mem_orthogonal _ _).mp hj ξ (Submodule.mem_span_singleton_self ξ)
      simp [f, h0]
    · have hi : (b i : V) ∈ (Submodule.span ℝ {ξ})ᗮ := hK ▸ (b i).2
      have h0 : inner ℝ (b i : V) ξ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hi ξ (Submodule.mem_span_singleton_self ξ)
      simp [f, h0]
    · simp only [f, Option.some.injEq]
      exact orthonormal_iff_ite.mp b.orthonormal i j
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ {ξ}) = 1 :=
    finrank_span_singleton hξ_ne
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ξ})
  rw [hdim_span, ← hK, add_comm] at hdim_sum
  have hcard : Fintype.card (Option (Fin (Module.finrank ℝ K))) = Module.finrank ℝ V := by
    rw [Fintype.card_option, Fintype.card_fin, hdim_sum]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [top_le_iff]
    exact hf_orth.linearIndependent.span_eq_top_of_card_eq_finrank hcard
  let bV := OrthonormalBasis.mk hf_orth hspan
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap bV, Fintype.sum_option]
  have hbV_none : bV none = ξ := by simp [bV, f]
  have hbV_some (i) : bV (some i) = (b i : V) := by simp [bV, f]
  simp only [hbV_none, hbV_some, ContinuousLinearMap.coe_coe, real_inner_comm ξ]

/-- Rewriting the hypersurface Ricci–Einstein equation as the rank-one perturbed quadratic
operator identity `A² X - m A X + β X + (3c / 4) ⟪X, ξ⟫ ξ = 0`. -/
theorem einsteinHypersurface_quad_of_ricci {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} {ξ : V} {c ρ : ℝ}
    (hRic : ∀ u v : V,
      (c / 4) * (((Module.finrank ℝ V : ℝ) + 2) * inner ℝ u v -
          3 * inner ℝ u ξ * inner ℝ v ξ) +
        LinearMap.trace ℝ V A.toLinearMap * inner ℝ (A u) v - inner ℝ (A (A u)) v =
      ρ * inner ℝ u v) :
    let m := LinearMap.trace ℝ V A.toLinearMap
    let β := ρ - (c / 4) * ((Module.finrank ℝ V : ℝ) + 2)
    ∀ X : V, A (A X) - m • A X + β • X + (3 * c / 4 * inner ℝ X ξ) • ξ = 0 := by
  intro m β X
  refine ext_inner_right ℝ fun Y ↦ ?_
  simp only [inner_zero_left, inner_add_left, inner_sub_left, real_inner_smul_left]
  have hcomm : inner ℝ ξ Y = inner ℝ Y ξ := real_inner_comm _ _
  rw [hcomm]
  have hR := hRic X Y
  dsimp only [m, β]
  linarith

/-- Pointwise spectral classification on an Einstein hypersurface in a nonflat complex space form:
forces `dim V = 2p + 1` (`p ≥ 2`), two distinct eigenvalues `lam1 < lam2` on `ξ^⊥`,
`α = (1 - p)m`, `2β - α m = c / 2`, `(p - 1)(2p - 1) m² + 2c = 0`, and `2 lamᵢ - α ≠ 0`. -/
theorem einsteinHypersurface_eigenvalue_split {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A P : V →L[ℝ] V} {ξ : V} {c ρ : ℝ}
    (hn : 3 ≤ Module.finrank ℝ V)
    (hA : A.toLinearMap.IsSymmetric)
    (hP_skew : ∀ u v : V, inner ℝ (P u) v = -inner ℝ u (P v))
    (hξ : ‖ξ‖ = 1) (hPξ : P ξ = 0)
    (hP2 : ∀ u : V, P (P u) = -u + inner ℝ u ξ • ξ)
    (hc : c ≠ 0)
    (hRic : ∀ u v : V,
      (c / 4) * (((Module.finrank ℝ V : ℝ) + 2) * inner ℝ u v -
          3 * inner ℝ u ξ * inner ℝ v ξ) +
        LinearMap.trace ℝ V A.toLinearMap * inner ℝ (A u) v - inner ℝ (A (A u)) v =
      ρ * inner ℝ u v)
    (hCod : ∀ u : V, inner ℝ u ξ = 0 →
      2 • A (P (A u)) - inner ℝ (A ξ) ξ • (A (P u) + P (A u)) = (c / 2) • P u) :
    let m := LinearMap.trace ℝ V A.toLinearMap
    let α := inner ℝ (A ξ) ξ
    let β := ρ - (c / 4) * ((Module.finrank ℝ V : ℝ) + 2)
    let p := (Module.finrank ℝ V - 1) / 2
    2 ≤ p ∧ Module.finrank ℝ V = 2 * p + 1 ∧
      (p - 1 : ℝ) * (2 * p - 1 : ℝ) * m ^ 2 + 2 * c = 0 ∧
      α = (1 - (p : ℝ)) * m ∧ 2 * β - α * m = c / 2 ∧
      ∃ lam1 lam2 : ℝ, lam1 < lam2 ∧ lam1 + lam2 = m ∧ lam1 * lam2 = β ∧
        2 * lam1 - α ≠ 0 ∧ 2 * lam2 - α ≠ 0 := by
  classical
  let m := LinearMap.trace ℝ V A.toLinearMap
  let α := inner ℝ (A ξ) ξ
  let β := ρ - (c / 4) * ((Module.finrank ℝ V : ℝ) + 2)
  have hquad := einsteinHypersurface_quad_of_ricci hRic
  have hAξ : A ξ = α • ξ := einsteinHypersurface_reeb_eigenvector hc hξ hquad
  have h1 : α ^ 2 - m * α + β + 3 * c / 4 = 0 :=
    einsteinHypersurface_reeb_quadratic hξ hAξ hquad
  let K : Submodule ℝ V := (Submodule.span ℝ {ξ})ᗮ
  have hmemK_iff (u : V) : u ∈ K ↔ inner ℝ u ξ = 0 := by
    simp only [K, Submodule.mem_orthogonal]
    constructor
    · intro h
      rw [real_inner_comm]
      exact h ξ (Submodule.mem_span_singleton_self ξ)
    · intro h v hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨r, rfl⟩
      rw [real_inner_smul_left, real_inner_comm, h, mul_zero]
  have hA_K {u : V} (hu : u ∈ K) : A u ∈ K := by
    rw [hmemK_iff] at hu ⊢
    change inner ℝ (A.toLinearMap u) ξ = 0
    rw [hA u ξ]
    change inner ℝ u (A ξ) = 0
    rw [hAξ, real_inner_smul_right, hu, mul_zero]
  have hP_K {u : V} (hu : u ∈ K) : P u ∈ K := by
    rw [hmemK_iff] at hu ⊢
    rw [hP_skew, hPξ, inner_zero_right, neg_zero]
  have hP_iso {u : V} (hu : u ∈ K) : inner ℝ (P u) (P u) = inner ℝ u u := by
    rw [hP_skew, hP2, (hmemK_iff u).mp hu, zero_smul, add_zero, inner_neg_right, neg_neg]
  have hP_inj : ∀ {u : V}, u ∈ K → P u = 0 → u = 0 := fun hu hPu ↦ by
    have h0 := hP_iso hu
    rw [hPu, inner_zero_left] at h0
    exact inner_self_eq_zero.mp h0.symm
  have hquad_K {u : V} (hu : u ∈ K) : A (A u) - m • A u + β • u = 0 := by
    have h := hquad u
    rw [(hmemK_iff u).mp hu, mul_zero, zero_smul, add_zero] at h
    exact h
  let S : K →ₗ[ℝ] K :=
    { toFun := fun u ↦ ⟨A u.1, hA_K u.2⟩
      map_add' := fun u v ↦ Subtype.ext (A.map_add u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (A.map_smul r u.1) }
  have hS : S.IsSymmetric := fun u v ↦ by
    change inner ℝ (A.toLinearMap u.1) v.1 = inner ℝ u.1 (A.toLinearMap v.1)
    exact hA u.1 v.1
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have hdimK : Module.finrank ℝ K + 1 = Module.finrank ℝ V := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ξ})
    rw [finrank_span_singleton hξ_ne, add_comm] at h
    exact h
  have hnK2 : 2 ≤ Module.finrank ℝ K := by omega
  let k := Module.finrank ℝ K
  let b := hS.eigenvectorBasis (rfl : Module.finrank ℝ K = k)
  let μ := hS.eigenvalues (rfl : Module.finrank ℝ K = k)
  have hm_sum : m = α + ∑ i : Fin k, μ i := by
    have htr := hypersurface_trace_decomp (A := A) hξ rfl b
    have hterm (i : Fin k) : inner ℝ (b i : V) (A (b i)) = μ i := by
      have hev : S (b i) = μ i • b i := hS.apply_eigenvectorBasis rfl i
      have hev' : A (b i) = μ i • (b i : V) := congrArg Subtype.val hev
      rw [hev', real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖(b i : V)‖ = ‖b i‖ from rfl, b.orthonormal.1 i, one_pow, mul_one]
    simp_rw [hterm] at htr
    exact htr
  have hb_ne (i : Fin k) : (b i : V) ≠ 0 := fun h0 ↦ by
    have hn1 := b.orthonormal.1 i
    change ‖(b i : V)‖ = 1 at hn1
    rw [h0, norm_zero] at hn1; norm_num at hn1
  have hroot (i : Fin k) : (μ i) ^ 2 - m * μ i + β = 0 := by
    have hev : A (b i) = μ i • (b i : V) := congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
    have hq := hquad_K (b i).2
    rw [hev, map_smul, hev, smul_smul] at hq
    have hcomb : ((μ i) ^ 2 - m * μ i + β) • (b i : V) = 0 := by rw [← hq]; module
    exact (smul_eq_zero.mp hcomb).resolve_right (hb_ne i)
  let i₀ : Fin k := ⟨0, by omega⟩
  let r₁ := μ i₀
  by_cases hall : ∀ i : Fin k, μ i = r₁
  · exfalso
    have hS_scalar (u : V) (hu : u ∈ K) : A u = r₁ • u := by
      have huK : u = ∑ i, inner ℝ (b i) (⟨u, hu⟩ : K) • (b i : V) := by
        simpa using (congrArg Subtype.val (b.sum_repr' (⟨u, hu⟩ : K))).symm
      rw [huK, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev : A (b i) = r₁ • (b i : V) := by
        rw [← hall i]; exact congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
      rw [map_smul, hev, smul_comm]
    have hcod_r₁ : r₁ * (r₁ - α) = c / 4 := by
      have hc0 := hCod (b i₀) ((hmemK_iff (b i₀)).mp (b i₀).2)
      have hPb0_ne : P (b i₀ : V) ≠ 0 := fun h0 ↦ hb_ne i₀ (hP_inj (b i₀).2 h0)
      rw [hS_scalar _ (b i₀).2, map_smul, map_smul, hS_scalar _ (hP_K (b i₀).2)] at hc0
      have hcomb : (2 * r₁ ^ 2 - 2 * α * r₁ - c / 2) • P (b i₀ : V) = 0 := by
        have hsub := congrArg (· - (c / 2) • P (b i₀ : V)) hc0
        rw [sub_self] at hsub; rw [← hsub]
        simp only [smul_add, smul_smul]; module
      linarith [(smul_eq_zero.mp hcomb).resolve_right hPb0_ne]
    have hm_r₁ : m = α + (k : ℝ) * r₁ := by
      rw [hm_sum]; congr 1
      simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiff := congrArg₂ (· - ·) h1 (hroot i₀)
    rw [sub_zero, hm_r₁] at hdiff
    have hfinal : ((k : ℝ) - 1) * (r₁ * (r₁ - α)) + 3 * c / 4 = 0 := by linarith
    rw [hcod_r₁] at hfinal
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnK2
    have hnonzero : ((k : ℝ) + 2) * c = 0 := by linarith
    exact hc ((mul_eq_zero.mp hnonzero).resolve_left (by linarith))
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    let r₂ := μ j₀
    have hr12 : r₁ ≠ r₂ := hj₀.symm
    have hvieta_sum : r₁ + r₂ = m := by
      have hsub := congrArg₂ (· - ·) (hroot i₀) (hroot j₀)
      rw [sub_zero] at hsub
      have hfac : (r₁ - r₂) * (r₁ + r₂ - m) = 0 := by dsimp only [r₁, r₂] at hsub ⊢; linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hr12)]
    have hvieta_prod : r₁ * r₂ = β := by
      have h1r := hroot i₀; dsimp only [r₁] at h1r ⊢; rw [← hvieta_sum] at h1r; linarith
    have hμ_dich (i : Fin k) : μ i = r₁ ∨ μ i = r₂ := by
      have hi := hroot i; rw [← hvieta_sum, ← hvieta_prod] at hi
      rcases mul_eq_zero.mp (by linarith : (μ i - r₁) * (μ i - r₂) = 0) with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    let E1 := Module.End.eigenspace S r₁
    let E2 := Module.End.eigenspace S r₂
    let p₁ := Module.finrank ℝ E1
    let p₂ := Module.finrank ℝ E2
    have hE_disj : Disjoint E1 E2 :=
      (hS.orthogonalFamily_eigenspaces.isOrtho (RCLike.ofReal_injective.ne hr12)).disjoint
    have hE_sup : E1 ⊔ E2 = ⊤ := by
      rw [eq_top_iff]; intro v _; rw [← b.sum_repr' v]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rcases hμ_dich i with hi | hi
      · exact Submodule.mem_sup_left
          (by rw [Module.End.mem_eigenspace_iff, ← hi]; exact hS.apply_eigenvectorBasis rfl i)
      · exact Submodule.mem_sup_right
          (by rw [Module.End.mem_eigenspace_iff, ← hi]; exact hS.apply_eigenvectorBasis rfl i)
    have hp_sum : p₁ + p₂ = k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq E1 E2
      rw [hE_sup, hE_disj.eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    have hp_pos (idx : Fin k) : 1 ≤ Module.finrank ℝ (Module.End.eigenspace S (μ idx)) := by
      refine Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr ?_)
      have hm : b idx ∈ Module.End.eigenspace S (μ idx) := by
        rw [Module.End.mem_eigenspace_iff]; exact hS.apply_eigenvectorBasis rfl idx
      refine ⟨⟨b idx, hm⟩, fun h0 ↦ hb_ne idx ?_⟩
      exact congrArg Subtype.val (congrArg Subtype.val h0)
    have hp1_pos : 1 ≤ p₁ := hp_pos i₀
    have hp2_pos : 1 ≤ p₂ := hp_pos j₀
    have hm_mult : m = α + (p₁ : ℝ) * r₁ + (p₂ : ℝ) * r₂ := by
      let S₁ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ μ i = r₁
      let S₂ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ μ i = r₂
      have hcard (r : ℝ) : (Finset.univ.filter fun i : Fin k ↦ μ i = r).card =
          Module.finrank ℝ (Module.End.eigenspace S r) := by
        simpa [μ] using hS.card_filter_eigenvalues_eq rfl r
      have huniv : Finset.univ = S₁ ∪ S₂ := by
        ext i; simp [S₁, S₂, hμ_dich i]
      have hdisj_f : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact hr12 (hi1.symm.trans hi2)
      have hsum_f (r : ℝ) : ∑ i ∈ (Finset.univ.filter fun i : Fin k ↦ μ i = r), μ i =
          (Module.finrank ℝ (Module.End.eigenspace S r) : ℝ) * r := by
        calc ∑ i ∈ (Finset.univ.filter fun i : Fin k ↦ μ i = r), μ i
            = ∑ _ ∈ (Finset.univ.filter fun i : Fin k ↦ μ i = r), r :=
                Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
          _ = _ := by rw [Finset.sum_const, hcard r, nsmul_eq_mul]
      rw [hm_sum, huniv, Finset.sum_union hdisj_f]
      dsimp only [S₁, S₂]
      rw [hsum_f r₁, hsum_f r₂]
      change α + ((p₁ : ℝ) * r₁ + (p₂ : ℝ) * r₂) = α + (p₁ : ℝ) * r₁ + (p₂ : ℝ) * r₂; ring
    let P_K : K →ₗ[ℝ] K :=
      { toFun := fun u ↦ ⟨P u.1, hP_K u.2⟩
        map_add' := fun u v ↦ Subtype.ext (P.map_add u.1 v.1)
        map_smul' := fun r u ↦ Subtype.ext (P.map_smul r u.1) }
    have hP_K_inj : Function.Injective P_K := fun u v huv ↦ by
      apply Subtype.ext
      rw [← sub_eq_zero]
      exact hP_inj (K.sub_mem u.2 v.2) (by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val huv)
    have hCod_eig (r : ℝ) (u : K) (hu : S u = r • u) :
        (2 * r - α) • S (P_K u) = (α * r + c / 2) • P_K u := by
      apply Subtype.ext
      have hc_u := hCod u.1 ((hmemK_iff u.1).mp u.2)
      have hu' : A u.1 = r • u.1 := congrArg Subtype.val hu
      change (2 * r - α) • A (P u.1) = (α * r + c / 2) • P u.1
      simp only [hu', map_smul] at hc_u
      have hsub := congrArg (· + (α * r) • P u.1) hc_u
      have hlhs :
          (2 • r • A (P u.1) - α • (A (P u.1) + r • P u.1)) + (α * r) • P u.1 =
            (2 * r - α) • A (P u.1) := by
        simp only [two_smul, smul_add, smul_smul]
        module
      have hrhs : (c / 2) • P u.1 + (α * r) • P u.1 = (α * r + c / 2) • P u.1 := by
        rw [← add_smul, add_comm]
      rw [hlhs, hrhs] at hsub
      exact hsub
    have h2a_absurd : ∀ (r s : ℝ) (Er Es : Submodule ℝ K) (pr ps : ℕ),
        r ≠ s → r + s = m → r * s = β → m = α + (pr : ℝ) * r + (ps : ℝ) * s →
        Er = Module.End.eigenspace S r → Es = Module.End.eigenspace S s →
        Module.finrank ℝ Er = pr → Module.finrank ℝ Es = ps →
        1 ≤ pr → 1 ≤ ps → 2 * r = α → False := by
      intro r s Er Es pr ps hrs hsum_rs hprod_rs hm_rs hEr hEs hfpr hfps hpr1 hps1 h2r
      obtain ⟨⟨u, hu_mem⟩, hu0'⟩ :=
        Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ Er)
      have hu0 : u ≠ 0 := fun h0 ↦ hu0' (Subtype.ext h0)
      have hu_eig : S u = r • u := Module.End.mem_eigenspace_iff.mp (hEr ▸ hu_mem)
      have hcr := hCod_eig r u hu_eig
      rw [h2r, sub_self, zero_smul] at hcr
      have hPu0 : P_K u ≠ 0 := fun h0 ↦ hu0 (hP_K_inj (by rw [h0, map_zero]))
      have har0 : α * r + c / 2 = 0 := (smul_eq_zero.mp hcr.symm).resolve_right hPu0
      have hc2_eq : c / 2 = -2 * r ^ 2 := by rw [← h2r] at har0; linarith
      have hr0 : r ≠ 0 := fun h ↦ hc (by rw [h] at hc2_eq; linarith)
      have h2s_ne : 2 * s - α ≠ 0 := fun h ↦ hrs (by linarith)
      have hmap_Es : Submodule.map P_K Es ≤ Er := by
        rintro _ ⟨v, hv, rfl⟩
        rw [hEr, Module.End.mem_eigenspace_iff]
        have hv_eig : S v = s • v := Module.End.mem_eigenspace_iff.mp (hEs ▸ hv)
        have hcv := hCod_eig s v hv_eig
        have hnum : α * s + c / 2 = r * (2 * s - α) := by rw [← h2r, hc2_eq]; ring
        rw [hnum, mul_comm r (2 * s - α), ← smul_smul] at hcv
        exact smul_right_injective K h2s_ne hcv
      have hle_p : ps ≤ pr := by
        rw [← hfps, ← hfpr, (Submodule.equivMapOfInjective P_K hP_K_inj Es).finrank_eq]
        exact Submodule.finrank_mono hmap_Es
      have h1' : -r * (r + s) = 0 := by
        have h1_copy := h1
        rw [← h2r, ← hsum_rs, ← hprod_rs] at h1_copy
        have h3c4 : 3 * c / 4 = -3 * r ^ 2 := by linarith
        rw [h3c4] at h1_copy
        linarith
      have hrs0 : r + s = 0 := by
        rcases mul_eq_zero.mp h1' with hnr | hrs'
        · exfalso; exact hr0 (by linarith)
        · exact hrs'
      have hm0 : m = 0 := by rw [← hsum_rs, hrs0]
      have hs_neg : s = -r := by linarith
      rw [hm0, ← h2r, hs_neg] at hm_rs
      have hmult0 : ((2 : ℝ) + pr - ps) * r = 0 := by linarith
      have hmult_c : (2 : ℝ) + pr - ps = 0 := (mul_eq_zero.mp hmult0).resolve_right hr0
      have hps_eq : ps = pr + 2 := by
        have hnat : (ps : ℝ) = ((pr + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hnat
      omega
    have h2r1 : 2 * r₁ - α ≠ 0 := fun h ↦
      h2a_absurd r₁ r₂ E1 E2 p₁ p₂ hr12 hvieta_sum hvieta_prod hm_mult rfl rfl rfl rfl
        hp1_pos hp2_pos (sub_eq_zero.mp h)
    have h2r2 : 2 * r₂ - α ≠ 0 := fun h ↦
      h2a_absurd r₂ r₁ E2 E1 p₂ p₁ hr12.symm (by linarith) (by linarith) (by linarith)
        rfl rfl rfl rfl hp2_pos hp1_pos (sub_eq_zero.mp h)
    let q₁ := (α * r₁ + c / 2) / (2 * r₁ - α)
    let q₂ := (α * r₂ + c / 2) / (2 * r₂ - α)
    have hmap1 : Submodule.map P_K E1 ≤ Module.End.eigenspace S q₁ := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      have hcu := hCod_eig r₁ u (Module.End.mem_eigenspace_iff.mp hu)
      have h := congrArg ((2 * r₁ - α)⁻¹ • ·) hcu
      rw [smul_smul, inv_mul_cancel₀ h2r1, one_smul, smul_smul] at h
      simpa only [q₁, div_eq_inv_mul] using h
    have hmap2 : Submodule.map P_K E2 ≤ Module.End.eigenspace S q₂ := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      have hcu := hCod_eig r₂ u (Module.End.mem_eigenspace_iff.mp hu)
      have h := congrArg ((2 * r₂ - α)⁻¹ • ·) hcu
      rw [smul_smul, inv_mul_cancel₀ h2r2, one_smul, smul_smul] at h
      simpa only [q₂, div_eq_inv_mul] using h
    have hq_mem (Er : Submodule ℝ K) (hpos : 1 ≤ Module.finrank ℝ Er) (q : ℝ)
        (hmap : Submodule.map P_K Er ≤ Module.End.eigenspace S q) :
        q = r₁ ∨ q = r₂ := by
      obtain ⟨⟨u, hu_mem⟩, hu0'⟩ :=
        Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ Er)
      have hu0 : u ≠ 0 := fun h0 ↦ hu0' (Subtype.ext h0)
      have hPu_eig : S (P_K u) = q • P_K u :=
        Module.End.mem_eigenspace_iff.mp (hmap (Submodule.mem_map_of_mem hu_mem))
      have hPu0 : P_K u ≠ 0 := fun h0 ↦ hu0 (hP_K_inj (by rw [h0, map_zero]))
      have hquad_q : q ^ 2 - m * q + β = 0 := by
        have hqK := hquad_K (P_K u).2
        have hPu_eig' : A (P_K u).1 = q • (P_K u).1 := congrArg Subtype.val hPu_eig
        rw [hPu_eig', map_smul, hPu_eig', smul_smul] at hqK
        have hcomb : (q ^ 2 - m * q + β) • (P_K u).1 = 0 := by rw [← hqK]; module
        exact (smul_eq_zero.mp hcomb).resolve_right (fun h ↦ hPu0 (Subtype.ext h))
      rw [← hvieta_sum, ← hvieta_prod] at hquad_q
      have hfac : (q - r₁) * (q - r₂) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    have hq1_dich := hq_mem E1 hp1_pos q₁ hmap1
    have hq2_dich := hq_mem E2 hp2_pos q₂ hmap2
    have hP_K_surj : Function.Surjective P_K :=
      LinearMap.injective_iff_surjective.mp hP_K_inj
    have htop_absurd (Er : Submodule ℝ K) (hr_lt : Module.finrank ℝ Er < k)
        (h1' : Submodule.map P_K E1 ≤ Er) (h2' : Submodule.map P_K E2 ≤ Er) : False := by
      have htop : (⊤ : Submodule ℝ K) ≤ Er := by
        intro w _; obtain ⟨z, rfl⟩ := hP_K_surj w
        obtain ⟨z1, hz1, z2, hz2, hz_eq⟩ :=
          Submodule.mem_sup.mp (hE_sup ▸ (Submodule.mem_top : z ∈ ⊤))
        rw [← hz_eq, map_add]
        exact Er.add_mem (h1' (Submodule.mem_map_of_mem hz1)) (h2' (Submodule.mem_map_of_mem hz2))
      have hbot := Submodule.finrank_mono htop
      rw [finrank_top] at hbot; omega
    have h2bi_absurd : q₁ = r₁ → False := by
      intro hq1
      have hq2 : q₂ = r₂ := by
        rcases hq2_dich with hq21 | hq22
        · exfalso; rw [hq1] at hmap1; rw [hq21] at hmap2
          exact htop_absurd E1 (by omega) hmap1 hmap2
        · exact hq22
      have hq_eq (r q : ℝ) (hq : q = (α * r + c / 2) / (2 * r - α)) (h2r : 2 * r - α ≠ 0)
          (hqr : q = r) : r ^ 2 - α * r - c / 4 = 0 := by
        have hmul : r * (2 * r - α) = α * r + c / 2 :=
          (eq_div_iff h2r).mp (hqr.symm.trans hq)
        linarith
      have hs1 := hq_eq r₁ q₁ rfl h2r1 hq1
      have hs2 := hq_eq r₂ q₂ rfl h2r2 hq2
      have hdiff_s := congrArg₂ (· - ·) hs1 hs2
      rw [sub_zero] at hdiff_s
      have hsum_α : r₁ + r₂ = α := by
        have hfac : (r₁ - r₂) * (r₁ + r₂ - α) = 0 := by linarith
        linarith [(mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hr12)]
      have hm_eq_α : m = α := by rw [← hvieta_sum, hsum_α]
      have hβ_eq : β = -c / 4 := by
        have := congrArg₂ (· + ·) hs1 (hroot i₀)
        dsimp only [r₁] at this ⊢; rw [hm_eq_α] at this; linarith
      rw [hm_eq_α, hβ_eq] at h1
      exact hc (by linarith)
    have hq1 : q₁ = r₂ := hq1_dich.resolve_left h2bi_absurd
    have hq2 : q₂ = r₁ := by
      rcases hq2_dich with hq21 | hq22
      · exact hq21
      · exfalso; rw [hq1] at hmap1; rw [hq22] at hmap2
        exact htop_absurd E2 (by omega) hmap1 hmap2
    have hp1_le : p₁ ≤ p₂ := by
      change Module.finrank ℝ E1 ≤ Module.finrank ℝ E2
      rw [(Submodule.equivMapOfInjective P_K hP_K_inj E1).finrank_eq]
      rw [hq1] at hmap1
      exact Submodule.finrank_mono hmap1
    have hp2_le : p₂ ≤ p₁ := by
      change Module.finrank ℝ E2 ≤ Module.finrank ℝ E1
      rw [(Submodule.equivMapOfInjective P_K hP_K_inj E2).finrank_eq]
      rw [hq2] at hmap2
      exact Submodule.finrank_mono hmap2
    have hp_eq : p₁ = p₂ := le_antisymm hp1_le hp2_le
    have hk_eq : k = 2 * p₁ := by omega
    have hdimV_eq : Module.finrank ℝ V = 2 * p₁ + 1 := by omega
    have hp_div : (Module.finrank ℝ V - 1) / 2 = p₁ := by omega
    have hrel_β : 2 * β - α * m = c / 2 := by
      have hr2' : (α * r₁ + c / 2) / (2 * r₁ - α) = r₂ := hq1
      have hmul := (eq_div_iff h2r1).mp hr2'.symm
      rw [← hvieta_sum, ← hvieta_prod]; linarith
    have hrel_α : α = (1 - (p₁ : ℝ)) * m := by
      rw [← hp_eq] at hm_mult
      have hsum' : (p₁ : ℝ) * r₁ + (p₁ : ℝ) * r₂ = (p₁ : ℝ) * m := by
        rw [← mul_add, hvieta_sum]
      linarith
    have hm_sq_eq : ((p₁ : ℝ) - 1) * (2 * (p₁ : ℝ) - 1) * m ^ 2 + 2 * c = 0 := by
      have hβ2 : 2 * β = (1 - (p₁ : ℝ)) * m ^ 2 + c / 2 := by rw [hrel_α] at hrel_β; linarith
      have h1_scaled : 2 * α ^ 2 - 2 * m * α + 2 * β + 3 * c / 2 = 0 := by linarith [h1]
      rw [hrel_α, hβ2] at h1_scaled; linarith
    have hp_ge2 : 2 ≤ p₁ := by
      by_contra hlt
      have hp_eq1 : p₁ = 1 := by omega
      rw [hp_eq1] at hm_sq_eq; simp at hm_sq_eq; exact hc (by linarith)
    refine ⟨hp_div ▸ hp_ge2, hp_div ▸ hdimV_eq, hp_div ▸ hm_sq_eq, hp_div ▸ hrel_α, hrel_β, ?_⟩
    rcases lt_or_gt_of_ne hr12 with hlt | hgt
    · exact ⟨r₁, r₂, hlt, hvieta_sum, hvieta_prod, h2r1, h2r2⟩
    · exact ⟨r₂, r₁, hgt, by rw [add_comm, hvieta_sum], by rw [mul_comm, hvieta_prod], h2r2, h2r1⟩

private lemma eigenspace_decompose_of_roots {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} {ξ : V} {c m β lam1 lam2 : ℝ}
    (hquad : ∀ X : V, A (A X) - m • A X + β • X + (3 * c / 4 * inner ℝ X ξ) • ξ = 0)
    (hsum : lam1 + lam2 = m) (hprod : lam1 * lam2 = β) (hne : lam1 ≠ lam2) :
    ∀ u : V, inner ℝ u ξ = 0 →
      ∃ u1 ∈ Module.End.eigenspace A.toLinearMap lam1,
      ∃ u2 ∈ Module.End.eigenspace A.toLinearMap lam2, u = u1 + u2 := by
  intro u hu
  have hne' : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hq : A (A u) - m • A u + β • u = 0 := by
    have h := hquad u
    rw [hu, mul_zero, zero_smul, add_zero] at h
    exact h
  have hAA : A (A u) = (lam1 + lam2) • A u - (lam1 * lam2) • u := by
    have hsub := eq_add_of_sub_eq (eq_neg_of_add_eq_zero_left hq)
    rw [hsub, ← hsum, ← hprod]
    simp only [add_smul, mul_smul]; module
  let u1 := (lam2 - lam1)⁻¹ • (lam2 • u - A u)
  let u2 := (lam2 - lam1)⁻¹ • (A u - lam1 • u)
  refine ⟨u1, ?_, u2, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    change A u1 = lam1 • u1
    dsimp only [u1]
    rw [map_smul, map_sub, map_smul, smul_comm lam1 (lam2 - lam1)⁻¹]
    congr 1
    rw [← sub_eq_zero, hAA]
    simp only [add_smul, mul_smul]; module
  · rw [Module.End.mem_eigenspace_iff]
    change A u2 = lam2 • u2
    dsimp only [u2]
    rw [map_smul, map_sub, map_smul, smul_comm lam2 (lam2 - lam1)⁻¹]
    congr 1
    rw [← sub_eq_zero, hAA]
    simp only [add_smul, mul_smul]; module
  · dsimp only [u1, u2]
    rw [← smul_add]
    have hsub : (lam2 • u - A u) + (A u - lam1 • u) = (lam2 - lam1) • u := by
      rw [sub_smul]; module
    rw [hsub, smul_smul, inv_mul_cancel₀ hne', one_smul]

/-- Every `ξ^⊥`-eigenvector of `A` corresponding to a root of `r² - m r + β = 0` is orthogonal
to `ξ`. -/
theorem einsteinHypersurface_eigenspace_orth_reeb {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} {ξ : V} {c m β α r : ℝ}
    (hc : c ≠ 0) (hA : A.toLinearMap.IsSymmetric) (hAξ : A ξ = α • ξ)
    (h1 : α ^ 2 - m * α + β + 3 * c / 4 = 0) (hr : r ^ 2 - m * r + β = 0)
    {u : V} (hu : u ∈ Module.End.eigenspace A.toLinearMap r) :
    inner ℝ u ξ = 0 := by
  have hne : α ≠ r := fun heq ↦ hc (by rw [heq] at h1; linarith)
  have hsymm : inner ℝ (A u) ξ = inner ℝ u (A ξ) := hA u ξ
  have hu' : A u = r • u := Module.End.mem_eigenspace_iff.mp hu
  rw [hu', hAξ, real_inner_smul_left, real_inner_smul_right] at hsymm
  exact (mul_eq_zero.mp (by linarith : (α - r) * inner ℝ u ξ = 0)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Injectivity of `shiftedReflection A ξ lam1 lam2 α` and identification of its negative
spectral subspace with `Module.End.eigenspace A.toLinearMap lam1`. -/
theorem einsteinHypersurface_shiftedReflection_spectral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} {ξ : V} {c m β α lam1 lam2 : ℝ}
    (hc : c ≠ 0) (hA : A.toLinearMap.IsSymmetric) (hξ : ‖ξ‖ = 1) (hAξ : A ξ = α • ξ)
    (h1 : α ^ 2 - m * α + β + 3 * c / 4 = 0)
    (hquad : ∀ X : V, A (A X) - m • A X + β • X + (3 * c / 4 * inner ℝ X ξ) • ξ = 0)
    (hsum : lam1 + lam2 = m) (hprod : lam1 * lam2 = β) (hlt : lam1 < lam2) :
    Function.Injective (shiftedReflection A ξ lam1 lam2 α) ∧
      Module.End.pointSpectralSubspace (shiftedReflection A ξ lam1 lam2 α).toLinearMap
        (Set.Iio 0) = Module.End.eigenspace A.toLinearMap lam1 := by
  let T := shiftedReflection A ξ lam1 lam2 α
  let δ := (lam2 - lam1) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hr1 : lam1 ^ 2 - m * lam1 + β = 0 := by rw [← hsum, ← hprod]; ring
  have hr2 : lam2 ^ 2 - m * lam2 + β = 0 := by rw [← hsum, ← hprod]; ring
  have hT_neg {u : V} (hu : u ∈ Module.End.eigenspace A.toLinearMap lam1) :
      T u = (-δ) • u := by
    have huξ : inner ℝ u ξ = 0 := einsteinHypersurface_eigenspace_orth_reeb hc hA hAξ h1 hr1 hu
    have hu' : A u = lam1 • u := Module.End.mem_eigenspace_iff.mp hu
    rw [show T = shiftedReflection A ξ lam1 lam2 α from rfl, shiftedReflection_apply,
      hu', huξ, mul_zero, zero_smul, add_zero, ← sub_smul]
    congr 1; dsimp only [δ]; ring
  have hT_pos {u : V} (hu : u ∈ Module.End.eigenspace A.toLinearMap lam2) :
      T u = δ • u := by
    have huξ : inner ℝ u ξ = 0 := einsteinHypersurface_eigenspace_orth_reeb hc hA hAξ h1 hr2 hu
    have hu' : A u = lam2 • u := Module.End.mem_eigenspace_iff.mp hu
    rw [show T = shiftedReflection A ξ lam1 lam2 α from rfl, shiftedReflection_apply,
      hu', huξ, mul_zero, zero_smul, add_zero, ← sub_smul]
    congr 1; dsimp only [δ]; ring
  have hT_ξ : T ξ = δ • ξ := by
    rw [show T = shiftedReflection A ξ lam1 lam2 α from rfl, shiftedReflection_apply, hAξ,
      real_inner_self_eq_norm_sq, hξ, one_pow, mul_one, ← sub_smul, ← add_smul]
    congr 1; dsimp only [δ]; ring
  have hdecomp (u : V) :
      ∃ u1 ∈ Module.End.eigenspace A.toLinearMap lam1,
      ∃ u2 ∈ Module.End.eigenspace A.toLinearMap lam2, u = u1 + (u2 + inner ℝ u ξ • ξ) := by
    have hu0 : inner ℝ (u - inner ℝ u ξ • ξ) ξ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one,
        sub_self]
    obtain ⟨u1, hu1, u2, hu2, hsum_u⟩ :=
      eigenspace_decompose_of_roots hquad hsum hprod hlt.ne (u - inner ℝ u ξ • ξ) hu0
    refine ⟨u1, hu1, u2, hu2, ?_⟩
    have hadd := eq_add_of_sub_eq hsum_u
    nth_rw 1 [hadd]
    exact add_assoc u1 u2 (inner ℝ u ξ • ξ)
  have hT_sq (u : V) : T (T u) = (δ ^ 2) • u := by
    obtain ⟨u1, hu1, u2, hu2, hu_eq⟩ := hdecomp u
    rw [hu_eq]
    simp only [map_add, map_smul, hT_neg hu1, hT_pos hu2, hT_ξ, smul_smul]
    have hneg2 : (-δ) * (-δ) = δ ^ 2 := by ring
    have hpos2 : δ * δ = δ ^ 2 := by ring
    rw [hneg2, hpos2]; module
  refine ⟨fun u v huv ↦ ?_, le_antisymm ?_ ?_⟩
  · rw [← sub_eq_zero]
    have h0 : T (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h2 : (δ ^ 2) • (u - v) = 0 := by rw [← hT_sq (u - v), h0, map_zero]
    exact (smul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hδ_pos.ne')
  · intro w hw
    obtain ⟨w1, hw1, w2, hw2, hw_eq⟩ := hdecomp w
    have hw_sub : w - w1 = w2 + inner ℝ w ξ • ξ := by
      nth_rw 1 [hw_eq]
      rw [add_sub_cancel_left]
    have hw1_sub : w1 ∈ Module.End.pointSpectralSubspace T.toLinearMap (Set.Iio 0) :=
      Module.End.eigenspace_le_pointSpectralSubspace (Set.mem_Iio.mpr (neg_lt_zero.mpr hδ_pos))
        (Module.End.mem_eigenspace_iff.mpr (hT_neg hw1))
    have hw_sub_mem : w - w1 ∈ Module.End.pointSpectralSubspace T.toLinearMap (Set.Iio 0) :=
      (Module.End.pointSpectralSubspace T.toLinearMap (Set.Iio 0)).sub_mem hw hw1_sub
    have htail_eig : w2 + inner ℝ w ξ • ξ ∈ Module.End.eigenspace T.toLinearMap δ := by
      rw [Module.End.mem_eigenspace_iff]
      change T (w2 + inner ℝ w ξ • ξ) = δ • (w2 + inner ℝ w ξ • ξ)
      rw [map_add, map_smul, hT_pos hw2, hT_ξ, smul_add, smul_comm]
    have htail_pos : w - w1 ∈ Module.End.pointSpectralSubspace T.toLinearMap (Set.Ioi 0) := by
      rw [hw_sub]
      exact Module.End.eigenspace_le_pointSpectralSubspace (Set.mem_Ioi.mpr hδ_pos) htail_eig
    have hdisj : Disjoint (Module.End.pointSpectralSubspace T.toLinearMap (Set.Iio 0))
        (Module.End.pointSpectralSubspace T.toLinearMap (Set.Ioi 0)) :=
      Module.End.disjoint_pointSpectralSubspace
        (Set.disjoint_left.mpr fun r hr1 hr2 ↦ absurd (lt_trans hr1 hr2) (lt_irrefl r))
    exact (sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ hw_sub_mem htail_pos)) ▸ hw1
  · intro w hw
    exact Module.End.eigenspace_le_pointSpectralSubspace (Set.mem_Iio.mpr (neg_lt_zero.mpr hδ_pos))
      (Module.End.mem_eigenspace_iff.mpr (hT_neg hw))

/-- Conjugation of `A`-eigenspaces by `P`: `P(E_{r₁}) ⊆ E_{r₂}`. -/
theorem einsteinHypersurface_P_maps_eigenspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A P : V →L[ℝ] V} {ξ : V} {c m β α r₁ r₂ : ℝ}
    (hc : c ≠ 0) (hA : A.toLinearMap.IsSymmetric) (hAξ : A ξ = α • ξ)
    (h1 : α ^ 2 - m * α + β + 3 * c / 4 = 0)
    (hsum : r₁ + r₂ = m) (hprod : r₁ * r₂ = β) (hrel : 2 * β - α * m = c / 2)
    (h2r1 : 2 * r₁ - α ≠ 0)
    (hCod : ∀ u : V, inner ℝ u ξ = 0 →
      2 • A (P (A u)) - α • (A (P u) + P (A u)) = (c / 2) • P u)
    {u : V} (hu : u ∈ Module.End.eigenspace A.toLinearMap r₁) :
    P u ∈ Module.End.eigenspace A.toLinearMap r₂ := by
  have hr1 : r₁ ^ 2 - m * r₁ + β = 0 := by rw [← hsum, ← hprod]; ring
  have huξ : inner ℝ u ξ = 0 := einsteinHypersurface_eigenspace_orth_reeb hc hA hAξ h1 hr1 hu
  have hc_u := hCod u huξ
  have hu' : A u = r₁ • u := Module.End.mem_eigenspace_iff.mp hu
  rw [hu', P.map_smul, A.map_smul] at hc_u
  have hstep : (2 * r₁ - α) • A (P u) = (α * r₁ + c / 2) • P u := by
    have hadd := congrArg (· + (α * r₁) • P u) hc_u
    have hlhs : (2 • r₁ • A (P u) - α • (A (P u) + r₁ • P u)) + (α * r₁) • P u =
        (2 * r₁ - α) • A (P u) := by
      simp only [smul_add, smul_smul]; module
    have hrhs : (c / 2) • P u + (α * r₁) • P u = (α * r₁ + c / 2) • P u := by
      rw [← add_smul, add_comm]
    rw [hlhs, hrhs] at hadd; exact hadd
  have hfac : α * r₁ + c / 2 = r₂ * (2 * r₁ - α) := by rw [← hsum, ← hprod] at hrel; linarith
  rw [hfac, mul_comm r₂, ← smul_smul] at hstep
  rw [Module.End.mem_eigenspace_iff]
  exact smul_right_injective V h2r1 hstep

/-- Dimension of the `lam1`-eigenspace equals `p` when `dim V = 2p + 1`. -/
theorem einsteinHypersurface_eigenspace_finrank_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A P : V →L[ℝ] V} {ξ : V} {c m β α lam1 lam2 : ℝ} {p : ℕ}
    (hc : c ≠ 0) (hA : A.toLinearMap.IsSymmetric) (hξ : ‖ξ‖ = 1) (hAξ : A ξ = α • ξ)
    (hP2 : ∀ u : V, P (P u) = -u + inner ℝ u ξ • ξ)
    (h1 : α ^ 2 - m * α + β + 3 * c / 4 = 0)
    (hquad : ∀ X : V, A (A X) - m • A X + β • X + (3 * c / 4 * inner ℝ X ξ) • ξ = 0)
    (hdimV : Module.finrank ℝ V = 2 * p + 1)
    (hsum : lam1 + lam2 = m) (hprod : lam1 * lam2 = β) (hlt : lam1 < lam2)
    (hrel : 2 * β - α * m = c / 2) (h2r1 : 2 * lam1 - α ≠ 0) (h2r2 : 2 * lam2 - α ≠ 0)
    (hCod : ∀ u : V, inner ℝ u ξ = 0 →
      2 • A (P (A u)) - α • (A (P u) + P (A u)) = (c / 2) • P u) :
    Module.finrank ℝ (Module.End.eigenspace A.toLinearMap lam1) = p := by
  let E1 := Module.End.eigenspace A.toLinearMap lam1
  let E2 := Module.End.eigenspace A.toLinearMap lam2
  let Sξ := Submodule.span ℝ {ξ}
  have hr1 : lam1 ^ 2 - m * lam1 + β = 0 := by rw [← hsum, ← hprod]; ring
  have hr2 : lam2 ^ 2 - m * lam2 + β = 0 := by rw [← hsum, ← hprod]; ring
  have hle_map (r₁ r₂ : ℝ) (hr1' : r₁ ^ 2 - m * r₁ + β = 0)
      (hsum' : r₁ + r₂ = m) (hprod' : r₁ * r₂ = β) (h2r' : 2 * r₁ - α ≠ 0) :
      Module.finrank ℝ (Module.End.eigenspace A.toLinearMap r₁) ≤
        Module.finrank ℝ (Module.End.eigenspace A.toLinearMap r₂) := by
    let φ : Module.End.eigenspace A.toLinearMap r₁ →ₗ[ℝ]
        Module.End.eigenspace A.toLinearMap r₂ :=
      { toFun := fun u ↦ ⟨P u.1, einsteinHypersurface_P_maps_eigenspace hc hA hAξ h1 hsum' hprod'
          hrel h2r' hCod u.2⟩
        map_add' := fun u v ↦ Subtype.ext (P.map_add u.1 v.1)
        map_smul' := fun r u ↦ Subtype.ext (P.map_smul r u.1) }
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun u v huv ↦
      Subtype.ext <| sub_eq_zero.mp ?_
    have h0 : P (u.1 - v.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val huv
    have hP2u := hP2 (u.1 - v.1)
    rw [h0, map_zero, einsteinHypersurface_eigenspace_orth_reeb hc hA hAξ h1 hr1'
      ((Module.End.eigenspace A.toLinearMap r₁).sub_mem u.2 v.2), zero_smul, add_zero] at hP2u
    exact neg_eq_zero.mp hP2u.symm
  have hle1 : Module.finrank ℝ E1 ≤ Module.finrank ℝ E2 :=
    hle_map lam1 lam2 hr1 hsum hprod h2r1
  have hle2 : Module.finrank ℝ E2 ≤ Module.finrank ℝ E1 :=
    hle_map lam2 lam1 hr2 (by linarith) (by linarith) h2r2
  have hE12_disj : Disjoint E1 E2 :=
    (hA.orthogonalFamily_eigenspaces.isOrtho (RCLike.ofReal_injective.ne hlt.ne)).disjoint
  have hS_orth (r : ℝ) (hr : r ^ 2 - m * r + β = 0) :
      Module.End.eigenspace A.toLinearMap r ≤ Sξᗮ := by
    intro u hu; rw [Submodule.mem_orthogonal]; rintro v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨s, rfl⟩
    rw [real_inner_smul_left, real_inner_comm u ξ,
      einsteinHypersurface_eigenspace_orth_reeb hc hA hAξ h1 hr hu, mul_zero]
  have hS_disj : Disjoint (E1 ⊔ E2) Sξ := by
    rw [Submodule.disjoint_def]; intro x hx1 hx2
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (sup_le (hS_orth lam1 hr1) (hS_orth lam2 hr2) hx1) x hx2)
  have htop : (E1 ⊔ E2) ⊔ Sξ = ⊤ := by
    rw [eq_top_iff]; intro u _
    have hu0 : inner ℝ (u - inner ℝ u ξ • ξ) ξ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one,
        sub_self]
    obtain ⟨u1, hu1, u2, hu2, hu_eq⟩ :=
      eigenspace_decompose_of_roots hquad hsum hprod hlt.ne (u - inner ℝ u ξ • ξ) hu0
    have hdecomp_u : u = (u1 + u2) + inner ℝ u ξ • ξ := by rw [← eq_add_of_sub_eq hu_eq]
    rw [hdecomp_u]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hu1 hu2)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ))
  have hdim12 : Module.finrank ℝ ↥(E1 ⊔ E2) = Module.finrank ℝ E1 + Module.finrank ℝ E2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq E1 E2
    rw [hE12_disj.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hdimS : Module.finrank ℝ Sξ = 1 :=
    finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hξ]; norm_num))
  have hdim_all := Submodule.finrank_sup_add_finrank_inf_eq (E1 ⊔ E2) Sξ
  rw [htop, hS_disj.eq_bot, finrank_top, finrank_bot, add_zero, hdim12, hdimS, hdimV] at hdim_all
  change Module.finrank ℝ E1 = p
  omega

/-- Any vector orthogonal to `ξ` and to `E_{μ₂}` lies in `E_{μ₁}`. -/
theorem einsteinHypersurface_mem_eigenspace_of_orth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →L[ℝ] V} {ξ : V} {c m β μ₁ μ₂ : ℝ}
    (hA : A.toLinearMap.IsSymmetric)
    (hquad : ∀ X : V, A (A X) - m • A X + β • X + (3 * c / 4 * inner ℝ X ξ) • ξ = 0)
    (hsum : μ₁ + μ₂ = m) (hprod : μ₁ * μ₂ = β) (hne : μ₁ ≠ μ₂)
    {v : V} (hvξ : inner ℝ v ξ = 0)
    (hv2 : ∀ w ∈ Module.End.eigenspace A.toLinearMap μ₂, inner ℝ v w = 0) :
    v ∈ Module.End.eigenspace A.toLinearMap μ₁ := by
  obtain ⟨v1, hv1, v2, hv2_mem, hv_eq⟩ :=
    eigenspace_decompose_of_roots hquad hsum hprod hne v hvξ
  have hv12 : inner ℝ v1 v2 = 0 := by
    have hsymm := hA v1 v2
    have h1' : A v1 = μ₁ • v1 := Module.End.mem_eigenspace_iff.mp hv1
    have h2' : A v2 = μ₂ • v2 := Module.End.mem_eigenspace_iff.mp hv2_mem
    change inner ℝ (A v1) v2 = inner ℝ v1 (A v2) at hsymm
    rw [h1', h2', real_inner_smul_left, real_inner_smul_right] at hsymm
    exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hne)
  have hzero : inner ℝ v2 v2 = 0 := by
    have h := hv2 v2 hv2_mem
    rw [hv_eq, inner_add_left, hv12, zero_add] at h; exact h
  have hv2_zero : v2 = 0 := inner_self_eq_zero.mp hzero
  rw [hv_eq, hv2_zero, add_zero]; exact hv1

end PaperLib.KahlerSubmanifold
