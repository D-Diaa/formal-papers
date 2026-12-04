/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Hilbert-Space Harmonic Representatives, Weak Compactness, and Weighted $L^2$ Limits

Functional-analytic and measure-theoretic foundations for Hilbert-space Dolbeault and $L^2$ Hodge
theory, formalizing
(`\label{subsec:geom-hodge-hilbert-dolbeault}`):

1. **Hilbert-space Hodge harmonic representatives (`harmonicRep`)**: orthogonal projection onto the
   orthogonal complement of a closed coboundary subspace $B \subseteq H$, Pythagorean norm
   decomposition, minimal-norm property within a cohomology class $\beta + B$, uniqueness of
   harmonic representatives, and invariance of continuous cohomology quotient maps
   $T : H \to_L Q$ on kernels.
2. **Weak sequential compactness in arbitrary complex Hilbert spaces (`TendstoWeak`)**: sequential
   weak convergence, uniqueness, linearity, weak lower semicontinuity of the norm and squared norm,
   Eberlein–Šmulian weak sequential compactness (`exists_tendstoWeak_subseq`, without separability),
   weak continuity of continuous linear maps (and norm convergence into finite-dimensional targets),
   and distributional $\bar{\partial}$-closedness under weak limits.
3. **Weighted $L^2$ dominated and monotone convergence**: small-parameter limit
   $\lim_{\rho \to 0^+} \int e^{-\rho \psi} f\,d\mu = \int f\,d\mu$ for nonpositive measurable
   weights $\psi \le 0$, factor-$2$ parameter selection, and monotone weight supremum identities.
4. **Nontrivial witnesses**: strict norm decrease of `harmonicRep` on $\mathbb{C}^2$ and the
   canonical orthonormal basis in $\ell^2(\mathbb{N}, \mathbb{C})$ converging weakly to $0$ while
   maintaining unit norm.

## Main declarations

- `TauCeti.harmonicRep`, `TauCeti.harmonicRep_def`,
  `TauCeti.harmonicRep_eq_starProjection_orthogonal`, `TauCeti.harmonicRep_mem_orthogonal`,
  `TauCeti.sub_harmonicRep_mem`, `TauCeti.harmonicRep_sub_mem`,
  `TauCeti.norm_sq_harmonicRep_add_norm_sq_starProjection`, `TauCeti.norm_harmonicRep_le`,
  `TauCeti.norm_sq_harmonicRep_le`, `TauCeti.harmonicRep_eq_of_sub_mem`,
  `TauCeti.norm_harmonicRep_le_of_sub_mem`,
  `TauCeti.eq_harmonicRep_iff_sub_mem_and_mem_orthogonal`,
  `TauCeti.eq_harmonicRep_of_sub_mem_of_mem_orthogonal`, `TauCeti.isClosed_ker_clm`,
  `TauCeti.map_harmonicRep_ker`.
- `TauCeti.TendstoWeak`, `TauCeti.tendstoWeak_def`, `TauCeti.tendstoWeak_iff`,
  `TauCeti.tendstoWeak_of_tendsto_norm`, `TauCeti.TendstoWeak.unique`,
  `TauCeti.TendstoWeak.add`, `TauCeti.TendstoWeak.smul`, `TauCeti.TendstoWeak.comp_strictMono`,
  `TauCeti.norm_le_of_tendstoWeak`, `TauCeti.norm_sq_le_of_tendstoWeak`,
  `TauCeti.exists_tendstoWeak_subseq`, `TauCeti.tendsto_strongDual_comp_of_tendstoWeak`,
  `TauCeti.map_eq_of_tendstoWeak`, `TauCeti.tendsto_of_tendstoWeak_finiteDimensional`,
  `TauCeti.inner_eq_zero_of_tendstoWeak_of_tendsto_zero`,
  `TauCeti.weak_dbar_eq_zero_of_norm_le_tendsto_zero`,
  `TauCeti.weak_dbar_eq_zero_of_tendsto_norm_zero`.
- `TauCeti.tendsto_lintegral_exp_neg_mul_zero`,
  `TauCeti.exists_rho_lintegral_exp_neg_mul_le_two_mul`,
  `TauCeti.lintegral_monotone_weight_le`, `TauCeti.iSup_lintegral_weight_eq`.
- `TauCeti.exists_nontrivial_harmonicRep_witness`, `TauCeti.exists_nontrivial_tendstoWeak_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Part 1: Hilbert-Space Hodge Harmonic Representatives -/

section HarmonicRep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The harmonic representative of a vector `β` modulo a closed subspace `B` admitting an
orthogonal projection, defined by subtracting the orthogonal projection onto `B`. -/
def harmonicRep (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) : H :=
  β - B.starProjection β

/-- Definitional unfolding of `harmonicRep`. -/
theorem harmonicRep_def (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    harmonicRep B β = β - B.starProjection β := by
  rfl

/-- The harmonic representative modulo `B` equals the orthogonal projection onto `Bᗮ`. -/
theorem harmonicRep_eq_starProjection_orthogonal (B : Submodule ℂ H)
    [B.HasOrthogonalProjection] (β : H) :
    harmonicRep B β = Bᗮ.starProjection β :=
  (Submodule.starProjection_orthogonal_val (K := B) β).symm

/-- The harmonic representative of `0` is `0`. -/
theorem harmonicRep_zero (B : Submodule ℂ H) [B.HasOrthogonalProjection] :
    harmonicRep B (0 : H) = 0 := by
  simp [harmonicRep_def]

@[simp]
theorem harmonicRep_add (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β₁ β₂ : H) :
    harmonicRep B (β₁ + β₂) = harmonicRep B β₁ + harmonicRep B β₂ := by
  simp [harmonicRep_def, map_add, sub_add_sub_comm]

@[simp]
theorem harmonicRep_sub (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β₁ β₂ : H) :
    harmonicRep B (β₁ - β₂) = harmonicRep B β₁ - harmonicRep B β₂ := by
  simp [harmonicRep_def, map_sub, sub_sub_sub_comm]

@[simp]
theorem harmonicRep_neg (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    harmonicRep B (-β) = -harmonicRep B β := by
  rw [harmonicRep_def, harmonicRep_def, map_neg]
  abel

@[simp]
theorem harmonicRep_smul (B : Submodule ℂ H) [B.HasOrthogonalProjection] (c : ℂ) (β : H) :
    harmonicRep B (c • β) = c • harmonicRep B β := by
  simp [harmonicRep_def, map_smul, smul_sub]

@[simp]
theorem harmonicRep_of_mem {B : Submodule ℂ H} [B.HasOrthogonalProjection] {β : H}
    (hβ : β ∈ B) : harmonicRep B β = 0 := by
  rw [harmonicRep_def, Submodule.starProjection_eq_self_iff.mpr hβ, sub_self]

@[simp]
theorem harmonicRep_of_mem_orthogonal {B : Submodule ℂ H} [B.HasOrthogonalProjection] {β : H}
    (hβ : β ∈ Bᗮ) : harmonicRep B β = β := by
  rw [harmonicRep_eq_starProjection_orthogonal, Submodule.starProjection_eq_self_iff.mpr hβ]

/-- Every harmonic representative lies in the orthogonal complement `Bᗮ`. -/
theorem harmonicRep_mem_orthogonal (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    harmonicRep B β ∈ Bᗮ :=
  Submodule.sub_starProjection_mem_orthogonal (K := B) β

@[simp]
theorem harmonicRep_idempotent (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    harmonicRep B (harmonicRep B β) = harmonicRep B β :=
  harmonicRep_of_mem_orthogonal (harmonicRep_mem_orthogonal B β)

/-- A vector differs from its harmonic representative by an element of `B`. -/
theorem sub_harmonicRep_mem (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    β - harmonicRep B β ∈ B := by
  rw [harmonicRep_def, sub_sub_cancel]
  exact B.starProjection_apply_mem β

/-- The harmonic representative differs from `β` by an element of `B`. -/
theorem harmonicRep_sub_mem (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    harmonicRep B β - β ∈ B := by
  have h : harmonicRep B β - β = -(β - harmonicRep B β) := by abel
  rw [h]
  exact B.neg_mem (sub_harmonicRep_mem B β)

/-- Pythagorean decomposition of `‖β‖ ^ 2` into its harmonic and coboundary components. -/
theorem norm_sq_harmonicRep_add_norm_sq_starProjection (B : Submodule ℂ H)
    [B.HasOrthogonalProjection] (β : H) :
    ‖harmonicRep B β‖ ^ 2 + ‖B.starProjection β‖ ^ 2 = ‖β‖ ^ 2 := by
  have horth : inner ℂ (harmonicRep B β) (B.starProjection β) = 0 :=
    Submodule.starProjection_inner_eq_zero (K := B) β (B.starProjection β)
      (B.starProjection_apply_mem β)
  have hsum : harmonicRep B β + B.starProjection β = β := by
    rw [harmonicRep_def, sub_add_cancel]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (harmonicRep B β) (B.starProjection β) horth
  simpa [hsum, sq] using hpyth.symm

/-- Taking the harmonic representative does not increase the squared norm. -/
theorem norm_sq_harmonicRep_le (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    ‖harmonicRep B β‖ ^ 2 ≤ ‖β‖ ^ 2 := by
  linarith [norm_sq_harmonicRep_add_norm_sq_starProjection B β, sq_nonneg ‖B.starProjection β‖]

/-- Taking the harmonic representative does not increase the norm. -/
theorem norm_harmonicRep_le (B : Submodule ℂ H) [B.HasOrthogonalProjection] (β : H) :
    ‖harmonicRep B β‖ ≤ ‖β‖ := by
  have h := norm_sq_harmonicRep_le B β
  nlinarith [norm_nonneg (harmonicRep B β), norm_nonneg β]

/-- Two vectors in the same cohomology class modulo `B` have the same harmonic representative. -/
theorem harmonicRep_eq_of_sub_mem {B : Submodule ℂ H} [B.HasOrthogonalProjection] {β u : H}
    (hu : u - β ∈ B) : harmonicRep B u = harmonicRep B β := by
  have h : harmonicRep B u - harmonicRep B β = 0 := by
    rw [← harmonicRep_sub, harmonicRep_of_mem hu]
  exact sub_eq_zero.mp h

/-- The harmonic representative minimizes the Hilbert-space norm across the cohomology class
`β + B`. -/
theorem norm_harmonicRep_le_of_sub_mem {B : Submodule ℂ H} [B.HasOrthogonalProjection] {β u : H}
    (hu : u - β ∈ B) : ‖harmonicRep B β‖ ≤ ‖u‖ := by
  rw [← harmonicRep_eq_of_sub_mem hu]
  exact norm_harmonicRep_le B u

/-- A vector equals `harmonicRep B β` if and only if it lies in the cohomology class `β + B`
and is orthogonal to `B`. -/
theorem eq_harmonicRep_iff_sub_mem_and_mem_orthogonal {B : Submodule ℂ H}
    [B.HasOrthogonalProjection] {β u : H} :
    u = harmonicRep B β ↔ u - β ∈ B ∧ u ∈ Bᗮ := by
  constructor
  · rintro rfl
    exact ⟨harmonicRep_sub_mem B β, harmonicRep_mem_orthogonal B β⟩
  · rintro ⟨hsub, horth⟩
    rw [← harmonicRep_of_mem_orthogonal horth, harmonicRep_eq_of_sub_mem hsub]

/-- Uniqueness of the harmonic representative in the cohomology class `β + B`. -/
theorem eq_harmonicRep_of_sub_mem_of_mem_orthogonal {B : Submodule ℂ H}
    [B.HasOrthogonalProjection] {β u : H} (hsub : u - β ∈ B) (horth : u ∈ Bᗮ) :
    u = harmonicRep B β :=
  eq_harmonicRep_iff_sub_mem_and_mem_orthogonal.mpr ⟨hsub, horth⟩

/-- The kernel of a continuous $\mathbb{C}$-linear map into a normed space is closed. -/
theorem isClosed_ker_clm {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (T : H →L[ℂ] Q) : IsClosed (LinearMap.ker T.toLinearMap : Set H) :=
  T.isClosed_ker

/-- A continuous $\mathbb{C}$-linear map `T : H →L[ℂ] Q` agrees on any vector `β` and its
harmonic representative modulo `ker T`. -/
theorem map_harmonicRep_ker [CompleteSpace H] {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] (T : H →L[ℂ] Q) (β : H) :
    let _ : CompleteSpace (LinearMap.ker T.toLinearMap) := (isClosed_ker_clm T).completeSpace_coe
    T (harmonicRep (LinearMap.ker T.toLinearMap) β) = T β := by
  let _ : CompleteSpace (LinearMap.ker T.toLinearMap) := (isClosed_ker_clm T).completeSpace_coe
  have hmem : harmonicRep (LinearMap.ker T.toLinearMap) β - β ∈ LinearMap.ker T.toLinearMap :=
    harmonicRep_sub_mem (LinearMap.ker T.toLinearMap) β
  have hzero : T (harmonicRep (LinearMap.ker T.toLinearMap) β - β) = 0 := hmem
  rwa [map_sub, sub_eq_zero] at hzero

end HarmonicRep

/-! ### Part 2: Weak Sequential Compactness in Complex Hilbert Spaces -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sequential weak convergence in a complex inner product space: `x k` converges weakly to `xLim`
if `⟪y, x k⟫_ℂ → ⟪y, xLim⟫_ℂ` for every test vector `y : H`. -/
def TendstoWeak (x : ℕ → H) (xLim : H) : Prop :=
  ∀ y : H, Tendsto (fun k ↦ inner ℂ y (x k)) atTop (𝓝 (inner ℂ y xLim))

/-- Definitional unfolding of `TendstoWeak`. -/
theorem tendstoWeak_def (x : ℕ → H) (xLim : H) :
    TendstoWeak x xLim ↔ ∀ y : H, Tendsto (fun k ↦ inner ℂ y (x k)) atTop (𝓝 (inner ℂ y xLim)) := by
  rfl

@[simp, grind =]
theorem tendstoWeak_iff (x : ℕ → H) (xLim : H) :
    TendstoWeak x xLim ↔ ∀ y : H, Tendsto (fun k ↦ inner ℂ y (x k)) atTop (𝓝 (inner ℂ y xLim)) := by
  rfl

/-- Norm convergence implies weak convergence. -/
theorem tendstoWeak_of_tendsto_norm {x : ℕ → H} {xLim : H} (hx : Tendsto x atTop (𝓝 xLim)) :
    TendstoWeak x xLim := by
  intro y
  exact ((continuous_const.inner continuous_id).continuousAt.tendsto).comp hx

/-- Weak limits in a complex inner product space are unique. -/
theorem TendstoWeak.unique {x : ℕ → H} {x₁ x₂ : H}
    (h₁ : TendstoWeak x x₁) (h₂ : TendstoWeak x x₂) : x₁ = x₂ := by
  refine ext_inner_left ℂ fun y ↦ ?_
  exact tendsto_nhds_unique (h₁ y) (h₂ y)

/-- Weak convergence is preserved under pointwise addition. -/
theorem TendstoWeak.add {x y : ℕ → H} {xLim yLim : H}
    (hx : TendstoWeak x xLim) (hy : TendstoWeak y yLim) :
    TendstoWeak (fun k ↦ x k + y k) (xLim + yLim) := by
  intro z
  simp_rw [inner_add_right]
  exact (hx z).add (hy z)

/-- Weak convergence is preserved under scalar multiplication. -/
theorem TendstoWeak.smul {x : ℕ → H} {xLim : H} (c : ℂ) (hx : TendstoWeak x xLim) :
    TendstoWeak (fun k ↦ c • x k) (c • xLim) := by
  intro z
  simp_rw [inner_smul_right]
  exact (hx z).const_mul c

/-- Weak convergence passes to every strictly increasing subsequence. -/
theorem TendstoWeak.comp_strictMono {x : ℕ → H} {xLim : H}
    (hx : TendstoWeak x xLim) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoWeak (x ∘ φ) xLim := by
  intro z
  exact (hx z).comp hφ.tendsto_atTop

/-- Weak lower semicontinuity of the norm: if `x k ⇀ xLim` and `‖x k‖ ≤ C` for all `k` with
`0 ≤ C`, then `‖xLim‖ ≤ C`. -/
theorem norm_le_of_tendstoWeak {x : ℕ → H} {xLim : H} (hx : TendstoWeak x xLim)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ k : ℕ, ‖x k‖ ≤ C) : ‖xLim‖ ≤ C := by
  have hlim : Tendsto (fun k ↦ ‖inner ℂ xLim (x k)‖) atTop (𝓝 (‖xLim‖ ^ 2)) := by
    simpa [inner_self_eq_norm_sq_to_K, norm_pow] using (hx xLim).norm
  have hle : ∀ k : ℕ, ‖inner ℂ xLim (x k)‖ ≤ ‖xLim‖ * C := fun k ↦
    (norm_inner_le_norm xLim (x k)).trans (mul_le_mul_of_nonneg_left (hbdd k) (norm_nonneg xLim))
  have hsq : ‖xLim‖ ^ 2 ≤ ‖xLim‖ * C := le_of_tendsto hlim (Eventually.of_forall hle)
  by_cases h0 : ‖xLim‖ = 0
  · linarith
  · have hpos : 0 < ‖xLim‖ := lt_of_le_of_ne (norm_nonneg xLim) (Ne.symm h0)
    nlinarith

/-- Weak lower semicontinuity of the squared norm: if `x k ⇀ xLim` and `‖x k‖ ^ 2 ≤ M` for all `k`
with `0 ≤ M`, then `‖xLim‖ ^ 2 ≤ M`. -/
theorem norm_sq_le_of_tendstoWeak {x : ℕ → H} {xLim : H} (hx : TendstoWeak x xLim)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ k : ℕ, ‖x k‖ ^ 2 ≤ M) : ‖xLim‖ ^ 2 ≤ M := by
  have hle : ∀ k : ℕ, ‖x k‖ ≤ Real.sqrt M := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (x k))]
    exact Real.sqrt_le_sqrt (hbdd k)
  have hnorm : ‖xLim‖ ≤ Real.sqrt M := norm_le_of_tendstoWeak hx (Real.sqrt_nonneg M) hle
  calc
    ‖xLim‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := by nlinarith [norm_nonneg xLim, Real.sqrt_nonneg M]
    _ = M := Real.sq_sqrt hM

/-- Diagonal extraction for a countable family of scalar sequences admitting convergent
subsequences from any index subsequence. -/
private lemma exists_diag_convergent_subseq (f : ℕ → ℕ → ℂ)
    (hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ),
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ c : ℂ, Tendsto (fun k ↦ f m (ψ (ρ k))) atTop (𝓝 c)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, ∃ c : ℂ, Tendsto (fun k ↦ f m (φ k)) atTop (𝓝 c) := by
  classical
  let stepRec : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec
      ⟨(hstep 0 id).choose, (hstep 0 id).choose_spec.1⟩
      (fun m prev ↦
        ⟨prev.1 ∘ (hstep (m + 1) prev.1).choose,
          prev.2.comp (hstep (m + 1) prev.1).choose_spec.1⟩)
  have hconv : ∀ m : ℕ, ∃ c : ℂ, Tendsto (fun k ↦ f m ((stepRec m).1 k)) atTop (𝓝 c) := by
    intro m
    cases m with
    | zero => exact (hstep 0 id).choose_spec.2
    | succ m => exact (hstep (m + 1) (stepRec m).1).choose_spec.2
  have hfactor : ∀ (m d : ℕ),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (stepRec (m + d)).1 = (stepRec m).1 ∘ τ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      rcases ih with ⟨τ, hτ, heq⟩
      let ρ := (hstep (m + d + 1) (stepRec (m + d)).1).choose
      have hρ : StrictMono ρ := (hstep (m + d + 1) (stepRec (m + d)).1).choose_spec.1
      refine ⟨τ ∘ ρ, hτ.comp hρ, ?_⟩
      change (stepRec (m + d)).1 ∘ ρ = (stepRec m).1 ∘ (τ ∘ ρ)
      rw [heq]
      rfl
  let φ : ℕ → ℕ := fun k ↦ (stepRec k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let ρ := (hstep (k + 1) (stepRec k).1).choose
    have hρ : StrictMono ρ := (hstep (k + 1) (stepRec k).1).choose_spec.1
    have hlt : k < ρ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hρ.id_le (k + 1))
    exact (stepRec k).2 hlt
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  rcases hconv m with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [← tendsto_add_atTop_iff_nat m]
  let θ : ℕ → ℕ := fun d ↦ (hfactor m d).choose (d + m)
  have hθ_ge : ∀ d : ℕ, d ≤ θ d := fun d ↦ by
    have hmono : StrictMono (hfactor m d).choose := (hfactor m d).choose_spec.1
    exact le_trans (Nat.le_add_right d m) (hmono.id_le (d + m))
  have hθ_top : Tendsto θ atTop atTop := tendsto_atTop_mono hθ_ge tendsto_id
  have hfun : (fun d ↦ f m (φ (d + m))) = fun d ↦ f m ((stepRec m).1 (θ d)) := by
    funext d
    have hspec := (hfactor m d).choose_spec.2
    have hcomm : d + m = m + d := Nat.add_comm d m
    change f m ((stepRec (d + m)).1 (d + m)) = f m ((stepRec m).1 ((hfactor m d).choose (d + m)))
    rw [hcomm]
    exact congrArg (fun g ↦ f m (g (m + d))) hspec
  rw [hfun]
  exact hc.comp hθ_top

/-- The submodule of vectors `y` for which `k ↦ ⟪y, x (φ k)⟫_ℂ` converges in `ℂ` is closed when
`x` is uniformly norm-bounded. -/
private lemma isClosed_convergent_inner_submodule {x : ℕ → H} {φ : ℕ → ℕ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hbdd : ∀ k : ℕ, ‖x k‖ ≤ C₀) :
    let L : Submodule ℂ H :=
      { carrier := {y : H | ∃ c : ℂ, Tendsto (fun k ↦ inner ℂ y (x (φ k))) atTop (𝓝 c)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro y₁ y₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ + c₂, ?_⟩
          simp_rw [inner_add_left]
          exact h₁.add h₂
        smul_mem' := by
          rintro a y ⟨c, hc⟩
          refine ⟨starRingEnd ℂ a * c, ?_⟩
          simp_rw [inner_smul_left]
          exact hc.const_mul (starRingEnd ℂ a) }
    IsClosed (L : Set H) := by
  intro L
  rw [← closure_subset_iff_isClosed]
  intro y hy
  suffices hC : CauchySeq (fun k ↦ inner ℂ y (x (φ k))) from
    cauchySeq_tendsto_of_complete hC
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hpos : 0 < ε / (3 * (C₀ + 1)) := by positivity
  rcases Metric.mem_closure_iff.mp hy (ε / (3 * (C₀ + 1))) hpos with ⟨z, hzL, hyz⟩
  rcases hzL with ⟨cz, hcz⟩
  rcases Metric.cauchySeq_iff.mp hcz.cauchySeq (ε / 3) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hyz_norm : ‖y - z‖ < ε / (3 * (C₀ + 1)) := by simpa [dist_eq_norm] using hyz
  have h1 : ‖inner ℂ (y - z) (x (φ m))‖ ≤ ‖y - z‖ * C₀ :=
    (norm_inner_le_norm (y - z) (x (φ m))).trans
      (mul_le_mul_of_nonneg_left (hbdd (φ m)) (norm_nonneg (y - z)))
  have h2 : ‖inner ℂ (y - z) (x (φ n))‖ ≤ ‖y - z‖ * C₀ :=
    (norm_inner_le_norm (y - z) (x (φ n))).trans
      (mul_le_mul_of_nonneg_left (hbdd (φ n)) (norm_nonneg (y - z)))
  have h3 : ‖inner ℂ z (x (φ m)) - inner ℂ z (x (φ n))‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN m hm n hn
  have hbound : ‖y - z‖ * C₀ < ε / 3 := by
    have hstep1 : ‖y - z‖ * C₀ ≤ ‖y - z‖ * (C₀ + 1) := by nlinarith [norm_nonneg (y - z)]
    have hstep2 : ‖y - z‖ * (C₀ + 1) < (ε / (3 * (C₀ + 1))) * (C₀ + 1) :=
      mul_lt_mul_of_pos_right hyz_norm (by positivity)
    have hstep3 : (ε / (3 * (C₀ + 1))) * (C₀ + 1) = ε / 3 := by
      field_simp
    linarith
  have hdecomp :
      inner ℂ y (x (φ m)) - inner ℂ y (x (φ n)) =
        inner ℂ (y - z) (x (φ m)) + (inner ℂ z (x (φ m)) - inner ℂ z (x (φ n))) -
          inner ℂ (y - z) (x (φ n)) := by
    simp only [inner_sub_left]
    ring
  rw [dist_eq_norm, hdecomp]
  calc
    ‖inner ℂ (y - z) (x (φ m)) + (inner ℂ z (x (φ m)) - inner ℂ z (x (φ n))) -
        inner ℂ (y - z) (x (φ n))‖
      ≤ ‖inner ℂ (y - z) (x (φ m)) + (inner ℂ z (x (φ m)) - inner ℂ z (x (φ n)))‖ +
          ‖inner ℂ (y - z) (x (φ n))‖ := norm_sub_le _ _
    _ ≤ (‖inner ℂ (y - z) (x (φ m))‖ + ‖inner ℂ z (x (φ m)) - inner ℂ z (x (φ n))‖) +
          ‖inner ℂ (y - z) (x (φ n))‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Eberlein–Šmulian weak sequential compactness for complex Hilbert spaces** (no separability
assumption): every norm-bounded sequence in a complex Hilbert space admits a weakly convergent
subsequence. -/
theorem exists_tendstoWeak_subseq [CompleteSpace H] {x : ℕ → H}
    (hbdd : ∃ C : ℝ, ∀ k : ℕ, ‖x k‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (xLim : H), StrictMono φ ∧ TendstoWeak (x ∘ φ) xLim := by
  rcases hbdd with ⟨C, hC⟩
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hbdd₀ : ∀ k : ℕ, ‖x k‖ ≤ C₀ := fun k ↦ (hC k).trans (le_max_left C 0)
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ),
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        ∃ c : ℂ, Tendsto (fun k ↦ inner ℂ (x m) (x (ψ (ρ k)))) atTop (𝓝 c) := by
    intro m ψ
    have hmem : ∀ k : ℕ, inner ℂ (x m) (x (ψ k)) ∈ Metric.closedBall (0 : ℂ) (‖x m‖ * C₀) := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm (x m) (x (ψ k))).trans
        (mul_le_mul_of_nonneg_left (hbdd₀ (ψ k)) (norm_nonneg (x m)))
    rcases (isCompact_closedBall (0 : ℂ) (‖x m‖ * C₀)).tendsto_subseq hmem with
      ⟨c, _, ρ, hρ_mono, hρ_lim⟩
    exact ⟨ρ, hρ_mono, c, hρ_lim⟩
  rcases exists_diag_convergent_subseq (fun m k ↦ inner ℂ (x m) (x k)) hstep with
    ⟨φ, hφ_mono, hφ_conv⟩
  let L : Submodule ℂ H :=
    { carrier := {y : H | ∃ c : ℂ, Tendsto (fun k ↦ inner ℂ y (x (φ k))) atTop (𝓝 c)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        refine ⟨c₁ + c₂, ?_⟩
        simp_rw [inner_add_left]
        exact h₁.add h₂
      smul_mem' := by
        rintro a y ⟨c, hc⟩
        refine ⟨starRingEnd ℂ a * c, ?_⟩
        simp_rw [inner_smul_left]
        exact hc.const_mul (starRingEnd ℂ a) }
  have hL_closed : IsClosed (L : Set H) := isClosed_convergent_inner_submodule hC₀ hbdd₀
  let S : Submodule ℂ H := (Submodule.span ℂ (Set.range x)).topologicalClosure
  have hS_le_L : S ≤ L := by
    refine (Submodule.span ℂ (Set.range x)).topologicalClosure_minimal ?_ hL_closed
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    exact hφ_conv m
  have hSorth_le_L : Sᗮ ≤ L := by
    intro w hw
    refine ⟨0, ?_⟩
    have hzero : ∀ k : ℕ, inner ℂ w (x (φ k)) = 0 := fun k ↦ by
      have hxS : x (φ k) ∈ S :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ k, rfl⟩)
      exact inner_eq_zero_symm.mp (hw (x (φ k)) hxS)
    simp [hzero]
  have hall : ∀ y : H, ∃ c : ℂ, Tendsto (fun k ↦ inner ℂ y (x (φ k))) atTop (𝓝 c) := by
    intro y
    let _ : CompleteSpace S :=
      (Submodule.span ℂ (Set.range x)).isClosed_topologicalClosure.completeSpace_coe
    have hy : y = S.starProjection y + (y - S.starProjection y) := (add_sub_cancel _ _).symm
    rw [hy]
    exact L.add_mem (hS_le_L (S.starProjection_apply_mem y))
      (hSorth_le_L (Submodule.sub_starProjection_mem_orthogonal (K := S) y))
  have hconj : ∀ y : H, ∃ c : ℂ, Tendsto (fun k ↦ inner ℂ (x (φ k)) y) atTop (𝓝 c) := by
    intro y
    rcases hall y with ⟨c, hc⟩
    refine ⟨starRingEnd ℂ c, ?_⟩
    have h := (Complex.continuous_conj.tendsto c).comp hc
    simpa [Function.comp_def, inner_conj_symm] using h
  let ℓFun : H → ℂ := fun y ↦ limUnder atTop (fun k ↦ inner ℂ (x (φ k)) y)
  have hℓLim : ∀ y : H, Tendsto (fun k ↦ inner ℂ (x (φ k)) y) atTop (𝓝 (ℓFun y)) := by
    intro y
    rcases hconj y with ⟨c, hc⟩
    have heq : ℓFun y = c := hc.limUnder_eq
    rwa [heq]
  let ℓLin : H →ₗ[ℂ] ℂ :=
    { toFun := ℓFun
      map_add' := fun y₁ y₂ ↦ by
        have hsum :
            Tendsto (fun k ↦ inner ℂ (x (φ k)) (y₁ + y₂)) atTop (𝓝 (ℓFun y₁ + ℓFun y₂)) := by
          simp_rw [inner_add_right]
          exact (hℓLim y₁).add (hℓLim y₂)
        exact tendsto_nhds_unique (hℓLim (y₁ + y₂)) hsum
      map_smul' := fun a y ↦ by
        have hsmul : Tendsto (fun k ↦ inner ℂ (x (φ k)) (a • y)) atTop (𝓝 (a * ℓFun y)) := by
          simp_rw [inner_smul_right]
          exact (hℓLim y).const_mul a
        simpa [RingHom.id_apply, smul_eq_mul] using tendsto_nhds_unique (hℓLim (a • y)) hsmul }
  let ℓ : StrongDual ℂ H := ℓLin.mkContinuous C₀ fun y ↦ by
    have hle : ∀ k : ℕ, ‖inner ℂ (x (φ k)) y‖ ≤ C₀ * ‖y‖ := fun k ↦
      (norm_inner_le_norm (x (φ k)) y).trans
        (mul_le_mul_of_nonneg_right (hbdd₀ (φ k)) (norm_nonneg y))
    exact le_of_tendsto (hℓLim y).norm (Eventually.of_forall hle)
  let xLim : H := (InnerProductSpace.toDual ℂ H).symm ℓ
  refine ⟨φ, xLim, hφ_mono, fun y ↦ ?_⟩
  have hinner : inner ℂ xLim y = ℓFun y :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (y := ℓ) (x := y)
  have hlim : Tendsto (fun k ↦ inner ℂ (x (φ k)) y) atTop (𝓝 (inner ℂ xLim y)) := by
    simpa [hinner] using hℓLim y
  have hfinal := (Complex.continuous_conj.tendsto (inner ℂ xLim y)).comp hlim
  simpa [Function.comp_def, inner_conj_symm] using hfinal

/-- Every continuous linear functional composed with a continuous linear map is sequentially
weakly continuous on a complex Hilbert space. -/
theorem tendsto_strongDual_comp_of_tendstoWeak [CompleteSpace H] {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (T : H →L[ℂ] Q) (ℓ : StrongDual ℂ Q)
    {x : ℕ → H} {xLim : H} (hx : TendstoWeak x xLim) :
    Tendsto (fun k ↦ ℓ (T (x k))) atTop (𝓝 (ℓ (T xLim))) := by
  let z : H := (InnerProductSpace.toDual ℂ H).symm (ℓ.comp T)
  have hz : ∀ v : H, inner ℂ z v = ℓ (T v) := fun v ↦
    InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (y := ℓ.comp T) (x := v)
  simpa [hz] using hx z

/-- Continuous linear constraints pass to weak limits: if `x k ⇀ xLim` and `T (x k) = c` for all
`k`, then `T xLim = c`. -/
theorem map_eq_of_tendstoWeak [CompleteSpace H] {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (T : H →L[ℂ] Q)
    {x : ℕ → H} {xLim : H} {c : Q} (hx : TendstoWeak x xLim) (hconst : ∀ k : ℕ, T (x k) = c) :
    T xLim = c := by
  by_contra hne
  have hnorm : ‖T xLim - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rcases exists_dual_vector ℂ (T xLim - c) hnorm with ⟨ℓ, _, hℓval⟩
  have hlim : Tendsto (fun k ↦ ℓ (T (x k))) atTop (𝓝 (ℓ (T xLim))) :=
    tendsto_strongDual_comp_of_tendstoWeak T ℓ hx
  have hconst_lim : Tendsto (fun k ↦ ℓ (T (x k))) atTop (𝓝 (ℓ c)) := by
    simp [hconst]
  have heq : ℓ (T xLim) = ℓ c := tendsto_nhds_unique hlim hconst_lim
  have hzero : ℓ (T xLim - c) = 0 := by rw [map_sub, heq, sub_self]
  rw [hℓval] at hzero
  exact hnorm (by simpa using hzero)

/-- A continuous linear map from a complex Hilbert space into a finite-dimensional normed space
converts weak convergence into norm convergence. -/
theorem tendsto_of_tendstoWeak_finiteDimensional [CompleteSpace H] {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    (T : H →L[ℂ] Q) {x : ℕ → H} {xLim : H} (hx : TendstoWeak x xLim) :
    Tendsto (fun k ↦ T (x k)) atTop (𝓝 (T xLim)) := by
  let b := Module.finBasis ℂ Q
  let e : Q ≃L[ℂ] (Fin (Module.finrank ℂ Q) → ℂ) := b.equivFun.toContinuousLinearEquiv
  have hcoord : ∀ i : Fin (Module.finrank ℂ Q),
      Tendsto (fun k ↦ e (T (x k)) i) atTop (𝓝 (e (T xLim) i)) := fun i ↦
    tendsto_strongDual_comp_of_tendstoWeak T
      ((ContinuousLinearMap.proj (R := ℂ) i).comp e.toContinuousLinearMap) hx
  have hpi : Tendsto (fun k ↦ e (T (x k))) atTop (𝓝 (e (T xLim))) := tendsto_pi_nhds.mpr hcoord
  simpa [Function.comp_def, e.symm_apply_apply] using
    (e.symm.continuous.continuousAt.tendsto).comp hpi

/-- If `v k ⇀ vLim` and `⟪w, v k⟫_ℂ → 0`, then `⟪w, vLim⟫_ℂ = 0`. -/
theorem inner_eq_zero_of_tendstoWeak_of_tendsto_zero {v : ℕ → H} {vLim w : H}
    (hv : TendstoWeak v vLim) (h0 : Tendsto (fun k ↦ inner ℂ w (v k)) atTop (𝓝 0)) :
    inner ℂ w vLim = 0 :=
  tendsto_nhds_unique (hv w) h0

/-- Distributional closedness under weak limits from a vanishing norm bound: if `v k ⇀ vLim`,
`‖dv k‖ → 0`, and `‖⟪w, v k⟫_ℂ‖ ≤ ‖φ‖ * ‖dv k‖` for all `k`, then `⟪w, vLim⟫_ℂ = 0`. -/
theorem weak_dbar_eq_zero_of_norm_le_tendsto_zero {H' : Type*} [NormedAddCommGroup H']
    {v : ℕ → H} {vLim w : H} {dv : ℕ → H'} {φ : H'}
    (hv : TendstoWeak v vLim) (hdv : Tendsto (fun k ↦ ‖dv k‖) atTop (𝓝 0))
    (hbound : ∀ k : ℕ, ‖inner ℂ w (v k)‖ ≤ ‖φ‖ * ‖dv k‖) :
    inner ℂ w vLim = 0 := by
  have hmul : Tendsto (fun k ↦ ‖φ‖ * ‖dv k‖) atTop (𝓝 0) := by
    simpa [mul_zero] using hdv.const_mul ‖φ‖
  have hnorm0 : Tendsto (fun k ↦ ‖inner ℂ w (v k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ norm_nonneg _) hbound hmul
  exact inner_eq_zero_of_tendstoWeak_of_tendsto_zero hv
    (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)

/-- Distributional $\bar{\partial}$-closedness under weak limits: if `v k ⇀ vLim`, `‖dv k‖ → 0`,
and `⟪w, v k⟫_ℂ = ⟪φ, dv k⟫_ℂ` for all `k`, then `⟪w, vLim⟫_ℂ = 0`. -/
theorem weak_dbar_eq_zero_of_tendsto_norm_zero {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {v : ℕ → H} {vLim w : H} {dv : ℕ → H'} {φ : H'}
    (hv : TendstoWeak v vLim) (hdv : Tendsto (fun k ↦ ‖dv k‖) atTop (𝓝 0))
    (hpair : ∀ k : ℕ, inner ℂ w (v k) = inner ℂ φ (dv k)) :
    inner ℂ w vLim = 0 :=
  weak_dbar_eq_zero_of_norm_le_tendsto_zero hv hdv fun k ↦ by
    rw [hpair k]
    exact norm_inner_le_norm φ (dv k)

end WeakConvergence

/-! ### Part 3: Weighted $L^2$ Monotone and Dominated Convergence -/

section WeightedL2

variable {Y : Type*} [MeasurableSpace Y]

/-- Dominated convergence for small-parameter exponential weights: if `ψ ≤ 0` is measurable,
`f : Y → ℝ≥0∞` is measurable, and `∫⁻ y, e^{-ρ₀ ψ(y)} f(y) dμ < ∞` for some `ρ₀ > 0`, then
`∫⁻ y, e^{-ρ ψ(y)} f(y) dμ → ∫⁻ y, f(y) dμ` as `ρ → 0⁺`. -/
theorem tendsto_lintegral_exp_neg_mul_zero (μ : Measure Y) {ψ : Y → ℝ}
    (hψ_meas : Measurable ψ) (hψ_nonpos : ∀ y, ψ y ≤ 0)
    {f : Y → ℝ≥0∞} (hf_meas : Measurable f) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hfin : ∫⁻ y, ENNReal.ofReal (Real.exp (-ρ₀ * ψ y)) * f y ∂μ ≠ ⊤) :
    Tendsto (fun ρ : ℝ ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (-ρ * ψ y)) * f y ∂μ)
      (𝓝[>] 0) (𝓝 (∫⁻ y, f y ∂μ)) := by
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun y ↦ ENNReal.ofReal (Real.exp (-ρ₀ * ψ y)) * f y) ?_ ?_ hfin ?_
  · exact Eventually.of_forall fun ρ ↦
      (Real.continuous_exp.measurable.comp (measurable_const.mul hψ_meas)).ennreal_ofReal.mul
        hf_meas
  · filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
    refine Eventually.of_forall fun y ↦ ?_
    have hexp : Real.exp (-ρ * ψ y) ≤ Real.exp (-ρ₀ * ψ y) :=
      Real.exp_le_exp.mpr (by nlinarith [hρ.2, hψ_nonpos y])
    have hof : ENNReal.ofReal (Real.exp (-ρ * ψ y)) ≤ ENNReal.ofReal (Real.exp (-ρ₀ * ψ y)) :=
      ENNReal.ofReal_le_ofReal hexp
    gcongr
  · refine Eventually.of_forall fun y ↦ ?_
    have hcont : Continuous (fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp (-ρ * ψ y))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
    have h1 : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (Real.exp (-ρ * ψ y))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)

/-- Small-parameter exponential weight selection: under the hypotheses of
`tendsto_lintegral_exp_neg_mul_zero`, there exists `ρ ∈ (0, ρ₀)` such that the weighted integral
is at most `2 * ∫⁻ y, f y ∂μ`. -/
theorem exists_rho_lintegral_exp_neg_mul_le_two_mul (μ : Measure Y) {ψ : Y → ℝ}
    (hψ_meas : Measurable ψ) (hψ_nonpos : ∀ y, ψ y ≤ 0)
    {f : Y → ℝ≥0∞} (hf_meas : Measurable f) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hfin : ∫⁻ y, ENNReal.ofReal (Real.exp (-ρ₀ * ψ y)) * f y ∂μ ≠ ⊤) :
    ∃ ρ ∈ Set.Ioo 0 ρ₀,
      ∫⁻ y, ENNReal.ofReal (Real.exp (-ρ * ψ y)) * f y ∂μ ≤ 2 * ∫⁻ y, f y ∂μ := by
  by_cases h0 : ∫⁻ y, f y ∂μ = 0
  · refine ⟨ρ₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hf0 : f =ᵐ[μ] 0 := (lintegral_eq_zero_iff hf_meas).mp h0
    have hmul0 : (fun y ↦ ENNReal.ofReal (Real.exp (-(ρ₀ / 2) * ψ y)) * f y) =ᵐ[μ] 0 := by
      filter_upwards [hf0] with y hy
      simp [hy]
    rw [lintegral_congr_ae hmul0, h0]
    simp
  · have hpos : 0 < ∫⁻ y, f y ∂μ := pos_iff_ne_zero.mpr h0
    have hle_fin : ∫⁻ y, f y ∂μ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-ρ₀ * ψ y)) * f y ∂μ := by
      refine lintegral_mono fun y ↦ ?_
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-ρ₀ * ψ y)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith [hρ₀, hψ_nonpos y]))
      calc
        f y = 1 * f y := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.exp (-ρ₀ * ψ y)) * f y := by gcongr
    have hf_ne_top : ∫⁻ y, f y ∂μ ≠ ⊤ := ne_top_of_le_ne_top hfin hle_fin
    have hlt : ∫⁻ y, f y ∂μ < 2 * ∫⁻ y, f y ∂μ := by
      rw [two_mul]
      simpa using ENNReal.add_lt_add_left hf_ne_top hpos
    have htend := tendsto_lintegral_exp_neg_mul_zero μ hψ_meas hψ_nonpos hf_meas hρ₀ hfin
    have hev : ∀ᶠ ρ in 𝓝[>] 0,
        ρ ∈ Set.Ioo 0 ρ₀ ∧
          ∫⁻ y, ENNReal.ofReal (Real.exp (-ρ * ψ y)) * f y ∂μ < 2 * ∫⁻ y, f y ∂μ :=
      Filter.inter_mem (Ioo_mem_nhdsGT hρ₀) (htend.eventually (Iio_mem_nhds hlt))
    rcases hev.exists with ⟨ρ, hρ_mem, hρ_lt⟩
    exact ⟨ρ, hρ_mem, hρ_lt.le⟩

/-- Monotonicity of weighted Lebesgue integrals with respect to monotone weight families. -/
theorem lintegral_monotone_weight_le (μ : Measure Y) {w : ℕ → Y → ℝ≥0∞}
    (hw_mono : Monotone w) (f : Y → ℝ≥0∞) {ν₀ ν : ℕ} (hν : ν₀ ≤ ν) :
    ∫⁻ y, w ν₀ y * f y ∂μ ≤ ∫⁻ y, w ν y * f y ∂μ :=
  lintegral_mono fun y ↦ by have h := hw_mono hν y; gcongr

/-- Monotone convergence for monotone sequences of measurable weights multiplying a measurable
nonnegative integrand. -/
theorem iSup_lintegral_weight_eq (μ : Measure Y) {w : ℕ → Y → ℝ≥0∞}
    (hw_meas : ∀ ν, Measurable (w ν)) (hw_mono : Monotone w)
    {f : Y → ℝ≥0∞} (hf_meas : Measurable f) :
    ∫⁻ y, (⨆ ν, w ν y) * f y ∂μ = ⨆ ν, ∫⁻ y, w ν y * f y ∂μ := by
  simp_rw [ENNReal.iSup_mul]
  exact lintegral_iSup (fun ν ↦ (hw_meas ν).mul hf_meas)
    fun _ _ h y ↦ by have hle := hw_mono h y; gcongr

end WeightedL2

/-! ### Part 4: Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness for `harmonicRep` on `EuclideanSpace ℂ (Fin 2)`: a proper nontrivial
closed subspace `B` and vector `β` with nonzero harmonic representative, nonzero projection onto
`B`, and strict norm decrease `‖harmonicRep B β‖ < ‖β‖`. -/
theorem exists_nontrivial_harmonicRep_witness :
    ∃ (B : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (β : EuclideanSpace ℂ (Fin 2)),
      B ≠ ⊥ ∧ B ≠ ⊤ ∧ harmonicRep B β ≠ 0 ∧ B.starProjection β ≠ 0 ∧
      ‖harmonicRep B β‖ < ‖β‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let B : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let β : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [he₀_norm] at this
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [he₁_norm] at this
  have he₀_mem : e₀ ∈ B := Submodule.subset_span (Set.mem_singleton e₀)
  have hinner01 : inner ℂ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁_orth : e₁ ∈ Bᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [inner_smul_left, hinner01, mul_zero]
  have hproj : B.starProjection β = e₀ :=
    Submodule.eq_starProjection_of_mem_orthogonal' he₀_mem he₁_orth rfl
  have hharm : harmonicRep B β = e₁ := by
    rw [harmonicRep_def, hproj]
    simp [β]
  have hB_ne_bot : B ≠ ⊥ := by
    intro h
    have : e₀ = 0 := by simpa [h] using he₀_mem
    exact he₀_ne this
  have hB_ne_top : B ≠ ⊤ := by
    intro h
    have he₁_mem : e₁ ∈ B := by simp [h]
    have hzero : inner ℂ e₁ e₁ = 0 := he₁_orth e₁ he₁_mem
    exact he₁_ne (inner_self_eq_zero.mp hzero)
  have hlt : ‖harmonicRep B β‖ < ‖β‖ := by
    have hpyth := norm_sq_harmonicRep_add_norm_sq_starProjection B β
    rw [hharm, hproj, he₁_norm, he₀_norm] at hpyth
    have hsq : ‖harmonicRep B β‖ ^ 2 < ‖β‖ ^ 2 := by
      rw [hharm, he₁_norm]
      linarith
    nlinarith [norm_nonneg (harmonicRep B β), norm_nonneg β]
  exact ⟨B, β, hB_ne_bot, hB_ne_top, by rwa [hharm], by rwa [hproj], hlt⟩

/-- Nontrivial witness for `TendstoWeak` on `lp (fun _ : ℕ ↦ ℂ) 2`: the standard orthonormal
basis converges weakly to `0` while every term has unit norm, so it fails to converge strongly to
`0` (and fails to converge weakly to its first basis vector). -/
theorem exists_nontrivial_tendstoWeak_witness :
    ∃ e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      TendstoWeak e 0 ∧ (∀ k : ℕ, ‖e k‖ = 1) ∧
      ¬ Tendsto e atTop (𝓝 0) ∧ ¬ TendstoWeak e (e 0) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 k (1 : ℂ)
  have hnorm : ∀ k : ℕ, ‖e k‖ = 1 := fun k ↦ by
    simp [e, lp.norm_single]
  have hweak : TendstoWeak e 0 := by
    intro y
    have hinner : ∀ k : ℕ, inner ℂ y (e k) = starRingEnd ℂ (y k) := fun k ↦ by
      simpa [e] using lp.inner_single_right (𝕜 := ℂ) k (1 : ℂ) y
    have hsum : Summable (fun k : ℕ ↦ ‖y k‖ ^ 2) := by
      simpa [Real.rpow_two] using
        (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hsq0 : Tendsto (fun k : ℕ ↦ ‖y k‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hnorm0 : Tendsto (fun k : ℕ ↦ ‖y k‖) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
    have hy0 : Tendsto (fun k : ℕ ↦ y k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hconj0 : Tendsto (fun k : ℕ ↦ starRingEnd ℂ (y k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp hy0
    simpa [hinner] using hconj0
  have hnot_strong : ¬ Tendsto e atTop (𝓝 0) := by
    intro hstr
    have h1 : Tendsto (fun k : ℕ ↦ ‖e k‖) atTop (𝓝 (1 : ℝ)) := by
      simp [hnorm]
    have h0 : Tendsto (fun k : ℕ ↦ ‖e k‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using hstr.norm
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
  have hnot_weak_e0 : ¬ TendstoWeak e (e 0) := by
    intro hw
    have heq : (0 : lp (fun _ : ℕ ↦ ℂ) 2) = e 0 := hweak.unique hw
    have := congrArg norm heq
    simp [hnorm 0] at this
  exact ⟨e, hweak, hnorm, hnot_strong, hnot_weak_e0⟩

end Witnesses

end TauCeti
