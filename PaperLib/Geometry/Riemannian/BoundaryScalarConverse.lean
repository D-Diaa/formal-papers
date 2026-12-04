/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Boundary Mean Curvature Converse: Riccati Lemma, Collar Smoothing, and 2D Inequalities

Under standard Lean axioms, algebraic and analytic foundations for the converse to
boundary-scalar-curvature rigidity
(`arXiv:2110.07551`, Sections 1–2):

1. **Riccati / trace lemma & Gauss–Codazzi step**: unit-vector bounds `⟪Ric v, v⟫ < (n - 1) K` and
   `trace Ric - 2 ⟪Ric v, v⟫ < (n - 1)(n - 2) K` for `n ≥ 3` (`≤` for `n ≥ 2`), manifold lift
   `ricciTensor_exists_unit_lt_and_sub_two_lt`, and hypersurface scalar-curvature inheritance
   `scalarCurvature_submanifold_lt_of_ambient_gap` / `..._of_minimal_ambient_gap`.
2. **$C^{1,1}$ collar smoothing profile**: `collarSmoothingProfile φ c c' L`, continuity (`0 ≤ L`),
   `C¹` regularity (`0 < L` and `L = 0, c = c'`), piecewise second derivatives on `(-∞, 0)`,
   `(0, L)`, `(L, ∞)`, and the explicit `C^∞` cutoff witness `collarBump`.
3. **2D normal-coordinate comparison inequalities**: `exists_alpha_twoDim_converse` and
   `exists_radius_alpha_twoDim_converse_with_error` for `R_z < 2 K`.
4. **Concrete `[Nontrivial]` witnesses & sharpness counterexamples**: negative-definite and
   indefinite `ℝ³` Ricci witnesses, `K = 0` / `n = 2` sharpness counterexamples, `L = 0, c ≠ c'`
   non-differentiability, and 2D comparison witness/sharpness.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti

namespace TauCeti.Manifold

/-! ### 1. Linear-Algebraic Riccati / Trace Lemma and Gauss–Codazzi Step -/

section RiccatiTraceLemma

private lemma shiftedOp_isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ric : H →ₗ[ℝ] H} (hRic : Ric.IsSymmetric) (c : ℝ) :
    (Ric - c • (LinearMap.id : H →ₗ[ℝ] H)).IsSymmetric := fun u v ↦ by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [hRic u v, real_inner_comm v u]

private lemma unit_mix_norm_and_quadratic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →ₗ[ℝ] H} {u₁ u₂ : H} {μ₁ μ₂ t : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : inner ℝ u₁ u₂ = 0)
    (hTu₁ : T u₁ = μ₁ • u₁) (hTu₂ : T u₂ = μ₂ • u₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let v := Real.sqrt (1 - t) • u₁ + Real.sqrt t • u₂
    ‖v‖ = 1 ∧ inner ℝ (T v) v = (1 - t) * μ₁ + t * μ₂ := by
  intro v
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have horth' : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact horth
  have hnorm_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      horth, horth', mul_zero, add_zero, zero_add]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, one_pow, mul_one,
      mul_one, ← sq, ← sq, Real.sq_sqrt h1t, Real.sq_sqrt ht0]
    ring
  refine ⟨by nlinarith [norm_nonneg v], ?_⟩
  dsimp only [v]
  rw [map_add, map_smul, map_smul, hTu₁, hTu₂]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    horth, horth', mul_zero, add_zero, zero_add]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, one_pow, mul_one, mul_one,
    ← mul_assoc, Real.mul_self_sqrt h1t, ← mul_assoc, Real.mul_self_sqrt ht0]

private lemma exists_unit_shifted_case
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hn : 2 ≤ Module.finrank ℝ H) {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric)
    (hS : LinearMap.trace ℝ H T < 0) :
    ∃ v : H, ‖v‖ = 1 ∧ inner ℝ (T v) v < 0 ∧
      LinearMap.trace ℝ H T ≤ 2 * inner ℝ (T v) v ∧
      (3 ≤ Module.finrank ℝ H → LinearMap.trace ℝ H T < 2 * inner ℝ (T v) v) := by
  classical
  let n : ℕ := Module.finrank ℝ H
  let _ : NeZero n := ⟨by omega⟩
  have hn_eq : Module.finrank ℝ H = n := rfl
  let μ : Fin n → ℝ := hT.eigenvalues hn_eq
  let e : OrthonormalBasis (Fin n) ℝ H := hT.eigenvectorBasis hn_eq
  have hanti : Antitone μ := hT.eigenvalues_antitone hn_eq
  have hμ (i : Fin n) : T (e i) = μ i • e i := hT.apply_eigenvectorBasis hn_eq i
  have htr : LinearMap.trace ℝ H T = ∑ i : Fin n, μ i := by
    rw [LinearMap.trace_eq_sum_inner T e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hμ i, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp only [i₀, i₁] at this; omega
  have hμ_last_neg : μ i₁ < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have hnonneg : 0 ≤ ∑ i : Fin n, μ i :=
      Finset.sum_nonneg fun i _ ↦ hge.trans (hanti (Nat.le_pred_of_lt i.2))
    linarith
  by_cases htop : μ i₀ < 0
  · have hinner0 : inner ℝ (T (e i₀)) (e i₀) = μ i₀ := by
      rw [hμ i₀, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i₀, one_pow,
        mul_one]
    have hle : ∑ i : Fin n, μ i ≤ (n : ℝ) * μ i₀ := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        hanti (show i₀ ≤ i from Fin.zero_le i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨e i₀, e.orthonormal.1 i₀, hinner0 ▸ htop, ?_, fun hn3 ↦ ?_⟩
    · rw [hinner0, htr]; nlinarith
    · have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      rw [hinner0, htr]; nlinarith
  · rw [not_lt] at htop
    let S : ℝ := LinearMap.trace ℝ H T
    let ε : ℝ := min (-S / 4) (-μ i₁ / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_S : 2 * ε ≤ -S / 2 := by
      have hmin : ε ≤ -S / 4 := min_le_left _ _
      linarith
    have hε_μ : ε ≤ -μ i₁ / 2 := min_le_right _ _
    let t : ℝ := (μ i₀ + ε) / (μ i₀ - μ i₁)
    have hden : 0 < μ i₀ - μ i₁ := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hmix := unit_mix_norm_and_quadratic (e.orthonormal.1 i₀) (e.orthonormal.1 i₁)
      (e.orthonormal.2 hi_ne) (hμ i₀) (hμ i₁) ht0 ht1
    have hval : (1 - t) * μ i₀ + t * μ i₁ = -ε := by
      dsimp only [t]; field_simp [hden.ne']; ring
    refine ⟨_, hmix.1, ?_, ?_, fun _ ↦ ?_⟩ <;> rw [hmix.2, hval] <;> linarith

private lemma exists_unit_ricci_aux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hn : 2 ≤ Module.finrank ℝ H) {Ric : H →ₗ[ℝ] H} (hRic : Ric.IsSymmetric) (K : ℝ)
    (hR : LinearMap.trace ℝ H Ric <
      (Module.finrank ℝ H : ℝ) * ((Module.finrank ℝ H : ℝ) - 1) * K) :
    ∃ v : H, ‖v‖ = 1 ∧ inner ℝ (Ric v) v < ((Module.finrank ℝ H : ℝ) - 1) * K ∧
      LinearMap.trace ℝ H Ric - 2 * inner ℝ (Ric v) v ≤
        ((Module.finrank ℝ H : ℝ) - 1) * ((Module.finrank ℝ H : ℝ) - 2) * K ∧
      (3 ≤ Module.finrank ℝ H →
        LinearMap.trace ℝ H Ric - 2 * inner ℝ (Ric v) v <
          ((Module.finrank ℝ H : ℝ) - 1) * ((Module.finrank ℝ H : ℝ) - 2) * K) := by
  let n : ℕ := Module.finrank ℝ H
  let c : ℝ := ((n : ℝ) - 1) * K
  let T : H →ₗ[ℝ] H := Ric - c • LinearMap.id
  have htrT : LinearMap.trace ℝ H T = LinearMap.trace ℝ H Ric - (n : ℝ) * c := by
    simp only [T, map_sub, map_smul, smul_eq_mul, LinearMap.trace_id]; dsimp only [n]; ring
  obtain ⟨v, hv_norm, hv_neg, hv_le, hv_lt⟩ := exists_unit_shifted_case hn
    (shiftedOp_isSymmetric hRic c) (by rw [htrT]; dsimp only [c, n]; linarith)
  have hinnerT : inner ℝ (T v) v = inner ℝ (Ric v) v - c := by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  refine ⟨v, hv_norm, by dsimp only [c, n] at hinnerT; linarith, ?_, fun hn3 ↦ ?_⟩
  · rw [htrT, hinnerT] at hv_le; dsimp only [c, n] at hv_le ⊢; linarith
  · have hlt := hv_lt hn3; rw [htrT, hinnerT] at hlt; dsimp only [c, n] at hlt ⊢; linarith

/-- **Linear-algebraic Riccati / trace lemma**: in a finite-dimensional real inner product space `H`
of dimension `n ≥ 3`, if a symmetric linear operator `Ric : H →ₗ[ℝ] H` satisfies
`trace Ric < n (n - 1) K`, then there exists a unit vector `v ∈ H` such that
`⟪Ric v, v⟫ < (n - 1) K` and `trace Ric - 2 ⟪Ric v, v⟫ < (n - 1)(n - 2) K`. -/
theorem exists_unit_ricci_lt_and_sub_two_ricci_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hn : 3 ≤ Module.finrank ℝ H) {Ric : H →ₗ[ℝ] H} (hRic : Ric.IsSymmetric) (K : ℝ)
    (hR : LinearMap.trace ℝ H Ric <
      (Module.finrank ℝ H : ℝ) * ((Module.finrank ℝ H : ℝ) - 1) * K) :
    ∃ v : H, ‖v‖ = 1 ∧
      inner ℝ (Ric v) v < ((Module.finrank ℝ H : ℝ) - 1) * K ∧
      LinearMap.trace ℝ H Ric - 2 * inner ℝ (Ric v) v <
        ((Module.finrank ℝ H : ℝ) - 1) * ((Module.finrank ℝ H : ℝ) - 2) * K := by
  obtain ⟨v, hv_norm, hv1, _, hv2⟩ := exists_unit_ricci_aux (by omega) hRic K hR
  exact ⟨v, hv_norm, hv1, hv2 hn⟩

/-- Non-strict `2 ≤ finrank ℝ H` variant of `exists_unit_ricci_lt_and_sub_two_ricci_lt`: when
`n ≥ 2` and `trace Ric < n (n - 1) K`, there exists a unit vector `v` with `⟪Ric v, v⟫ < (n - 1) K`
and `trace Ric - 2 ⟪Ric v, v⟫ ≤ (n - 1)(n - 2) K`. (Strict `<` fails at `n = 2`.) -/
theorem exists_unit_ricci_lt_and_sub_two_ricci_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hn : 2 ≤ Module.finrank ℝ H) {Ric : H →ₗ[ℝ] H} (hRic : Ric.IsSymmetric) (K : ℝ)
    (hR : LinearMap.trace ℝ H Ric <
      (Module.finrank ℝ H : ℝ) * ((Module.finrank ℝ H : ℝ) - 1) * K) :
    ∃ v : H, ‖v‖ = 1 ∧
      inner ℝ (Ric v) v < ((Module.finrank ℝ H : ℝ) - 1) * K ∧
      LinearMap.trace ℝ H Ric - 2 * inner ℝ (Ric v) v ≤
        ((Module.finrank ℝ H : ℝ) - 1) * ((Module.finrank ℝ H : ℝ) - 2) * K := by
  obtain ⟨v, hv_norm, hv1, hv2, _⟩ := exists_unit_ricci_aux hn hRic K hR
  exact ⟨v, hv_norm, hv1, hv2⟩

/-- **Manifold Ricci-tensor trace lemma**: at a point `z` of a smooth Riemannian manifold `Z` of
dimension `n ≥ 3` satisfying `Sc_Z(z) < n (n - 1) K`, there exists a unit tangent vector `v ∈ T_z Z`
with `Ric_Z(z)(v, v) < (n - 1) K` and `Sc_Z(z) - 2 Ric_Z(z)(v, v) < (n - 1)(n - 2) K`. -/
theorem ricciTensor_exists_unit_lt_and_sub_two_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
    [RiemannianBundle (fun x : Z ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : Z ↦ TangentSpace I x)]
    (hn : 3 ≤ Module.finrank ℝ E) (z : Z) (K : ℝ)
    (hR : (leviCivitaConnection I Z).scalarCurvature z <
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * K) :
    ∃ v : TangentSpace I z, ‖v‖ = 1 ∧
      (leviCivitaConnection I Z).ricciTensor z v v <
        ((Module.finrank ℝ E : ℝ) - 1) * K ∧
      (leviCivitaConnection I Z).scalarCurvature z -
        2 * (leviCivitaConnection I Z).ricciTensor z v v <
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) * K := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : Z ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let V := TangentSpace I z
  let B := (leviCivitaConnection I Z).ricciTensor z
  let RicOp : V →ₗ[ℝ] V :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ V).symm (B u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by simp [map_add]
      map_smul' := fun c u ↦ by simp [map_smul] }
  have hRicOp : ∀ u w : V, inner ℝ (RicOp u) w = B u w := fun u w ↦ by
    simp only [RicOp, LinearMap.coe_mk, AddHom.coe_mk, InnerProductSpace.toDual_symm_apply,
      LinearMap.coe_toContinuousLinearMap']
  have hsymm : RicOp.IsSymmetric := fun u w ↦ by
    rw [hRicOp, real_inner_comm, hRicOp]
    exact CovariantDerivative.IsMetricCompatible.ricciTensor_comm
      (cov := leviCivitaConnection I Z) (isMetricCompatible_leviCivitaConnection I)
      (torsion_leviCivitaConnection_eq_zero I) z u w
  have htr : LinearMap.trace ℝ V RicOp = (leviCivitaConnection I Z).scalarCurvature z := by
    let b := stdOrthonormalBasis ℝ V
    rw [LinearMap.trace_eq_sum_inner RicOp b, (leviCivitaConnection I Z).scalarCurvature_eq_sum z b]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, hRicOp]
  have hdim : Module.finrank ℝ V = Module.finrank ℝ E := rfl
  obtain ⟨v, hv_norm, hv1, hv2⟩ := exists_unit_ricci_lt_and_sub_two_ricci_lt
    (by rwa [hdim]) hsymm K (by rwa [htr, hdim])
  rw [hRicOp, hdim] at hv1
  rw [htr, hRicOp, hdim] at hv2
  exact ⟨v, hv_norm, hv1, hv2⟩

/-- **Gauss–Codazzi scalar-curvature step**: for a codimension-one `C³` isometric immersion
`φ : M → N` with unit normal `ν` at `x`, if `|H² - |A|²|` is strictly smaller than
`(n - 1)(n - 2) K - (Sc_N(φ x) - 2 Ric_N(φ x)(ν, ν))`, then the submanifold scalar curvature
satisfies `Sc_M(x) < (n - 1)(n - 2) K`. -/
theorem scalarCurvature_submanifold_lt_of_ambient_gap
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (K : ℝ)
    (hgap : |(scalarMeanCurvature I_M I_N φ x ν) ^ 2 -
        scalarSecondFundamentalFormNormSq I_M I_N φ x ν| <
      ((Module.finrank ℝ E_N : ℝ) - 1) * ((Module.finrank ℝ E_N : ℝ) - 2) * K -
        ((leviCivitaConnection I_N N).scalarCurvature (φ x) -
          2 * (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν)) :
    (leviCivitaConnection I_M M).scalarCurvature x <
      (Module.finrank ℝ E_M : ℝ) * ((Module.finrank ℝ E_M : ℝ) - 1) * K := by
  have hgauss := scalarCurvature_submanifold_eq_ambient_sub_two_ricci_add_sq_sub_normSq
    hφ x hcodim hν_mem hν_norm
  have hdim : (Module.finrank ℝ E_N : ℝ) = (Module.finrank ℝ E_M : ℝ) + 1 := by
    exact_mod_cast hcodim
  have habs := le_abs_self ((scalarMeanCurvature I_M I_N φ x ν) ^ 2 -
    scalarSecondFundamentalFormNormSq I_M I_N φ x ν)
  rw [hdim] at hgap; linarith

/-- **Minimal-hypersurface Gauss–Codazzi step**:
If a codimension-one `C³` isometric immersion `φ : M → N` is minimal at `x` (`H_ν(x) = 0`) and
`Sc_N(φ x) - 2 Ric_N(φ x)(ν, ν) < (n - 1)(n - 2) K`, then `Sc_M(x) < (n - 1)(n - 2) K`
unconditionally, since `H² - |A|² = -|A|² ≤ 0`. -/
theorem scalarCurvature_submanifold_lt_of_minimal_ambient_gap
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (hmin : scalarMeanCurvature I_M I_N φ x ν = 0) (K : ℝ)
    (hgap : (leviCivitaConnection I_N N).scalarCurvature (φ x) -
        2 * (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν <
      ((Module.finrank ℝ E_N : ℝ) - 1) * ((Module.finrank ℝ E_N : ℝ) - 2) * K) :
    (leviCivitaConnection I_M M).scalarCurvature x <
      (Module.finrank ℝ E_M : ℝ) * ((Module.finrank ℝ E_M : ℝ) - 1) * K := by
  have hgauss := scalarCurvature_submanifold_eq_ambient_sub_two_ricci_add_sq_sub_normSq
    hφ x hcodim hν_mem hν_norm
  have hnonneg : 0 ≤ scalarSecondFundamentalFormNormSq I_M I_N φ x ν :=
    scalarSecondFundamentalFormNormSq_nonneg φ x ν
  have hdim : (Module.finrank ℝ E_N : ℝ) = (Module.finrank ℝ E_M : ℝ) + 1 := by
    exact_mod_cast hcodim
  rw [hmin] at hgauss
  rw [hdim] at hgap
  linarith

end RiccatiTraceLemma

/-! ### 2. $C^{1,1}$ Collar Smoothing Profile -/

section CollarSmoothingProfile

/-- The piecewise $C^{1,1}$ collar smoothing profile interpolating over `[0, L]` between
`-c * φ(-x)` for `x ≤ 0` and `(c + c') / 2 * L + c' * φ(x - L)` for `x > L`. -/
def collarSmoothingProfile (φ : ℝ → ℝ) (c c' L x : ℝ) : ℝ :=
  if x ≤ 0 then -c * φ (-x)
  else if x ≤ L then c * x + (c' - c) / (2 * L) * x ^ 2
  else (c + c') / 2 * L + c' * φ (x - L)

theorem collarSmoothingProfile_def (φ : ℝ → ℝ) (c c' L x : ℝ) :
    collarSmoothingProfile φ c c' L x =
      if x ≤ 0 then -c * φ (-x)
      else if x ≤ L then c * x + (c' - c) / (2 * L) * x ^ 2
      else (c + c') / 2 * L + c' * φ (x - L) :=
  rfl

@[simp]
theorem collarSmoothingProfile_of_nonpos (φ : ℝ → ℝ) (c c' L : ℝ) {x : ℝ} (hx : x ≤ 0) :
    collarSmoothingProfile φ c c' L x = -c * φ (-x) := by
  rw [collarSmoothingProfile_def, ite_eq_left_iff]; exact fun h ↦ (h hx).elim

@[simp]
theorem collarSmoothingProfile_of_pos_of_le (φ : ℝ → ℝ) (c c' L : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hxL : x ≤ L) :
    collarSmoothingProfile φ c c' L x = c * x + (c' - c) / (2 * L) * x ^ 2 := by
  rw [collarSmoothingProfile_def, ite_eq_right_iff.mpr (fun h ↦ absurd hx0 (not_lt.mpr h)),
    ite_eq_left_iff.mpr (fun h ↦ (h hxL).elim)]

@[simp]
theorem collarSmoothingProfile_of_lt (φ : ℝ → ℝ) (c c' L : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hxL : L < x) :
    collarSmoothingProfile φ c c' L x = (c + c') / 2 * L + c' * φ (x - L) := by
  rw [collarSmoothingProfile_def, ite_eq_right_iff.mpr (fun h ↦ absurd hx0 (not_lt.mpr h)),
    ite_eq_right_iff.mpr (fun h ↦ absurd hxL (not_lt.mpr h))]

theorem collarSmoothingProfile_zero (φ : ℝ → ℝ) {c c' L : ℝ} (hφ0 : φ 0 = 0) :
    collarSmoothingProfile φ c c' L 0 = 0 := by
  simp [hφ0]

@[simp]
theorem collarSmoothingProfile_at_length (φ : ℝ → ℝ) {c c' L : ℝ} (hL : 0 ≤ L) (hφ0 : φ 0 = 0) :
    collarSmoothingProfile φ c c' L L = (c + c') / 2 * L := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [hφ0]
  · rw [collarSmoothingProfile_of_pos_of_le _ _ _ _ hL_pos le_rfl]
    field_simp [hL_pos.ne']; ring

theorem collarSmoothingProfile_of_le_neg_two {φ : ℝ → ℝ} (c c' L : ℝ)
    (hsupp : ∀ y, 2 ≤ y → φ y = 0) {x : ℝ} (hx : x ≤ -2) :
    collarSmoothingProfile φ c c' L x = 0 := by
  rw [collarSmoothingProfile_of_nonpos _ _ _ _ (by linarith), hsupp (-x) (by linarith), mul_zero]

theorem collarSmoothingProfile_of_add_two_le {φ : ℝ → ℝ} (c c' : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hsupp : ∀ y, 2 ≤ y → φ y = 0) {x : ℝ} (hx : L + 2 ≤ x) :
    collarSmoothingProfile φ c c' L x = (c + c') / 2 * L := by
  rw [collarSmoothingProfile_of_lt _ _ _ _ (by linarith) (by linarith),
    hsupp (x - L) (by linarith), mul_zero, add_zero]

private lemma continuous_of_union_Iic_Ici {f : ℝ → ℝ} {a : ℝ}
    (h1 : ContinuousOn f (Iic a)) (h2 : ContinuousOn f (Ici a)) : Continuous f := by
  have hu := h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at hu
  exact continuousOn_univ.mp hu

/-- `collarSmoothingProfile φ c c' L` is continuous on `ℝ` whenever `φ` is continuous with
`φ 0 = 0` and `0 ≤ L`. -/
theorem continuous_collarSmoothingProfile {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : φ 0 = 0)
    (c c' : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Continuous (collarSmoothingProfile φ c c' L) := by
  let u := collarSmoothingProfile φ c c' L
  have h1 : ContinuousOn u (Iic 0) :=
    (Continuous.continuousOn (show Continuous (fun x ↦ -c * φ (-x)) by fun_prop)).congr
      fun x hx ↦ collarSmoothingProfile_of_nonpos φ c c' L hx
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have h2 : ContinuousOn u (Ici 0) :=
      (Continuous.continuousOn (show Continuous (fun x ↦ (c + c') / 2 * 0 + c' * φ (x - 0)) by
        fun_prop)).congr fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hx_pos
        · simp [u, hφ0]
        · exact collarSmoothingProfile_of_lt φ c c' 0 hx_pos hx_pos
    exact continuous_of_union_Iic_Ici h1 h2
  · have h12 : ContinuousOn u (Icc 0 L) :=
      (Continuous.continuousOn (show Continuous (fun x ↦ c * x + (c' - c) / (2 * L) * x ^ 2) by
        fun_prop)).congr fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · simp [u, hφ0]
        · exact collarSmoothingProfile_of_pos_of_le φ c c' L hx_pos hx.2
    have h3 : ContinuousOn u (Ici L) :=
      (Continuous.continuousOn (show Continuous (fun x ↦ (c + c') / 2 * L + c' * φ (x - L)) by
        fun_prop)).congr fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hx_gt
        · dsimp only [u]; rw [collarSmoothingProfile_at_length φ hL hφ0]; simp [hφ0]
        · exact collarSmoothingProfile_of_lt φ c c' L (hL_pos.trans hx_gt) hx_gt
    have h12' : ContinuousOn u (Iic L) := by
      rw [show Iic L = Iic 0 ∪ Icc 0 L from (Iic_union_Icc_eq_Iic hL).symm]
      exact h1.union_of_isClosed h12 isClosed_Iic isClosed_Icc
    exact continuous_of_union_Iic_Ici h12' h3

private noncomputable def collarSmoothingDeriv (φ : ℝ → ℝ) (c c' L x : ℝ) : ℝ :=
  if x ≤ 0 then c * deriv φ (-x)
  else if x ≤ L then c + (c' - c) / L * x
  else c' * deriv φ (x - L)

private lemma continuous_collarSmoothingDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd0 : deriv φ 0 = 1) (c c' : ℝ) {L : ℝ} (hL : 0 < L) :
    Continuous (collarSmoothingDeriv φ c c' L) := by
  have hdφ : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  let g := collarSmoothingDeriv φ c c' L
  have h1 : ContinuousOn g (Iic 0) :=
    (Continuous.continuousOn (show Continuous (fun x ↦ c * deriv φ (-x)) by fun_prop)).congr
      fun x hx ↦ by simp [g, collarSmoothingDeriv, show x ≤ 0 from hx]
  have h2 : ContinuousOn g (Icc 0 L) :=
    (Continuous.continuousOn (show Continuous (fun x ↦ c + (c' - c) / L * x) by
      fun_prop)).congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [g, collarSmoothingDeriv, hd0]
      · simp [g, collarSmoothingDeriv, not_le.mpr hx_pos, show x ≤ L from hx.2]
  have h3 : ContinuousOn g (Ici L) :=
    (Continuous.continuousOn (show Continuous (fun x ↦ c' * deriv φ (x - L)) by
      fun_prop)).congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hx_gt
      · simp only [g, collarSmoothingDeriv, not_le.mpr hL, le_refl, ↓reduceIte]
        rw [sub_self, hd0, mul_one]; field_simp [hL.ne']; ring
      · simp [g, collarSmoothingDeriv, not_le.mpr (hL.trans hx_gt), not_le.mpr hx_gt]
  have h12 : ContinuousOn g (Iic L) := by
    rw [show Iic L = Iic 0 ∪ Icc 0 L from (Iic_union_Icc_eq_Iic hL.le).symm]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  exact continuous_of_union_Iic_Ici h12 h3

private lemma hasDerivAt_left_branch {φ : ℝ → ℝ} (hdiff : Differentiable ℝ φ) (c y : ℝ) :
    HasDerivAt (fun z ↦ -c * φ (-z)) (c * deriv φ (-y)) y :=
  (((hdiff (-y)).hasDerivAt.comp y (hasDerivAt_neg y)).const_mul (-c)).congr_deriv (by ring)

/-- Exact derivative of `collarSmoothingProfile φ c c' L` at every point `x : ℝ` when `φ` is `C¹`
with `φ 0 = 0`, `deriv φ 0 = 1`, and `0 < L`. -/
theorem hasDerivAt_collarSmoothingProfile {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hd0 : deriv φ 0 = 1) (c c' : ℝ) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    HasDerivAt (collarSmoothingProfile φ c c' L)
      (if x ≤ 0 then c * deriv φ (-x)
       else if x ≤ L then c + (c' - c) / L * x
       else c' * deriv φ (x - L)) x := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hmid_hd : ∀ y : ℝ, HasDerivAt (fun z ↦ c * z + (c' - c) / (2 * L) * z ^ 2)
      (c + (c' - c) / L * y) y := fun y ↦
    (((hasDerivAt_id y).const_mul c).add
      ((hasDerivAt_pow 2 y).const_mul ((c' - c) / (2 * L)))).congr_deriv
      (by field_simp [hL.ne']; ring)
  have hright_hd : ∀ y : ℝ, HasDerivAt (fun z ↦ (c + c') / 2 * L + c' * φ (z - L))
      (c' * deriv φ (y - L)) y := fun y ↦ by
    have hsub : HasDerivAt (fun z : ℝ ↦ z - L) 1 y := (hasDerivAt_id y).sub_const L
    have h1 := ((hdiff (y - L)).hasDerivAt.comp y hsub).congr_deriv (by ring)
    exact (h1.const_mul c').const_add ((c + c') / 2 * L)
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx_neg.le).elim)]
    exact (hasDerivAt_left_branch hdiff c x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx_neg) fun z hz ↦
        collarSmoothingProfile_of_nonpos φ c c' L hz.le)
  · simp only [le_refl, ↓reduceIte, neg_zero, hd0, mul_one]
    have hleft_w : HasDerivWithinAt (collarSmoothingProfile φ c c' L) c (Iic 0) 0 := by
      simpa [hd0] using (hasDerivAt_left_branch hdiff c 0).hasDerivWithinAt.congr
        (fun z hz ↦ collarSmoothingProfile_of_nonpos φ c c' L hz) (by simp [hφ0])
    have hmid0 : HasDerivWithinAt (fun z ↦ c * z + (c' - c) / (2 * L) * z ^ 2) c (Ico 0 L) 0 := by
      simpa using (hmid_hd 0).hasDerivWithinAt
    have hright_ico : HasDerivWithinAt (collarSmoothingProfile φ c c' L) c (Ico 0 L) 0 :=
      hmid0.congr (fun z hz ↦ by
        rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
        · simp [hφ0]
        · exact collarSmoothingProfile_of_pos_of_le φ c c' L hz_pos hz.2.le) (by simp [hφ0])
    have hunion := hleft_w.union (hright_ico.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hL))
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hx_pos (not_lt.mpr h))]
    rcases lt_trichotomy x L with hx_lt | hx_eq | hx_gt
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx_lt.le).elim)]
      exact (hmid_hd x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx_pos, hx_lt⟩) fun z hz ↦
          collarSmoothingProfile_of_pos_of_le φ c c' L hz.1 hz.2.le)
    · subst hx_eq
      rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
      have hleft_ioc : HasDerivWithinAt (collarSmoothingProfile φ c c' x)
          (c + (c' - c) / x * x) (Ioc 0 x) x :=
        (hmid_hd x).hasDerivWithinAt.congr
          (fun z hz ↦ collarSmoothingProfile_of_pos_of_le φ c c' x hz.1 hz.2)
          (collarSmoothingProfile_of_pos_of_le φ c c' x hL le_rfl)
      have hright_w : HasDerivWithinAt (collarSmoothingProfile φ c c' x)
          (c + (c' - c) / x * x) (Ici x) x := by
        rw [show c + (c' - c) / x * x = c' * deriv φ (x - x) by
          rw [sub_self, hd0, mul_one]; field_simp [hL.ne']; ring]
        exact (hright_hd x).hasDerivWithinAt.congr (fun z hz ↦ by
          rcases eq_or_lt_of_le hz with rfl | hz_gt
          · rw [collarSmoothingProfile_at_length φ hL.le hφ0]; simp [hφ0]
          · exact collarSmoothingProfile_of_lt φ c c' x (hL.trans hz_gt) hz_gt)
          (by rw [collarSmoothingProfile_at_length φ hL.le hφ0]; simp [hφ0])
      have hunion := (hleft_ioc.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hL)).union hright_w
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hx_gt (not_lt.mpr h))]
      exact (hright_hd x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx_gt) fun z hz ↦
          collarSmoothingProfile_of_lt φ c c' L (hL.trans hz) hz)

/-- When `φ` is `C¹` with `φ 0 = 0`, `deriv φ 0 = 1`, and `0 < L`, the collar smoothing profile
`collarSmoothingProfile φ c c' L` is globally `C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_one_collarSmoothingProfile {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hd0 : deriv φ 0 = 1) (c c' : ℝ) {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ 1 (collarSmoothingProfile φ c c' L) := by
  rw [contDiff_one_iff_deriv]
  have hhd := hasDerivAt_collarSmoothingProfile hφ hφ0 hd0 c c' hL
  refine ⟨fun x ↦ (hhd x).differentiableAt, ?_⟩
  rw [show deriv (collarSmoothingProfile φ c c' L) = collarSmoothingDeriv φ c c' L from
    funext fun x ↦ (hhd x).deriv]
  exact continuous_collarSmoothingDeriv hφ hd0 c c' hL

/-- Degenerate `L = 0, c = c'` case: `collarSmoothingProfile φ c c 0` is `C¹` when `φ` is `C¹`
with `φ 0 = 0`. -/
theorem contDiff_one_collarSmoothingProfile_of_zero_of_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = 0) (c : ℝ) :
    ContDiff ℝ 1 (collarSmoothingProfile φ c c 0) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hdφ : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then c * deriv φ (-x) else c * deriv φ x
  have hhd : ∀ x, HasDerivAt (collarSmoothingProfile φ c c 0) (g x) x := fun x ↦ by
    have hright : ∀ y : ℝ, HasDerivAt (fun z ↦ c * φ z) (c * deriv φ y) y :=
      fun y ↦ ((hdiff y).hasDerivAt).const_mul c
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · simpa [g, hx_neg.le] using (hasDerivAt_left_branch hdiff c x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx_neg) fun z hz ↦
          collarSmoothingProfile_of_nonpos φ c c 0 hz.le)
    · have hleft_w : HasDerivWithinAt (collarSmoothingProfile φ c c 0) (c * deriv φ 0)
          (Iic 0) 0 := by
        simpa using (hasDerivAt_left_branch hdiff c 0).hasDerivWithinAt.congr
          (fun z hz ↦ collarSmoothingProfile_of_nonpos φ c c 0 hz) (by simp [hφ0])
      have hright_w : HasDerivWithinAt (collarSmoothingProfile φ c c 0) (c * deriv φ 0)
          (Ici 0) 0 :=
        (hright 0).hasDerivWithinAt.congr (fun z hz ↦ by
          rcases eq_or_lt_of_le hz with rfl | hz_pos
          · simp [hφ0]
          · simp [collarSmoothingProfile_of_lt φ c c 0 hz_pos hz_pos]) (by simp [hφ0])
      have hunion := hleft_w.union hright_w
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; simpa [g] using hunion
    · simpa [g, not_le.mpr hx_pos] using (hright x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx_pos) fun z hz ↦ by
          simpa using collarSmoothingProfile_of_lt φ c c 0 hz hz)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hhd x).differentiableAt, ?_⟩
  rw [show deriv (collarSmoothingProfile φ c c 0) = g from funext fun x ↦ (hhd x).deriv]
  have h1 : ContinuousOn g (Iic 0) :=
    (Continuous.continuousOn (show Continuous (fun x ↦ c * deriv φ (-x)) by fun_prop)).congr
      fun x hx ↦ by simp [g, show x ≤ 0 from hx]
  have h2 : ContinuousOn g (Ici 0) :=
    (Continuous.continuousOn (show Continuous (fun x ↦ c * deriv φ x) by fun_prop)).congr
      fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [g]
      · simp [g, not_le.mpr hx_pos]
  exact continuous_of_union_Iic_Ici h1 h2

/-- Piecewise second derivative of `collarSmoothingProfile φ c c' L` on `(-∞, 0)`. -/
theorem hasDerivAt_deriv_collarSmoothingProfile_of_neg {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : φ 0 = 0) (hd0 : deriv φ 0 = 1) (c c' : ℝ) {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : x < 0) :
    HasDerivAt (deriv (collarSmoothingProfile φ c c' L)) (-c * deriv (deriv φ) (-x)) x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hd_diff : Differentiable ℝ (deriv φ) :=
    (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv.mp hφ).2.2)).1
  have hev : deriv (collarSmoothingProfile φ c c' L) =ᶠ[𝓝 x] fun z ↦ c * deriv φ (-z) :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun z hz ↦ by
      rw [(hasDerivAt_collarSmoothingProfile hφ1 hφ0 hd0 c c' hL z).deriv,
        ite_eq_left_iff.mpr fun h ↦ (h hz.le).elim]
  have h1 : HasDerivAt (fun z ↦ deriv φ (-z)) (-deriv (deriv φ) (-x)) x :=
    ((hd_diff (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  exact ((h1.const_mul c).congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- Piecewise second derivative of `collarSmoothingProfile φ c c' L` on `(0, L)`: it equals the
constant `(c' - c) / L`. -/
theorem hasDerivAt_deriv_collarSmoothingProfile_of_mem_Ioo {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = 0) (hd0 : deriv φ 0 = 1) (c c' : ℝ) {L : ℝ} (hL : 0 < L)
    {x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    HasDerivAt (deriv (collarSmoothingProfile φ c c' L)) ((c' - c) / L) x := by
  have hev : deriv (collarSmoothingProfile φ c c' L) =ᶠ[𝓝 x] fun z ↦ c + (c' - c) / L * z :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx0, hxL⟩) fun z hz ↦ by
      rw [(hasDerivAt_collarSmoothingProfile hφ hφ0 hd0 c c' hL z).deriv,
        ite_eq_right_iff.mpr fun h ↦ absurd hz.1 (not_lt.mpr h),
        ite_eq_left_iff.mpr fun h ↦ (h hz.2.le).elim]
  have hlin : HasDerivAt (fun z ↦ c + (c' - c) / L * z) ((c' - c) / L) x := by
    simpa using ((hasDerivAt_id x).const_mul ((c' - c) / L)).const_add c
  exact hlin.congr_of_eventuallyEq hev

/-- Piecewise second derivative of `collarSmoothingProfile φ c c' L` on `(L, ∞)`. -/
theorem hasDerivAt_deriv_collarSmoothingProfile_of_gt {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : φ 0 = 0) (hd0 : deriv φ 0 = 1) (c c' : ℝ) {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : L < x) :
    HasDerivAt (deriv (collarSmoothingProfile φ c c' L)) (c' * deriv (deriv φ) (x - L)) x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hd_diff : Differentiable ℝ (deriv φ) :=
    (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv.mp hφ).2.2)).1
  have hev : deriv (collarSmoothingProfile φ c c' L) =ᶠ[𝓝 x] fun z ↦ c' * deriv φ (z - L) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun z hz ↦ by
      rw [(hasDerivAt_collarSmoothingProfile hφ1 hφ0 hd0 c c' hL z).deriv,
        ite_eq_right_iff.mpr fun h ↦ absurd (hL.trans hz) (not_lt.mpr h),
        ite_eq_right_iff.mpr fun h ↦ absurd hz (not_lt.mpr h)]
  have hsub : HasDerivAt (fun z : ℝ ↦ z - L) 1 x := (hasDerivAt_id x).sub_const L
  have h1 : HasDerivAt (fun z ↦ deriv φ (z - L)) (deriv (deriv φ) (x - L)) x := by
    have hc := (hd_diff (x - L)).hasDerivAt.comp x hsub
    rw [mul_one] at hc
    exact hc
  exact (h1.const_mul c').congr_of_eventuallyEq hev

/-- On the transition collar `(0, L)`, the magnitude of the second derivative equals `|c' - c| / L`,
so the slope-matching curvature error vanishes as `L → ∞`. -/
theorem abs_secondDeriv_collarSmoothingProfile_Ioo {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = 0) (hd0 : deriv φ 0 = 1) (c c' : ℝ) {L : ℝ} (hL : 0 < L)
    {x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    |deriv (deriv (collarSmoothingProfile φ c c' L)) x| = |c' - c| / L := by
  rw [(hasDerivAt_deriv_collarSmoothingProfile_of_mem_Ioo hφ hφ0 hd0 c c' hL hx0 hxL).deriv,
    abs_div, abs_of_pos hL]

/-- Explicit smooth cutoff bump `φ(x) = x (1 - smoothTransition (x - 1))` satisfying `φ 0 = 0`,
`φ'(0) = 1`, and `φ(x) = 0` for all `x ≥ 2`, witnessing `collarSmoothingProfile`. -/
def collarBump (x : ℝ) : ℝ :=
  x * (1 - Real.smoothTransition (x - 1))

theorem collarBump_def (x : ℝ) :
    collarBump x = x * (1 - Real.smoothTransition (x - 1)) :=
  rfl

theorem contDiff_collarBump : ContDiff ℝ ∞ collarBump :=
  contDiff_id.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

@[simp]
theorem collarBump_zero : collarBump 0 = 0 := by
  simp [collarBump_def]

@[simp]
theorem deriv_collarBump_zero : deriv collarBump 0 = 1 := by
  have hev : collarBump =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
    have hy1 : y - 1 ≤ 0 := sub_nonpos.mpr (mem_Iio.mp hy).le
    rw [collarBump_def, Real.smoothTransition.zero_of_nonpos hy1, sub_zero, mul_one, id_eq]
  rw [hev.deriv_eq, deriv_id']

theorem collarBump_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) : collarBump x = 0 := by
  rw [collarBump_def, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

/-- The explicit witness `collarSmoothingProfile collarBump c c' L` is `C¹` for every `L > 0`. -/
theorem contDiff_one_collarSmoothingProfile_collarBump (c c' : ℝ) {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ 1 (collarSmoothingProfile collarBump c c' L) :=
  contDiff_one_collarSmoothingProfile (contDiff_collarBump.of_le (by simp)) collarBump_zero
    deriv_collarBump_zero c c' hL

end CollarSmoothingProfile

/-! ### 3. Two-Dimensional Normal-Coordinate Comparison Inequalities -/

section TwoDimTaylorConverse

/-- **Exact 2D normal-coordinate comparison inequality**: whenever `R_z < 2 K` and `r₀ > 0`, there
exists `α ∈ (0, 1)` satisfying both `1 / (α r₀) - K α r₀ / 3 < 1 / r₀ - R_z r₀ / 6` and
`α² (1 - K α² r² / 3) < 1 - R_z r² / 6` for every `r`. -/
theorem exists_alpha_twoDim_converse {R_z K r₀ : ℝ} (hR : R_z < 2 * K) (hr₀ : 0 < r₀) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      1 / (α * r₀) - K * α * r₀ / 3 < 1 / r₀ - R_z * r₀ / 6 ∧
      ∀ r : ℝ, α ^ 2 * (1 - K * α ^ 2 * r ^ 2 / 3) < 1 - R_z * r ^ 2 / 6 := by
  have ht1 : Tendsto (fun α : ℝ ↦ 1 / (α * r₀) - K * α * r₀ / 3) (𝓝[<] 1)
      (𝓝 (1 / (1 * r₀) - K * 1 * r₀ / 3)) :=
    Tendsto.mono_left ((tendsto_const_nhds.div (tendsto_id.mul tendsto_const_nhds)
      (by simp [hr₀.ne'])).sub (((tendsto_const_nhds.mul tendsto_id).mul
      tendsto_const_nhds).div_const 3)) nhdsWithin_le_nhds
  have hev1 : ∀ᶠ α in 𝓝[<] (1 : ℝ), 1 / (α * r₀) - K * α * r₀ / 3 < 1 / r₀ - R_z * r₀ / 6 :=
    ht1.eventually (gt_mem_nhds (by rw [one_mul, mul_one]; nlinarith))
  have ht2 : Tendsto (fun α : ℝ ↦ K * α ^ 4 / 3) (𝓝[<] 1) (𝓝 (K * (1 : ℝ) ^ 4 / 3)) :=
    Tendsto.mono_left ((tendsto_const_nhds.mul (tendsto_id.pow 4)).div_const 3) nhdsWithin_le_nhds
  have hev2 : ∀ᶠ α in 𝓝[<] (1 : ℝ), R_z / 6 < K * α ^ 4 / 3 :=
    ht2.eventually (lt_mem_nhds (by norm_num; linarith))
  have hev_pos : ∀ᶠ α in 𝓝[<] (1 : ℝ), (0 : ℝ) < α :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds one_pos)
  obtain ⟨α, hα_pos, hα_lt, hα_mc, hα_met⟩ :=
    (hev_pos.and ((eventually_nhdsWithin_of_forall fun _ h ↦ h).and (hev1.and hev2))).exists
  change α < 1 at hα_lt
  refine ⟨α, hα_pos, hα_lt, hα_mc, fun r ↦ ?_⟩
  have hsq : α ^ 2 < 1 := by nlinarith
  have hquad : R_z / 6 * r ^ 2 ≤ K * α ^ 4 / 3 * r ^ 2 :=
    mul_le_mul_of_nonneg_right hα_met.le (sq_nonneg r)
  calc α ^ 2 * (1 - K * α ^ 2 * r ^ 2 / 3)
      = α ^ 2 - K * α ^ 4 / 3 * r ^ 2 := by ring
    _ ≤ α ^ 2 - R_z / 6 * r ^ 2 := by linarith
    _ < 1 - R_z * r ^ 2 / 6 := by linarith

/-- **Taylor-remainder 2D normal-coordinate comparison**: given remainders controlled by
`|h_err r| ≤ C r²` and `|g_err r| ≤ C |r|³`, when `R_z < 2 K` there exist `r₀ > 0` and
`α ∈ (0, 1)` satisfying both inequalities with the remainder terms included. -/
theorem exists_radius_alpha_twoDim_converse_with_error
    {R_z K C : ℝ} (hC : 0 ≤ C) (hR : R_z < 2 * K) {h_err g_err : ℝ → ℝ}
    (hh : ∀ r : ℝ, 0 < r → |h_err r| ≤ C * r ^ 2)
    (hg : ∀ r : ℝ, |g_err r| ≤ C * |r| ^ 3) :
    ∃ r₀ > 0, ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      1 / (α * r₀) - K * α * r₀ / 3 < 1 / r₀ - R_z * r₀ / 6 + h_err r₀ ∧
      ∀ r ∈ Icc 0 r₀, α ^ 2 * (1 - K * α ^ 2 * r ^ 2 / 3) < 1 - R_z * r ^ 2 / 6 + g_err r := by
  let δ : ℝ := 2 * K - R_z
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let η : ℝ := min (1 / 4) (δ / 24)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_q : η ≤ 1 / 4 := min_le_left _ _
  have hη_δ : η ≤ δ / 24 := min_le_right _ _
  let r₀ : ℝ := min 1 (min (η / (2 * (C + 1))) (min (δ / (24 * (|K| + 1))) (δ / (24 * (C + 1)))))
  have hr₀ : 0 < r₀ := lt_min one_pos (lt_min (div_pos hη_pos (by positivity))
    (lt_min (div_pos hδ (by positivity)) (div_pos hδ (by positivity))))
  have hr₀_one : r₀ ≤ 1 := min_le_left _ _
  have hfrac_le {a b k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hb : 0 ≤ b)
      (hle : r₀ ≤ b / (k * (a + 1))) : a * r₀ ≤ b / k := by
    have h1 := mul_le_mul_of_nonneg_left hle ha
    have h2 : a * (b / (k * (a + 1))) ≤ b / k := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hk]; nlinarith
    exact h1.trans h2
  have hC_η : C * r₀ ≤ η / 2 :=
    hfrac_le hC two_pos hη_pos.le ((min_le_right _ _).trans (min_le_left _ _))
  have hK_δ : |K| * r₀ ≤ δ / 24 := hfrac_le (abs_nonneg K) (by norm_num) hδ.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hC_δ : C * r₀ ≤ δ / 24 := hfrac_le hC (by norm_num) hδ.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let α : ℝ := 1 - η * r₀ ^ 2
  have hr2_le1 : r₀ ^ 2 ≤ 1 := by nlinarith
  have hηr2_pos : 0 < η * r₀ ^ 2 := mul_pos hη_pos (sq_pos_of_pos hr₀)
  have hηr2_le : η * r₀ ^ 2 ≤ 1 / 4 := by nlinarith
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 := by dsimp only [α]; linarith
  have hα_ge : (3 : ℝ) / 4 ≤ α := by dsimp only [α]; linarith
  have h1α : 1 - α = η * r₀ ^ 2 := by dsimp only [α]; ring
  have hδr₀ : 0 < δ * r₀ := mul_pos hδ hr₀
  refine ⟨r₀, hr₀, α, hα_pos, hα_lt, ?_, ?_⟩
  · have h_inv : 1 / (α * r₀) - 1 / r₀ ≤ 4 / 3 * η * r₀ := by
      rw [show 1 / (α * r₀) - 1 / r₀ = (1 - α) / (α * r₀) by field_simp [hα_pos.ne', hr₀.ne'],
        h1α, show η * r₀ ^ 2 / (α * r₀) = η * r₀ / α by field_simp [hα_pos.ne', hr₀.ne'],
        div_le_iff₀ hα_pos]
      have : 0 ≤ η * r₀ := (mul_pos hη_pos hr₀).le
      nlinarith
    have h_inv_δ : 4 / 3 * η * r₀ ≤ δ * r₀ / 18 := by
      have h1 : 4 / 3 * η ≤ δ / 18 := by linarith
      linarith [mul_le_mul_of_nonneg_right h1 hr₀.le]
    have hK_diff : K * (1 - α) * r₀ / 3 ≤ δ * r₀ / 72 := by
      have habs : |K| * (1 - α) ≤ δ / 24 := by
        rw [h1α]
        calc |K| * (η * r₀ ^ 2) = (|K| * r₀) * (η * r₀) := by ring
          _ ≤ (δ / 24) * (1 / 4 * 1) :=
              mul_le_mul hK_δ (by nlinarith) (by positivity) (by positivity)
          _ ≤ δ / 24 := by linarith
      have h1 : K * (1 - α) ≤ |K| * (1 - α) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
      have h2 : K * (1 - α) * r₀ ≤ (δ / 24) * r₀ :=
        mul_le_mul_of_nonneg_right (h1.trans habs) hr₀.le
      linarith
    have herr : -h_err r₀ ≤ δ * r₀ / 24 := by
      have h2 := hh r₀ hr₀
      have h3 : C * r₀ ^ 2 ≤ (δ / 24) * r₀ := by nlinarith
      linarith [neg_le_abs (h_err r₀)]
    have hid : 1 / (α * r₀) - K * α * r₀ / 3 - (1 / r₀ - R_z * r₀ / 6 + h_err r₀) =
        (1 / (α * r₀) - 1 / r₀) + K * (1 - α) * r₀ / 3 - δ * r₀ / 6 - h_err r₀ := by
      dsimp only [δ]; ring
    linarith
  · intro r ⟨hr0, hr_le⟩
    have h1_α : η * r₀ ^ 2 ≤ 1 - α ^ 2 := by dsimp only [α]; nlinarith
    have hg_b : -g_err r ≤ C * r ^ 3 := by
      have h2 := hg r; rw [abs_of_nonneg hr0] at h2; linarith [neg_le_abs (g_err r)]
    have hCr_b : C * r ^ 3 ≤ η / 2 * r₀ ^ 2 := by
      calc C * r ^ 3 ≤ C * r₀ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_le 3) hC
        _ = (C * r₀) * r₀ ^ 2 := by ring
        _ ≤ (η / 2) * r₀ ^ 2 := mul_le_mul_of_nonneg_right hC_η (sq_nonneg _)
    have hcurv : R_z / 6 - K * α ^ 4 / 3 ≤ -δ / 12 := by
      have h0α4 : 0 ≤ 1 - α ^ 4 := by nlinarith
      have hα4 : 1 - α ^ 4 ≤ 4 * η * r₀ := by
        have hfact : 1 - α ^ 4 = (1 - α) * ((1 + α) * (1 + α ^ 2)) := by ring
        have h4 : (1 + α) * (1 + α ^ 2) ≤ 4 := by nlinarith
        calc 1 - α ^ 4 ≤ (η * r₀ ^ 2) * 4 := by
              rw [hfact, h1α]; exact mul_le_mul_of_nonneg_left h4 hηr2_pos.le
          _ = 4 * η * r₀ * r₀ := by ring
          _ ≤ 4 * η * r₀ * 1 := mul_le_mul_of_nonneg_left hr₀_one (by positivity)
          _ = 4 * η * r₀ := by ring
      have hK_diff : |K| * (1 - α ^ 4) / 3 ≤ δ / 12 := by
        calc |K| * (1 - α ^ 4) / 3 ≤ |K| * (4 * η * r₀) / 3 := by
              have := mul_le_mul_of_nonneg_left hα4 (abs_nonneg K); linarith
          _ = (|K| * r₀) * (4 * η) / 3 := by ring
          _ ≤ (δ / 24) * 1 / 3 := by
              have h4η : 4 * η ≤ 1 := by linarith
              linarith [mul_le_mul hK_δ h4η (by positivity) (by positivity)]
          _ ≤ δ / 12 := by linarith
      have hK_le : K * (1 - α ^ 4) / 3 ≤ |K| * (1 - α ^ 4) / 3 := by
        linarith [mul_le_mul_of_nonneg_right (le_abs_self K) h0α4]
      have hsub : R_z / 6 - K * α ^ 4 / 3 = -δ / 6 + K * (1 - α ^ 4) / 3 := by
        dsimp only [δ]; ring
      linarith
    have hprod : (R_z / 6 - K * α ^ 4 / 3) * r ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)
    have hid : α ^ 2 * (1 - K * α ^ 2 * r ^ 2 / 3) - (1 - R_z * r ^ 2 / 6 + g_err r) =
        -(1 - α ^ 2) + (R_z / 6 - K * α ^ 4 / 3) * r ^ 2 - g_err r := by ring
    linarith

end TwoDimTaylorConverse

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma norm_euclideanThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma inner_euclideanThree (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- **Negative-definite Riccati/trace witness** on `ℝ³` (`Ric = -id`, `trace = -3 < 0`). -/
theorem ricci_negId_euclideanThree_witness :
    let Ric : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := -LinearMap.id
    Ric.IsSymmetric ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Ric = -3 ∧
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
      inner ℝ (Ric v) v < ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 0 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Ric - 2 * inner ℝ (Ric v) v <
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) *
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2) * 0 := by
  let Ric : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := -LinearMap.id
  have hsymm : Ric.IsSymmetric := fun u v ↦ by simp [Ric]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Ric = -3 := by
    simp [Ric, LinearMap.trace_id]
  have hfin : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [finrank_euclideanSpace_fin]
  have hR : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Ric <
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) *
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 0 := by rw [htr]; norm_num
  refine ⟨hsymm, htr, exists_unit_ricci_lt_and_sub_two_ricci_lt hfin hsymm 0 hR⟩

/-- **Indefinite Riccati/trace witness** on `ℝ³` with `K = 0` (`Ric = diag(1, -1, -1)`, top
eigenvalue `1 > 0`, `trace = -1 < 0`): explicit unit vector `v = (√2, √3, 0) / √5`. -/
theorem ricci_indef_euclideanThree_witness :
    let Ric : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1, -x 2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    Ric.IsSymmetric ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Ric = -1 ∧
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ inner ℝ (Ric v) v < 0 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Ric - 2 * inner ℝ (Ric v) v < 0 := by
  let Ric : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1, -x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hsymm : Ric.IsSymmetric := fun u v ↦ by
    rw [inner_euclideanThree, inner_euclideanThree]; simp [Ric]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) Ric = -1 := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [LinearMap.trace_eq_sum_inner Ric b, Fin.sum_univ_three]
    have hb (i : Fin 3) : b i = EuclideanSpace.single i 1 := by
      ext j; simp [b, PiLp.single_apply, eq_comm]
    simp only [hb, inner_euclideanThree, Ric, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.single_apply]; norm_num
  let v : EuclideanSpace ℝ (Fin 3) := (1 / Real.sqrt 5) •
    (Real.sqrt 2 • EuclideanSpace.single 0 1 + Real.sqrt 3 • EuclideanSpace.single 1 1)
  have hv0 : v 0 = Real.sqrt 2 / Real.sqrt 5 := by simp [v, div_eq_inv_mul, mul_comm]
  have hv1 : v 1 = Real.sqrt 3 / Real.sqrt 5 := by simp [v, div_eq_inv_mul, mul_comm]
  have hv2 : v 2 = 0 := by simp [v]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [norm_euclideanThree, hv0, hv1, hv2, div_pow, div_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg v]
  have hquad : inner ℝ (Ric v) v = -1 / 5 := by
    rw [inner_euclideanThree]
    simp only [Ric, LinearMap.coe_mk, AddHom.coe_mk, hv0, hv1, hv2]
    calc (Real.sqrt 2 / Real.sqrt 5) * (Real.sqrt 2 / Real.sqrt 5) +
          (-(Real.sqrt 3 / Real.sqrt 5)) * (Real.sqrt 3 / Real.sqrt 5) + (-0) * 0
        = (Real.sqrt 2 ^ 2 - Real.sqrt 3 ^ 2) / Real.sqrt 5 ^ 2 := by ring
      _ = -1 / 5 := by
          rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
  refine ⟨hsymm, htr, v, hv_norm, ?_, ?_⟩ <;> linarith

/-- **Sharpness counterexample for `R < n (n - 1) K`**: on `ℝ³` with `K = 0` and `Ric = 0`
(`trace = 0`), no unit vector satisfies `⟪Ric v, v⟫ < 0`. -/
theorem not_exists_unit_ricci_lt_zero_of_zero :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
      inner ℝ ((0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) v) v < 0 := by
  rintro ⟨v, _, hv⟩; simp at hv

/-- **Sharpness counterexample for `R < n (n - 1) K`**: on `ℝ³` with `K = 0` and `Ric = id`
(`trace = 3 > 0`), no unit vector satisfies `⟪Ric v, v⟫ < 0`. -/
theorem not_exists_unit_ricci_lt_zero_of_id :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
      inner ℝ ((LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) v) v <
        0 := by
  rintro ⟨v, hv_norm, hv⟩
  rw [LinearMap.id_apply, real_inner_self_eq_norm_sq, hv_norm, one_pow] at hv; norm_num at hv

/-- **Sharpness counterexample for `3 ≤ finrank` in the Riccati/trace lemma**: on `ℝ²` with
`Ric = 0` and `K = 1`, `trace Ric = 0 < 2 * (2 - 1) * 1`, yet strict `<` fails for
`trace Ric - 2 ⟪Ric v, v⟫ < (2 - 1)(2 - 2) * 1`. -/
theorem not_exists_unit_ricci_lt_and_sub_two_ricci_lt_fin_two :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) <
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * 1 ∧
    ¬ ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧
      inner ℝ ((0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) v) v <
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) -
        2 * inner ℝ ((0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) v) v <
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) *
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 2) * 1 := by
  refine ⟨by simp, ?_⟩
  rintro ⟨v, _, _, h2⟩; simp at h2

/-- **Sharpness counterexample for `L > 0` in `collarSmoothingProfile`**: when `L = 0` and `c ≠ c'`,
`collarSmoothingProfile collarBump c c' 0` is not differentiable at `0`. -/
theorem not_differentiableAt_collarSmoothingProfile_zero {c c' : ℝ} (hne : c ≠ c') :
    ¬ DifferentiableAt ℝ (collarSmoothingProfile collarBump c c' 0) 0 := by
  intro hd
  have hdiff : Differentiable ℝ collarBump :=
    (contDiff_collarBump.of_le (by simp)).differentiable one_ne_zero
  have hleft_base : HasDerivAt (fun z : ℝ ↦ -c * collarBump (-z)) c 0 := by
    have h1 := ((hdiff (-0)).hasDerivAt.comp 0 (hasDerivAt_neg 0)).congr_deriv
      (show deriv collarBump (-0) * -1 = -deriv collarBump (-0) by ring)
    rw [neg_zero, deriv_collarBump_zero] at h1
    exact (h1.const_mul (-c)).congr_deriv (by ring)
  have hright_base : HasDerivAt (fun z : ℝ ↦ c' * collarBump z) c' 0 := by
    simpa [deriv_collarBump_zero] using (hdiff 0).hasDerivAt.const_mul c'
  have hleft_w : HasDerivWithinAt (collarSmoothingProfile collarBump c c' 0) c (Iic 0) 0 :=
    hleft_base.hasDerivWithinAt.congr
      (fun z hz ↦ collarSmoothingProfile_of_nonpos collarBump c c' 0 hz) (by simp)
  have hright_w : HasDerivWithinAt (collarSmoothingProfile collarBump c c' 0) c' (Ici 0) 0 :=
    hright_base.hasDerivWithinAt.congr (fun z hz ↦ by
      rcases eq_or_lt_of_le hz with rfl | hz_pos
      · simp
      · simp [collarSmoothingProfile_of_lt collarBump c c' 0 hz_pos hz_pos]) (by simp)
  have hc1 := hleft_w.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hc2 := hright_w.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hd1 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hd2 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hd1] at hc1; rw [hd2] at hc2
  rw [← hc1, hc2] at hne; exact hne rfl

/-- **Concrete 2D normal-coordinate comparison witness**: for `R_z = 0`, `K = 1`, `r₀ = 1`,
`α = 9 / 10` explicitly satisfies both comparison inequalities. -/
theorem twoDim_converse_witness :
    (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) < 1 ∧
      1 / ((9 / 10 : ℝ) * 1) - 1 * (9 / 10) * 1 / 3 < 1 / 1 - 0 * 1 / 6 ∧
      ∀ r : ℝ, (9 / 10 : ℝ) ^ 2 * (1 - 1 * (9 / 10) ^ 2 * r ^ 2 / 3) < 1 - 0 * r ^ 2 / 6 :=
  ⟨by norm_num, by norm_num, by norm_num, fun r ↦ by nlinarith [sq_nonneg r]⟩

/-- **Sharpness counterexample for `R_z < 2 K`**: when `2 * K ≤ R_z` and `0 ≤ K`, no `α ∈ (0, 1)`
satisfies the 2D mean-curvature comparison inequality for any `r₀ > 0`. -/
theorem not_exists_alpha_twoDim_converse_of_ge {R_z K r₀ : ℝ}
    (hK : 0 ≤ K) (hR : 2 * K ≤ R_z) (hr₀ : 0 < r₀) :
    ¬ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      1 / (α * r₀) - K * α * r₀ / 3 < 1 / r₀ - R_z * r₀ / 6 := by
  rintro ⟨α, hα_pos, hα_lt, hmc⟩
  have h1 : 1 / r₀ < 1 / (α * r₀) := by
    rw [div_lt_div_iff₀ hr₀ (mul_pos hα_pos hr₀), one_mul, one_mul]
    exact mul_lt_of_lt_one_left hr₀ hα_lt
  have hKa : K * α ≤ K := mul_le_of_le_one_right hK hα_lt.le
  have h2 : K * α * r₀ / 3 ≤ R_z * r₀ / 6 := by nlinarith
  linarith


end WitnessesAndSharpness

end TauCeti.Manifold

end
