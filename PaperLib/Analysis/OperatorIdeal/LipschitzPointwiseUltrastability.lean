/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LipschitzMaximalIdeal
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Pointwise Lower Semicontinuity and Ultrastability of Maximal Lipschitz Ideals

This module proves the Albarracín–Turco converse under pointwise lower semicontinuity: every
maximal Banach Lipschitz ideal whose ideal gauges are pointwise lower semicontinuous on uniformly
Lipschitz nets is ultrastable. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NormedSpace.BanachLipschitzIdeal.PointwiseLsc`: pointwise lower semicontinuity of a
  Banach Lipschitz ideal along uniformly Lipschitz nets, with characterization
  `PaperLib.NormedSpace.BanachLipschitzIdeal.pointwiseLsc_iff` and eliminator
  `PaperLib.NormedSpace.BanachLipschitzIdeal.PointwiseLsc.enorm_le_liminf`.

## Main results

* `PaperLib.NormedSpace.BanachLipschitzIdeal.isUltrastable_of_isMaximal_of_pointwiseLsc`: every
  maximal Banach Lipschitz ideal satisfying `PointwiseLsc` is ultrastable.

## Implementation notes

The proof proceeds in three stages:

1. **Finite-dimensional subspace lifting** (`exists_finSubspace_ultraproduct_lifting`): any
   finite-dimensional subspace `Z` of a Banach ultraproduct `(X i)_𝒰` lifts along `𝒰` to bounded
   linear maps `T i : Z.Space →L[𝕜] X i` with `‖T i‖ ≤ 1 + ε` eventually.
2. **Cofinite-dimensional quotient lifting** (`exists_cofinQuot_ultraproduct_lifting`): for a
   contractive projection `q_G : (E i)_𝒰 →L[𝕜] G` onto a finite-dimensional quotient `G` and a
   finite-dimensional subspace `W` lifted by `U i : W →L[𝕜] E i`, a geometric Hahn–Banach
   separation argument, compactness on the unit sphere of `(W →L[𝕜] G)*`, and a finite `ε`-net
   approximation on the closed unit ball of `G*` produce bounded linear maps `Q : E i →L[𝕜] G`
   with `‖Q‖ ≤ 1 + r` and `‖Q.comp (U i) - q_G.comp W_incl‖ ≤ r` eventually along `𝒰`.
3. **Directed net approximation** (`exists_finDim_approximant` and
   `isUltrastable_of_isMaximal_of_pointwiseLsc`): directing pairs `(s, δ)` of finite subsets
   `s : Finset Z.Space` and tolerances `δ ∈ (0, 1 / 12]` yields a uniformly Lipschitz net in
   `PointedLipschitz Z.Space Y.Quot` converging pointwise to `q_Y ∘ f_𝒰 ∘ ι_Z`, to which
   `PointwiseLsc` applies. Note that `PointwiseLsc` is stated for all Banach pairs `(X, E)` while
   the proof invokes it only on the finite-dimensional components `(Z.Space, Y.Quot)`.

## References

* S. Heinrich, *Ultraproducts in Banach space theory* (1980), Journal für die reine und angewandte
  Mathematik 313, 72--104, doi:10.1515/crll.1980.313.72.
* A. Pietsch, *Operator Ideals* (1980), North-Holland Mathematical Library 20, Chapter 8, ISBN
  0-444-85293-X.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), McGraw-Hill, Chapter 3, ISBN 0-07-054236-8,
  Zbl 0867.46001.
* J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators* (1995), Cambridge Studies in
  Advanced Mathematics 43, Chapter 8, doi:10.1017/cbo9780511526138, ISBN 0-521-43168-9.
* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016), Graduate
  Texts in Mathematics 233, ISBN 3-319-31557-9.
* D. Achour, P. Rueda, E. A. Sánchez-Pérez, and R. Yahi, *Lipschitz operator ideals and the
  approximation property* (2016), Journal of Mathematical Analysis and Applications 436, 217--236.
* Albarracín and P. Turco, *On the Lipschitz operator ideal Lip₀ ∘ A ∘ Lip₀* (2024), Studia
  Mathematica 277, 243--269.

## Tags

Lipschitz operator ideal, Banach ultraproduct, ultrastability, maximal ideal, lower semicontinuity
-/

public section

noncomputable section

open Filter Metric Set Topology NormedSpace
open scoped BigOperators ENNReal NNReal

universe u v

namespace PaperLib.NormedSpace.BanachLipschitzIdeal

section Properties

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Pointwise lower semicontinuity of a Banach Lipschitz ideal on uniformly Lipschitz nets: for
every proper filter `l` and every uniformly Lipschitz net `g_net : ι → PointedLipschitz X E`
converging pointwise to `g` between Banach spaces `X` and `E`,
`𝒜.enorm g ≤ l.liminf (fun a ↦ 𝒜.enorm (g_net a))`. -/
def PointwiseLsc (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) : Prop :=
  ∀ {ι : Type v} (l : Filter ι) [l.NeBot] {X E : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (g_net : ι → PointedLipschitz X E) (g : PointedLipschitz X E),
    BddAbove (Set.range fun a ↦ ‖g_net a‖) →
    (∀ z, Tendsto (fun a ↦ g_net a z) l (𝓝 (g z))) →
    𝒜.enorm g ≤ l.liminf fun a ↦ 𝒜.enorm (g_net a)

/-- Characterization of `PointwiseLsc` for external module callers. -/
theorem pointwiseLsc_iff (𝒜 : BanachLipschitzIdeal.{u, v} 𝕜) :
    PointwiseLsc 𝒜 ↔
      ∀ {ι : Type v} (l : Filter ι) [l.NeBot] {X E : Type v}
        [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
        (g_net : ι → PointedLipschitz X E) (g : PointedLipschitz X E),
        BddAbove (Set.range fun a ↦ ‖g_net a‖) →
        (∀ z, Tendsto (fun a ↦ g_net a z) l (𝓝 (g z))) →
        𝒜.enorm g ≤ l.liminf fun a ↦ 𝒜.enorm (g_net a) := Iff.rfl

/-- Apply pointwise lower semicontinuity to a uniformly Lipschitz pointwise convergent net. -/
theorem PointwiseLsc.enorm_le_liminf {𝒜 : BanachLipschitzIdeal.{u, v} 𝕜}
    (hlsc : PointwiseLsc 𝒜) {ι : Type v} (l : Filter ι) [l.NeBot] {X E : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (g_net : ι → PointedLipschitz X E) (g : PointedLipschitz X E)
    (hbdd : BddAbove (Set.range fun a ↦ ‖g_net a‖))
    (htend : ∀ z, Tendsto (fun a ↦ g_net a z) l (𝓝 (g z))) :
    𝒜.enorm g ≤ l.liminf fun a ↦ 𝒜.enorm (g_net a) :=
  hlsc l g_net g hbdd htend

private lemma exists_finSubspace_ultraproduct_lifting {I : Type v} (𝒰 : Ultrafilter I)
    {X : I → Type v} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (Z : FinSubspace 𝕜 (BanachUltraproduct 𝒰 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ∀ i, Z.Space →L[𝕜] X i,
      (∀ z : Z.Space, ∃ hz : Memℓp (fun i ↦ T i z) ∞,
        BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ T i z) hz = Z.incl z) ∧
      (∀ᶠ i in (𝒰 : Filter I), ‖T i‖ ≤ 1 + ε) := by
  -- Step 1: Lift a finite basis of `Z.Space` coordinatewise into `X i`.
  let b := Module.finBasis 𝕜 Z.Space
  let T_lin : ∀ i, Z.Space →ₗ[𝕜] X i := fun i ↦
    { toFun := fun z ↦ ∑ k, b.repr z k • BanachUltraproduct.rep (Z.incl (b k)) i
      map_add' := fun z₁ z₂ ↦ by simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by simp [map_smul, smul_smul, Finset.smul_sum] }
  let T : ∀ i, Z.Space →L[𝕜] X i := fun i ↦ (T_lin i).toContinuousLinearMap
  have hmem : ∀ z : Z.Space, Memℓp (fun i ↦ T i z) ∞ := fun z ↦ memℓp_infty
    ⟨∑ k, ‖b.repr z k‖ * ‖BanachUltraproduct.rep (Z.incl (b k))‖, by
      rintro _ ⟨i, rfl⟩
      calc ‖T i z‖ = ‖∑ k, b.repr z k • BanachUltraproduct.rep (Z.incl (b k)) i‖ := rfl
        _ ≤ ∑ k, ‖b.repr z k • BanachUltraproduct.rep (Z.incl (b k)) i‖ := norm_sum_le _ _
        _ ≤ ∑ k, ‖b.repr z k‖ * ‖BanachUltraproduct.rep (Z.incl (b k))‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_; rw [norm_smul]
            exact mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i) (norm_nonneg _)⟩
  -- Step 2: Verify that `T` represents `Z.incl` in the ultraproduct.
  have hmk : ∀ z : Z.Space,
      BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ T i z) (hmem z) = Z.incl z := fun z ↦ by
    let u : lp X ∞ := ∑ k, b.repr z k • BanachUltraproduct.rep (Z.incl (b k))
    have hu_eq : (fun i ↦ T i z) = ⇑u := by
      ext i; simp only [u, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
      rfl
    have hmk_u : BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ T i z) (hmem z) =
        BanachUltraproduct.mk 𝒰 u := by
      rw [BanachUltraproduct.mkOfBounded_def]; congr 1; exact Subtype.ext hu_eq
    rw [hmk_u]
    have hz_sum : Z.incl (∑ k, b.repr z k • b k) = ∑ k, b.repr z k • Z.incl (b k) := by
      rw [map_sum]; simp_rw [map_smul]
    calc BanachUltraproduct.mk 𝒰 u
        = ∑ k, b.repr z k • BanachUltraproduct.mk 𝒰 (BanachUltraproduct.rep (Z.incl (b k))) := by
          simp only [u, BanachUltraproduct.mk_sum, BanachUltraproduct.mk_smul]
      _ = ∑ k, b.repr z k • Z.incl (b k) := by simp [BanachUltraproduct.mk_rep]
      _ = Z.incl (∑ k, b.repr z k • b k) := hz_sum.symm
      _ = Z.incl z := by rw [b.sum_repr]
  -- Step 3: Control `‖T i‖` eventually using a finite `δ`-net on the unit sphere of `Z.Space`.
  let δ : ℝ := min (ε / 3) (1 / 6)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 6 := min_le_right _ _
  have h3δ : 3 * δ ≤ ε := by linarith [min_le_left (ε / 3) (1 / 6)]
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    totallyBounded_iff_subset.mp (isCompact_sphere (0 : Z.Space) 1).totallyBounded
      {p : Z.Space × Z.Space | dist p.1 p.2 < δ} (Metric.dist_mem_uniformity hδ_pos)
  have h_pt : ∀ v ∈ t, ∀ᶠ i in (𝒰 : Filter I), 1 - δ < ‖T i v‖ ∧ ‖T i v‖ < 1 + δ :=
    fun v hv ↦ by
      have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (ht_sub hv)
      have htend : Tendsto (fun i ↦ ‖T i v‖) (𝒰 : Filter I) (𝓝 1) := by
        have ht0 := BanachUltraproduct.tendsto_norm_finset_sum (𝒰 := 𝒰) Finset.univ
          (fun k ↦ b.repr v k) (fun k ↦ BanachUltraproduct.rep (Z.incl (b k)))
        have hlim : ‖∑ k, b.repr v k • BanachUltraproduct.mk 𝒰
            (BanachUltraproduct.rep (Z.incl (b k)))‖ = 1 := by
          have hv_sum : Z.incl (∑ k, b.repr v k • b k) = ∑ k, b.repr v k • Z.incl (b k) := by
            rw [map_sum]; simp_rw [map_smul]
          have : ∑ k, b.repr v k • BanachUltraproduct.mk 𝒰
              (BanachUltraproduct.rep (Z.incl (b k))) = Z.incl v := by
            simp_rw [BanachUltraproduct.mk_rep]
            rw [← hv_sum, b.sum_repr]
          rw [this, FinSubspace.norm_incl_apply]; exact hv_norm
        change Tendsto
            (fun i ↦ ‖∑ k, b.repr v k • BanachUltraproduct.rep (Z.incl (b k)) i‖)
            (𝒰 : Filter I) (𝓝 1)
        rw [← hlim]; exact ht0
      exact htend.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  refine ⟨T, fun z ↦ ⟨hmem z, hmk z⟩, (ht_fin.eventually_all.mpr h_pt).mono fun i hi ↦ ?_⟩
  have hnear : ∀ w : Z.Space, ‖w‖ = 1 → ∃ v ∈ t, ‖w - v‖ < δ := fun w hw ↦ by
    have hmem_cov := ht_cov (mem_sphere_zero_iff_norm.mpr hw)
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hmem_cov
    obtain ⟨v, hv, hwv⟩ := hmem_cov
    exact ⟨v, hv, by simpa [dist_eq_norm] using hwv⟩
  have hbd := ContinuousLinearMap.norm_apply_bounds_of_net (T i) hnear
    (fun v hv ↦ (hi v hv).1) (fun v hv ↦ (hi v hv).2) hδ_le
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    (hbd.2 v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

section CofinLift
open scoped Pointwise

private def unitPhase (z : 𝕜) : 𝕜 :=
  if z = 0 then 1 else (‖z‖ : 𝕜) / z

private lemma norm_unitPhase (z : 𝕜) : ‖unitPhase z‖ = 1 := by
  dsimp only [unitPhase]
  split_ifs with hz
  · simp
  · simp [norm_div, div_self (norm_ne_zero_iff.mpr hz)]

private lemma re_unitPhase_mul (z : 𝕜) : RCLike.re (unitPhase z * z) = ‖z‖ := by
  dsimp only [unitPhase]
  split_ifs with hz
  · simp [hz]
  · rw [div_mul_cancel₀ _ hz, RCLike.ofReal_re]

private lemma cofin_hahn_banach_sep {E_i W_sp G : Type v}
    [NormedAddCommGroup E_i] [NormedSpace 𝕜 E_i]
    [NormedAddCommGroup W_sp] [NormedSpace 𝕜 W_sp]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (U : W_sp →L[𝕜] E_i) (S₀ : W_sp →L[𝕜] G) {r : ℝ} (hr0 : 0 < r)
    (hni : ¬ ∃ Q : E_i →L[𝕜] G, ‖Q‖ ≤ 1 + r ∧ ‖Q.comp U - S₀‖ ≤ r) :
    ∃ Φ : StrongDual 𝕜 (W_sp →L[𝕜] G), ‖Φ‖ = 1 ∧
      ∀ Q : E_i →L[𝕜] G, ‖Q‖ ≤ 1 →
        (1 + r) * ‖Φ (Q.comp U)‖ + r / 2 ≤ RCLike.re (Φ S₀) := by
  -- Step 1: Separate `S₀` from the closed convex set `closure (B + closedBall 0 (r / 2))`.
  let : NormedSpace ℝ (W_sp →L[𝕜] G) := NormedSpace.restrictScalars ℝ 𝕜 (W_sp →L[𝕜] G)
  let : IsScalarTower ℝ 𝕜 (W_sp →L[𝕜] G) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let B : Set (W_sp →L[𝕜] G) := {A | ∃ Q : E_i →L[𝕜] G, ‖Q‖ ≤ 1 + r ∧ A = Q.comp U}
  let K : Set (W_sp →L[𝕜] G) := closure (B + Metric.closedBall (0 : W_sp →L[𝕜] G) (r / 2))
  have hconv_B : Convex ℝ B := fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ by
    obtain ⟨Q₁, hQ₁, rfl⟩ := hA₁; obtain ⟨Q₂, hQ₂, rfl⟩ := hA₂
    refine ⟨(a : 𝕜) • Q₁ + (b : 𝕜) • Q₂, ?_, by ext w; simp⟩
    calc ‖(a : 𝕜) • Q₁ + (b : 𝕜) • Q₂‖ ≤ ‖(a : 𝕜) • Q₁‖ + ‖(b : 𝕜) • Q₂‖ := norm_add_le _ _
      _ = a * ‖Q₁‖ + b * ‖Q₂‖ := by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 + r) + b * (1 + r) := by gcongr
      _ = 1 + r := by rw [← add_mul, hab, one_mul]
  have hS₀_not : S₀ ∉ K := fun hmem ↦ by
    obtain ⟨A, hA_mem, hA_dist⟩ := Metric.mem_closure_iff.mp hmem (r / 2) (by positivity)
    obtain ⟨A₁, ⟨Q, hQ, rfl⟩, A₂, hA₂, rfl⟩ := Set.mem_add.mp hA_mem
    have hR : ‖A₂‖ ≤ r / 2 := by simpa using hA₂
    have hd : ‖Q.comp U - S₀‖ ≤ r := by
      have h1 : ‖(Q.comp U + A₂) - S₀‖ < r / 2 := by
        simpa [dist_eq_norm, norm_sub_rev] using hA_dist
      calc ‖Q.comp U - S₀‖ = ‖((Q.comp U + A₂) - S₀) - A₂‖ := by congr 1; abel
        _ ≤ ‖(Q.comp U + A₂) - S₀‖ + ‖A₂‖ := norm_sub_le _ _
        _ ≤ r / 2 + r / 2 := add_le_add h1.le hR
        _ = r := add_halves r
    exact hni ⟨Q, hQ, hd⟩
  obtain ⟨(Φ₀ : StrongDual 𝕜 (W_sp →L[𝕜] G)), u₀, hu₀, hS₀_gt⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (hconv_B.add (convex_closedBall (0 : W_sp →L[𝕜] G) (r / 2))).closure isClosed_closure
      hS₀_not
  -- Step 2: Normalize the separating functional `Φ₀` to unit norm `Φ`.
  have h0_mem : (0 : W_sp →L[𝕜] G) ∈ K := subset_closure
    ⟨0, ⟨0, by simp only [norm_zero]; positivity, by ext; simp⟩,
      0, Metric.mem_closedBall_self (by positivity), add_zero 0⟩
  have hu₀_pos : 0 < u₀ := by have h0 := hu₀ 0 h0_mem; simpa only [map_zero] using h0
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 ↦ by
    simp only [h0, zero_apply, map_zero] at hS₀_gt; linarith
  have hΦ₀_pos : 0 < ‖Φ₀‖ := norm_pos_iff.mpr hΦ₀_ne
  let Φ : StrongDual 𝕜 (W_sp →L[𝕜] G) := (‖Φ₀‖⁻¹ : 𝕜) • Φ₀
  have hΦ_norm : ‖Φ‖ = 1 := by simp [Φ, norm_smul, inv_mul_cancel₀ hΦ₀_pos.ne']
  -- Step 3: Phase-align `Q` and a near-norming operator `R₀` inside `K` to obtain the lower bound.
  refine ⟨Φ, hΦ_norm, fun Q hQ ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun δ₀ hδ₀ ↦ ?_
  have hlt_op : 1 - min (δ₀ / (r + 1)) (1 / 2) < ‖Φ‖ := by
    rw [hΦ_norm]
    linarith [lt_min (by positivity : 0 < δ₀ / (r + 1)) (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨R₀, hR₀_lt, hR₀_gt⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm Φ hlt_op
  let R₁ : W_sp →L[𝕜] G := ((r / 2 : ℝ) : 𝕜) • (unitPhase (Φ R₀) • R₀)
  have hR₁_mem : R₁ ∈ Metric.closedBall (0 : W_sp →L[𝕜] G) (r / 2) := by
    simp only [Metric.mem_closedBall, dist_zero_right, R₁, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (by positivity : 0 < r / 2), norm_unitPhase, one_mul]
    exact mul_le_of_le_one_right (by positivity) hR₀_lt.le
  let Q' : E_i →L[𝕜] G := ((1 + r : ℝ) : 𝕜) • (unitPhase (Φ (Q.comp U)) • Q)
  have hQ'_norm : ‖Q'‖ ≤ 1 + r := by
    simp only [Q', norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity : 0 < 1 + r),
      norm_unitPhase, one_mul]
    exact mul_le_of_le_one_right (by positivity) hQ
  have hK_mem : Q'.comp U + R₁ ∈ K :=
    subset_closure ⟨Q'.comp U, ⟨Q', hQ'_norm, rfl⟩, R₁, hR₁_mem, rfl⟩
  have hre_lt : RCLike.re (Φ (Q'.comp U + R₁)) < RCLike.re (Φ S₀) := by
    have hlt1 := (hu₀ _ hK_mem).trans hS₀_gt
    have hsc : ∀ A : W_sp →L[𝕜] G, RCLike.re (Φ A) = ‖Φ₀‖⁻¹ * RCLike.re (Φ₀ A) := fun A ↦ by
      dsimp only [Φ]
      rw [smul_apply, smul_eq_mul, ← RCLike.ofReal_inv, RCLike.re_ofReal_mul]
    rw [hsc, hsc]; exact mul_lt_mul_of_pos_left hlt1 (inv_pos.mpr hΦ₀_pos)
  have hre_Q : RCLike.re (Φ (Q'.comp U)) = (1 + r) * ‖Φ (Q.comp U)‖ := by
    have hcomp : Q'.comp U = (((1 + r : ℝ) : 𝕜) * unitPhase (Φ (Q.comp U))) • Q.comp U := by
      ext w; simp [Q', mul_smul]
    rw [hcomp, map_smul, smul_eq_mul, mul_assoc, RCLike.re_ofReal_mul, re_unitPhase_mul]
  have hre_R : (r / 2) * (1 - min (δ₀ / (r + 1)) (1 / 2)) < RCLike.re (Φ R₁) := by
    have hr_eq : RCLike.re (Φ R₁) = (r / 2) * ‖Φ R₀‖ := by
      simp only [R₁, map_smul, smul_eq_mul, RCLike.re_ofReal_mul, re_unitPhase_mul]
    rw [hr_eq]; exact mul_lt_mul_of_pos_left hR₀_gt (by positivity)
  have hδ_le : (r / 2) * min (δ₀ / (r + 1)) (1 / 2) < δ₀ := by
    have h1 : min (δ₀ / (r + 1)) (1 / 2) ≤ δ₀ / (r + 1) := min_le_left _ _
    calc (r / 2) * min (δ₀ / (r + 1)) (1 / 2) ≤ (r / 2) * (δ₀ / (r + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < 1 * δ₀ := by
          have : r / (2 * (r + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          calc (r / 2) * (δ₀ / (r + 1)) = (r / (2 * (r + 1))) * δ₀ := by field_simp
            _ < 1 * δ₀ := mul_lt_mul_of_pos_right this hδ₀
      _ = δ₀ := one_mul δ₀
  rw [map_add, map_add (RCLike.re : 𝕜 →+ ℝ), hre_Q] at hre_lt
  linarith

private def cofin_chi (G : Type v) [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [FiniteDimensional 𝕜 G] (s : Fin (Module.finrank 𝕜 G)) : StrongDual 𝕜 G :=
  ((Module.finBasis 𝕜 G).coord s).toContinuousLinearMap

private def cofin_z (W_sp G : Type v) [NormedAddCommGroup W_sp] [NormedSpace 𝕜 W_sp]
    [FiniteDimensional 𝕜 W_sp] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    (Φlim : StrongDual 𝕜 (W_sp →L[𝕜] G)) (s : Fin (Module.finrank 𝕜 G)) : W_sp :=
  ∑ a, Φlim (((Module.finBasis 𝕜 W_sp).coord a).toContinuousLinearMap.smulRight
    (Module.finBasis 𝕜 G s)) • Module.finBasis 𝕜 W_sp a

private lemma cofin_chi_basis (G : Type v) [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [FiniteDimensional 𝕜 G] (s t : Fin (Module.finrank 𝕜 G)) :
    cofin_chi (𝕜 := 𝕜) G s (Module.finBasis 𝕜 G t) = if t = s then 1 else 0 := by
  change (Module.finBasis 𝕜 G).coord s (Module.finBasis 𝕜 G t) = _
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

private lemma cofin_dual_rep {W_sp G : Type v}
    [NormedAddCommGroup W_sp] [NormedSpace 𝕜 W_sp] [FiniteDimensional 𝕜 W_sp]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    (Φlim : StrongDual 𝕜 (W_sp →L[𝕜] G)) (A : W_sp →L[𝕜] G) :
    Φlim A = ∑ s, cofin_chi (𝕜 := 𝕜) G s (A (cofin_z (𝕜 := 𝕜) W_sp G Φlim s)) := by
  let b_W := Module.finBasis 𝕜 W_sp
  let b_G := Module.finBasis 𝕜 G
  have hA_eq : A = ∑ a, ∑ s, cofin_chi (𝕜 := 𝕜) G s (A (b_W a)) •
      ((b_W.coord a).toContinuousLinearMap.smulRight (b_G s)) := by
    ext w
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    calc A w = A (∑ a, b_W.coord a w • b_W a) := by
          simp_rw [Module.Basis.coord_apply]; rw [b_W.sum_repr w]
      _ = ∑ a, b_W.coord a w • A (b_W a) := by simp only [map_sum, map_smul]
      _ = ∑ a, b_W.coord a w • (∑ s, b_G.coord s (A (b_W a)) • b_G s) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [Module.Basis.coord_apply]; rw [b_G.sum_repr (A (b_W a))]
      _ = ∑ a, ∑ s, cofin_chi (𝕜 := 𝕜) G s (A (b_W a)) •
            ((b_W.coord a).toContinuousLinearMap w • b_G s) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact smul_comm _ _ _
  conv_lhs => rw [hA_eq]
  simp only [map_sum, map_smul, smul_eq_mul, cofin_z]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma cofin_dual_operator {E_i G : Type v}
    [NormedAddCommGroup E_i] [NormedSpace 𝕜 E_i]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    (Ψ : StrongDual 𝕜 (G →L[𝕜] E_i)) :
    ∃ Q : E_i →L[𝕜] G, ∀ (φ : StrongDual 𝕜 G) (y : E_i), φ (Q y) = Ψ (φ.smulRight y) := by
  let e_G : G ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 G) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜)
      (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := 𝕜) (E := G))
  have hQdd_bd : ∀ (y : E_i) (φ : StrongDual 𝕜 G), ‖Ψ (φ.smulRight y)‖ ≤ ‖Ψ‖ * ‖y‖ * ‖φ‖ :=
    fun y φ ↦ by
      have hsm : ‖φ.smulRight y‖ ≤ ‖φ‖ * ‖y‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ by
          simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
          calc ‖φ g‖ * ‖y‖ ≤ (‖φ‖ * ‖g‖) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (φ.le_opNorm g) (norm_nonneg _)
            _ = (‖φ‖ * ‖y‖) * ‖g‖ := by ring
      calc ‖Ψ (φ.smulRight y)‖ ≤ ‖Ψ‖ * ‖φ.smulRight y‖ := Ψ.le_opNorm _
        _ ≤ ‖Ψ‖ * (‖φ‖ * ‖y‖) := mul_le_mul_of_nonneg_left hsm (norm_nonneg _)
        _ = (‖Ψ‖ * ‖y‖) * ‖φ‖ := by ring
  let Q_dd : E_i →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 G) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ LinearMap.mkContinuous
          { toFun := fun φ ↦ Ψ (φ.smulRight y)
            map_add' := fun φ₁ φ₂ ↦ by
              have hadd : (φ₁ + φ₂).smulRight y = φ₁.smulRight y + φ₂.smulRight y := by
                ext g; simp [add_smul]
              rw [hadd, map_add]
            map_smul' := fun c φ ↦ by
              have hsm : (c • φ).smulRight y = c • φ.smulRight y := by ext g; simp [smul_smul]
              rw [hsm, map_smul, RingHom.id_apply] }
          (‖Ψ‖ * ‖y‖) (hQdd_bd y)
        map_add' := fun y₁ y₂ ↦ by
          ext φ; change Ψ (φ.smulRight (y₁ + y₂)) = Ψ (φ.smulRight y₁) + Ψ (φ.smulRight y₂)
          have hadd : φ.smulRight (y₁ + y₂) = φ.smulRight y₁ + φ.smulRight y₂ := by
            ext g; simp [smul_add]
          rw [hadd, map_add]
        map_smul' := fun c y ↦ by
          ext φ; change Ψ (φ.smulRight (c • y)) = c • Ψ (φ.smulRight y)
          have hsm : φ.smulRight (c • y) = c • φ.smulRight y := by
            ext g; simp only [smul_apply, ContinuousLinearMap.smulRight_apply]
            exact smul_comm _ _ _
          rw [hsm, map_smul] }
      ‖Ψ‖ fun y ↦ LinearMap.mkContinuous_norm_le _
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hQdd_bd y)
  let Q : E_i →L[𝕜] G := e_G.symm.toLinearIsometry.toContinuousLinearMap.comp Q_dd
  refine ⟨Q, fun φ y ↦ ?_⟩
  have h1 : φ (Q y) = e_G (Q y) φ := rfl
  have h2 : e_G (Q y) = Q_dd y := e_G.apply_symm_apply _
  rw [h1, h2]; rfl

private lemma cofin_mem_closure_convexHull {E_i W_sp G : Type v}
    [NormedAddCommGroup E_i] [NormedSpace 𝕜 E_i]
    [NormedAddCommGroup W_sp] [NormedSpace 𝕜 W_sp] [FiniteDimensional 𝕜 W_sp]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    [NormedSpace ℝ (G →L[𝕜] E_i)] [IsScalarTower ℝ 𝕜 (G →L[𝕜] E_i)]
    (U : W_sp →L[𝕜] E_i) (Φlim : StrongDual 𝕜 (W_sp →L[𝕜] G)) {R : ℝ} (hR_pos : 0 < R)
    (hbd : ∀ Q : E_i →L[𝕜] G, ‖Q‖ ≤ 1 → ‖Φlim (Q.comp U)‖ ≤ R) :
    (∑ s, (cofin_chi (𝕜 := 𝕜) G s).smulRight (U (cofin_z (𝕜 := 𝕜) W_sp G Φlim s))) ∈
      closure (convexHull ℝ {M : G →L[𝕜] E_i |
        ∃ (φ : StrongDual 𝕜 G) (y : E_i), ‖φ‖ ≤ 1 ∧ ‖y‖ ≤ R ∧ M = φ.smulRight y}) := by
  -- Step 1: Suppose `L` lies outside the closed convex hull and separate it via `Ψ`.
  let L : G →L[𝕜] E_i :=
    ∑ s, (cofin_chi (𝕜 := 𝕜) G s).smulRight (U (cofin_z (𝕜 := 𝕜) W_sp G Φlim s))
  let S_set : Set (G →L[𝕜] E_i) :=
    {M | ∃ (φ : StrongDual 𝕜 G) (y : E_i), ‖φ‖ ≤ 1 ∧ ‖y‖ ≤ R ∧ M = φ.smulRight y}
  by_contra hnot_mem
  obtain ⟨(Ψ : StrongDual 𝕜 (G →L[𝕜] E_i)), u, hu, hLu⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (convex_convexHull ℝ S_set).closure isClosed_closure hnot_mem
  have h0_mem : (0 : G →L[𝕜] E_i) ∈ closure (convexHull ℝ S_set) :=
    subset_closure (subset_convexHull ℝ S_set ⟨0, 0, by simp, by simp [hR_pos.le], by ext; simp⟩)
  have hu_pos : 0 < u := by have h0 := hu 0 h0_mem; simpa only [map_zero] using h0
  -- Step 2: Reindex `Ψ` via finite-dimensional reflexivity of `G` into `Q : E_i →L[𝕜] G`.
  obtain ⟨Q, hφQ⟩ := cofin_dual_operator Ψ
  have hΨL : Ψ L = Φlim (Q.comp U) := by
    have hL_sum : Ψ L =
        ∑ s, Ψ ((cofin_chi (𝕜 := 𝕜) G s).smulRight (U (cofin_z (𝕜 := 𝕜) W_sp G Φlim s))) := by
      dsimp only [L]; rw [map_sum]
    rw [hL_sum, cofin_dual_rep]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (hφQ (cofin_chi (𝕜 := 𝕜) G s) (U (cofin_z (𝕜 := 𝕜) W_sp G Φlim s))).symm
  -- Step 3: Bound `R * ‖Q‖ ≤ u` on rank-one tensors and contradict `hbd`.
  have hQ_norm : R * ‖Q‖ ≤ u := by
    rw [← le_div_iff₀' hR_pos]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hu_pos.le hR_pos.le) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let y₀ : E_i := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
      have hy₀_norm : ‖y₀‖ = 1 := by simp [y₀, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hQy₀ : R * ‖Q y₀‖ < u := by
        by_cases hq0 : Q y₀ = 0
        · simpa [hq0] using hu_pos
        · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' 𝕜 (Q y₀)
          let y' : E_i := (R : 𝕜) • y₀
          have hy'_norm : ‖y'‖ ≤ R := by simp [y', norm_smul, abs_of_pos hR_pos, hy₀_norm]
          have hmemS : φ.smulRight y' ∈ closure (convexHull ℝ S_set) :=
            subset_closure (subset_convexHull ℝ S_set ⟨φ, y', hφ_norm, hy'_norm, rfl⟩)
          have hlt_u := hu _ hmemS
          have hval : RCLike.re (Ψ (φ.smulRight y')) = R * ‖Q y₀‖ := by
            rw [← hφQ φ y']
            dsimp only [y']
            rw [map_smul, map_smul, smul_eq_mul, RCLike.re_ofReal_mul, hφ_val, RCLike.ofReal_re]
          linarith
      have hy_eq : y = (‖y‖ : 𝕜) • y₀ := by
        dsimp only [y₀]
        rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hy_pos.ne', RCLike.ofReal_one, one_smul]
      calc ‖Q y‖ = ‖(‖y‖ : 𝕜) • Q y₀‖ := by conv_lhs => rw [hy_eq, map_smul]
        _ = ‖y‖ * ‖Q y₀‖ := by simp [norm_smul]
        _ ≤ ‖y‖ * (u / R) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [le_div_iff₀' hR_pos]; exact hQy₀.le
        _ = u / R * ‖y‖ := mul_comm _ _
  by_cases hQ0 : Q = 0
  · have h0 : RCLike.re (Ψ L) = 0 := by rw [hΨL, hQ0]; simp
    linarith
  · have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
    let Q₀ : E_i →L[𝕜] G := (‖Q‖⁻¹ : 𝕜) • Q
    have hQ₀_norm : ‖Q₀‖ = 1 := by simp [Q₀, norm_smul, inv_mul_cancel₀ hQ_pos.ne']
    have hbdQ₀ := hbd Q₀ hQ₀_norm.le
    have hscale : Φlim (Q.comp U) = (‖Q‖ : 𝕜) * Φlim (Q₀.comp U) := by
      have hcomp : Q.comp U = (‖Q‖ : 𝕜) • (Q₀.comp U) := by
        ext e; change Q (U e) = (‖Q‖ : 𝕜) • (Q₀ (U e)); dsimp only [Q₀]
        rw [smul_apply, smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hQ_pos.ne'), one_smul]
      rw [hcomp, map_smul, smul_eq_mul]
    have hlt_R : u < ‖Q‖ * R := calc
      u < RCLike.re (Ψ L) := hLu
      _ = RCLike.re (Φlim (Q.comp U)) := by rw [hΨL]
      _ ≤ ‖Φlim (Q.comp U)‖ := RCLike.re_le_norm _
      _ = ‖Q‖ * ‖Φlim (Q₀.comp U)‖ := by
          rw [hscale, norm_mul, RCLike.norm_ofReal, abs_of_pos hQ_pos]
      _ ≤ ‖Q‖ * R := mul_le_mul_of_nonneg_left hbdQ₀ hQ_pos.le
    linarith

private lemma cofin_convexHull_approx {E_i G : Type v}
    [NormedAddCommGroup E_i] [NormedSpace 𝕜 E_i]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedSpace ℝ (G →L[𝕜] E_i)] [IsScalarTower ℝ 𝕜 (G →L[𝕜] E_i)]
    (L : G →L[𝕜] E_i) {R ε₀ ε₁ : ℝ} (hε₀_pos : 0 < ε₀) (hε₁_pos : 0 < ε₁)
    (F : Finset (StrongDual 𝕜 G))
    (hF_cov : ∀ φ : StrongDual 𝕜 G, ‖φ‖ ≤ 1 → ∃ ψ ∈ F, ‖φ - ψ‖ < ε₀)
    (hi : L ∈ closure (convexHull ℝ {M : G →L[𝕜] E_i |
      ∃ (φ : StrongDual 𝕜 G) (y : E_i), ‖φ‖ ≤ 1 ∧ ‖y‖ ≤ R ∧ M = φ.smulRight y})) :
    ∃ Y : F → E_i, (∑ ψ : F, ‖Y ψ‖) ≤ R ∧
      ‖L - ∑ ψ : F, (ψ : StrongDual 𝕜 G).smulRight (Y ψ)‖ ≤ ε₁ + ε₀ * R := by
  classical
  -- Step 1: Approximate `L` by a finite convex combination and snap each functional into `F`.
  obtain ⟨M, hM_hull, hM_dist⟩ := Metric.mem_closure_iff.mp hi ε₁ hε₁_pos
  obtain ⟨κ, _, w, m, hw0, hw1, hm_mem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hM_hull
  choose φ_fn y_fn hφ_bd hy_bd hm_eq using fun j : κ ↦ hm_mem j
  choose ψ_fn hψ_mem hψ_dist using fun j : κ ↦ hF_cov (φ_fn j) (hφ_bd j)
  let Y : F → E_i := fun ψ ↦
    ∑ j : κ, if ψ_fn j = ψ.1 then ((w j : ℝ) : 𝕜) • y_fn j else 0
  -- Step 2: Bound the `ℓ₁` sum of the grouped vectors `Y ψ` by `R`.
  have hY_sum : (∑ ψ : F, ‖Y ψ‖) ≤ R := by
    calc ∑ ψ : F, ‖Y ψ‖
        ≤ ∑ ψ : F, ∑ j : κ, ‖if ψ_fn j = ψ.1 then ((w j : ℝ) : 𝕜) • y_fn j else 0‖ :=
          Finset.sum_le_sum fun ψ _ ↦ norm_sum_le _ _
      _ = ∑ j : κ, ∑ ψ : F, if ψ_fn j = ψ.1 then w j * ‖y_fn j‖ else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun ψ _ ↦ ?_
          split_ifs
          · simp [norm_smul, abs_of_nonneg (hw0 j)]
          · simp
      _ = ∑ j : κ, w j * ‖y_fn j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmem_F : (⟨ψ_fn j, hψ_mem j⟩ : F) ∈ (Finset.univ : Finset F) := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨ψ_fn j, hψ_mem j⟩
            (fun ψ _ hne ↦ by
              split_ifs with heq
              · exact absurd (Subtype.ext heq.symm) hne
              · rfl)
            (fun habs ↦ absurd hmem_F habs)]
          simp
      _ ≤ ∑ j : κ, w j * R := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hy_bd j) (hw0 j)
      _ = R := by rw [← Finset.sum_mul, hw1, one_mul]
  -- Step 3: Compare the snapped sum `M'` with the convex combination `M` and then `L`.
  let M' : G →L[𝕜] E_i := ∑ ψ : F, (ψ : StrongDual 𝕜 G).smulRight (Y ψ)
  have hsm_sum : ∀ (φ : StrongDual 𝕜 G) (u : κ → E_i),
      φ.smulRight (∑ j, u j) = ∑ j, φ.smulRight (u j) := fun φ u ↦ by
    ext g; simp [Finset.smul_sum]
  have hM'_eq : M' = ∑ j : κ, (ψ_fn j).smulRight (((w j : ℝ) : 𝕜) • y_fn j) := by
    dsimp only [M']
    simp_rw [Y, hsm_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : ∀ ψ : F, (ψ : StrongDual 𝕜 G).smulRight
        (if ψ_fn j = ψ.1 then ((w j : ℝ) : 𝕜) • y_fn j else 0) =
        if ψ_fn j = ψ.1 then (ψ : StrongDual 𝕜 G).smulRight (((w j : ℝ) : 𝕜) • y_fn j)
        else 0 := fun ψ ↦ by
      split_ifs
      · rfl
      · ext; simp
    simp_rw [h0]
    have hmem_F : (⟨ψ_fn j, hψ_mem j⟩ : F) ∈ (Finset.univ : Finset F) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨ψ_fn j, hψ_mem j⟩
      (fun ψ _ hne ↦ by
        split_ifs with heq
        · exact absurd (Subtype.ext heq.symm) hne
        · rfl)
      (fun habs ↦ absurd hmem_F habs)]
    simp
  have hM_eq : (∑ j : κ, w j • m j) =
      ∑ j : κ, (φ_fn j).smulRight (((w j : ℝ) : 𝕜) • y_fn j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hm_eq j, RCLike.real_smul_eq_coe_smul (K := 𝕜)]; ext g
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply]
    exact smul_comm _ _ _
  have hM_M' : ‖(∑ j : κ, w j • m j) - M'‖ ≤ ε₀ * R := by
    rw [hM_eq, hM'_eq, ← Finset.sum_sub_distrib]
    have hsub : ∀ j : κ, (φ_fn j).smulRight (((w j : ℝ) : 𝕜) • y_fn j) -
        (ψ_fn j).smulRight (((w j : ℝ) : 𝕜) • y_fn j) =
        (φ_fn j - ψ_fn j).smulRight (((w j : ℝ) : 𝕜) • y_fn j) := fun j ↦ by
      ext g; simp [sub_smul]
    simp_rw [hsub]
    calc ‖∑ j : κ, (φ_fn j - ψ_fn j).smulRight (((w j : ℝ) : 𝕜) • y_fn j)‖
        ≤ ∑ j : κ, ‖(φ_fn j - ψ_fn j).smulRight (((w j : ℝ) : 𝕜) • y_fn j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : κ, ‖φ_fn j - ψ_fn j‖ * (w j * ‖y_fn j‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (norm_nonneg _) (mul_nonneg (hw0 j) (norm_nonneg _))) fun g ↦ ?_
          simp only [ContinuousLinearMap.smulRight_apply, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (hw0 j)]
          calc ‖(φ_fn j - ψ_fn j) g‖ * (w j * ‖y_fn j‖)
              ≤ (‖φ_fn j - ψ_fn j‖ * ‖g‖) * (w j * ‖y_fn j‖) :=
                mul_le_mul_of_nonneg_right ((φ_fn j - ψ_fn j).le_opNorm g)
                  (mul_nonneg (hw0 j) (norm_nonneg _))
            _ = ‖φ_fn j - ψ_fn j‖ * (w j * ‖y_fn j‖) * ‖g‖ := by ring
      _ ≤ ∑ j : κ, ε₀ * (w j * R) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hψ_dist j).le (mul_le_mul_of_nonneg_left (hy_bd j) (hw0 j))
            (mul_nonneg (hw0 j) (norm_nonneg _)) hε₀_pos.le
      _ = ε₀ * R := by simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one]
  have hL_M' : ‖L - M'‖ ≤ ε₁ + ε₀ * R := by
    calc ‖L - M'‖ = ‖(L - ∑ j : κ, w j • m j) + ((∑ j : κ, w j • m j) - M')‖ := by
          congr 1; abel
      _ ≤ ‖L - ∑ j : κ, w j • m j‖ + ‖(∑ j : κ, w j • m j) - M'‖ := norm_add_le _ _
      _ ≤ ε₁ + ε₀ * R := add_le_add (by simpa [dist_eq_norm] using hM_dist.le) hM_M'
  exact ⟨Y, hY_sum, hL_M'⟩

private lemma cofin_exists_ultralimit_functional {I : Type v} (𝒰 : Ultrafilter I)
    {E : I → Type v} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {W_sp G : Type v} [NormedAddCommGroup W_sp] [NormedSpace 𝕜 W_sp] [FiniteDimensional 𝕜 W_sp]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    (U : ∀ i, W_sp →L[𝕜] E i) (hU_bdd : ∀ᶠ i in (𝒰 : Filter I), ‖U i‖ ≤ 2)
    (S₀ : W_sp →L[𝕜] G) (hS₀_norm : ‖S₀‖ ≤ 1) {r : ℝ} (hr0 : 0 < r)
    (hev_not : ∀ᶠ i in (𝒰 : Filter I),
      ¬ ∃ Q : E i →L[𝕜] G, ‖Q‖ ≤ 1 + r ∧ ‖Q.comp (U i) - S₀‖ ≤ r) :
    ∃ Φlim : StrongDual 𝕜 (W_sp →L[𝕜] G),
      r / 2 ≤ RCLike.re (Φlim S₀) ∧ RCLike.re (Φlim S₀) ≤ 1 ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ Q : E i →L[𝕜] G, ‖Q‖ ≤ 1 →
        ‖Φlim (Q.comp (U i))‖ ≤ (1 + r)⁻¹ * (RCLike.re (Φlim S₀) - r / 3) := by
  classical
  -- Step 1: Select separating unit functionals coordinatewise and extract a sphere ultralimit.
  choose Φ hΦ_norm hΦ_bd using fun i (hni : ¬ ∃ Q : E i →L[𝕜] G,
    ‖Q‖ ≤ 1 + r ∧ ‖Q.comp (U i) - S₀‖ ≤ r) ↦ cofin_hahn_banach_sep (U i) S₀ hr0 hni
  have hS₀_ne : S₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := hev_not.exists
    intro h0
    exact hi ⟨0, by rw [norm_zero]; positivity, by
      rw [h0, ContinuousLinearMap.zero_comp, zero_sub, norm_neg, norm_zero]; exact hr0.le⟩
  have hDual_nontriv : Nontrivial (StrongDual 𝕜 (W_sp →L[𝕜] G)) :=
    let ⟨φ₀, _, hφ₀⟩ := exists_dual_vector'' 𝕜 S₀
    ⟨⟨φ₀, 0, fun h ↦ by
      have h0 : ‖S₀‖ = 0 := by have h1 := congrArg RCLike.re hφ₀; simp [h] at h1; exact h1.symm
      exact hS₀_ne (norm_eq_zero.mp h0)⟩⟩
  obtain ⟨Φ₀_unit, hΦ₀_unit⟩ := exists_ne (0 : StrongDual 𝕜 (W_sp →L[𝕜] G))
  let Φ_base : StrongDual 𝕜 (W_sp →L[𝕜] G) := ((‖Φ₀_unit‖⁻¹ : ℝ) : 𝕜) • Φ₀_unit
  have hΦ_base : Φ_base ∈ Metric.sphere (0 : StrongDual 𝕜 (W_sp →L[𝕜] G)) 1 := by
    simp [Φ_base, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΦ₀_unit)]
  let Φ_tot : I → StrongDual 𝕜 (W_sp →L[𝕜] G) := fun i ↦
    if hex : ∃ Q : E i →L[𝕜] G, ‖Q‖ ≤ 1 + r ∧ ‖Q.comp (U i) - S₀‖ ≤ r
    then Φ_base else Φ i hex
  have hΦ_sphere : ∀ i, Φ_tot i ∈ Metric.sphere (0 : StrongDual 𝕜 (W_sp →L[𝕜] G)) 1 := fun i ↦ by
    dsimp only [Φ_tot]; split_ifs with hex
    · exact hΦ_base
    · exact mem_sphere_zero_iff_norm.mpr (hΦ_norm i hex)
  have : FiniteDimensional 𝕜 (W_sp →L[𝕜] G) := ContinuousLinearMap.finiteDimensional
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 (W_sp →L[𝕜] G)) :=
    ContinuousLinearMap.finiteDimensional
  have : ProperSpace (StrongDual 𝕜 (W_sp →L[𝕜] G)) := FiniteDimensional.proper_rclike 𝕜 _
  obtain ⟨Φlim, hΦlim_mem, hΦlim_lim⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_sphere (0 : StrongDual 𝕜 (W_sp →L[𝕜] G)) 1) (𝒰.map Φ_tot)
    (Filter.mem_map.mpr (Eventually.of_forall hΦ_sphere))
  have hΦ_tend : Tendsto Φ_tot (𝒰 : Filter I) (𝓝 Φlim) := hΦlim_lim
  have hΦlim_norm : ‖Φlim‖ = 1 := mem_sphere_zero_iff_norm.mp hΦlim_mem
  -- Step 2: Transfer the lower and upper bounds on `RCLike.re (Φlim S₀)` through the ultralimit.
  have hre_lb : r / 2 ≤ RCLike.re (Φlim S₀) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((RCLike.continuous_re.tendsto _).comp
        ((ContinuousLinearMap.apply 𝕜 𝕜 S₀).continuous.tendsto _ |>.comp hΦ_tend)) ?_
    filter_upwards [hev_not] with i hni
    have h0 := hΦ_bd i hni 0 (by simp)
    simp only [ContinuousLinearMap.zero_comp, map_zero, norm_zero, mul_zero, zero_add] at h0
    change r / 2 ≤ RCLike.re (Φ_tot i S₀)
    have htot_eq : Φ_tot i = Φ i hni := by
      dsimp only [Φ_tot]; split_ifs; rfl
    rw [htot_eq]; exact h0
  have hre_ub : RCLike.re (Φlim S₀) ≤ 1 := by
    calc RCLike.re (Φlim S₀) ≤ ‖Φlim S₀‖ := RCLike.re_le_norm _
      _ ≤ ‖Φlim‖ * ‖S₀‖ := Φlim.le_opNorm S₀
      _ ≤ 1 * 1 := by rw [hΦlim_norm]; gcongr
      _ = 1 := one_mul 1
  -- Step 3: Absorb the `Φ_tot i - Φlim` perturbation into the `r / 6` margin.
  let ε_Φ : ℝ := r / (6 * (2 * (1 + r) + 1))
  have hε_Φ_pos : 0 < ε_Φ := by positivity
  have hΦ_close : ∀ᶠ i in (𝒰 : Filter I), ‖Φ_tot i - Φlim‖ < ε_Φ :=
    (Metric.tendsto_nhds.mp hΦ_tend ε_Φ hε_Φ_pos).mono fun i hi ↦ by
      simpa [dist_eq_norm] using hi
  refine ⟨Φlim, hre_lb, hre_ub, ?_⟩
  filter_upwards [hev_not, hU_bdd, hΦ_close] with i hni hUi hΦi Q hQ
  have h1 := hΦ_bd i hni Q hQ
  have htot_eq : Φ_tot i = Φ i hni := by
    dsimp only [Φ_tot]; split_ifs; rfl
  rw [← htot_eq] at h1
  have hQU : ‖Q.comp (U i)‖ ≤ 2 := (Q.opNorm_comp_le (U i)).trans
    ((mul_le_mul hQ hUi (norm_nonneg _) zero_le_one).trans_eq (one_mul 2))
  have hdiff_Q : ‖Φlim (Q.comp (U i))‖ ≤ ‖Φ_tot i (Q.comp (U i))‖ + 2 * ε_Φ := by
    calc ‖Φlim (Q.comp (U i))‖
        = ‖Φ_tot i (Q.comp (U i)) - (Φ_tot i - Φlim) (Q.comp (U i))‖ := by
          congr 1; simp [sub_eq_add_neg]
      _ ≤ ‖Φ_tot i (Q.comp (U i))‖ + ‖(Φ_tot i - Φlim) (Q.comp (U i))‖ := norm_sub_le _ _
      _ ≤ ‖Φ_tot i (Q.comp (U i))‖ + ‖Φ_tot i - Φlim‖ * ‖Q.comp (U i)‖ :=
          add_le_add le_rfl ((Φ_tot i - Φlim).le_opNorm (Q.comp (U i)))
      _ ≤ ‖Φ_tot i (Q.comp (U i))‖ + ε_Φ * 2 := by gcongr
      _ = ‖Φ_tot i (Q.comp (U i))‖ + 2 * ε_Φ := by rw [mul_comm ε_Φ 2]
  have hdiff_S : RCLike.re (Φ_tot i S₀) ≤ RCLike.re (Φlim S₀) + ε_Φ := by
    have hsub : RCLike.re (Φ_tot i S₀) - RCLike.re (Φlim S₀) ≤ ‖(Φ_tot i - Φlim) S₀‖ := by
      rw [← map_sub (RCLike.re : 𝕜 →+ ℝ)]; exact RCLike.re_le_norm _
    have hbdS : ‖(Φ_tot i - Φlim) S₀‖ ≤ ε_Φ :=
      ((Φ_tot i - Φlim).le_opNorm S₀).trans
        ((mul_le_mul hΦi.le hS₀_norm (norm_nonneg _) hε_Φ_pos.le).trans_eq (mul_one ε_Φ))
    linarith
  have herr : 2 * (1 + r) * ε_Φ + ε_Φ = r / 6 := by
    dsimp only [ε_Φ]
    have hne : (2 * (1 + r) + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hmul : (1 + r) * ‖Φlim (Q.comp (U i))‖ ≤ RCLike.re (Φlim S₀) - r / 3 := by
    calc (1 + r) * ‖Φlim (Q.comp (U i))‖
        ≤ (1 + r) * (‖Φ_tot i (Q.comp (U i))‖ + 2 * ε_Φ) :=
          mul_le_mul_of_nonneg_left hdiff_Q (by positivity)
      _ = (1 + r) * ‖Φ_tot i (Q.comp (U i))‖ + 2 * (1 + r) * ε_Φ := by ring
      _ ≤ (RCLike.re (Φ_tot i S₀) - r / 2) + 2 * (1 + r) * ε_Φ := by linarith
      _ ≤ (RCLike.re (Φlim S₀) + ε_Φ - r / 2) + 2 * (1 + r) * ε_Φ := by linarith
      _ = RCLike.re (Φlim S₀) - r / 2 + (2 * (1 + r) * ε_Φ + ε_Φ) := by ring
      _ = RCLike.re (Φlim S₀) - r / 3 := by rw [herr]; ring
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 1 + r)]
  linarith

private lemma exists_cofinQuot_ultraproduct_lifting {I : Type v} (𝒰 : Ultrafilter I)
    {E : I → Type v} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {W_sp G : Type v} [NormedAddCommGroup W_sp] [NormedSpace 𝕜 W_sp] [FiniteDimensional 𝕜 W_sp]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    (U : ∀ i, W_sp →L[𝕜] E i) (W_incl : W_sp →L[𝕜] BanachUltraproduct 𝒰 E)
    (hU : ∀ w, ∃ hw : Memℓp (fun i ↦ U i w) ∞,
      BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ U i w) hw = W_incl w)
    (hU_bdd : ∀ᶠ i in (𝒰 : Filter I), ‖U i‖ ≤ 2)
    (q_G : BanachUltraproduct 𝒰 E →L[𝕜] G) (hq_norm : ‖q_G‖ ≤ 1)
    (S₀ : W_sp →L[𝕜] G) (hS₀ : S₀ = q_G.comp W_incl) {r : ℝ} (hr0 : 0 < r)
    (hW_norm : ‖W_incl‖ ≤ 1) :
    ∀ᶠ i in (𝒰 : Filter I), ∃ Q : E i →L[𝕜] G, ‖Q‖ ≤ 1 + r ∧ ‖Q.comp (U i) - S₀‖ ≤ r := by
  classical
  -- Step 1: Assume the contrary and obtain the separating ultralimit functional `Φlim`.
  by_contra hnot
  have hev_not : ∀ᶠ i in (𝒰 : Filter I),
      ¬ ∃ Q : E i →L[𝕜] G, ‖Q‖ ≤ 1 + r ∧ ‖Q.comp (U i) - S₀‖ ≤ r :=
    Ultrafilter.eventually_not.mpr hnot
  have hS₀_norm : ‖S₀‖ ≤ 1 := by
    rw [hS₀]; exact (q_G.opNorm_comp_le W_incl).trans
      ((mul_le_mul hq_norm hW_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  obtain ⟨Φlim, hre_lb, hre_ub, hΦlim_bd⟩ :=
    cofin_exists_ultralimit_functional 𝒰 U hU_bdd S₀ hS₀_norm hr0 hev_not
  let R : ℝ := (1 + r)⁻¹ * (RCLike.re (Φlim S₀) - r / 3)
  have hR_pos : 0 < R := mul_pos (inv_pos.mpr (by positivity)) (by linarith)
  have hR_le_one : R ≤ 1 := by
    dsimp only [R]; rw [← div_eq_inv_mul, div_le_one (by positivity)]; linarith
  -- Step 2: Approximate `L i` via a finite `ε₀`-net `F` in the dual unit ball and pass to `Ylim`.
  let b_G := Module.finBasis 𝕜 G
  let χ : Fin (Module.finrank 𝕜 G) → StrongDual 𝕜 G := cofin_chi (𝕜 := 𝕜) G
  let z : Fin (Module.finrank 𝕜 G) → W_sp := cofin_z (𝕜 := 𝕜) W_sp G Φlim
  let L : ∀ i, G →L[𝕜] E i := fun i ↦ ∑ s, (χ s).smulRight (U i (z s))
  let : ∀ i, NormedSpace ℝ (G →L[𝕜] E i) :=
    fun i ↦ NormedSpace.restrictScalars ℝ 𝕜 (G →L[𝕜] E i)
  let : ∀ i, IsScalarTower ℝ 𝕜 (G →L[𝕜] E i) :=
    fun i ↦ IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let S_set : ∀ i, Set (G →L[𝕜] E i) := fun i ↦
    {M | ∃ (φ : StrongDual 𝕜 G) (y : E i), ‖φ‖ ≤ 1 ∧ ‖y‖ ≤ R ∧ M = φ.smulRight y}
  have hL_hull : ∀ᶠ i in (𝒰 : Filter I), L i ∈ closure (convexHull ℝ (S_set i)) :=
    hΦlim_bd.mono fun i hi ↦ cofin_mem_closure_convexHull (U i) Φlim hR_pos hi
  let C_G : ℝ := 1 + ∑ s : Fin (Module.finrank 𝕜 G), ‖χ s‖ * ‖b_G s‖
  have hC_G_pos : 0 < C_G := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let ε₀ : ℝ := r / (12 * C_G)
  let ε₁ : ℝ := r / (12 * C_G)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₁_pos : 0 < ε₁ := by positivity
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 G) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace (StrongDual 𝕜 G) := FiniteDimensional.proper_rclike 𝕜 _
  obtain ⟨t_net, ht_sub, ht_fin, ht_cov⟩ :=
    totallyBounded_iff_subset.mp
      (isCompact_closedBall (0 : StrongDual 𝕜 G) 1).totallyBounded
      {p : StrongDual 𝕜 G × StrongDual 𝕜 G | dist p.1 p.2 < ε₀}
      (Metric.dist_mem_uniformity hε₀_pos)
  let F : Finset (StrongDual 𝕜 G) := ht_fin.toFinset
  have hF_sub : ∀ ψ ∈ F, ‖ψ‖ ≤ 1 := fun ψ hψ ↦ by
    have hmem : ψ ∈ Metric.closedBall (0 : StrongDual 𝕜 G) 1 :=
      ht_sub (ht_fin.mem_toFinset.mp hψ)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hF_cov : ∀ φ : StrongDual 𝕜 G, ‖φ‖ ≤ 1 → ∃ ψ ∈ F, ‖φ - ψ‖ < ε₀ := fun φ hφ ↦ by
    have hmem : φ ∈ Metric.closedBall (0 : StrongDual 𝕜 G) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hφ
    have hcov := ht_cov hmem
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hcov
    obtain ⟨ψ, hψt, hdist⟩ := hcov
    exact ⟨ψ, ht_fin.mem_toFinset.mpr hψt, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  choose Y_fn hY_sum hY_dist using fun i (hi : L i ∈ closure (convexHull ℝ (S_set i))) ↦
    cofin_convexHull_approx (L i) hε₀_pos hε₁_pos F hF_cov hi
  let Y_tot : ∀ i, F → E i := fun i ψ ↦
    if hi : L i ∈ closure (convexHull ℝ (S_set i)) then Y_fn i hi ψ else 0
  have hY_tot_norm : ∀ i ψ, ‖Y_tot i ψ‖ ≤ R := fun i ψ ↦ by
    dsimp only [Y_tot]; split_ifs with hi
    · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ψ)).trans
        (hY_sum i hi)
    · simp [hR_pos.le]
  have hY_mem : ∀ ψ : F, Memℓp (fun i ↦ Y_tot i ψ) ∞ := fun ψ ↦
    memℓp_infty ⟨R, by rintro _ ⟨i, rfl⟩; exact hY_tot_norm i ψ⟩
  let Ylim : F → BanachUltraproduct 𝒰 E := fun ψ ↦
    BanachUltraproduct.mkOfBounded 𝒰 (fun i ↦ Y_tot i ψ) (hY_mem ψ)
  have hYlim_sum : (∑ ψ : F, ‖Ylim ψ‖) ≤ R := by
    have ht : Tendsto (fun i ↦ ∑ ψ : F, ‖Y_tot i ψ‖) (𝒰 : Filter I) (𝓝 (∑ ψ : F, ‖Ylim ψ‖)) :=
      tendsto_finsetSum _ fun ψ _ ↦ by
        dsimp only [Ylim]; rw [BanachUltraproduct.mkOfBounded_def]
        exact BanachUltraproduct.tendsto_norm _
    refine le_of_tendsto ht (hL_hull.mono fun i hi ↦ ?_)
    have heq : (fun ψ : F ↦ Y_tot i ψ) = Y_fn i hi := by
      ext ψ; dsimp only [Y_tot]; split_ifs; rfl
    simpa [heq] using hY_sum i hi
  -- Step 3: Compare `Φlim S₀` against `dual_sum = ∑ ψ, ψ (q_G (Ylim ψ))` to reach a contradiction.
  have happrox : ∀ s : Fin (Module.finrank 𝕜 G),
      ‖W_incl (z s) - ∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Ylim ψ‖ ≤
        (ε₁ + ε₀ * R) * ‖b_G s‖ := fun s ↦ by
    obtain ⟨hw_s, hmk_s⟩ := hU (z s)
    let u_s : lp E ∞ := ⟨fun i ↦ U i (z s), hw_s⟩
    let v_s : lp E ∞ := ∑ ψ : F, ((ψ : StrongDual 𝕜 G) (b_G s)) • ⟨fun i ↦ Y_tot i ψ, hY_mem ψ⟩
    have hv_mk : BanachUltraproduct.mk 𝒰 v_s =
        ∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Ylim ψ := by
      simp only [v_s, BanachUltraproduct.mk_sum, BanachUltraproduct.mk_smul, Ylim,
        BanachUltraproduct.mkOfBounded_def]
    have hu_mk : BanachUltraproduct.mk 𝒰 u_s = W_incl (z s) := by
      rw [← hmk_s, BanachUltraproduct.mkOfBounded_def]
    rw [← hu_mk, ← hv_mk, ← BanachUltraproduct.mk_sub]
    refine BanachUltraproduct.norm_mk_le_of_eventually (hL_hull.mono fun i hi ↦ ?_)
    have hL_app : L i (b_G s) = U i (z s) := by
      dsimp only [L, χ, b_G]
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, cofin_chi_basis]
      rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts.symm]) (by simp)]
      simp
    have hM'_app : (∑ ψ : F, (ψ : StrongDual 𝕜 G).smulRight (Y_fn i hi ψ)) (b_G s) =
        ∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Y_tot i ψ := by
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      congr 1; dsimp only [Y_tot]; split_ifs; rfl
    have hdiff_i : (u_s - v_s) i =
        U i (z s) - ∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Y_tot i ψ := by
      simp only [u_s, v_s, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply]
    change ‖(u_s - v_s) i‖ ≤ _
    rw [hdiff_i, ← hL_app, ← hM'_app, ← sub_apply]
    exact ((L i - ∑ ψ : F, (ψ : StrongDual 𝕜 G).smulRight (Y_fn i hi ψ)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hY_dist i hi) (norm_nonneg _))
  let dual_sum : 𝕜 := ∑ ψ : F, (ψ : StrongDual 𝕜 G) (q_G (Ylim ψ))
  have hdual_sum_eq :
      ∑ s, χ s (q_G (∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Ylim ψ)) = dual_sum := by
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hre : (ψ : StrongDual 𝕜 G) (q_G (Ylim ψ)) =
        ∑ s, (ψ : StrongDual 𝕜 G) (b_G s) * χ s (q_G (Ylim ψ)) := by
      conv_lhs => rw [← b_G.sum_repr (q_G (Ylim ψ))]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    exact hre.symm
  have hdual_norm : ‖dual_sum‖ ≤ R := by
    calc ‖dual_sum‖ ≤ ∑ ψ : F, ‖(ψ : StrongDual 𝕜 G) (q_G (Ylim ψ))‖ := norm_sum_le _ _
      _ ≤ ∑ ψ : F, ‖(ψ : StrongDual 𝕜 G)‖ * (‖q_G‖ * ‖Ylim ψ‖) :=
          Finset.sum_le_sum fun ψ _ ↦ ((ψ : StrongDual 𝕜 G).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (q_G.le_opNorm _) (norm_nonneg _))
      _ ≤ ∑ ψ : F, 1 * (1 * ‖Ylim ψ‖) := Finset.sum_le_sum fun ψ _ ↦
          mul_le_mul (hF_sub ψ ψ.2) (mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _))
            (by positivity) zero_le_one
      _ = ∑ ψ : F, ‖Ylim ψ‖ := by simp
      _ ≤ R := hYlim_sum
  have hΦ_dual_diff : ‖Φlim S₀ - dual_sum‖ ≤ r / 6 := by
    have hS_eq : Φlim S₀ = ∑ s, χ s (q_G (W_incl (z s))) := by
      rw [cofin_dual_rep Φlim S₀, hS₀]; rfl
    rw [hS_eq, ← hdual_sum_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ s, χ s (q_G (W_incl (z s))) -
        χ s (q_G (∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Ylim ψ)) =
        χ s (q_G (W_incl (z s) - ∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Ylim ψ)) :=
      fun s ↦ by rw [← map_sub (χ s), ← map_sub q_G]
    simp_rw [hterm]
    calc ‖∑ s, χ s (q_G (W_incl (z s) - ∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Ylim ψ))‖
        ≤ ∑ s, ‖χ s (q_G (W_incl (z s) - ∑ ψ : F, (ψ : StrongDual 𝕜 G) (b_G s) • Ylim ψ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s, ‖χ s‖ * (‖q_G‖ * ((ε₁ + ε₀ * R) * ‖b_G s‖)) :=
          Finset.sum_le_sum fun s _ ↦ ((χ s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((q_G.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (happrox s) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ ∑ s, ‖χ s‖ * (1 * ((ε₁ + ε₀ * R) * ‖b_G s‖)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hq_norm (by positivity)) (norm_nonneg _)
      _ = (ε₁ + ε₀ * R) * ∑ s, ‖χ s‖ * ‖b_G s‖ := by
          simp_rw [one_mul]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ (ε₁ + ε₀ * 1) * C_G :=
          mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR_le_one hε₀_pos.le))
            (le_add_of_nonneg_left zero_le_one)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (by positivity)
      _ = r / 6 := by
          dsimp only [ε₁, ε₀]; field_simp [hC_G_pos.ne']; ring
  have hre_contra : RCLike.re (Φlim S₀) ≤ R + r / 6 := by
    calc RCLike.re (Φlim S₀) ≤ ‖Φlim S₀‖ := RCLike.re_le_norm _
      _ = ‖dual_sum + (Φlim S₀ - dual_sum)‖ := by congr 1; abel
      _ ≤ ‖dual_sum‖ + ‖Φlim S₀ - dual_sum‖ := norm_add_le _ _
      _ ≤ R + r / 6 := add_le_add hdual_norm hΦ_dual_diff
  have hR_lt : R < RCLike.re (Φlim S₀) - r / 3 := by
    dsimp only [R]; rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity : 0 < 1 + r)]
    have hpos : 0 < RCLike.re (Φlim S₀) - r / 3 := by linarith
    nlinarith
  linarith

end CofinLift

private lemma exists_finDim_approximant {𝒜 : BanachLipschitzIdeal.{u, v} 𝕜}
    {I : Type v} (𝒰 : Ultrafilter I)
    {X E : I → Type v}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] [∀ i, CompleteSpace (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (f : ∀ i, PointedLipschitz (X i) (E i)) (hf : BddAbove (Set.range fun i ↦ ‖f i‖))
    {M_f : ℝ} (hM_f_nonneg : 0 ≤ M_f) (hf_norm : ∀ i, ‖f i‖ ≤ M_f)
    (Z : FinSubspace 𝕜 (BanachUltraproduct 𝒰 X))
    (Y : CofinSubspace 𝕜 (BanachUltraproduct 𝒰 E))
    (s : Finset Z.Space) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 12) :
    ∃ g_a : PointedLipschitz Z.Space Y.Quot,
      ‖g_a‖ ≤ 4 * M_f ∧
      𝒜.enorm g_a ≤ ENNReal.ofReal (1 + δ) * (⨆ i, 𝒜.enorm (f i)) * ENNReal.ofReal (1 + δ) ∧
      ∀ z ∈ s,
        ‖g_a z - Y.quotProj (PointedLipschitz.ultraproduct 𝒰 f hf (Z.incl z))‖ ≤ δ := by
  classical
  -- Step 1: Lift `Z` and the finite span `W = span(f_𝒰 (Z.incl '' s))` into the factors.
  let f_𝒰 := PointedLipschitz.ultraproduct 𝒰 f hf
  obtain ⟨T, hT_mk, hT_bdd⟩ := exists_finSubspace_ultraproduct_lifting 𝒰 Z hδ_pos
  let W : FinSubspace 𝕜 (BanachUltraproduct 𝒰 E) :=
    FinSubspace.spanFinset (s.image (fun z ↦ f_𝒰 (Z.incl z)))
  obtain ⟨U, hU_mk, hU_bdd⟩ :=
    exists_finSubspace_ultraproduct_lifting 𝒰 W (by norm_num : (0 : ℝ) < 1)
  have hU_bdd2 : ∀ᶠ i in (𝒰 : Filter I), ‖U i‖ ≤ 2 :=
    hU_bdd.mono fun i hi ↦ by linarith
  -- Step 2: Lift `Y.quotProj` on `W` and pick a factor index where all estimates hold jointly.
  let K_norm : ℝ := 1 + ∑ z ∈ s, ‖f_𝒰 (Z.incl z)‖
  have hK_pos : 0 < K_norm := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let r : ℝ := min δ (δ / (2 * K_norm))
  have hr0 : 0 < r := lt_min hδ_pos (div_pos hδ_pos (by positivity))
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hQ_ev := exists_cofinQuot_ultraproduct_lifting 𝒰 U W.incl hU_mk hU_bdd2
    Y.quotProj Y.norm_quotProj_le (Y.quotProj.comp W.incl) rfl hr0 W.norm_incl_le
  have hpt_ev : ∀ᶠ i in (𝒰 : Filter I),
      ∀ z ∈ s, ∃ wz : W.Space, (wz : BanachUltraproduct 𝒰 E) = f_𝒰 (Z.incl z) ∧
        ‖f i (T i z) - U i wz‖ ≤ δ / 4 := by
    refine s.eventually_all.mpr fun z hz ↦ ?_
    let wz : W.Space := ⟨f_𝒰 (Z.incl z),
      FinSubspace.mem_spanFinset (Finset.mem_image_of_mem _ hz)⟩
    obtain ⟨hTz, hT_eq⟩ := hT_mk z
    obtain ⟨hUw, hU_eq⟩ := hU_mk wz
    have hfu_mem : Memℓp (fun i ↦ f i (T i z)) ∞ :=
      PointedLipschitz.memℓp_ultraproduct hf ⟨fun i ↦ T i z, hTz⟩
    let u₁ : lp E ∞ := ⟨fun i ↦ f i (T i z), hfu_mem⟩
    let u₂ : lp E ∞ := ⟨fun i ↦ U i wz, hUw⟩
    let diff_u : lp E ∞ := u₁ - u₂
    have hmk_zero : BanachUltraproduct.mk 𝒰 diff_u = 0 := by
      have hfu_mk : BanachUltraproduct.mk 𝒰 u₁ = f_𝒰 (Z.incl z) := by
        change BanachUltraproduct.mk 𝒰 ⟨fun i ↦ f i (T i z), hfu_mem⟩ =
          PointedLipschitz.ultraproduct 𝒰 f hf (Z.incl z)
        rw [← hT_eq, PointedLipschitz.ultraproduct_mkOfBounded,
          BanachUltraproduct.mkOfBounded_def]
      have hUw_mk : BanachUltraproduct.mk 𝒰 u₂ = f_𝒰 (Z.incl z) := by
        change BanachUltraproduct.mk 𝒰 ⟨fun i ↦ U i wz, hUw⟩ = f_𝒰 (Z.incl z)
        have hW_eq : W.incl wz = f_𝒰 (Z.incl z) := by simp [wz]
        rw [← hW_eq, ← hU_eq, BanachUltraproduct.mkOfBounded_def]
      rw [BanachUltraproduct.mk_sub, hfu_mk, hUw_mk, sub_self]
    have htend : Tendsto (fun i ↦ ‖diff_u i‖) (𝒰 : Filter I) (𝓝 0) := by
      simpa [hmk_zero] using BanachUltraproduct.tendsto_norm (𝒰 := 𝒰) diff_u
    exact (htend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).mono
      fun i hi ↦ ⟨wz, rfl, hi⟩
  -- Step 3: Form `g_a = Q ∘ f i ∘ T i` and verify its Lipschitz, ideal-gauge, and pointwise bounds.
  obtain ⟨i, hiT, ⟨Q, hQ_norm, hQ_comp⟩, hi_pt⟩ := (hT_bdd.and (hQ_ev.and hpt_ev)).exists
  let g_a : PointedLipschitz Z.Space Y.Quot :=
    (Q.toPointedLipschitz.comp (f i)).comp (T i).toPointedLipschitz
  have hQ_le_δ : ‖Q‖ ≤ 1 + δ := hQ_norm.trans (by linarith)
  have hQ_le2 : ‖Q‖ ≤ 2 := hQ_le_δ.trans (by linarith)
  have hT_le2 : ‖T i‖ ≤ 2 := hiT.trans (by linarith)
  refine ⟨g_a, ?_, ?_, ?_⟩
  · have hg1 : ‖g_a‖ ≤ ‖Q.toPointedLipschitz.comp (f i)‖ * ‖(T i).toPointedLipschitz‖ :=
      (Q.toPointedLipschitz.comp (f i)).norm_comp_le (T i).toPointedLipschitz
    have hg2 : ‖Q.toPointedLipschitz.comp (f i)‖ ≤ ‖Q.toPointedLipschitz‖ * ‖f i‖ :=
      Q.toPointedLipschitz.norm_comp_le (f i)
    calc ‖g_a‖ ≤ (‖Q.toPointedLipschitz‖ * ‖f i‖) * ‖(T i).toPointedLipschitz‖ :=
          hg1.trans (mul_le_mul_of_nonneg_right hg2 (norm_nonneg _))
      _ = (‖Q‖ * ‖f i‖) * ‖T i‖ := by
          simp only [ContinuousLinearMap.norm_toPointedLipschitz]
      _ ≤ (2 * M_f) * 2 := mul_le_mul (mul_le_mul hQ_le2 (hf_norm i) (norm_nonneg _)
          zero_le_two) hT_le2 (norm_nonneg _) (by positivity)
      _ = 4 * M_f := by ring
  · have hQe : ‖Q‖ₑ ≤ ENNReal.ofReal (1 + δ) := by
      rw [← _root_.ofReal_norm]; exact ENNReal.ofReal_le_ofReal hQ_le_δ
    have hTe : ‖(T i).toPointedLipschitz‖ₑ ≤ ENNReal.ofReal (1 + δ) := by
      rw [← _root_.ofReal_norm, ContinuousLinearMap.norm_toPointedLipschitz]
      exact ENNReal.ofReal_le_ofReal hiT
    have hfe : 𝒜.enorm (f i) ≤ ⨆ j, 𝒜.enorm (f j) := le_iSup (fun j ↦ 𝒜.enorm (f j)) i
    exact (𝒜.enorm_comp_le Q (f i) (T i).toPointedLipschitz).trans (by gcongr)
  · intro z hz
    obtain ⟨wz, hwz_eq, hwz_pt⟩ := hi_pt z hz
    have hwz_norm : ‖wz‖ ≤ K_norm := by
      have hle_sum : ‖f_𝒰 (Z.incl z)‖ ≤ ∑ w ∈ s, ‖f_𝒰 (Z.incl w)‖ :=
        Finset.single_le_sum (f := fun w ↦ ‖f_𝒰 (Z.incl w)‖) (fun _ _ ↦ norm_nonneg _) hz
      change ‖(wz : BanachUltraproduct 𝒰 E)‖ ≤ _
      rw [hwz_eq]; linarith
    have hr_mul : r * ‖wz‖ ≤ δ / 2 := by
      have hr_bound : r ≤ δ / (2 * K_norm) := min_le_right _ _
      calc r * ‖wz‖ ≤ (δ / (2 * K_norm)) * K_norm :=
            mul_le_mul hr_bound hwz_norm (norm_nonneg _) (by positivity)
        _ = δ / 2 := by field_simp [hK_pos.ne']
    have h1 : ‖Q (f i (T i z) - U i wz)‖ ≤ δ / 2 :=
      (Q.le_opNorm _).trans ((mul_le_mul hQ_le2 hwz_pt (norm_nonneg _) zero_le_two).trans_eq
        (by ring))
    have h2 : ‖Q (U i wz) - Y.quotProj (f_𝒰 (Z.incl z))‖ ≤ δ / 2 := by
      have heq : Q (U i wz) - Y.quotProj (f_𝒰 (Z.incl z)) =
          (Q.comp (U i) - Y.quotProj.comp W.incl) wz := by
        simp [hwz_eq]
      rw [heq]
      exact ((Q.comp (U i) - Y.quotProj.comp W.incl).le_opNorm wz).trans
        ((mul_le_mul_of_nonneg_right hQ_comp (norm_nonneg _)).trans hr_mul)
    have hga_eq : g_a z - Y.quotProj (f_𝒰 (Z.incl z)) =
        Q (f i (T i z)) - Y.quotProj (f_𝒰 (Z.incl z)) := by
      simp only [g_a, PointedLipschitz.comp_apply, ContinuousLinearMap.toPointedLipschitz_apply]
    calc ‖g_a z - Y.quotProj (f_𝒰 (Z.incl z))‖
        = ‖Q (f i (T i z)) - Y.quotProj (f_𝒰 (Z.incl z))‖ := by rw [hga_eq]
      _ = ‖Q (f i (T i z) - U i wz) + (Q (U i wz) - Y.quotProj (f_𝒰 (Z.incl z)))‖ := by
          congr 1; rw [map_sub]; abel
      _ ≤ ‖Q (f i (T i z) - U i wz)‖ + ‖Q (U i wz) - Y.quotProj (f_𝒰 (Z.incl z))‖ :=
          norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
      _ = δ := add_halves δ

/-- If a Banach Lipschitz ideal is maximal and pointwise lower semicontinuous on uniformly
Lipschitz nets, then it is ultrastable (Albarracín–Turco 2024). -/
theorem isUltrastable_of_isMaximal_of_pointwiseLsc {𝒜 : BanachLipschitzIdeal.{u, v} 𝕜}
    (hmax : 𝒜.IsMaximal) (hlsc : PointwiseLsc 𝒜) : 𝒜.IsUltrastable := by
  classical
  -- Step 1: Reduce via maximality to bounding `𝒜.enorm (q_Y ∘ f_𝒰 ∘ ι_Z)` on finite components.
  rw [𝒜.isUltrastable_iff]
  intro I 𝒰 X E _ _ _ _ _ _ f hf
  rw [hmax.enorm_eq_maxEnorm, BanachLipschitzIdeal.maxEnorm_def]
  refine iSup₂_le fun Z Y ↦ ?_
  let f_𝒰 := PointedLipschitz.ultraproduct 𝒰 f hf
  let g : PointedLipschitz Z.Space Y.Quot :=
    Y.quotProj.toPointedLipschitz.comp (f_𝒰.comp Z.incl.toPointedLipschitz)
  let C : ℝ≥0∞ := ⨆ i, 𝒜.enorm (f i)
  by_cases hC_top : C = ∞
  · change 𝒜.enorm g ≤ C; simp [hC_top]
  have ⟨M₀, hM₀⟩ := hf
  let M_f : ℝ := max M₀ 0
  have hf_norm : ∀ i, ‖f i‖ ≤ M_f := fun i ↦ (hM₀ ⟨i, rfl⟩).trans (le_max_left _ 0)
  have hM_f_nonneg : 0 ≤ M_f := le_max_right _ 0
  -- Step 2: Direct pairs `(s, δ)` by inclusion of `s` and decrease of `δ`, and build `g_net`.
  let ι : Type v := Finset Z.Space × Set.Ioc (0 : ℝ) (1 / 12)
  let l : Filter ι := ⨅ p : ι, principal {a : ι | p.1 ⊆ a.1 ∧ a.2.1 ≤ p.2.1}
  have : Nonempty ι := ⟨(∅, ⟨1 / 12, by norm_num, le_rfl⟩)⟩
  have hl_ne : l.NeBot := Filter.iInf_neBot_of_directed
    (fun p q ↦ ⟨(p.1 ∪ q.1, ⟨min p.2.1 q.2.1, lt_min p.2.2.1 q.2.2.1,
        (min_le_left _ _).trans p.2.2.2⟩),
      principal_mono.mpr fun _ ha ↦ ⟨Finset.subset_union_left.trans ha.1,
        ha.2.trans (min_le_left _ _)⟩,
      principal_mono.mpr fun _ ha ↦ ⟨Finset.subset_union_right.trans ha.1,
        ha.2.trans (min_le_right _ _)⟩⟩)
    fun p ↦ principal_neBot_iff.mpr ⟨p, subset_rfl, le_rfl⟩
  choose g_net hg_norm hg_enorm hg_close using fun a : ι ↦
    exists_finDim_approximant (𝒜 := 𝒜) 𝒰 f hf hM_f_nonneg hf_norm Z Y a.1 a.2.2.1 a.2.2.2
  have hg_bdd : BddAbove (Set.range fun a ↦ ‖g_net a‖) :=
    ⟨4 * M_f, by rintro _ ⟨a, rfl⟩; exact hg_norm a⟩
  have hg_tend : ∀ z : Z.Space, Tendsto (fun a ↦ g_net a z) l (𝓝 (g z)) := fun z ↦ by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let δ₀ : ℝ := min (ε / 2) (1 / 12)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε) (by norm_num)
    have hδ₀_le : δ₀ ≤ 1 / 12 := min_le_right _ _
    let p₀ : ι := ({z}, ⟨δ₀, hδ₀_pos, hδ₀_le⟩)
    refine mem_iInf_of_mem p₀ (mem_principal.2 fun a ha ↦ ?_)
    have hz_mem : z ∈ a.1 := ha.1 (Finset.mem_singleton_self z)
    change dist (g_net a z) (g z) < ε
    rw [dist_eq_norm]
    simpa only [g, PointedLipschitz.comp_apply, ContinuousLinearMap.toPointedLipschitz_apply] using
      ((hg_close a z hz_mem).trans ha.2).trans_lt (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hε))
  -- Step 3: Apply `PointwiseLsc` along `l` and pass to the limit `δ₁ → 0`.
  have hlsc_bd := hlsc l g_net g hg_bdd hg_tend
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let δ₁ : ℝ := min (1 / 12) ((ε : ℝ) / (3 * (C.toReal + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (div_pos hε_pos (by positivity))
  have hδ₁_le : δ₁ ≤ 1 / 12 := min_le_left _ _
  let p₁ : ι := (∅, ⟨δ₁, hδ₁_pos, hδ₁_le⟩)
  have hev_C : ∀ᶠ a in l, 𝒜.enorm (g_net a) ≤
      ENNReal.ofReal (1 + δ₁) * C * ENNReal.ofReal (1 + δ₁) := by
    refine mem_iInf_of_mem p₁ (mem_principal.2 fun a ha ↦ (hg_enorm a).trans ?_)
    have hle : ENNReal.ofReal (1 + a.2.1) ≤ ENNReal.ofReal (1 + δ₁) :=
      ENNReal.ofReal_le_ofReal (by linarith [ha.2])
    gcongr
  have hlim_bd : l.liminf (fun a ↦ 𝒜.enorm (g_net a)) ≤
      ENNReal.ofReal (1 + δ₁) * C * ENNReal.ofReal (1 + δ₁) :=
    Filter.liminf_le_of_frequently_le' hev_C.frequently
  have hsq : (1 + δ₁) * (1 + δ₁) * C.toReal ≤ C.toReal + ε := by
    have h1 : (1 + δ₁) * (1 + δ₁) ≤ 1 + 3 * δ₁ := by
      have hsq_le : δ₁ * δ₁ ≤ δ₁ :=
        mul_le_of_le_one_right hδ₁_pos.le (hδ₁_le.trans (by norm_num))
      linarith
    have h2 : 3 * δ₁ ≤ (ε : ℝ) / (C.toReal + 1) := by
      have hle : δ₁ ≤ (ε : ℝ) / (3 * (C.toReal + 1)) := min_le_right _ _
      calc 3 * δ₁ ≤ 3 * ((ε : ℝ) / (3 * (C.toReal + 1))) := by linarith
        _ = (ε : ℝ) / (C.toReal + 1) := by field_simp
    have h3 : (1 + δ₁) * (1 + δ₁) * C.toReal ≤ (1 + (ε : ℝ) / (C.toReal + 1)) * C.toReal :=
      mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    have h4 : ((ε : ℝ) / (C.toReal + 1)) * C.toReal ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < C.toReal + 1)]
      nlinarith [hε_pos]
    linarith
  have hC_eq : C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC_top).symm
  calc 𝒜.enorm g ≤ l.liminf (fun a ↦ 𝒜.enorm (g_net a)) := hlsc_bd
    _ ≤ ENNReal.ofReal (1 + δ₁) * C * ENNReal.ofReal (1 + δ₁) := hlim_bd
    _ = ENNReal.ofReal ((1 + δ₁) * (1 + δ₁) * C.toReal) := by
        conv_lhs =>
          rw [hC_eq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + δ₁),
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C.toReal + ε) := ENNReal.ofReal_le_ofReal hsq
    _ = C + ε := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le,
          ENNReal.ofReal_toReal hC_top, ENNReal.ofReal_coe_nnreal]

/-- Non-vacuity witness: the full pointed-Lipschitz ideal `f ↦ ‖f‖ₑ` is maximal and satisfies
`PointwiseLsc`, demonstrating joint satisfiability of the hypotheses of
`isUltrastable_of_isMaximal_of_pointwiseLsc`. -/
example : ∃ 𝒜 : BanachLipschitzIdeal.{u, v} 𝕜,
    𝒜.IsMaximal ∧ PointwiseLsc 𝒜 ∧ 𝒜.IsUltrastable := by
  let 𝒜 : BanachLipschitzIdeal.{u, v} 𝕜 := BanachLipschitzIdeal.ofLowerSemicontinuous
    (fun f ↦ ‖f‖ₑ)
    (fun f g ↦ eNorm_add_le f g)
    (fun c f ↦ eNorm_smul c f)
    (fun _ ↦ le_rfl)
    (fun h y ↦ by
      rw [← _root_.ofReal_norm, PointedLipschitz.norm_smulRight,
        ENNReal.ofReal_mul (norm_nonneg _), _root_.ofReal_norm, _root_.ofReal_norm])
    (fun T f h ↦ by
      rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (((T.toPointedLipschitz.comp f).norm_comp_le h).trans
        (mul_le_mul_of_nonneg_right ((T.toPointedLipschitz.norm_comp_le f).trans
          (by rw [ContinuousLinearMap.norm_toPointedLipschitz])) (norm_nonneg _))))
    (fun _ _ ↦ continuous_eNorm.lowerSemicontinuous)
  have h𝒜 : ∀ {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      (f : PointedLipschitz X E), 𝒜.enorm f = ‖f‖ₑ := fun f ↦
    BanachLipschitzIdeal.ofLowerSemicontinuous_enorm _ _ _ _ _ _ _ f
  have hreg : 𝒜.IsRegular := by
    rw [BanachLipschitzIdeal.isRegular_iff]
    intro X E _ _ _ _ _ _ f
    have hnorm_eq : ‖f‖ = ‖(inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f‖ := by
      apply le_antisymm
      · refine (PointedLipschitz.norm_le_iff (norm_nonneg _)).2 fun x y ↦ ?_
        have hsub :=
          ((inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f).norm_sub_apply_le x y
        simp only [PointedLipschitz.comp_apply, ContinuousLinearMap.toPointedLipschitz_apply,
          ← map_sub, inclusionInSmallDoubleDual_norm_map] at hsub
        simpa only [dist_eq_norm] using hsub
      · calc ‖(inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz.comp f‖
            ≤ ‖(inclusionInSmallDoubleDual 𝕜 E).toPointedLipschitz‖ * ‖f‖ :=
              PointedLipschitz.norm_comp_le _ _
          _ = ‖inclusionInSmallDoubleDual 𝕜 E‖ * ‖f‖ := by
              rw [ContinuousLinearMap.norm_toPointedLipschitz]
          _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (inclusionInSmallDoubleDual_norm_le 𝕜 E)
              (norm_nonneg _)
          _ = ‖f‖ := one_mul _
    simp only [h𝒜, ← _root_.ofReal_norm, hnorm_eq, and_self]
  have hult : 𝒜.IsUltrastable := by
    rw [BanachLipschitzIdeal.isUltrastable_iff]
    intro I 𝒰 X E _ _ _ _ _ _ f hf
    simp only [h𝒜]
    have hle : ‖PointedLipschitz.ultraproduct 𝒰 f hf‖ ≤ ⨆ i, ‖f i‖ :=
      PointedLipschitz.norm_ultraproduct_le 𝒰 f hf
    rw [← _root_.ofReal_norm]
    calc ENNReal.ofReal ‖PointedLipschitz.ultraproduct 𝒰 f hf‖
        ≤ ENNReal.ofReal (⨆ i, ‖f i‖) := ENNReal.ofReal_le_ofReal hle
      _ ≤ ⨆ i, ‖f i‖ₑ := by
          by_cases hI : IsEmpty I
          · simp
          · rw [not_isEmpty_iff] at hI
            have htop : (⨆ j, ‖f j‖ₑ) ≠ ⊤ := by
              obtain ⟨M, hM⟩ := hf
              exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| iSup_le fun j ↦ by
                rw [← _root_.ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM ⟨j, rfl⟩)
            refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr (ciSup_le fun i ↦ ?_)
            have hle_i : ENNReal.ofReal ‖f i‖ ≤ ⨆ j, ‖f j‖ₑ := by
              rw [_root_.ofReal_norm]; exact le_iSup (fun j ↦ ‖f j‖ₑ) i
            exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle_i
  have hmax : 𝒜.IsMaximal := BanachLipschitzIdeal.isMaximal_of_isRegular_of_isUltrastable hreg hult
  have hlsc : PointwiseLsc 𝒜 := by
    intro ι l hl X E _ _ _ _ _ _ g_net g _ htend
    simp only [h𝒜]
    set L : ℝ≥0∞ := l.liminf fun a ↦ ‖g_net a‖ₑ
    by_cases hL : L = ∞
    · simp [hL]
    · rw [← _root_.ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hL]
      refine (PointedLipschitz.norm_le_iff ENNReal.toReal_nonneg).2 fun x y ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hL_lt : L < L + ENNReal.ofReal (ε / (2 * (dist x y + 1))) := by
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (2 * (dist x y + 1))) :=
          ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))
        exact ENNReal.lt_add_right hL hpos.ne'
      have hfreq : ∃ᶠ a in l, ‖g_net a‖ₑ < L + ENNReal.ofReal (ε / (2 * (dist x y + 1))) :=
        Filter.frequently_lt_of_liminf_lt (Filter.isCoboundedUnder_ge_of_le l fun _ ↦ le_top) hL_lt
      have hev : ∀ᶠ a in l,
          dist (g x) (g y) - ε / 2 < dist (g_net a x) (g_net a y) := by
        have hdist := (htend x).dist (htend y)
        exact hdist.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨a, ha_n, ha_d⟩ := (hfreq.and_eventually hev).exists
      have ha_fin : L + ENNReal.ofReal (ε / (2 * (dist x y + 1))) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hL, ENNReal.ofReal_ne_top⟩
      have ha_real : ‖g_net a‖ ≤ L.toReal + ε / (2 * (dist x y + 1)) := by
        have h1 : ‖g_net a‖ ≤ (L + ENNReal.ofReal (ε / (2 * (dist x y + 1)))).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal ha_fin).mp (by rw [_root_.ofReal_norm]; exact ha_n.le)
        rwa [ENNReal.toReal_add hL ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (div_nonneg hε.le (by positivity))] at h1
      have hmul : dist (g_net a x) (g_net a y) ≤
          (L.toReal + ε / (2 * (dist x y + 1))) * dist x y :=
        (g_net a).dist_apply_le_mul x y |>.trans (mul_le_mul_of_nonneg_right ha_real dist_nonneg)
      have hdiv : ε / (2 * (dist x y + 1)) * dist x y ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (dist x y + 1))]
        nlinarith [dist_nonneg (x := x) (y := y)]
      nlinarith
  exact ⟨𝒜, hmax, hlsc, isUltrastable_of_isMaximal_of_pointwiseLsc hmax hlsc⟩

end Properties

end PaperLib.NormedSpace.BanachLipschitzIdeal
