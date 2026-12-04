/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.HyperbolicSet

import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Homoclinic Non-Maximal Shadowing Counterexample for Arnold's Cat Map

This module constructs an explicit nonzero homoclinic point `Dynamics.catHomoclinicPoint` and
homoclinic compact invariant set `Dynamics.catHomoclinicSet` for Arnold's cat map on the flat
$2$-torus `UnitAddTorus (Fin 2)`, proves that `Dynamics.catHomoclinicSet` is a uniformly hyperbolic
compact invariant set (`Dynamics.IsUniformlyHyperbolicSetWith`), and proves that intrinsic shadowing
inside `catHomoclinicSet` fails (`Dynamics.not_exists_mem_catHomoclinicSet_shadows`), witnessing
that `catHomoclinicSet` is not locally maximal (`Dynamics.not_isLocallyMaximalSet_catHomoclinicSet`)
and that local maximality is essential for intrinsic hyperbolic-set shadowing.

## Main declarations

* `Dynamics.catHomoclinicPoint`, `Dynamics.catHomoclinicPoint_def`,
  `Dynamics.catHomoclinicPoint_ne_zero`: explicit nonzero homoclinic point of Arnold's cat map on
  `UnitAddTorus (Fin 2)`.
* `Dynamics.catHomoclinicSet`, `Dynamics.catHomoclinicSet_def`, `Dynamics.mem_catHomoclinicSet_iff`:
  compact invariant homoclinic closure `{0} ∪ {f^n(catHomoclinicPoint) | n ∈ ℤ}`.
* `Dynamics.isUniformlyHyperbolicSetWith_catHomoclinicSet`,
  `Dynamics.isUniformlyHyperbolicSet_catHomoclinicSet`: uniform hyperbolicity of
  `catHomoclinicSet` with constants `(1, (3 - √5) / 2)`.
* `Dynamics.not_exists_mem_catHomoclinicSet_shadows`,
  `Dynamics.not_isLocallyMaximalSet_catHomoclinicSet`: failure of intrinsic `catHomoclinicSet`
  shadowing and failure of local maximality.
-/

public section

open Filter Matrix Set Topology UnitAddTorus
open scoped FlatTorus Manifold

namespace Dynamics

section CatHomoclinicCounterexample

/-- Nonzero transverse homoclinic point of Arnold's cat map on `UnitAddTorus (Fin 2)` at `0`,
defined as the torus projection of `(1 / (1 + φ ^ 2)) • catStableVec` where `φ = (1 + √5) / 2`. -/
noncomputable def catHomoclinicPoint : UnitAddTorus (Fin 2) :=
  UnitAddTorus.ofEuclidean 2 ((1 / (1 + ((1 + Real.sqrt 5) / 2) ^ 2)) • catStableVec)

/-- Definitional unfolding of `Dynamics.catHomoclinicPoint`. -/
lemma catHomoclinicPoint_def :
    catHomoclinicPoint =
      UnitAddTorus.ofEuclidean 2 ((1 / (1 + ((1 + Real.sqrt 5) / 2) ^ 2)) • catStableVec) := by
  rfl

/-- `Dynamics.catHomoclinicPoint` is distinct from `0 : UnitAddTorus (Fin 2)`. -/
theorem catHomoclinicPoint_ne_zero : catHomoclinicPoint ≠ 0 := by
  intro h0
  have hcoord : (((1 / (1 + ((1 + Real.sqrt 5) / 2) ^ 2)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have h := congrFun h0 0
    simpa [catHomoclinicPoint, UnitAddTorus.ofEuclidean_apply, catStableVec_zero] using h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp hcoord)
  rw [zsmul_eq_mul, mul_one] at hk
  have hs5 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi : 1 < ((1 + Real.sqrt 5) / 2) ^ 2 := by nlinarith
  have hk_pos : ((0 : ℤ) : ℝ) < (k : ℝ) := by simp only [Int.cast_zero, hk]; positivity
  have hk_lt1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by
    simp only [Int.cast_one, hk]; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hk0 : 0 < k := Int.cast_lt.mp hk_pos
  have hk1 : k < 1 := Int.cast_lt.mp hk_lt1
  omega

/-- Compact invariant homoclinic set `{0} ∪ {f ^ n (catHomoclinicPoint) | n ∈ ℤ}` of Arnold's cat
map on `UnitAddTorus (Fin 2)`. -/
noncomputable def catHomoclinicSet : Set (UnitAddTorus (Fin 2)) :=
  insert 0 (Set.range fun n : ℤ ↦
    ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph ^ n) catHomoclinicPoint)

/-- Definitional unfolding of `Dynamics.catHomoclinicSet`. -/
lemma catHomoclinicSet_def :
    catHomoclinicSet = insert 0 (Set.range fun n : ℤ ↦
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph ^ n)
        catHomoclinicPoint) := by rfl

/-- Membership characterization for `Dynamics.catHomoclinicSet`. -/
@[simp, grind =] lemma mem_catHomoclinicSet_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ catHomoclinicSet ↔ x = 0 ∨ ∃ n : ℤ,
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph ^ n)
        catHomoclinicPoint = x := by
  change x ∈ insert 0 _ ↔ _; simp only [mem_insert_iff, mem_range]

private lemma matrixEndomorphism_ofEuclidean_two (B : Matrix (Fin 2) (Fin 2) ℤ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus.matrixEndomorphism B (UnitAddTorus.ofEuclidean 2 v) =
      UnitAddTorus.ofEuclidean 2 (euclideanMatrixCLM B v) := by
  rw [UnitAddTorus.ofEuclidean_def, UnitAddTorus.matrixEndomorphism_coe,
    UnitAddTorus.ofEuclidean_def]
  ext i; simp [euclideanMatrixCLM_apply]

private lemma tendsto_catHomoclinicPoint_fwd_bwd :
    Tendsto (fun n : ℕ ↦
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph)^[n]
        catHomoclinicPoint) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph).symm^[n]
        catHomoclinicPoint) atTop (𝓝 0) := by
  obtain ⟨hdet, -, hlam0, hlam1, -, -, -, -, -, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp isEuclideanHyperbolicMatrixWith_catMap
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hden : 0 < 1 + φ ^ 2 := by positivity
  let vs : EuclideanSpace ℝ (Fin 2) := (1 / (1 + φ ^ 2)) • catStableVec
  let wu : EuclideanSpace ℝ (Fin 2) := -((φ / (1 + φ ^ 2)) • catUnstableVec)
  have hvs_mem : vs ∈ catStableSubmodule := by
    rw [catStableSubmodule_def]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hwu_mem : wu ∈ catUnstableSubmodule := by
    rw [catUnstableSubmodule_def]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hq_wu : catHomoclinicPoint = UnitAddTorus.ofEuclidean 2 wu := by
    have heq : vs = WithLp.toLp 2 ![1, 0] + wu := by
      ext i; fin_cases i
      · simp [vs, wu, catStableVec_zero, catUnstableVec_zero]; field_simp [hden.ne']; ring
      · simp [vs, wu, catStableVec_one, catUnstableVec_one]; ring
    have he₀ : UnitAddTorus.ofEuclidean 2 (WithLp.toLp 2 ![1, 0]) = 0 := by
      ext i; rw [UnitAddTorus.ofEuclidean_apply, Pi.zero_apply]
      fin_cases i <;> [simp; exact QuotientAddGroup.mk_zero _]
    change UnitAddTorus.ofEuclidean 2 vs = _
    rw [heq, UnitAddTorus.ofEuclidean_add, he₀, zero_add]
  have hinv_mat : (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).val =
      unimodularInvMatrix TauCeti.catMap := by
    calc (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).val
        = (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).val *
            (UnitAddTorus.catMapGL.val * unimodularInvMatrix TauCeti.catMap) := by
          rw [UnitAddTorus.catMapGL_val, mul_unimodularInvMatrix_of_abs_det_eq_one hdet, mul_one]
      _ = ((UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).val * UnitAddTorus.catMapGL.val) *
            unimodularInvMatrix TauCeti.catMap := (Matrix.mul_assoc _ _ _).symm
      _ = unimodularInvMatrix TauCeti.catMap := by
          rw [UnitAddTorus.catMapGL.inv_mul, one_mul]
  refine ⟨?_, ?_⟩
  · have hlimE : Tendsto (fun n : ℕ ↦ euclideanMatrixCLM (TauCeti.catMap ^ n) vs) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ by simpa only [one_mul] using hconFs n vs hvs_mem)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const ‖vs‖)
    have hlimT := ((UnitAddTorus.continuous_ofEuclidean 2).tendsto 0).comp hlimE
    rw [UnitAddTorus.ofEuclidean_zero] at hlimT
    refine hlimT.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have h1 : ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph)^[n]
        catHomoclinicPoint =
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL)^[n]
          (UnitAddTorus.ofEuclidean 2 vs) := rfl
    rw [h1, UnitAddTorus.matrixAutomorphism_iterate, UnitAddTorus.catMapGL_val,
      matrixEndomorphism_ofEuclidean_two]
  · have hlimE : Tendsto (fun n : ℕ ↦
        euclideanMatrixCLM (unimodularInvMatrix TauCeti.catMap ^ n) wu) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ by simpa only [one_mul] using hconFu n wu hwu_mem)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const ‖wu‖)
    have hlimT := ((UnitAddTorus.continuous_ofEuclidean 2).tendsto 0).comp hlimE
    rw [UnitAddTorus.ofEuclidean_zero] at hlimT
    refine hlimT.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hq_wu]
    have hsymm_fn : (((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph).symm :
          UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
          UnitAddTorus.matrixEndomorphism (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).val :=
      funext (UnitAddTorus.matrixAutomorphism_symm_apply UnitAddTorus.catMapGL)
    rw [hsymm_fn, UnitAddTorus.matrixEndomorphism_iterate, hinv_mat,
      matrixEndomorphism_ofEuclidean_two]

private lemma isCompact_and_invariant_catHomoclinicSet :
    IsCompact catHomoclinicSet ∧
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph '' catHomoclinicSet =
        catHomoclinicSet := by
  let f := (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph
  obtain ⟨hfwd, hbwd⟩ := tendsto_catHomoclinicPoint_fwd_bwd
  have hcomp_eq : catHomoclinicSet =
      insert 0 (Set.range fun n : ℕ ↦ f^[n] catHomoclinicPoint) ∪
        insert 0 (Set.range fun n : ℕ ↦ f.symm^[n] catHomoclinicPoint) := by
    ext x; simp only [mem_catHomoclinicSet_iff, mem_union, mem_insert_iff, mem_range]
    constructor
    · rintro (rfl | ⟨n, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases hn : 0 ≤ n
        · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
          exact Or.inl (Or.inr ⟨m, (homeomorph_zpow_natCast_eq_iterate f m _).symm⟩)
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
          rw [hm, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
          exact Or.inr (Or.inr ⟨m, rfl⟩)
    · rintro ((rfl | ⟨m, rfl⟩) | (rfl | ⟨m, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨m, homeomorph_zpow_natCast_eq_iterate f m _⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨-(m : ℤ), ?_⟩
        rw [← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
  have hf0 : f 0 = 0 := map_zero (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL)
  refine ⟨hcomp_eq ▸ hfwd.isCompact_insert_range.union hbwd.isCompact_insert_range, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rcases mem_catHomoclinicSet_iff.mp hx with rfl | ⟨n, rfl⟩
    · rw [hf0]; exact mem_catHomoclinicSet_iff.mpr (Or.inl rfl)
    · refine mem_catHomoclinicSet_iff.mpr (Or.inr ⟨n + 1, ?_⟩)
      rw [add_comm n 1, homeomorph_zpow_add_apply, zpow_one]
  · intro y hy
    rcases mem_catHomoclinicSet_iff.mp hy with rfl | ⟨n, rfl⟩
    · exact ⟨0, mem_catHomoclinicSet_iff.mpr (Or.inl rfl), hf0⟩
    · refine ⟨(f ^ (n - 1)) catHomoclinicPoint, mem_catHomoclinicSet_iff.mpr (Or.inr ⟨n - 1, rfl⟩),
        ?_⟩
      rw [show f ((f ^ (n - 1)) catHomoclinicPoint) = (f ^ (1 + (n - 1))) catHomoclinicPoint by
        rw [homeomorph_zpow_add_apply, zpow_one], show 1 + (n - 1) = n by omega]

/-- `Dynamics.catHomoclinicSet` is a uniformly hyperbolic compact invariant set of Arnold's cat
map on `UnitAddTorus (Fin 2)` with constants `(1, (3 - √5) / 2)`. -/
theorem isUniformlyHyperbolicSetWith_catHomoclinicSet :
    IsUniformlyHyperbolicSetWith (ModelWithCorners.pi (fun _ : Fin 2 ↦ 𝓘(ℝ)))
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph
      catHomoclinicSet 1 ((3 - Real.sqrt 5) / 2) :=
  isAnosovDiffeoWith_catMapGL.isUniformlyHyperbolicSetWith
    isCompact_and_invariant_catHomoclinicSet.1 isCompact_and_invariant_catHomoclinicSet.2

/-- Existential form of `Dynamics.isUniformlyHyperbolicSetWith_catHomoclinicSet`. -/
theorem isUniformlyHyperbolicSet_catHomoclinicSet :
    IsUniformlyHyperbolicSet (ModelWithCorners.pi (fun _ : Fin 2 ↦ 𝓘(ℝ)))
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph
      catHomoclinicSet :=
  ⟨1, (3 - Real.sqrt 5) / 2, isUniformlyHyperbolicSetWith_catHomoclinicSet⟩

/-- Sharpness of local maximality in the hyperbolic-set shadowing theorem: there exists `ε > 0` such
that for every `δ > 0`, Arnold's cat map admits a two-sided `δ`-pseudo-orbit entirely contained in
`Dynamics.catHomoclinicSet` that is not `ε`-shadowed by any point inside `catHomoclinicSet`. -/
theorem not_exists_mem_catHomoclinicSet_shadows :
    ∃ ε > 0, ∀ {δ : ℝ}, 0 < δ →
      ∃ ξ : ℤ → UnitAddTorus (Fin 2),
        IsTwoSidedPseudoOrbit
          (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph δ ξ ∧
        (∀ k : ℤ, ξ k ∈ catHomoclinicSet) ∧
        ¬ ∃ z ∈ catHomoclinicSet, TwoSidedShadows
          (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph ε z ξ := by
  obtain ⟨hfwd, hbwd⟩ := tendsto_catHomoclinicPoint_fwd_bwd
  let f := (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph
  let q := catHomoclinicPoint
  have hdq : 0 < dist q 0 := dist_pos.mpr catHomoclinicPoint_ne_zero
  let ε : ℝ := dist q 0 / 3
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0, fun {δ} hδ ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hfwd) (δ / 2) (half_pos hδ)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hbwd) (δ / 2) (half_pos hδ)
  let K : ℕ := max 1 (max M₁ M₂)
  have hd_fwd : dist (f^[K] q) 0 < δ / 2 := hM₁ K ((le_max_left _ _).trans (le_max_right _ _))
  have hd_bwd : dist (f.symm^[K] q) 0 < δ / 2 :=
    hM₂ K ((le_max_right _ _).trans (le_max_right _ _))
  let L : ℤ := 2 * (K : ℤ)
  have hL_pos : 0 < L := by dsimp only [L]; omega
  let ξ : ℤ → UnitAddTorus (Fin 2) := fun k ↦ (f ^ ((k % L) - (K : ℤ))) q
  have hξ_mem : ∀ k : ℤ, ξ k ∈ catHomoclinicSet := fun k ↦
    mem_catHomoclinicSet_iff.mpr (Or.inr ⟨(k % L) - K, rfl⟩)
  have hξ_pseudo : IsTwoSidedPseudoOrbit f δ ξ := isTwoSidedPseudoOrbit_iff.mpr ⟨hδ, fun k ↦ by
    have hmod0 : 0 ≤ k % L := Int.emod_nonneg k hL_pos.ne'
    have hmodL : k % L < L := Int.emod_lt_of_pos k hL_pos
    have hk_div : k + 1 = ((k % L) + 1) + L * (k / L) := by
      have h := Int.emod_add_mul_ediv k L; linarith
    by_cases hlast : (k % L) + 1 < L
    · have hmod1 : (k + 1) % L = (k % L) + 1 := by
        rw [hk_div, mul_comm L, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hlast]
      dsimp only [ξ]
      rw [hmod1, show f ((f ^ (k % L - K)) q) = (f ^ (1 + (k % L - K))) q by
        rw [homeomorph_zpow_add_apply, zpow_one],
        show 1 + (k % L - (K : ℤ)) = k % L + 1 - K by omega, dist_self]
      exact hδ
    · have hmod_eq : k % L + 1 = L := by omega
      have hmod1 : (k + 1) % L = 0 := by
        rw [hk_div, hmod_eq, show L + L * (k / L) = L * (k / L + 1) by ring, Int.mul_emod_right]
      dsimp only [ξ]
      rw [hmod1, zero_sub, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
        show f ((f ^ (k % L - K)) q) = (f ^ (1 + (k % L - K))) q by
          rw [homeomorph_zpow_add_apply, zpow_one],
        show 1 + (k % L - (K : ℤ)) = (K : ℤ) by dsimp only [L] at hmod_eq; omega,
        homeomorph_zpow_natCast_eq_iterate]
      exact (dist_triangle _ 0 _).trans_lt ((add_lt_add hd_fwd (by rwa [dist_comm])).trans_eq
        (add_halves δ))⟩
  refine ⟨ξ, hξ_pseudo, hξ_mem, ?_⟩
  rintro ⟨z, hzΛ, hz_shad⟩
  have hz_dist := (twoSidedShadows_iff.mp hz_shad).2
  have hξ_hit : ∀ s : ℕ, ξ ((s : ℤ) * L + K) = q := fun s ↦ by
    dsimp only [ξ]
    have hmod : ((s : ℤ) * L + K) % L = K := by
      rw [add_comm, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by dsimp only [L]; omega)]
    rw [hmod, sub_self, zpow_zero]; rfl
  have hf0 : ∀ n : ℕ, f^[n] 0 = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact map_zero (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL)
  rcases mem_catHomoclinicSet_iff.mp hzΛ with rfl | ⟨m, rfl⟩
  · have hd0 := hz_dist K
    have hξK : ξ K = q := by simpa using hξ_hit 0
    rw [hξK, homeomorph_zpow_natCast_eq_iterate, hf0 K, dist_comm] at hd0
    linarith [show ε = dist q 0 / 3 from rfl]
  · obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hfwd) ε hε0
    let s : ℕ := N₀ + m.natAbs
    let ks : ℤ := (s : ℤ) * L + K
    have hks_m : (N₀ : ℤ) ≤ ks + m := by
      have hsL : (s : ℤ) * 2 ≤ (s : ℤ) * L :=
        mul_le_mul_of_nonneg_left (by dsimp only [L]; omega) (Nat.cast_nonneg s)
      dsimp only [ks, s] at hsL ⊢; omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_trans (Nat.cast_nonneg N₀) hks_m)
    have hzk : (f ^ ks) ((f ^ m) q) = f^[n] q := by
      rw [← homeomorph_zpow_add_apply, hn, homeomorph_zpow_natCast_eq_iterate]
    have hd1 := hz_dist ks; rw [hξ_hit s, hzk] at hd1
    have hd2 : dist (f^[n] q) 0 < ε := hN₀ n (by exact_mod_cast (hn ▸ hks_m))
    have htri : dist q 0 ≤ dist (f^[n] q) q + dist (f^[n] q) 0 := dist_triangle_left q 0 (f^[n] q)
    linarith [show ε = dist q 0 / 3 from rfl]

/-- `Dynamics.catHomoclinicSet` is not locally maximal for Arnold's cat map on
`UnitAddTorus (Fin 2)`. -/
theorem not_isLocallyMaximalSet_catHomoclinicSet :
    ¬ IsLocallyMaximalSet
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph catHomoclinicSet := by
  intro hmax
  obtain ⟨η, hη, hiso⟩ := isLocallyMaximalSet_iff.mp hmax
  obtain ⟨ε, hε, hcounter⟩ := not_exists_mem_catHomoclinicSet_shadows
  obtain ⟨δ, hδ, hshad⟩ :=
    hasTwoSidedShadowing_iff.mp hasTwoSidedShadowing_catMapGL (min ε η) (lt_min hε hη)
  obtain ⟨ξ, hξ_ps, hξ_mem, hno⟩ := hcounter hδ
  obtain ⟨z, hz_sh⟩ := hshad ξ hξ_ps
  have hz_dist := (twoSidedShadows_iff.mp hz_sh).2
  have hzΛ : z ∈ catHomoclinicSet := hiso z fun n ↦
    ⟨ξ n, hξ_mem n, (hz_dist n).trans_le (min_le_right _ _)⟩
  exact hno ⟨z, hzΛ, twoSidedShadows_iff.mpr ⟨hε, fun n ↦ (hz_dist n).trans_le (min_le_left _ _)⟩⟩

end CatHomoclinicCounterexample

end Dynamics
