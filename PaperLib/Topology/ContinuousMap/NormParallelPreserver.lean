/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormedSpace.ParallelPairs
public import PaperLib.Topology.ContinuousMap.BanachStone

/-!
# Norm-Parallel and Triangle Equality Attaining Preservers on Function Spaces

Two-sided preservation predicates for triangle equality attaining (TEA) pairs
(`NormedSpace.IsTEAPair`) and norm-parallel pairs (`NormedSpace.IsParallelPair`) on arbitrary
seminormed and normed spaces, together with invariance under nonzero scalar multiples of linear
isometries and applications to `C(X, 𝕜)` and `C₀(X, 𝕜)`, proved under standard Lean axioms.

## Main definitions

- `PaperLib.PreservesTEAPairsBothWays`: two-sided TEA-pair preservation for maps between
  seminormed additive commutative groups.
- `PaperLib.PreservesNormParallelBothWays`: two-sided norm-parallel preservation for maps
  between normed spaces over a normed field `𝕜`.

## Main results

- `PaperLib.PreservesTEAPairsBothWays.preservesNormParallelBothWays`: every `𝕜`-linear map
  preserving TEA pairs in both directions also preserves norm-parallel pairs in both directions.
- `PaperLib.smul_linearIsometry_preservesTEAPairsBothWays`,
  `PaperLib.smul_linearIsometry_preservesNormParallelBothWays`: nonzero scalar multiples of
  linear isometries preserve both TEA pairs and norm-parallel pairs in both directions.
- `PaperLib.ContinuousMap.isTEAPair_iff`, `PaperLib.ContinuousMap.isParallelPair_iff`:
  pointwise norm-attainment characterizations of TEA and norm-parallel pairs in `C(X, E)` and
  `C(X, 𝕜)` for compact nonempty `X`.
- `PaperLib.ZeroAtInftyContinuousMap.isTEAPair_iff`,
  `PaperLib.ZeroAtInftyContinuousMap.isParallelPair_iff`: pointwise norm-attainment
  characterizations of TEA and norm-parallel pairs in `C₀(X, E)` and `C₀(X, 𝕜)` for nonempty
  spaces `X`.
- `PaperLib.ContinuousMap.weightedCompLinearIsometryEquiv_preservesTEAPairsBothWays`,
  `PaperLib.ContinuousMap.weightedCompLinearIsometryEquiv_preservesNormParallelBothWays`,
  `PaperLib.ContinuousMap.smul_weightedComp_preservesTEAPairsBothWays`,
  `PaperLib.ContinuousMap.smul_weightedComp_preservesNormParallelBothWays`: two-sided invariance
  for weighted composition operators and their nonzero scalar multiples on `C(X, 𝕜)`.
- `PaperLib.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv_preservesTEAPairsBothWays`,
  `PaperLib.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv_preservesNormParallelBothWays`,
  `PaperLib.ZeroAtInftyContinuousMap.smul_weightedComp_preservesTEAPairsBothWays`,
  `PaperLib.ZeroAtInftyContinuousMap.smul_weightedComp_preservesNormParallelBothWays`:
  two-sided invariance for weighted composition operators and their nonzero scalar multiples on
  `C₀(X, 𝕜)`.

## References

- A. Seddik, *Rank one operators and norm of elementary operators*, Linear Algebra Appl. 424
  (2007), 177–183, doi:10.1016/j.laa.2006.10.003.
- A. Zamani and M. S. Moslehian, *Norm-parallelism in the geometry of Hilbert C\*-modules*,
  Indag. Math. (N.S.) 27 (2016), 266–281, doi:10.1016/j.indag.2015.10.008.
- P. Wójcik, *Norm-parallelism in classical M-ideals*, Indag. Math. (N.S.) 28 (2017), 287–293,
  doi:10.1016/j.indag.2016.07.001.
- J. Manna, K. Mandal, K. Paul, and D. Sain, *A study on preservation of parallel pairs and
  triangle equality attaining pairs*, Linear Algebra Appl. (2026),
  doi:10.1016/j.laa.2026.08.023.
- J. B. Conway, *A Course in Functional Analysis*, Springer, 1985, doi:10.1007/978-1-4757-3828-5.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 2015, doi:10.1201/b19172.
-/

public section

open scoped Topology ZeroAtInfty

namespace PaperLib

section GeneralPreservers

/-- A map `f : E → F` between seminormed additive commutative groups *preserves TEA pairs in both
directions* if `NormedSpace.IsTEAPair (f x) (f y) ↔ NormedSpace.IsTEAPair x y` for all
`x, y : E`. -/
@[expose]
def PreservesTEAPairsBothWays {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) : Prop :=
  ∀ x y : E, NormedSpace.IsTEAPair (f x) (f y) ↔ NormedSpace.IsTEAPair x y

/-- Characterization of `PaperLib.PreservesTEAPairsBothWays`. -/
theorem preservesTEAPairsBothWays_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} :
    PreservesTEAPairsBothWays f ↔
      ∀ x y : E, NormedSpace.IsTEAPair (f x) (f y) ↔ NormedSpace.IsTEAPair x y :=
  Iff.rfl

/-- Two-sided TEA-pair preservation implies forward TEA-pair preservation. -/
theorem PreservesTEAPairsBothWays.preservesTEAPairs {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} (hf : PreservesTEAPairsBothWays f) :
    NormedSpace.PreservesTEAPairs f :=
  NormedSpace.preservesTEAPairs_def.mpr fun x y h ↦ (hf x y).mpr h

/-- The identity map preserves TEA pairs in both directions. -/
theorem preservesTEAPairsBothWays_id (E : Type*) [SeminormedAddCommGroup E] :
    PreservesTEAPairsBothWays (id : E → E) :=
  fun _ _ ↦ Iff.rfl

/-- Composition preserves `PreservesTEAPairsBothWays`. -/
theorem PreservesTEAPairsBothWays.comp {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] {f : E → F} {g : F → G}
    (hg : PreservesTEAPairsBothWays g) (hf : PreservesTEAPairsBothWays f) :
    PreservesTEAPairsBothWays (g ∘ f) :=
  fun x y ↦ (hg (f x) (f y)).trans (hf x y)

/-- A map `f : E → F` between normed spaces over `𝕜` *preserves norm-parallel pairs in both
directions* if `NormedSpace.IsParallelPair 𝕜 (f x) (f y) ↔ NormedSpace.IsParallelPair 𝕜 x y` for
all `x, y : E`. -/
@[expose]
def PreservesNormParallelBothWays (𝕜 : Type*) {E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) : Prop :=
  ∀ x y : E, NormedSpace.IsParallelPair 𝕜 (f x) (f y) ↔ NormedSpace.IsParallelPair 𝕜 x y

/-- Characterization of `PaperLib.PreservesNormParallelBothWays`. -/
theorem preservesNormParallelBothWays_iff (𝕜 : Type*) {E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} :
    PreservesNormParallelBothWays 𝕜 f ↔
      ∀ x y : E, NormedSpace.IsParallelPair 𝕜 (f x) (f y) ↔ NormedSpace.IsParallelPair 𝕜 x y :=
  Iff.rfl

/-- Two-sided norm-parallel preservation implies forward norm-parallel preservation. -/
theorem PreservesNormParallelBothWays.preservesParallelPairs {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (hf : PreservesNormParallelBothWays 𝕜 f) :
    NormedSpace.PreservesParallelPairs 𝕜 f :=
  (NormedSpace.preservesParallelPairs_def 𝕜).mpr fun x y h ↦ (hf x y).mpr h

/-- The identity map preserves norm-parallel pairs in both directions. -/
theorem preservesNormParallelBothWays_id (𝕜 E : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    PreservesNormParallelBothWays 𝕜 (id : E → E) :=
  fun _ _ ↦ Iff.rfl

/-- Composition preserves `PreservesNormParallelBothWays`. -/
theorem PreservesNormParallelBothWays.comp {𝕜 E F G : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E → F} {g : F → G}
    (hg : PreservesNormParallelBothWays 𝕜 g) (hf : PreservesNormParallelBothWays 𝕜 f) :
    PreservesNormParallelBothWays 𝕜 (g ∘ f) :=
  fun x y ↦ (hg (f x) (f y)).trans (hf x y)

/-- Every `𝕜`-linear map preserving TEA pairs in both directions also preserves norm-parallel
pairs in both directions. -/
theorem PreservesTEAPairsBothWays.preservesNormParallelBothWays {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →ₗ[𝕜] F} (hT : PreservesTEAPairsBothWays T) :
    PreservesNormParallelBothWays 𝕜 T := by
  intro x y
  rw [NormedSpace.isParallelPair_def, NormedSpace.isParallelPair_def]
  refine exists_congr fun μ ↦ and_congr_right fun hμ ↦ ?_
  have h1 : NormedSpace.IsTEAPair (T x) (T (μ • y)) ↔
      ‖T x + μ • T y‖ = ‖T x‖ + ‖T y‖ := by
    rw [NormedSpace.isTEAPair_def, map_smul, norm_smul, hμ, one_mul]
  have h2 : NormedSpace.IsTEAPair x (μ • y) ↔ ‖x + μ • y‖ = ‖x‖ + ‖y‖ := by
    rw [NormedSpace.isTEAPair_def, norm_smul, hμ, one_mul]
  exact h1.symm.trans ((hT x (μ • y)).trans h2)

end GeneralPreservers

section IsometryInvariance

/-- Every linear isometry preserves TEA pairs in both directions. -/
theorem linearIsometry_preservesTEAPairsBothWays {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]
    (S : E →ₗᵢ[R] F) : PreservesTEAPairsBothWays S :=
  fun _ _ ↦ S.isTEAPair_iff

/-- Every linear isometric equivalence preserves TEA pairs in both directions. -/
theorem linearIsometryEquiv_preservesTEAPairsBothWays {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]
    (S : E ≃ₗᵢ[R] F) : PreservesTEAPairsBothWays S :=
  fun _ _ ↦ S.isTEAPair_iff

/-- Every `𝕜`-linear isometry preserves norm-parallel pairs in both directions. -/
theorem linearIsometry_preservesNormParallelBothWays {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : E →ₗᵢ[𝕜] F) : PreservesNormParallelBothWays 𝕜 S :=
  fun _ _ ↦ S.isParallelPair_iff

/-- Every `𝕜`-linear isometric equivalence preserves norm-parallel pairs in both directions. -/
theorem linearIsometryEquiv_preservesNormParallelBothWays {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : E ≃ₗᵢ[𝕜] F) : PreservesNormParallelBothWays 𝕜 S :=
  fun _ _ ↦ S.isParallelPair_iff

/-- Any nonzero scalar multiple of a linear isometry preserves TEA pairs in both directions. -/
theorem smul_linearIsometry_preservesTEAPairsBothWays {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {c : 𝕜} (hc : c ≠ 0) (S : E →ₗᵢ[𝕜] F) :
    PreservesTEAPairsBothWays (c • S.toLinearMap) := by
  intro x y
  have hc_norm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  simp only [NormedSpace.isTEAPair_def, LinearMap.smul_apply, LinearIsometry.coe_toLinearMap,
    ← smul_add, norm_smul, ← map_add, S.norm_map, ← mul_add]
  exact mul_right_inj' hc_norm

/-- Any nonzero scalar multiple of a linear isometric equivalence preserves TEA pairs in both
directions. -/
theorem smul_linearIsometryEquiv_preservesTEAPairsBothWays {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {c : 𝕜} (hc : c ≠ 0) (S : E ≃ₗᵢ[𝕜] F) :
    PreservesTEAPairsBothWays (c • S.toLinearMap) :=
  smul_linearIsometry_preservesTEAPairsBothWays hc S.toLinearIsometry

/-- Any nonzero scalar multiple of a linear isometry preserves norm-parallel pairs in both
directions. -/
theorem smul_linearIsometry_preservesNormParallelBothWays {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {c : 𝕜} (hc : c ≠ 0) (S : E →ₗᵢ[𝕜] F) :
    PreservesNormParallelBothWays 𝕜 (c • S.toLinearMap) :=
  (smul_linearIsometry_preservesTEAPairsBothWays hc S).preservesNormParallelBothWays

/-- Any nonzero scalar multiple of a linear isometric equivalence preserves norm-parallel pairs in
both directions. -/
theorem smul_linearIsometryEquiv_preservesNormParallelBothWays {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {c : 𝕜} (hc : c ≠ 0) (S : E ≃ₗᵢ[𝕜] F) :
    PreservesNormParallelBothWays 𝕜 (c • S.toLinearMap) :=
  smul_linearIsometry_preservesNormParallelBothWays hc S.toLinearIsometry

end IsometryInvariance

private lemma rclike_isParallelPair {𝕜 : Type*} [RCLike 𝕜] (a b : 𝕜) :
    NormedSpace.IsParallelPair 𝕜 a b := by
  by_cases ha : a = 0
  · subst ha; exact NormedSpace.isParallelPair_zero_left b
  by_cases hb : b = 0
  · subst hb; exact NormedSpace.isParallelPair_zero_right a
  let μ : 𝕜 := (a / (‖a‖ : 𝕜)) * ((‖b‖ : 𝕜) / b)
  have hμ_norm : ‖μ‖ = 1 := by
    simp only [μ, norm_mul, norm_div, RCLike.norm_ofReal, abs_norm]
    rw [div_self (norm_ne_zero_iff.mpr ha), div_self (norm_ne_zero_iff.mpr hb), one_mul]
  rw [NormedSpace.isParallelPair_def]
  refine ⟨μ, hμ_norm, ?_⟩
  have hsum : a + μ • b = ((1 + ‖b‖ / ‖a‖ : ℝ) : 𝕜) • a := by
    change a + ((a / (‖a‖ : 𝕜)) * ((‖b‖ : 𝕜) / b)) * b = ((1 + ‖b‖ / ‖a‖ : ℝ) : 𝕜) * a
    calc
      a + ((a / (‖a‖ : 𝕜)) * ((‖b‖ : 𝕜) / b)) * b
          = a + (a / (‖a‖ : 𝕜)) * (((‖b‖ : 𝕜) / b) * b) := by ring
      _ = a + (a / (‖a‖ : 𝕜)) * (‖b‖ : 𝕜) := by rw [div_mul_cancel₀ _ hb]
      _ = (1 + (‖b‖ : 𝕜) / (‖a‖ : 𝕜)) * a := by ring
      _ = ((1 + ‖b‖ / ‖a‖ : ℝ) : 𝕜) * a := by push_cast; rfl
  rw [hsum, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr ha]

namespace ContinuousMap

section Characterizations

variable {X E 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

/-- Pointwise norm-attainment characterization of TEA pairs in `C(X, E)` for compact nonempty
`X`. -/
theorem isTEAPair_iff [NormedAddCommGroup E] {f g : C(X, E)} :
    NormedSpace.IsTEAPair f g ↔
      ∃ x : X, ‖f x‖ = ‖f‖ ∧ ‖g x‖ = ‖g‖ ∧ NormedSpace.IsTEAPair (f x) (g x) := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp (f + g).continuous).continuousOn
    have hx_eq : ‖f x + g x‖ = ‖f + g‖ := by
      refine le_antisymm ((f + g).norm_coe_le_norm x) ?_
      refine (_root_.ContinuousMap.norm_le _ (norm_nonneg (f x + g x))).mpr fun y ↦ ?_
      exact hx (Set.mem_univ y)
    rw [NormedSpace.isTEAPair_def] at h
    have hfx : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
    have hgx : ‖g x‖ ≤ ‖g‖ := g.norm_coe_le_norm x
    have htri : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    have hsum : ‖f x + g x‖ = ‖f‖ + ‖g‖ := hx_eq.trans h
    exact ⟨x, by linarith, by linarith, by rw [NormedSpace.isTEAPair_def]; linarith⟩
  · rintro ⟨x, hfx, hgx, htea⟩
    rw [NormedSpace.isTEAPair_def]
    refine le_antisymm (norm_add_le f g) ?_
    calc
      ‖f‖ + ‖g‖ = ‖f x‖ + ‖g x‖ := by rw [hfx, hgx]
      _ = ‖(f + g) x‖ := (NormedSpace.isTEAPair_def.mp htea).symm
      _ ≤ ‖f + g‖ := (f + g).norm_coe_le_norm x

/-- Pointwise norm-attainment characterization of norm-parallel pairs in `C(X, 𝕜)` for compact
nonempty `X` and `𝕜 ∈ {ℝ, ℂ}`. -/
theorem isParallelPair_iff [RCLike 𝕜] {f g : C(X, 𝕜)} :
    NormedSpace.IsParallelPair 𝕜 f g ↔ ∃ x : X, ‖f x‖ = ‖f‖ ∧ ‖g x‖ = ‖g‖ := by
  constructor
  · intro hpar
    obtain ⟨μ, hμ, heq⟩ := (NormedSpace.isParallelPair_def.mp hpar)
    have htea : NormedSpace.IsTEAPair f (μ • g) := by
      simpa [NormedSpace.isTEAPair_def, norm_smul, hμ] using heq
    obtain ⟨x, hfx, hgx, _⟩ := ContinuousMap.isTEAPair_iff.mp htea
    exact ⟨x, hfx, by simpa [norm_smul, hμ] using hgx⟩
  · rintro ⟨x, hfx, hgx⟩
    obtain ⟨μ, hμ, heq⟩ :=
      NormedSpace.isParallelPair_def.mp (rclike_isParallelPair (f x) (g x))
    rw [NormedSpace.isParallelPair_def]
    refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
    · simpa [norm_smul, hμ] using norm_add_le f (μ • g)
    · calc
        ‖f‖ + ‖g‖ = ‖f x‖ + ‖g x‖ := by rw [hfx, hgx]
        _ = ‖(f + μ • g) x‖ := heq.symm
        _ ≤ ‖f + μ • g‖ := (f + μ • g).norm_coe_le_norm x

end Characterizations

section WeightedCompInvariance

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [NormedField 𝕜]

/-- Every weighted composition operator on `C(X, 𝕜)` preserves TEA pairs in both directions. -/
theorem weightedCompLinearIsometryEquiv_preservesTEAPairsBothWays (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) :
    PreservesTEAPairsBothWays
      (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap :=
  linearIsometryEquiv_preservesTEAPairsBothWays
    (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

/-- Every weighted composition operator on `C(X, 𝕜)` preserves norm-parallel pairs in both
directions. -/
theorem weightedCompLinearIsometryEquiv_preservesNormParallelBothWays (φ : Y ≃ₜ X)
    (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1) :
    PreservesNormParallelBothWays 𝕜
      (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap :=
  linearIsometryEquiv_preservesNormParallelBothWays
    (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

/-- Any nonzero scalar multiple of a weighted composition operator on `C(X, 𝕜)` preserves TEA
pairs in both directions. -/
theorem smul_weightedComp_preservesTEAPairsBothWays {c : 𝕜} (hc : c ≠ 0) (φ : Y ≃ₜ X)
    (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1) :
    PreservesTEAPairsBothWays
      (c • (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap) :=
  smul_linearIsometryEquiv_preservesTEAPairsBothWays hc
    (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

/-- Any nonzero scalar multiple of a weighted composition operator on `C(X, 𝕜)` preserves
norm-parallel pairs in both directions. -/
theorem smul_weightedComp_preservesNormParallelBothWays {c : 𝕜} (hc : c ≠ 0) (φ : Y ≃ₜ X)
    (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1) :
    PreservesNormParallelBothWays 𝕜
      (c • (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap) :=
  smul_linearIsometryEquiv_preservesNormParallelBothWays hc
    (_root_.ContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

end WeightedCompInvariance

end ContinuousMap

private lemma zeroAtInfty_exists_norm_eq {X E : Type*} [TopologicalSpace X] [Nonempty X]
    [NormedAddCommGroup E] (f : C₀(X, E)) : ∃ x : X, ‖f x‖ = ‖f‖ := by
  by_cases hf : f = 0
  · subst hf; exact ⟨Classical.arbitrary X, by simp⟩
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨K, hK, hK_lt⟩ := Filter.mem_cocompact.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f))
      (Metric.ball_mem_nhds 0 (half_pos hpos)))
  have hK_nonempty : K.Nonempty := by
    by_contra hne
    have hle : ‖f‖ ≤ ‖f‖ / 2 := (f.norm_le (by positivity)).mpr fun x ↦ by
      have hx : x ∈ Kᶜ := fun hxK ↦ hne ⟨x, hxK⟩
      have hball : ‖f x‖ ∈ Metric.ball (0 : ℝ) (‖f‖ / 2) := hK_lt hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_norm] at hball
      exact hball.le
    linarith
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn hK_nonempty
    (continuous_norm.comp f.continuous).continuousOn
  refine ⟨x, le_antisymm (f.norm_coe_le_norm x) ?_⟩
  refine (f.norm_le (norm_nonneg (f x))).mpr fun y ↦ ?_
  by_cases hyK : y ∈ K
  · exact hx hyK
  · have hball : ‖f y‖ ∈ Metric.ball (0 : ℝ) (‖f‖ / 2) := hK_lt hyK
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_norm] at hball
    have hx_ge : ‖f‖ / 2 ≤ ‖f x‖ := by
      by_contra hlt_x
      have hle' : ‖f‖ ≤ ‖f‖ / 2 := (f.norm_le (by positivity)).mpr fun z ↦ by
        by_cases hzK : z ∈ K
        · exact (hx hzK).trans (not_le.mp hlt_x).le
        · have hb : ‖f z‖ ∈ Metric.ball (0 : ℝ) (‖f‖ / 2) := hK_lt hzK
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_norm] at hb
          exact hb.le
      linarith
    exact hball.le.trans hx_ge

namespace ZeroAtInftyContinuousMap

section Characterizations

variable {X E 𝕜 : Type*} [TopologicalSpace X] [Nonempty X]

/-- Pointwise norm-attainment characterization of TEA pairs in `C₀(X, E)` for nonempty `X`. -/
theorem isTEAPair_iff [NormedAddCommGroup E] {f g : C₀(X, E)} :
    NormedSpace.IsTEAPair f g ↔
      ∃ x : X, ‖f x‖ = ‖f‖ ∧ ‖g x‖ = ‖g‖ ∧ NormedSpace.IsTEAPair (f x) (g x) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := zeroAtInfty_exists_norm_eq (f + g)
    rw [NormedSpace.isTEAPair_def] at h
    have hfx : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
    have hgx : ‖g x‖ ≤ ‖g‖ := g.norm_coe_le_norm x
    have htri : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    have hsum : ‖f x + g x‖ = ‖f‖ + ‖g‖ := hx.trans h
    exact ⟨x, by linarith, by linarith, by rw [NormedSpace.isTEAPair_def]; linarith⟩
  · rintro ⟨x, hfx, hgx, htea⟩
    rw [NormedSpace.isTEAPair_def]
    refine le_antisymm (norm_add_le f g) ?_
    calc
      ‖f‖ + ‖g‖ = ‖f x‖ + ‖g x‖ := by rw [hfx, hgx]
      _ = ‖(f + g) x‖ := (NormedSpace.isTEAPair_def.mp htea).symm
      _ ≤ ‖f + g‖ := (f + g).norm_coe_le_norm x

/-- Pointwise norm-attainment characterization of norm-parallel pairs in `C₀(X, 𝕜)` for nonempty
`X` and `𝕜 ∈ {ℝ, ℂ}`. -/
theorem isParallelPair_iff [RCLike 𝕜] {f g : C₀(X, 𝕜)} :
    NormedSpace.IsParallelPair 𝕜 f g ↔ ∃ x : X, ‖f x‖ = ‖f‖ ∧ ‖g x‖ = ‖g‖ := by
  constructor
  · intro hpar
    obtain ⟨μ, hμ, heq⟩ := NormedSpace.isParallelPair_def.mp hpar
    have htea : NormedSpace.IsTEAPair f (μ • g) := by
      simpa [NormedSpace.isTEAPair_def, norm_smul, hμ] using heq
    obtain ⟨x, hfx, hgx, _⟩ := ZeroAtInftyContinuousMap.isTEAPair_iff.mp htea
    exact ⟨x, hfx, by simpa [norm_smul, hμ] using hgx⟩
  · rintro ⟨x, hfx, hgx⟩
    obtain ⟨μ, hμ, heq⟩ :=
      NormedSpace.isParallelPair_def.mp (rclike_isParallelPair (f x) (g x))
    rw [NormedSpace.isParallelPair_def]
    refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
    · simpa [norm_smul, hμ] using norm_add_le f (μ • g)
    · calc
        ‖f‖ + ‖g‖ = ‖f x‖ + ‖g x‖ := by rw [hfx, hgx]
        _ = ‖(f + μ • g) x‖ := heq.symm
        _ ≤ ‖f + μ • g‖ := (f + μ • g).norm_coe_le_norm x

end Characterizations

section WeightedCompInvariance

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedField 𝕜]

/-- Every weighted composition operator on `C₀(X, 𝕜)` preserves TEA pairs in both directions. -/
theorem weightedCompLinearIsometryEquiv_preservesTEAPairsBothWays (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) :
    PreservesTEAPairsBothWays
      (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap :=
  linearIsometryEquiv_preservesTEAPairsBothWays
    (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

/-- Every weighted composition operator on `C₀(X, 𝕜)` preserves norm-parallel pairs in both
directions. -/
theorem weightedCompLinearIsometryEquiv_preservesNormParallelBothWays (φ : Y ≃ₜ X)
    (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1) :
    PreservesNormParallelBothWays 𝕜
      (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap :=
  linearIsometryEquiv_preservesNormParallelBothWays
    (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

/-- Any nonzero scalar multiple of a weighted composition operator on `C₀(X, 𝕜)` preserves TEA
pairs in both directions. -/
theorem smul_weightedComp_preservesTEAPairsBothWays {c : 𝕜} (hc : c ≠ 0) (φ : Y ≃ₜ X)
    (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1) :
    PreservesTEAPairsBothWays
      (c •
        (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap) :=
  smul_linearIsometryEquiv_preservesTEAPairsBothWays hc
    (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

/-- Any nonzero scalar multiple of a weighted composition operator on `C₀(X, 𝕜)` preserves
norm-parallel pairs in both directions. -/
theorem smul_weightedComp_preservesNormParallelBothWays {c : 𝕜} (hc : c ≠ 0) (φ : Y ≃ₜ X)
    (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1) :
    PreservesNormParallelBothWays 𝕜
      (c •
        (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu).toLinearMap) :=
  smul_linearIsometryEquiv_preservesNormParallelBothWays hc
    (_root_.ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv φ u hu)

end WeightedCompInvariance

end ZeroAtInftyContinuousMap

end PaperLib
