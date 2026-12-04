module

public import PaperLib.AlgebraicGeometry.AdicSpace.Berkovich
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDomination.Domination
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
public import PaperLib.AlgebraicGeometry.Rigid.AffinoidRigidDagger
public import PaperLib.AlgebraicGeometry.Berkovich.BerkovichSkeleta
public import PaperLib.AlgebraicGeometry.FormalScheme.FormalSchemesRaynaud
public import PaperLib.AlgebraicGeometry.Rigid.HuberAdicPerfectoid
public import PaperLib.AlgebraicGeometry.Berkovich.NonArchPotential
public import PaperLib.RingTheory.Affinoid.SupremumNorm

import TauCeti.RingTheory.Affinoid.MaximumModulus
import TauCeti.RingTheory.Affinoid.PowerBounded
import TauCeti.RingTheory.Affinoid.QuotientNorm

/-!
# Raynaud–Berkovich–Huber Comparison, Formal Tubes, Model Towers, and Skeleton Measures

Develops the cross-theory comparison infrastructure unifying classical rigid-analytic spaces,
overconvergent Grosse–Klönne dagger spaces, Huber adic spectra and Scholze tilts, adic formal
schemes and Zariski–Riemann model towers, schematic Berkovich analytifications, dual-graph skeleta,
and signed Chambert–Loir measures, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Intrinsic affinoid Berkovich spaces, norm-independence, and Huber equivalence
   (`PaperLib.BerkovichSeminorm.AffinoidBerkovichSpace`,
   `PaperLib.BerkovichSeminorm.berkovichSpectrumHomeomorphAffinoidBerkovich`,
   `PaperLib.BerkovichSeminorm.spaSepHomeomorphAffinoidBerkovich`)**:
   defines the canonical norm-free Berkovich affinoid space $\mathcal{M}(A)$ inside
   `PaperLib.BerkovichSeminorm.BaseExtensionLocus K A` via the intrinsic spectral supremum bound
   `v a ≤ supSeminorm K a`, proves compact Hausdorffness via Tychonoff's theorem, establishes that
   boundedness with respect to *any* complete ultrametric `K`-algebra norm on `A` coincides with
   `supSeminorm K`-boundedness, and derives canonical homeomorphisms with `BerkovichSpectrum A` and
   Huber's Hausdorff maximal-point quotient `Spa(A, A°)ₛₑₚ`.
2. **Raynaud–Berkovich analytification functor, Type-I classical locus, nilradical invariance,
   dagger bridge, and Raynaud–Huber–Berkovich triangle
   (`PaperLib.AlgebraicGeometry.RigidAnalytic`)**:
   embeds classical points `MaximalSpectrum A` into `AffinoidBerkovichSpace K A` and as Type-I
   points into `(Spec A)^{\mathrm{an}}`, proves Berkovich's spectral maximum-modulus identity
   `(⨆ v, v f) = supSeminorm K f`, lifts morphisms of Raynaud affine generic fibers covariantly
   via `raynaudBerkovichMap`, establishes topological invariance under `ReducedQuotient A`, bridges
   Grosse–Klönne `daggerCompletionPointEquiv` to `AffinoidBerkovichSpace`, and proves commutativity
   of the classical-point triangle through
   `PaperLib.AlgebraicGeometry.AdicSpace.classicalPointsToSpa`.
3. **Scholze adic tilt descent to Hausdorff Berkovich quotients
   (`PaperLib.AlgebraicGeometry.AdicSpace.spaSepTilt`,
   `PaperLib.AlgebraicGeometry.AdicSpace.spaSepTiltHomeomorphOfCharP`)**:
   descends `PaperLib.AlgebraicGeometry.AdicSpace.spaTilt` across `toSpaSep` to a continuous map
   between compact Hausdorff maximal-point quotients `Spa(B, B⁺)ₛₑₚ → Spa(B♭, B♭⁺)ₛₑₚ`, proves
   naturality under Huber-pair morphisms, and upgrades it to a homeomorphism for perfect rings of
   characteristic `p`.
4. **Raynaud–Zariski–Riemann reduction towers, generic-locus localization, and formal tubes
   (`PaperLib.AlgebraicGeometry.isGenericLocusIso_of_properFlatModelDomination`,
   `PaperLib.AlgebraicGeometry.berkovichToZariskiRiemann`,
   `PaperLib.AlgebraicGeometry.reductionTube`)**:
   proves that morphisms between proper flat `K°`-models belong to `genericLocusIsoProp`, assembles
   compatible `reductionCenter` maps into `ZariskiRiemannSpace`, proves formal-fiber decomposition
   and blow-up invariance of Raynaud–Berthelot tubes `reductionTube`, and establishes closedness of
   compact-open preimages and openness of retrocompact closed tubes.
5. **Semistable skeleta connectivity, common formal-model metric domination, skeleton Chambert–Loir
   pushforward, and `p`-adic / affine-line separation witnesses**:
   proves nonemptiness and connectedness of `X^{\mathrm{an}}` from a `SemistableCurveSkeleton`,
   constructs simultaneous proper flat models for pairs of algebraic model metrics, defines the
   retracted Radon pairing `skeletonSignedPairing` for signed Chambert–Loir measures, and proves
   `ℚ_[p]`/`ℂ_[p]` non-vacuity and compact Tate-disc vs non-compact `(𝔸¹_K)^{\mathrm{an}}`
   sharpness.

## Main declarations

* `PaperLib.BerkovichSeminorm.affinoidBerkovichSet`,
  `PaperLib.BerkovichSeminorm.AffinoidBerkovichSpace`,
  `PaperLib.BerkovichSeminorm.isBounded_iff_mem_affinoidBerkovichSet`,
  `PaperLib.BerkovichSeminorm.berkovichSpectrumHomeomorphAffinoidBerkovich`,
  `PaperLib.BerkovichSeminorm.spaSepHomeomorphAffinoidBerkovich`
* `PaperLib.AlgebraicGeometry.RigidAnalytic.affinoidPointBerkovichSeminorm`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.affinoidPointToBerkovich`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.iSup_affinoidBerkovichSpace_eq_supSeminorm`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.raynaudBerkovichMap`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.affinoidBerkovichReducedHomeomorph`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.daggerPointToBerkovich`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.affinoidBerkovichToSpecAnalytification`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.isBerkovichTypeI_affinoidPointToSpecAnalytification`,
  `PaperLib.AlgebraicGeometry.RigidAnalytic.spaSepHomeomorphAffinoidBerkovich_classicalPointsToSpa`
* `PaperLib.AlgebraicGeometry.AdicSpace.plus_le_powerBounded`,
  `PaperLib.AlgebraicGeometry.AdicSpace.spaSepTilt`,
  `PaperLib.AlgebraicGeometry.AdicSpace.spaSepTilt_spaComap`,
  `PaperLib.AlgebraicGeometry.AdicSpace.spaSepTiltHomeomorphOfCharP`
* `PaperLib.AlgebraicGeometry.genericValSubringOpen`,
  `PaperLib.AlgebraicGeometry.isGenericLocusIso_of_properFlatModelDomination`,
  `PaperLib.AlgebraicGeometry.modelTopDiagram`,
  `PaperLib.AlgebraicGeometry.berkovichToZariskiRiemann`,
  `PaperLib.AlgebraicGeometry.reductionTube`,
  `PaperLib.AlgebraicGeometry.isClosed_reductionTube_of_isOpen_of_isCompact`,
  `PaperLib.AlgebraicGeometry.isOpen_reductionTube_of_isClosed_of_isCompact_compl`
* `PaperLib.AlgebraicGeometry.SemistableCurveSkeleton.nonempty_analytification`,
  `PaperLib.AlgebraicGeometry.SemistableCurveSkeleton.connectedSpace_analytification`,
  `PaperLib.AlgebraicGeometry.SemistableCurveSkeleton.skeletonSignedPairing`,
  `PaperLib.AlgebraicGeometry.exists_common_model_of_isAlgebraicModelMetric`,
  `PaperLib.AlgebraicGeometry.compact_tateDisc_vs_noncompact_affineLine`
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MeasureTheory
open scoped Topology NNReal unitInterval ContinuousMap

universe u v

namespace PaperLib

/-! ### 1. Intrinsic Norm-Free Affinoid Berkovich Spaces and Huber Equivalence -/

namespace BerkovichSeminorm

open _root_.BerkovichSeminorm

section AffinoidBerkovichDefs

variable (K : Type u) [NontriviallyNormedField K] (A : Type u) [CommRing A] [Algebra K A]

/-- Subset of `BaseExtensionLocus K A` cut out by the intrinsic spectral supremum bound
`∀ a : A, v a ≤ TauCeti.supSeminorm K a`. -/
def affinoidBerkovichSet : Set (BaseExtensionLocus K A) :=
  {v : BaseExtensionLocus K A | ∀ a : A, v.1 a ≤ TauCeti.supSeminorm K a}

/-- Explicit set-builder formula for `PaperLib.BerkovichSeminorm.affinoidBerkovichSet`. -/
theorem affinoidBerkovichSet_def :
    affinoidBerkovichSet K A =
      {v : BaseExtensionLocus K A | ∀ a : A, v.1 a ≤ TauCeti.supSeminorm K a} := by
  rfl

variable {K A} in
/-- Membership characterization for `PaperLib.BerkovichSeminorm.affinoidBerkovichSet`. -/
@[grind =]
theorem mem_affinoidBerkovichSet_iff {v : BaseExtensionLocus K A} :
    v ∈ affinoidBerkovichSet K A ↔ ∀ a : A, v.1 a ≤ TauCeti.supSeminorm K a := by
  rfl

/-- `affinoidBerkovichSet K A` is closed in `BaseExtensionLocus K A`. -/
theorem isClosed_affinoidBerkovichSet : IsClosed (affinoidBerkovichSet K A) := by
  have heq : affinoidBerkovichSet K A =
      ⋂ a : A, {v : BaseExtensionLocus K A | v.1 a ≤ TauCeti.supSeminorm K a} := by
    ext v; simp [affinoidBerkovichSet]
  rw [heq]
  exact isClosed_iInter fun a ↦
    isClosed_le ((continuous_eval a).comp continuous_subtype_val) continuous_const

/-- The intrinsic **Berkovich affinoid space** `𝓜(A)` associated to a `K`-algebra `A`, defined
canonically without choosing a Banach presentation norm as the subspace of multiplicative
ultrametric seminorms extending `‖·‖` on `K` and bounded by `TauCeti.supSeminorm K`. -/
abbrev AffinoidBerkovichSpace : Type u :=
  ↥(affinoidBerkovichSet K A)

/-- `AffinoidBerkovichSpace K A` is Hausdorff (`T2Space`). -/
instance instT2SpaceAffinoidBerkovichSpace : T2Space (AffinoidBerkovichSpace K A) :=
  inferInstanceAs (T2Space ↥(affinoidBerkovichSet K A))

/-- `AffinoidBerkovichSpace K A` is compact (`CompactSpace`) by Tychonoff's theorem on bounded
seminorm cubes. -/
instance instCompactSpaceAffinoidBerkovichSpace : CompactSpace (AffinoidBerkovichSpace K A) := by
  let Bset : Set (BerkovichSeminorm A) := ⋂ a : A, {w | w a ≤ TauCeti.supSeminorm K a}
  have hB_closed : IsClosed Bset :=
    isClosed_iInter fun a ↦ isClosed_le (continuous_eval a) continuous_const
  let S : Set (BerkovichSeminorm A) := baseExtensionSet K A ∩ Bset
  have hS_closed : IsClosed S := isClosed_baseExtensionSet.inter hB_closed
  let cube : Set (A → ℝ) := Set.pi Set.univ fun a : A ↦ Set.Icc 0 (TauCeti.supSeminorm K a)
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg_closed : IsClosed ((DFunLike.coe : BerkovichSeminorm A → A → ℝ) '' S) :=
    isClosedEmbedding_coe.isClosedMap S hS_closed
  have himg_sub : ((DFunLike.coe : BerkovichSeminorm A → A → ℝ) '' S) ⊆ cube := by
    rintro _ ⟨w, ⟨-, hw⟩, rfl⟩ a -
    exact ⟨_root_.BerkovichSeminorm.apply_nonneg w a, Set.mem_iInter.mp hw a⟩
  have hS_compact : IsCompact S :=
    isClosedEmbedding_coe.isCompact_iff.mpr (hcube_compact.of_isClosed_subset himg_closed himg_sub)
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS_compact
  let ψ : ↥S → BaseExtensionLocus K A := fun w ↦ ⟨w.1, w.2.1⟩
  have hψ_cont : Continuous ψ := Continuous.subtype_mk continuous_subtype_val _
  have hψ_range : Set.range ψ = affinoidBerkovichSet K A := by
    ext v
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ fun a ↦ Set.mem_iInter.mp w.2.2 a,
      fun hv ↦ ⟨⟨v.1, v.2, Set.mem_iInter.mpr hv⟩, rfl⟩⟩
  refine isCompact_iff_compactSpace.mp ?_
  rw [← hψ_range]
  exact isCompact_range hψ_cont

private theorem berkovichSpectrum_extends_norm {B : Type u} [SeminormedCommRing B]
    [NormedAlgebra K B] [NormOneClass B] (v : BerkovichSpectrum B) (c : K) :
    v.toBerkovichSeminorm (algebraMap K B c) = ‖c‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hle1 : v.toBerkovichSeminorm (algebraMap K B c) ≤ ‖c‖ :=
      (v.le_norm (algebraMap K B c)).trans_eq (norm_algebraMap' B c)
    have hle2 : v.toBerkovichSeminorm (algebraMap K B c⁻¹) ≤ ‖c‖⁻¹ :=
      (v.le_norm (algebraMap K B c⁻¹)).trans_eq ((norm_algebraMap' B c⁻¹).trans (norm_inv c))
    have hmul : v.toBerkovichSeminorm (algebraMap K B c) *
        v.toBerkovichSeminorm (algebraMap K B c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm hle1 ?_
    have h := mul_le_mul_of_nonneg_left hle2
      (_root_.BerkovichSeminorm.apply_nonneg v.toBerkovichSeminorm (algebraMap K B c))
    rw [hmul, ← div_eq_mul_inv, one_le_div hc_pos] at h
    exact h

end AffinoidBerkovichDefs

section NormIndependenceAndHuber

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem exists_int_nat_pow_btwn {r b w₀ : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hb : 0 ≤ b) (hbw : b < w₀) :
    ∃ (k : ℤ) (m : ℕ), 0 < m ∧ b ^ m < r ^ k ∧ r ^ k < w₀ ^ m := by
  have hw₀ : 0 < w₀ := hb.trans_lt hbw
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hw₀ hr₁
    refine ⟨(N : ℤ), 1, Nat.one_pos, ?_, ?_⟩
    · simp only [zero_pow Nat.one_ne_zero, zpow_natCast]
      exact pow_pos hr₀ N
    · simpa only [zpow_natCast, pow_one] using hN
  · obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (1 / r) ((one_lt_div hb_pos).mpr hbw)
    have hm : 0 < M + 1 := Nat.succ_pos M
    have hM' : 1 / r < (w₀ / b) ^ (M + 1) :=
      hM.trans_le (pow_le_pow_right₀ ((one_le_div hb_pos).mpr hbw.le) M.le_succ)
    have hgap : b ^ (M + 1) / r < w₀ ^ (M + 1) := by
      rw [div_pow, div_lt_div_iff₀ hr₀ (pow_pos hb_pos _), one_mul] at hM'
      exact (div_lt_iff₀ hr₀).mpr hM'
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (pow_pos hb_pos (M + 1)) hr₁
    obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (w₀ ^ (M + 1)) ((one_lt_inv₀ hr₀).mpr hr₁)
    have hn₂' : w₀ ^ (M + 1) < r ^ (-(n₂ : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn₂
    let P : ℕ → Prop := fun j ↦ r ^ ((n₁ : ℤ) - (j : ℤ)) < w₀ ^ (M + 1)
    have hP0 : P 0 := by
      change r ^ ((n₁ : ℤ) - ((0 : ℕ) : ℤ)) < w₀ ^ (M + 1)
      rw [Nat.cast_zero, sub_zero, zpow_natCast]
      exact hn₁.trans (pow_lt_pow_left₀ hbw hb_pos.le hm.ne')
    have hPn : ¬ P (n₁ + n₂) := by
      change ¬ (r ^ ((n₁ : ℤ) - ((n₁ + n₂ : ℕ) : ℤ)) < w₀ ^ (M + 1))
      push Not
      have hsub : (n₁ : ℤ) - ((n₁ + n₂ : ℕ) : ℤ) = -(n₂ : ℤ) := by omega
      rw [hsub]; exact hn₂'.le
    classical
    let j₀ := Nat.find (⟨n₁ + n₂, hPn⟩ : ∃ j, ¬ P j)
    have hj₀_spec : ¬ P j₀ := Nat.find_spec (⟨n₁ + n₂, hPn⟩ : ∃ j, ¬ P j)
    have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ hj₀_spec (h0 ▸ hP0)
    have hj_prev : P (j₀ - 1) :=
      of_not_not (Nat.find_min (⟨n₁ + n₂, hPn⟩ : ∃ j, ¬ P j) (Nat.sub_lt hj₀_pos Nat.one_pos))
    let k : ℤ := (n₁ : ℤ) - ((j₀ - 1 : ℕ) : ℤ)
    have hk_sub_ge : w₀ ^ (M + 1) ≤ r ^ (k - 1) := by
      have hstep : (n₁ : ℤ) - (j₀ : ℤ) = k - 1 := by dsimp [k]; omega
      change ¬ (r ^ ((n₁ : ℤ) - (j₀ : ℤ)) < w₀ ^ (M + 1)) at hj₀_spec
      rw [hstep] at hj₀_spec; exact not_lt.mp hj₀_spec
    have hbk : b ^ (M + 1) < r ^ k := by
      have hrk1 : r ^ (k - 1) = r ^ k / r := zpow_sub_one₀ hr₀.ne' k
      exact (div_lt_div_iff_of_pos_right hr₀).mp (hgap.trans_le (hk_sub_ge.trans_eq hrk1))
    exact ⟨k, M + 1, hm, hbk, hj_prev⟩

/-- **Norm-Independence of Affinoid Berkovich Boundedness**: for any affinoid `K`-algebra `B`
equipped with a complete ultrametric `K`-algebra norm and any `v : BaseExtensionLocus K B`, `v` is
bounded by the Banach norm `‖·‖` if and only if `v` is bounded by `TauCeti.supSeminorm K`. -/
theorem isBounded_iff_mem_affinoidBerkovichSet {B : Type u} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] (hB : TauCeti.IsAffinoidAlgebra K B)
    (v : BaseExtensionLocus K B) :
    v.1.IsBounded ↔ v ∈ affinoidBerkovichSet K B := by
  rw [isBounded_iff, mem_affinoidBerkovichSet_iff]
  refine ⟨fun hnorm f ↦ ?_, fun hsup f ↦ (hsup f).trans (hB.supSeminorm_le_norm f)⟩
  by_contra! hgt
  obtain ⟨u, hu₀, hu₁⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨k, m, hm, hsup_lt, hv_gt⟩ :=
    exists_int_nat_pow_btwn hu₀ hu₁ (TauCeti.supSeminorm_nonneg f) hgt
  let uK : Kˣ := Units.mk0 u (norm_pos_iff.mp hu₀)
  let c : K := ((uK ^ (-k) : Kˣ) : K)
  have hc_norm : ‖c‖ = ‖u‖ ^ (-k) := by
    change ‖((uK ^ (-k) : Kˣ) : K)‖ = ‖u‖ ^ (-k)
    cases k with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, norm_inv, norm_pow]; rfl
    | negSucc n =>
      simp only [Int.neg_negSucc, zpow_natCast, Units.val_pow_eq_pow_val, norm_pow]; rfl
  have hsup_lt1 : TauCeti.supSeminorm K (c • f ^ m) < 1 := by
    rw [TauCeti.supSeminorm_smul, TauCeti.supSeminorm_pow f hm.ne', hc_norm]
    calc ‖u‖ ^ (-k) * TauCeti.supSeminorm K f ^ m
        < ‖u‖ ^ (-k) * ‖u‖ ^ k := mul_lt_mul_of_pos_left hsup_lt (zpow_pos hu₀ (-k))
      _ = 1 := by rw [← zpow_add₀ hu₀.ne', neg_add_cancel, zpow_zero]
  have htn : IsTopologicallyNilpotent (c • f ^ m) :=
    hB.isTopologicallyNilpotent_iff_supSeminorm_lt_one.mpr hsup_lt1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htn.eventually (Metric.ball_mem_nhds 0 one_pos))
  have hpow_norm : ‖(c • f ^ m) ^ (N + 1)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hN (N + 1) (Nat.le_succ N)
  have hv_pow_lt1 : v.1 (c • f ^ m) ^ (N + 1) < 1 := by
    rw [← _root_.map_pow]
    exact (hnorm _).trans_lt hpow_norm
  have hv_c : v.1 (algebraMap K B c) = ‖c‖ := mem_baseExtensionSet_iff.mp v.2 c
  have hv_gt1 : 1 < v.1 (c • f ^ m) := by
    rw [Algebra.smul_def, map_mul, _root_.map_pow, hv_c, hc_norm]
    calc 1 = ‖u‖ ^ (-k) * ‖u‖ ^ k := by
          rw [← zpow_add₀ hu₀.ne', neg_add_cancel, zpow_zero]
      _ < ‖u‖ ^ (-k) * v.1 f ^ m := mul_lt_mul_of_pos_left hv_gt (zpow_pos hu₀ (-k))
  exact hv_pow_lt1.not_ge (one_le_pow₀ hv_gt1.le)

/-- Canonical continuous comparison map from the Banach `BerkovichSpectrum B` into the norm-free
`AffinoidBerkovichSpace K B`. -/
noncomputable def berkovichSpectrumToAffinoidBerkovich (B : Type u) [NormedCommRing B]
    [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass B]
    [hB : Fact (TauCeti.IsAffinoidAlgebra K B)] :
    C(BerkovichSpectrum B, AffinoidBerkovichSpace K B) where
  toFun v :=
    let hv_ext : v.toBerkovichSeminorm ∈ baseExtensionSet K B :=
      mem_baseExtensionSet_iff.mpr (berkovichSpectrum_extends_norm K v)
    ⟨⟨v.toBerkovichSeminorm, hv_ext⟩,
      (isBounded_iff_mem_affinoidBerkovichSet K hB.out ⟨v.toBerkovichSeminorm, hv_ext⟩).mp
        v.isBounded_toBerkovichSeminorm⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk BerkovichSpectrum.isClosedEmbedding_toBerkovichSeminorm.continuous _) _

/-- **Banach–Intrinsic Affinoid Berkovich Homeomorphism**: for any complete ultrametric normed
affinoid `K`-algebra `B` with `‖(1 : B)‖ = 1`, `BerkovichSpectrum B` is canonically homeomorphic to
`AffinoidBerkovichSpace K B`. -/
noncomputable def berkovichSpectrumHomeomorphAffinoidBerkovich (B : Type u) [NormedCommRing B]
    [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass B]
    [hB : Fact (TauCeti.IsAffinoidAlgebra K B)] :
    BerkovichSpectrum B ≃ₜ AffinoidBerkovichSpace K B :=
  let e : BerkovichSpectrum B ≃ AffinoidBerkovichSpace K B :=
    { toFun := berkovichSpectrumToAffinoidBerkovich K B
      invFun := fun w ↦
        ⟨w.1.1, (isBounded_iff_mem_affinoidBerkovichSet K hB.out w.1).mpr w.2⟩
      left_inv := fun v ↦ by ext a; rfl
      right_inv := fun w ↦ by apply Subtype.ext; apply Subtype.ext; ext a; rfl }
  have he : Continuous e := (berkovichSpectrumToAffinoidBerkovich K B).continuous
  he.homeoOfEquivCompactToT2

/-- Evaluation of `berkovichSpectrumHomeomorphAffinoidBerkovich` preserves seminorm values. -/
@[simp, grind =]
theorem berkovichSpectrumHomeomorphAffinoidBerkovich_apply (B : Type u) [NormedCommRing B]
    [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] (v : BerkovichSpectrum B) (b : B) :
    (berkovichSpectrumHomeomorphAffinoidBerkovich K B v).1.1 b = v b := by
  rfl

/-- **Huber–Berkovich Affinoid Comparison Homeomorphism**: for any completely normed affinoid
`K`-algebra `B` with `‖(1 : B)‖ = 1`, the Hausdorff maximal-point quotient `Spa(B, B°)ₛₑₚ` is
canonically homeomorphic to `AffinoidBerkovichSpace K B`. -/
noncomputable def spaSepHomeomorphAffinoidBerkovich (B : Type u) [NormedCommRing B]
    [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] :
    have : TauCeti.Huber.IsTateRing B := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
    TauCeti.ValuationSpectrum.SpaSep (le_refl (TauCeti.Huber.powerBoundedSubring B)) ≃ₜ
      AffinoidBerkovichSpace K B :=
  have : TauCeti.Huber.IsTateRing B := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  (TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K B).trans
    (berkovichSpectrumHomeomorphAffinoidBerkovich K B)

end NormIndependenceAndHuber

end BerkovichSeminorm

/-! ### 2. Raynaud–Berkovich Functoriality, Classical Type-I Locus, Dagger & Huber Triangle -/

namespace AlgebraicGeometry.RigidAnalytic

open _root_.AlgebraicGeometry

section AffinoidClassicalAndFunctoriality

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (A : Type u) [CommRing A] [Algebra K A] [hA : Fact (TauCeti.IsAffinoidAlgebra K A)]

/-- Berkovich multiplicative ultrametric seminorm on an affinoid `K`-algebra `A` attached to a
classical rigid point `x : MaximalSpectrum A` via `TauCeti.pointNorm K x`. -/
noncomputable def affinoidPointBerkovichSeminorm (x : MaximalSpectrum A) :
    _root_.BerkovichSeminorm A where
  toFun a := TauCeti.pointNorm K x a
  map_zero' := TauCeti.pointNorm_zero
  add_le' a b := (hA.out.pointNorm_add_le x a b).trans
    (max_le_add_of_nonneg (TauCeti.pointNorm_nonneg a) (TauCeti.pointNorm_nonneg b))
  neg' a := MaximalSpectrum.pointNorm_neg x a
  map_one' := TauCeti.pointNorm_one
  map_mul' a b := hA.out.pointNorm_mul x a b
  map_add_le_max' a b := hA.out.pointNorm_add_le x a b

/-- Evaluation of `affinoidPointBerkovichSeminorm K A x` at `a : A` equals
`TauCeti.pointNorm K x a`. -/
@[simp, grind =]
theorem affinoidPointBerkovichSeminorm_apply (x : MaximalSpectrum A) (a : A) :
    affinoidPointBerkovichSeminorm K A x a = TauCeti.pointNorm K x a := by
  rfl

/-- The support ideal of `affinoidPointBerkovichSeminorm K A x` is `x.asIdeal`. -/
@[simp, grind =]
theorem supp_affinoidPointBerkovichSeminorm (x : MaximalSpectrum A) :
    (affinoidPointBerkovichSeminorm K A x).supp = x.asIdeal := by
  ext a
  exact hA.out.pointNorm_eq_zero_iff

/-- Canonical embedding of classical rigid points `MaximalSpectrum A` into the compact Hausdorff
Berkovich affinoid space `BerkovichSeminorm.AffinoidBerkovichSpace K A`. -/
noncomputable def affinoidPointToBerkovich (x : MaximalSpectrum A) :
    BerkovichSeminorm.AffinoidBerkovichSpace K A :=
  ⟨⟨affinoidPointBerkovichSeminorm K A x,
      BerkovichSeminorm.mem_baseExtensionSet_iff.mpr fun c ↦ TauCeti.pointNorm_algebraMap c⟩,
    fun a ↦ hA.out.pointNorm_le_supSeminorm x a⟩

/-- Evaluation of `affinoidPointToBerkovich K A x` at `a : A` equals `TauCeti.pointNorm K x a`. -/
@[simp, grind =]
theorem affinoidPointToBerkovich_apply (x : MaximalSpectrum A) (a : A) :
    (affinoidPointToBerkovich K A x).1.1 a = TauCeti.pointNorm K x a := by
  rfl

/-- `affinoidPointToBerkovich K A` is injective on `MaximalSpectrum A`. -/
theorem affinoidPointToBerkovich_injective :
    Function.Injective (affinoidPointToBerkovich K A) := by
  intro x y hxy
  apply MaximalSpectrum.ext
  have hsem : affinoidPointBerkovichSeminorm K A x = affinoidPointBerkovichSeminorm K A y :=
    congrArg (fun z : BerkovichSeminorm.AffinoidBerkovichSpace K A ↦ z.1.1) hxy
  rw [← supp_affinoidPointBerkovichSeminorm K A x, ← supp_affinoidPointBerkovichSeminorm K A y,
    hsem]

/-- **Berkovich Spectral Supremum Identity**: on every affinoid `K`-algebra `A`, the supremum of
`v f` over all points `v ∈ AffinoidBerkovichSpace K A` equals the classical rigid supremum seminorm
`TauCeti.supSeminorm K f`. -/
theorem iSup_affinoidBerkovichSpace_eq_supSeminorm (f : A) :
    (⨆ v : BerkovichSeminorm.AffinoidBerkovichSpace K A, v.1.1 f) = TauCeti.supSeminorm K f := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · have : IsEmpty (BerkovichSeminorm.AffinoidBerkovichSpace K A) := ⟨fun v ↦ by
      have h1 : v.1.1 (1 : A) = 1 := map_one v.1.1
      have h0 : v.1.1 (0 : A) = 0 := map_zero v.1.1
      rw [Subsingleton.elim (1 : A) 0, h0] at h1
      exact zero_ne_one h1⟩
    rw [Real.iSup_of_isEmpty, TauCeti.supSeminorm_eq_zero_of_subsingleton]
  · obtain ⟨x, hx⟩ := hA.out.exists_pointNorm_eq_supSeminorm f
    have : Nonempty (BerkovichSeminorm.AffinoidBerkovichSpace K A) :=
      ⟨affinoidPointToBerkovich K A x⟩
    have hbdd : BddAbove
        (Set.range fun v : BerkovichSeminorm.AffinoidBerkovichSpace K A ↦ v.1.1 f) :=
      ⟨TauCeti.supSeminorm K f, by rintro _ ⟨v, rfl⟩; exact v.2 f⟩
    refine le_antisymm (ciSup_le fun v ↦ v.2 f) ?_
    rw [← hx, ← affinoidPointToBerkovich_apply K A x f]
    exact le_ciSup hbdd (affinoidPointToBerkovich K A x)

variable {K A} in
/-- Contravariant continuous map `AffinoidBerkovichSpace K B → AffinoidBerkovichSpace K A` induced
by a `K`-algebra homomorphism `φ : A →ₐ[K] B` between affinoid `K`-algebras. -/
noncomputable def affinoidBerkovichComap {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (TauCeti.IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    C(BerkovichSeminorm.AffinoidBerkovichSpace K B,
      BerkovichSeminorm.AffinoidBerkovichSpace K A) where
  toFun v :=
    ⟨⟨v.1.1.comap φ.toRingHom, BerkovichSeminorm.mem_baseExtensionSet_iff.mpr fun c ↦ by
        change v.1.1 (φ (algebraMap K A c)) = ‖c‖
        rw [φ.commutes c]
        exact BerkovichSeminorm.mem_baseExtensionSet_iff.mp v.1.2 c⟩,
      fun a ↦ (v.2 (φ a)).trans (hA.out.supSeminorm_map_le hB.out φ a)⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        ((_root_.BerkovichSeminorm.continuous_comap φ.toRingHom).comp
          (continuous_subtype_val.comp continuous_subtype_val)) _) _

variable {K A} in
/-- Evaluation of `affinoidBerkovichComap φ` at `v` and `a : A` equals `v (φ a)`. -/
@[simp, grind =]
theorem affinoidBerkovichComap_apply {B : Type u} [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B)
    (v : BerkovichSeminorm.AffinoidBerkovichSpace K B) (a : A) :
    (affinoidBerkovichComap φ v).1.1 a = v.1.1 (φ a) := by
  rfl

/-- `affinoidBerkovichComap` maps the identity algebra homomorphism to the identity continuous map.
-/
@[simp, grind =]
theorem affinoidBerkovichComap_id :
    affinoidBerkovichComap (AlgHom.id K A) =
      ContinuousMap.id (BerkovichSeminorm.AffinoidBerkovichSpace K A) := by
  ext v : 1
  apply Subtype.ext; apply Subtype.ext; ext a; rfl

variable {K A} in
/-- `affinoidBerkovichComap` reverses composition of `K`-algebra homomorphisms. -/
@[simp, grind =]
theorem affinoidBerkovichComap_comp {B C : Type u} [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] [CommRing C] [Algebra K C]
    [Fact (TauCeti.IsAffinoidAlgebra K C)] (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    affinoidBerkovichComap (ψ.comp φ) =
      (affinoidBerkovichComap φ).comp (affinoidBerkovichComap ψ) := by
  ext v : 1
  apply Subtype.ext; apply Subtype.ext; ext a; rfl

variable {K A} in
/-- `affinoidBerkovichComap` commutes with `affinoidPointToBerkovich` and `maximalSpectrumComap`. -/
theorem affinoidBerkovichComap_affinoidPoint {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (TauCeti.IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    affinoidBerkovichComap φ (affinoidPointToBerkovich K B y) =
      affinoidPointToBerkovich K A (hB.out.maximalSpectrumComap φ y) := by
  apply Subtype.ext; apply Subtype.ext; ext a
  exact (hB.out.pointNorm_maximalSpectrumComap φ y a).symm

variable {K A} in
/-- **Raynaud–Berkovich Analytification Map on Affine Generic Fibers**: transports any morphism
`f : raynaudAffineGenericFiber K B ⟶ raynaudAffineGenericFiber K A` of affine rigid spaces to a
continuous map `C(AffinoidBerkovichSpace K B, AffinoidBerkovichSpace K A)`. -/
noncomputable def raynaudBerkovichMap {B : Type u} [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)]
    (f : raynaudAffineGenericFiber K B ⟶ raynaudAffineGenericFiber K A) :
    C(BerkovichSeminorm.AffinoidBerkovichSpace K B,
      BerkovichSeminorm.AffinoidBerkovichSpace K A) :=
  affinoidBerkovichComap (raynaudAffineGenericFiberHomEquiv K A B f)

/-- `raynaudBerkovichMap` on `raynaudAffineGenericFiberMap φ` recovers `affinoidBerkovichComap φ`.
-/
@[simp, grind =]
theorem raynaudBerkovichMap_raynaudAffineGenericFiberMap {B : Type u} [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    raynaudBerkovichMap (raynaudAffineGenericFiberMap φ) = affinoidBerkovichComap φ := by
  dsimp only [raynaudBerkovichMap]
  rw [← raynaudAffineGenericFiberHomEquiv_symm_apply, Equiv.apply_symm_apply]

/-- `raynaudBerkovichMap` preserves identity morphisms of affine Raynaud generic fibers. -/
@[simp, grind =]
theorem raynaudBerkovichMap_id :
    raynaudBerkovichMap (𝟙 (raynaudAffineGenericFiber K A)) =
      ContinuousMap.id (BerkovichSeminorm.AffinoidBerkovichSpace K A) := by
  rw [← raynaudAffineGenericFiberMap_id (K := K) A,
    raynaudBerkovichMap_raynaudAffineGenericFiberMap, affinoidBerkovichComap_id]

variable {K A} in
/-- `raynaudBerkovichMap` is covariant under composition of morphisms of affine Raynaud generic
fibers. -/
@[simp, grind =]
theorem raynaudBerkovichMap_comp {B C : Type u} [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] [CommRing C] [Algebra K C]
    [Fact (TauCeti.IsAffinoidAlgebra K C)]
    (g : raynaudAffineGenericFiber K C ⟶ raynaudAffineGenericFiber K B)
    (f : raynaudAffineGenericFiber K B ⟶ raynaudAffineGenericFiber K A) :
    raynaudBerkovichMap (g ≫ f) = (raynaudBerkovichMap f).comp (raynaudBerkovichMap g) := by
  obtain ⟨φ, rfl⟩ := (raynaudAffineGenericFiberHomEquiv K A B).symm.surjective f
  obtain ⟨ψ, rfl⟩ := (raynaudAffineGenericFiberHomEquiv K B C).symm.surjective g
  rw [raynaudAffineGenericFiberHomEquiv_symm_apply, raynaudAffineGenericFiberHomEquiv_symm_apply,
    ← raynaudAffineGenericFiberMap_comp, raynaudBerkovichMap_raynaudAffineGenericFiberMap,
    raynaudBerkovichMap_raynaudAffineGenericFiberMap,
    raynaudBerkovichMap_raynaudAffineGenericFiberMap, affinoidBerkovichComap_comp]

/-- **Nilradical Invariance of Affinoid Berkovich Spaces**: passing to `TauCeti.ReducedQuotient A`
induces a canonical homeomorphism on `AffinoidBerkovichSpace`. -/
noncomputable def affinoidBerkovichReducedHomeomorph :
    let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.ReducedQuotient A)) :=
      ⟨hA.out.reducedQuotient⟩
    BerkovichSeminorm.AffinoidBerkovichSpace K (TauCeti.ReducedQuotient A) ≃ₜ
      BerkovichSeminorm.AffinoidBerkovichSpace K A := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.ReducedQuotient A)) :=
    ⟨hA.out.reducedQuotient⟩
  have hvan : ∀ (w : BerkovichSeminorm.AffinoidBerkovichSpace K A) (a : A),
      a ∈ nilradical A → w.1.1 a = 0 := by
    intro w a ha
    obtain ⟨n, hn⟩ := mem_nilradical.mp ha
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow, hn, map_zero])
  let invFun : BerkovichSeminorm.AffinoidBerkovichSpace K A →
      BerkovichSeminorm.AffinoidBerkovichSpace K (TauCeti.ReducedQuotient A) := fun w ↦
    ⟨⟨{ toFun := Quotient.lift w.1.1 fun a b hab ↦ by
          have hrel : -a + b ∈ nilradical A := QuotientAddGroup.leftRel_apply.mp hab
          have hb_sub : b - a ∈ nilradical A := by rwa [sub_eq_add_neg, add_comm]
          have h0' : w.1.1 (b - a) = 0 := hvan w (b - a) hb_sub
          have h0 : w.1.1 (a - b) = 0 := by rw [← neg_sub, map_neg_eq_map, h0']
          have h1 : w.1.1 a ≤ max (w.1.1 (a - b)) (w.1.1 b) := by
            simpa [sub_add_cancel] using w.1.1.map_add_le_max' (a - b) b
          have h2 : w.1.1 b ≤ max (w.1.1 (b - a)) (w.1.1 a) := by
            simpa [sub_add_cancel] using w.1.1.map_add_le_max' (b - a) a
          rw [h0, max_eq_right (apply_nonneg w.1.1 b)] at h1
          rw [h0', max_eq_right (apply_nonneg w.1.1 a)] at h2
          exact le_antisymm h1 h2
        map_zero' := map_zero w.1.1
        add_le' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact map_add_le_add w.1.1 a b
        neg' := fun x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact map_neg_eq_map w.1.1 a
        map_one' := map_one w.1.1
        map_mul' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact map_mul w.1.1 a b
        map_add_le_max' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact w.1.1.map_add_le_max' a b },
      BerkovichSeminorm.mem_baseExtensionSet_iff.mpr fun c ↦
        BerkovichSeminorm.mem_baseExtensionSet_iff.mp w.1.2 c⟩,
      fun x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (w.2 a).trans_eq (TauCeti.supSeminorm_mk_nilradical a).symm⟩
  let e : BerkovichSeminorm.AffinoidBerkovichSpace K (TauCeti.ReducedQuotient A) ≃
      BerkovichSeminorm.AffinoidBerkovichSpace K A :=
    { toFun := affinoidBerkovichComap (TauCeti.reducedQuotientMk K A)
      invFun := invFun
      left_inv := fun v ↦ by
        apply Subtype.ext; apply Subtype.ext; ext x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      right_inv := fun w ↦ by
        apply Subtype.ext; apply Subtype.ext; ext a; rfl }
  have he : Continuous e := (affinoidBerkovichComap (TauCeti.reducedQuotientMk K A)).continuous
  exact he.homeoOfEquivCompactToT2

end AffinoidClassicalAndFunctoriality

section DaggerAndSchematicAnalytificationBridge

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **Grosse–Klönne Dagger-to-Berkovich Point Embedding**: sends each classical point of a
`K`-dagger algebra `D` across `(daggerCompletionPointEquiv K D).symm` into the Berkovich affinoid
space of its rigidification coordinate ring `completion K D`. -/
noncomputable def daggerPointToBerkovich (D : Type u) [CommRing D] [Algebra K D]
    [TauCeti.Dagger.IsDaggerAlgebra K D] (x : MaximalSpectrum D) :
    let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K D)) :=
      ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
    BerkovichSeminorm.AffinoidBerkovichSpace K (TauCeti.Dagger.completion K D) :=
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K D)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  affinoidPointToBerkovich K (TauCeti.Dagger.completion K D)
    ((DaggerSpace.daggerCompletionPointEquiv K D).symm x)

/-- `daggerPointToBerkovich K D` is injective and preserves overconvergent point norms along
`TauCeti.Dagger.toCompletion K D`. -/
theorem daggerPointToBerkovich_injective (D : Type u) [CommRing D] [Algebra K D]
    [TauCeti.Dagger.IsDaggerAlgebra K D] :
    let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K D)) :=
      ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
    Function.Injective (daggerPointToBerkovich K D) ∧
      ∀ (x : MaximalSpectrum D) (d : D),
        (daggerPointToBerkovich K D x).1.1 (TauCeti.Dagger.toCompletion K D d) =
          TauCeti.pointNorm K x d := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra K (TauCeti.Dagger.completion K D)) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  refine ⟨(affinoidPointToBerkovich_injective K _).comp
    (DaggerSpace.daggerCompletionPointEquiv K D).symm.injective, fun x d ↦ ?_⟩
  change TauCeti.pointNorm K ((DaggerSpace.daggerCompletionPointEquiv K D).symm x)
    (TauCeti.Dagger.toCompletion K D d) = _
  rw [← DaggerSpace.pointNorm_daggerCompletionPointEquiv, Equiv.apply_symm_apply]

section SpecAnalytificationEmbedding

variable (A : Type u) [CommRing A] [Algebra K A] [hA : Fact (TauCeti.IsAffinoidAlgebra K A)]

/-- Structural `Spec (.of K)`-scheme instance on `Spec (.of A)` for affine analytification bridges.
-/
noncomputable local instance instSpecAlgebraOverComparison :
    _root_.AlgebraicGeometry.Scheme.Over (Spec (.of A)) (Spec (.of K)) where
  hom := Spec.map (CommRingCat.ofHom (algebraMap K A))

/-- Canonical continuous inclusion of `AffinoidBerkovichSpace K A` into the algebraic Berkovich
analytification `(Spec (.of A)).BerkovichAnalytification K`. -/
noncomputable def affinoidBerkovichToSpecAnalytification :
    C(BerkovichSeminorm.AffinoidBerkovichSpace K A,
      (Spec (.of A)).BerkovichAnalytification K) where
  toFun v := (Scheme.specBerkovichAnalytificationHomeomorph K A).symm v.1
  continuous_toFun :=
    (Scheme.specBerkovichAnalytificationHomeomorph K A).continuous_symm.comp continuous_subtype_val

omit [IsUltrametricDist K] [CompleteSpace K] hA in
/-- `affinoidBerkovichToSpecAnalytification K A` is a closed topological embedding into
`(Spec (.of A)).BerkovichAnalytification K`. -/
theorem isClosedEmbedding_affinoidBerkovichToSpecAnalytification :
    Topology.IsClosedEmbedding (affinoidBerkovichToSpecAnalytification K A) :=
  (Scheme.specBerkovichAnalytificationHomeomorph K A).symm.isClosedEmbedding.comp
    (BerkovichSeminorm.isClosed_affinoidBerkovichSet K A).isClosedEmbedding_subtypeVal

/-- Composite comparison map sending a classical rigid point `x : MaximalSpectrum A` to its point in
`(Spec (.of A)).BerkovichAnalytification K`. -/
noncomputable def affinoidPointToSpecAnalytification (x : MaximalSpectrum A) :
    (Spec (.of A)).BerkovichAnalytification K :=
  affinoidBerkovichToSpecAnalytification K A (affinoidPointToBerkovich K A x)

/-- **Type-I Characterization of Classical Rigid Points**: for every affinoid `K`-algebra `A` and
every classical point `x : MaximalSpectrum A`, `affinoidPointToSpecAnalytification K A x` is a
Berkovich Type I point in `(Spec (.of A)).BerkovichAnalytification K`. -/
theorem isBerkovichTypeI_affinoidPointToSpecAnalytification (x : MaximalSpectrum A) :
    Scheme.BerkovichAnalytification.IsBerkovichTypeI
      (affinoidPointToSpecAnalytification K A x) := by
  let p := affinoidPointToSpecAnalytification K A x
  apply Scheme.BerkovichAnalytification.isBerkovichTypeI_of_isAlgebraic
  let pPt : PrimeSpectrum A := p.point
  have hpt_eq : pPt = (affinoidPointBerkovichSeminorm K A x).toPrimeSpectrum :=
    Scheme.point_specBerkovichAnalytificationHomeomorph_symm K A (affinoidPointToBerkovich K A x).1
  have hp_ideal : pPt.asIdeal = x.asIdeal := by
    rw [hpt_eq, _root_.BerkovichSeminorm.toPrimeSpectrum_asIdeal,
      supp_affinoidPointBerkovichSeminorm]
  have : pPt.asIdeal.IsMaximal := hp_ideal ▸ x.isMaximal
  let _ : Field (A ⧸ pPt.asIdeal) := Ideal.Quotient.field pPt.asIdeal
  have : Module.Finite K (A ⧸ pPt.asIdeal) := hA.out.finite_quotient_of_isMaximal pPt.asIdeal
  have halg_quot : Algebra.IsAlgebraic K (A ⧸ pPt.asIdeal) := inferInstance
  let isoP := Scheme.Spec.residueFieldIso (.of A) pPt
  let φ := (Spec (.of A)).residueFieldFromBase K pPt
  let _ : Algebra K ((Spec (.of A)).residueField p.point) := φ.toAlgebra
  have hsurj_frac : Function.Surjective
      (algebraMap (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField) := fun z ↦ by
    obtain ⟨⟨q₁, s⟩, hqs⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ pPt.asIdeal)) z
    have hs_ne : (s : A ⧸ pPt.asIdeal) ≠ 0 := nonZeroDivisors.ne_zero s.2
    refine ⟨q₁ * (s : A ⧸ pPt.asIdeal)⁻¹, ?_⟩
    have hs_map_ne : algebraMap (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField s.1 ≠ 0 :=
      fun h0 ↦ hs_ne ((IsFractionRing.injective (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField)
        (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hs_map_ne
    rw [← map_mul, inv_mul_cancel_right₀ hs_ne, hqs]
  have hcomm_base : ∀ c : K,
      isoP.inv (algebraMap (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField (algebraMap K _ c)) =
        φ c := fun c ↦ by
    have h1 : algebraMap (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField (algebraMap K _ c) =
        algebraMap A pPt.asIdeal.ResidueField (algebraMap K A c) :=
      (IsScalarTower.algebraMap_apply A (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField _).symm
    rw [h1]
    have h2 := Scheme.Spec.algebraMap_residueFieldIso_inv (.of A) pPt
    rw [(Spec (.of A)).germ_residue (U := ⊤) pPt trivial] at h2
    have h3 : isoP.inv (algebraMap A pPt.asIdeal.ResidueField (algebraMap K A c)) =
        (Spec (.of A)).evaluation ⊤ pPt trivial
          ((Scheme.ΓSpecIso (.of A)).inv (algebraMap K A c)) :=
      congrArg (fun ψ ↦ ψ.hom (algebraMap K A c)) h2
    rw [h3]
    have hnat := (Scheme.SpecΓIdentity.inv.naturality (CommRingCat.ofHom (algebraMap K A))).symm
    have hmap : (Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop
        ((Scheme.ΓSpecIso (.of K)).inv c) = (Scheme.ΓSpecIso (.of A)).inv (algebraMap K A c) :=
      congrArg (fun ψ ↦ ψ.hom c) hnat
    rw [← hmap]
    exact (congrArg (fun ψ ↦ ψ c)
      (Scheme.residueFieldFromBase_eq_Γevaluation K (Spec (.of A)) pPt)).symm
  let ψ : (A ⧸ pPt.asIdeal) →ₐ[K] (Spec (.of A)).residueField p.point :=
    { (isoP.inv.hom.comp (algebraMap (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField)) with
      commutes' := hcomm_base }
  have hψ_surj : Function.Surjective ψ :=
    (ConcreteCategory.bijective_of_isIso isoP.inv).2.comp hsurj_frac
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨q, rfl⟩ := hψ_surj z
  exact (halg_quot.isAlgebraic q).algHom ψ

end SpecAnalytificationEmbedding

section RaynaudHuberBerkovichTriangle

/-- Underlying valuation-spectrum equality identifying `affinoidPointBerkovichSeminorm` with Huber's
`AdicSpace.classicalPointsToSpa`. -/
theorem toValuationSpectrum_affinoidPointBerkovichSeminorm {B : Type u} [CommRing B]
    [TopologicalSpace B] [NonarchimedeanRing B] [Algebra K B] [ContinuousSMul K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)]
    (hB_tft : TauCeti.Huber.IsTopologicallyFiniteType (algebraMap K B))
    (x : MaximalSpectrum B) :
    (affinoidPointBerkovichSeminorm K B x).toValuationSpectrum =
      (AdicSpace.classicalPointsToSpa K hB_tft x).1 := by
  apply TauCeti.ValuationSpectrum.ext'
  intro a b
  rw [_root_.BerkovichSeminorm.vle_toValuationSpectrum_iff, affinoidPointBerkovichSeminorm_apply,
    affinoidPointBerkovichSeminorm_apply]
  let _ : Field (B ⧸ x.asIdeal) := Ideal.Quotient.field x.asIdeal
  have hspec : ∀ c : B,
      TauCeti.pointNorm K x c = spectralNorm K (B ⧸ x.asIdeal) (Ideal.Quotient.mk x.asIdeal c) :=
    fun c ↦ TauCeti.pointNorm_eq_spectralNorm (ψ := Ideal.Quotient.mkₐ K x.asIdeal)
      (fun _ hd ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hd) c
  rw [hspec a, hspec b]
  exact (TauCeti.ValuationSpectrum.maximalSpectrumToSpa_vle_iff (K := K) (hA := hB_tft) x a b).symm

/-- **Commutativity of the Raynaud–Huber–Berkovich Classical-Point Triangle**: for any completely
normed affinoid `K`-algebra `B` with `‖(1 : B)‖ = 1` topologically of finite type over `K`, sending
a classical point `x : MaximalSpectrum B` to `Spa(B, B°)` via `AdicSpace.classicalPointsToSpa`,
projecting to `Spa(B, B°)ₛₑₚ`, and applying `spaSepHomeomorphAffinoidBerkovich` recovers
`affinoidPointToBerkovich K B x`. -/
theorem spaSepHomeomorphAffinoidBerkovich_classicalPointsToSpa {B : Type u} [NormedCommRing B]
    [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass B]
    [hB : Fact (TauCeti.IsAffinoidAlgebra K B)]
    (hB_tft : TauCeti.Huber.IsTopologicallyFiniteType (algebraMap K B))
    (x : MaximalSpectrum B) :
    have : TauCeti.Huber.IsTateRing B := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
    BerkovichSeminorm.spaSepHomeomorphAffinoidBerkovich K B
        (TauCeti.ValuationSpectrum.toSpaSep (le_refl (TauCeti.Huber.powerBoundedSubring B))
          (AdicSpace.classicalPointsToSpa K hB_tft x)) =
      affinoidPointToBerkovich K B x := by
  have : TauCeti.Huber.IsTateRing B := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  dsimp only
  let vx := (BerkovichSeminorm.berkovichSpectrumHomeomorphAffinoidBerkovich K B).symm
    (affinoidPointToBerkovich K B x)
  have hvx_sem : vx.toBerkovichSeminorm = affinoidPointBerkovichSeminorm K B x := by
    ext b
    change vx b = affinoidPointBerkovichSeminorm K B x b
    rw [← BerkovichSeminorm.berkovichSpectrumHomeomorphAffinoidBerkovich_apply K B vx b,
      Homeomorph.apply_symm_apply, affinoidPointToBerkovich_apply,
      affinoidPointBerkovichSeminorm_apply]
  have hsymm :=
    TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra_symm_apply K B vx
  have h1 : TauCeti.ValuationSpectrum.toSpaSep (le_refl (TauCeti.Huber.powerBoundedSubring B))
      (AdicSpace.classicalPointsToSpa K hB_tft x) =
      (TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K B).symm vx := by
    rw [hsymm]
    obtain ⟨ϖ, hϖ⟩ := TauCeti.Huber.IsTateRing.exists_isPseudoUniformizer (A := B)
    rw [TauCeti.ValuationSpectrum.berkovichSpectrumToSpaSep_def hϖ]
    congr 1
    apply Subtype.ext
    change (AdicSpace.classicalPointsToSpa K hB_tft x).1 =
      vx.toBerkovichSeminorm.toValuationSpectrum
    rw [hvx_sem]
    exact (toValuationSpectrum_affinoidPointBerkovichSeminorm K hB_tft x).symm
  rw [h1]
  change ((TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K B).trans
      (BerkovichSeminorm.berkovichSpectrumHomeomorphAffinoidBerkovich K B))
        ((TauCeti.ValuationSpectrum.spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K B).symm vx) =
    affinoidPointToBerkovich K B x
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end RaynaudHuberBerkovichTriangle

end DaggerAndSchematicAnalytificationBridge

end AlgebraicGeometry.RigidAnalytic

/-! ### 3. Scholze Adic Tilt Descent to Hausdorff Berkovich / Maximal-Point Quotients -/

namespace AlgebraicGeometry.AdicSpace

section SpaSepTilt

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid

/-- Every ring of integral elements `Q.plus` of a Huber pair `Q : Pair R` is contained in
`powerBoundedSubring R`. -/
theorem plus_le_powerBounded {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsHuberRing R] (Q : Pair R) : Q.plus ≤ powerBoundedSubring R :=
  fun _ ha ↦ mem_powerBoundedSubring.mpr (Q.isRingOfIntegralElements.isPowerBounded_of_mem ha)

variable (p : ℕ) [hp : Fact p.Prime]
  {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]

/-- **Hausdorff Berkovich / Maximal-Point Quotient Tilting Map**: descends Scholze's continuous adic
tilting map `spaTilt p P : ↥(spa P.plus) → ↥(spa (P.tilt).plus)` across `toSpaSep` to a continuous
map between the compact Hausdorff quotients `SpaSep`. -/
noncomputable def spaSepTilt (P : Pair B) :
    C(SpaSep (plus_le_powerBounded P), SpaSep (plus_le_powerBounded (P.tilt (p := p)))) :=
  spaSepLift (plus_le_powerBounded P)
    ⟨toSpaSep (plus_le_powerBounded (P.tilt (p := p))) ∘ spaTilt p P,
      (continuous_toSpaSep _).comp (continuous_spaTilt p P)⟩

/-- `spaSepTilt p P` commutes with the quotient projections `toSpaSep`. -/
@[simp, grind =]
theorem spaSepTilt_toSpaSep (P : Pair B) (x : ↥(spa P.plus)) :
    spaSepTilt p P (toSpaSep (plus_le_powerBounded P) x) =
      toSpaSep (plus_le_powerBounded (P.tilt (p := p))) (spaTilt p P x) :=
  spaSepLift_toSpaSep (plus_le_powerBounded P) _ x

/-- Functorial naturality of `spaSepTilt` along Huber-pair morphisms `f : Pair.Hom P Q`. -/
theorem spaSepTilt_spaComap {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
    [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)]
    {P : Pair B} {Q : Pair C} (f : Pair.Hom P Q) (y : ↥(spa Q.plus)) :
    spaSepTilt p P (toSpaSep (plus_le_powerBounded P) (f.spaComap y)) =
      toSpaSep (plus_le_powerBounded (P.tilt (p := p)))
        ((f.tilt (p := p)).spaComap (spaTilt p Q y)) := by
  rw [spaSepTilt_toSpaSep, spaTilt_spaComap]

/-- In characteristic `p` (`[CharP B p] [PerfectRing B p]`), `spaSepTilt p P` is a homeomorphism
between the compact Hausdorff quotients `SpaSep` of `P` and `P.tilt`. -/
noncomputable def spaSepTiltHomeomorphOfCharP [CharP B p] [PerfectRing B p] (P : Pair B) :
    SpaSep (plus_le_powerBounded P) ≃ₜ SpaSep (plus_le_powerBounded (P.tilt (p := p))) :=
  let h := spaTiltHomeomorphOfCharP p P
  let invMap : C(SpaSep (plus_le_powerBounded (P.tilt (p := p))),
      SpaSep (plus_le_powerBounded P)) :=
    spaSepLift (plus_le_powerBounded (P.tilt (p := p)))
      ⟨toSpaSep (plus_le_powerBounded P) ∘ h.symm,
        (continuous_toSpaSep _).comp h.continuous_symm⟩
  let e : SpaSep (plus_le_powerBounded P) ≃ SpaSep (plus_le_powerBounded (P.tilt (p := p))) :=
    { toFun := spaSepTilt p P
      invFun := invMap
      left_inv := fun q ↦ by
        induction q using SpaSep.inductionOn with | h x =>
        rw [spaSepTilt_toSpaSep]
        change spaSepLift _ _ (toSpaSep _ (h x)) = _
        rw [spaSepLift_toSpaSep]
        exact congrArg (toSpaSep _) (h.symm_apply_apply x)
      right_inv := fun q ↦ by
        induction q using SpaSep.inductionOn with | h y =>
        change spaSepTilt p P (spaSepLift _ _ (toSpaSep _ y)) = _
        rw [spaSepLift_toSpaSep]
        change spaSepTilt p P (toSpaSep _ (h.symm y)) = _
        rw [spaSepTilt_toSpaSep]
        exact congrArg (toSpaSep _) (h.apply_symm_apply y) }
  have he : Continuous e := (spaSepTilt p P).continuous
  he.homeoOfEquivCompactToT2

end SpaSepTilt

end AlgebraicGeometry.AdicSpace

/-! ### 4. Raynaud–Zariski–Riemann Towers, Generic-Locus Localization, and Formal Tubes -/

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

section ZariskiRiemannAndFormalTubes

/-- Distinguished generic open `Spec K ⊆ Spec K°` cut out by the open immersion
`NormedField.specValuationSubringMap K`. -/
noncomputable def genericValSubringOpen (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    (Spec (.of (NormedField.valuationSubring K))).Opens :=
  let _ : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValSubringMap K
  (NormedField.specValuationSubringMap K).opensRange

/-- **Model-Modification Localization Theorem**: every `Spec K°`-morphism `π : 𝒳' ⟶ 𝒳` between
proper flat `K°`-models of a `K`-scheme `X` commuting with the generic-fiber immersions belongs to
`genericLocusIsoProp (genericValSubringOpen K)`. -/
theorem isGenericLocusIso_of_properFlatModelDomination {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳' : Scheme.{u}} [X.Over (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳) (hjπ : j' ≫ π = j)
    (hπbase : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K)))) :
    genericLocusIsoProp (genericValSubringOpen K)
      (Over.homMk π hπbase :
        Over.mk (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) ⟶
          Over.mk (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))) := by
  let S := Spec (.of (NormedField.valuationSubring K))
  let U := genericValSubringOpen K
  let _ : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValSubringMap K
  let _ : IsOpenImmersion j := h𝒳.isOpenImmersion_genericFiber
  let _ : IsOpenImmersion j' := h𝒳'.isOpenImmersion_genericFiber
  have hrange_eq : ∀ {𝒴 : Scheme.{u}} [𝒴.Over S] {i : X ⟶ 𝒴} [IsOpenImmersion i],
      IsProperFlatModelOver K X 𝒴 i →
      Set.range i = Set.range (modelGenericOpen U (Over.mk (𝒴 ↘ S))).ι := by
    intro 𝒴 _ i _ h𝒴
    have hr1 : Set.range i = (𝒴 ↘ S) ⁻¹' Set.range (NormedField.specValuationSubringMap K) := by
      rw [← h𝒴.isPullback.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
        Set.range_comp]
      have hsurj : Function.Surjective h𝒴.isPullback.isoPullback.hom :=
        (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso h𝒴.isPullback.isoPullback)).surjective
      rw [hsurj.range_eq, Set.image_univ]
      exact Scheme.Pullback.range_fst _ _
    rw [hr1, Scheme.Opens.range_ι]
    rfl
  let e𝒳 : X ≅ modelGenericScheme U (Over.mk (𝒳 ↘ S)) :=
    IsOpenImmersion.isoOfRangeEq j (modelGenericOpen U (Over.mk (𝒳 ↘ S))).ι (hrange_eq h𝒳)
  let e𝒳' : X ≅ modelGenericScheme U (Over.mk (𝒳' ↘ S)) :=
    IsOpenImmersion.isoOfRangeEq j' (modelGenericOpen U (Over.mk (𝒳' ↘ S))).ι (hrange_eq h𝒳')
  let m : Over.mk (𝒳' ↘ S) ⟶ Over.mk (𝒳 ↘ S) := Over.homMk π hπbase
  have hm_left : m.left = π := rfl
  rw [genericLocusIsoProp_iff, isGenericLocusIso_iff]
  change IsIso (modelGenericMap U m)
  have hcomm : e𝒳'.hom ≫ modelGenericMap U m = e𝒳.hom := by
    rw [← cancel_mono (modelGenericOpen U (Over.mk (𝒳 ↘ S))).ι, Category.assoc,
      modelGenericMap_ι U m, hm_left]
    dsimp only [e𝒳, e𝒳']
    rw [← Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac j' _ (hrange_eq h𝒳'), hjπ,
      IsOpenImmersion.isoOfRangeEq_hom_fac j _ (hrange_eq h𝒳)]
  have heq : modelGenericMap U m = e𝒳'.inv ≫ e𝒳.hom := by
    rw [← hcomm, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨⟨e𝒳.inv ≫ e𝒳'.hom, ?_, ?_⟩⟩
  · rw [heq, Category.assoc, ← Category.assoc e𝒳.hom, Iso.hom_inv_id, Category.id_comp,
      Iso.inv_hom_id]
  · rw [heq, ← Category.assoc, Category.assoc e𝒳.inv, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id]

/-- Underlying topological diagram `J ⥤ TopCat.{u}` of a diagram `M : J ⥤ Over S` of `S`-models. -/
noncomputable abbrev modelTopDiagram {S : Scheme.{u}} {J : Type v} [Category.{v} J]
    (M : J ⥤ Over S) : J ⥤ TopCat.{u} where
  obj i := (M.obj i).left.toTopCat
  map f := (M.map f).left.base
  map_id i := by rw [M.map_id, Over.id_left, Scheme.Hom.id_base]; rfl
  map_comp f g := by rw [M.map_comp, Over.comp_left, Scheme.Hom.comp_base]

/-- **Berkovich-to-Zariski–Riemann Reduction Map**: for any diagram `M : J ⥤ Over (Spec K°)` of
proper flat `K°`-models of `X` with compatible generic-fiber immersions `j i : X ⟶ (M.obj i).left`,
the reduction centers `reductionCenter (hM i) p` form a compatible thread in
`ZariskiRiemannSpace (modelTopDiagram M)`. -/
noncomputable def berkovichToZariskiRiemann {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {J : Type v} [Category.{v} J]
    (M : J ⥤ Over (Spec (.of (NormedField.valuationSubring K))))
    (j : ∀ i : J, X ⟶ (M.obj i).left)
    (hM : ∀ i : J,
      let _ : (M.obj i).left.Over (Spec (.of (NormedField.valuationSubring K))) := ⟨(M.obj i).hom⟩
      IsProperFlatModelOver K X (M.obj i).left (j i))
    (hj : ∀ ⦃i₁ i₂ : J⦄ (f : i₁ ⟶ i₂), j i₁ ≫ (M.map f).left = j i₂)
    (p : X.BerkovichAnalytification K) :
    ZariskiRiemannSpace (modelTopDiagram M) :=
  ⟨fun i ↦
    let _ : (M.obj i).left.Over (Spec (.of (NormedField.valuationSubring K))) := ⟨(M.obj i).hom⟩
    reductionCenter (𝒳 := (M.obj i).left) (hM i) p,
    fun i₁ i₂ f ↦ by
      let _ : (M.obj i₁).left.Over (Spec (.of (NormedField.valuationSubring K))) :=
        ⟨(M.obj i₁).hom⟩
      let _ : (M.obj i₂).left.Over (Spec (.of (NormedField.valuationSubring K))) :=
        ⟨(M.obj i₂).hom⟩
      exact reductionCenter_comp_of_morphism (𝒳 := (M.obj i₂).left) (𝒳' := (M.obj i₁).left)
        (hM i₂) (hM i₁) (M.map f).left (hj f) (Over.w (M.map f)) p⟩

/-- Projecting `berkovichToZariskiRiemann` to level `i : J` recovers `reductionCenter (hM i) p`. -/
@[simp, grind =]
theorem zrProj_berkovichToZariskiRiemann {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {J : Type v} [Category.{v} J]
    (M : J ⥤ Over (Spec (.of (NormedField.valuationSubring K))))
    (j : ∀ i : J, X ⟶ (M.obj i).left)
    (hM : ∀ i : J,
      let _ : (M.obj i).left.Over (Spec (.of (NormedField.valuationSubring K))) := ⟨(M.obj i).hom⟩
      IsProperFlatModelOver K X (M.obj i).left (j i))
    (hj : ∀ ⦃i₁ i₂ : J⦄ (f : i₁ ⟶ i₂), j i₁ ≫ (M.map f).left = j i₂)
    (i : J) (p : X.BerkovichAnalytification K) :
    zrProj (modelTopDiagram M) i (berkovichToZariskiRiemann M j hM hj p) =
      (let _ : (M.obj i).left.Over (Spec (.of (NormedField.valuationSubring K))) := ⟨(M.obj i).hom⟩
       reductionCenter (𝒳 := (M.obj i).left) (hM i) p) := by
  rw [zrProj_apply]
  rfl

section FormalTubes

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
  {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
  [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}

/-- The **Raynaud–Berthelot formal tube** `]Z[_𝒳 ⊆ X^{\mathrm{an}}` of a subset `Z ⊆ 𝒳` on a proper
flat `K°`-model `(𝒳, j)`, consisting of all points `p ∈ X^{\mathrm{an}}` whose reduction center
lies in `Z`. -/
noncomputable def reductionTube (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (Z : Set 𝒳) :
    Set (X.BerkovichAnalytification K) :=
  reductionCenter h𝒳 ⁻¹' Z

/-- Explicit definition of `reductionTube`. -/
theorem reductionTube_def (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (Z : Set 𝒳) :
    reductionTube h𝒳 Z = reductionCenter h𝒳 ⁻¹' Z := by
  rfl

/-- Membership characterization for `reductionTube h𝒳 Z`. -/
@[simp, grind =]
theorem mem_reductionTube_iff (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (Z : Set 𝒳)
    (p : X.BerkovichAnalytification K) :
    p ∈ reductionTube h𝒳 Z ↔ reductionCenter h𝒳 p ∈ Z := by
  rfl

/-- **Blow-Up / Modification Invariance of Raynaud–Berthelot Tubes**: for any morphism `π : 𝒳' ⟶ 𝒳`
of proper flat `K°`-models of `X` commuting with generic-fiber immersions, the tube of `π ⁻¹' Z` on
`𝒳'` equals the tube of `Z` on `𝒳`. -/
theorem reductionTube_preimage_eq {𝒳' : Scheme.{u}}
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))] {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳) (hjπ : j' ≫ π = j)
    (hπbase : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))))
    (Z : Set 𝒳) :
    reductionTube h𝒳' (π ⁻¹' Z) = reductionTube h𝒳 Z := by
  ext p
  simp only [mem_reductionTube_iff, Set.mem_preimage,
    reductionCenter_comp_of_morphism h𝒳 h𝒳' π hjπ hπbase p]

/-- **Formal-Fiber Partition of Pointwise Reduction Tubes**: under a model morphism `π : 𝒳' ⟶ 𝒳`,
`reductionTube h𝒳 {s}` decomposes as the union of `reductionTube h𝒳' {s'}` over `s'` in the formal
fiber `FormalScheme.formalFiber (_root_.AlgebraicGeometry.Scheme.toFormalSchemeFunctor.map π) s`. -/
theorem reductionTube_singleton_eq_biUnion_formalFiber {𝒳' : Scheme.{u}}
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))] {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳) (hjπ : j' ≫ π = j)
    (hπbase : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))))
    (s : 𝒳) :
    reductionTube h𝒳 {s} =
      ⋃ s' ∈ FormalScheme.formalFiber
          (_root_.AlgebraicGeometry.Scheme.toFormalSchemeFunctor.map π) s,
        reductionTube h𝒳' {s'} := by
  rw [← reductionTube_preimage_eq h𝒳 h𝒳' π hjπ hπbase {s}]
  ext p
  simp only [mem_reductionTube_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
    exists_prop]
  exact ⟨fun h ↦ ⟨reductionCenter h𝒳' p, h, rfl⟩, fun ⟨s', hs', hp⟩ ↦ hp.symm ▸ hs'⟩

/-- **Anticontinuity of Reduction on Quasi-Compact Opens**: for every compact open `𝒰 : 𝒳.Opens`,
`reductionTube h𝒳 (𝒰 : Set 𝒳)` is closed in `X.BerkovichAnalytification K`. -/
theorem isClosed_reductionTube_of_isOpen_of_isCompact (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {𝒰 : 𝒳.Opens} (hcomp : IsCompact (𝒰 : Set 𝒳)) :
    IsClosed (reductionTube h𝒳 (𝒰 : Set 𝒳)) := by
  classical
  have hcov : (𝒰 : Set 𝒳) ⊆
      ⋃ 𝒱 ∈ {𝒱 : 𝒳.Opens | IsAffineOpen 𝒱 ∧ 𝒱 ≤ 𝒰}, (𝒱 : Set 𝒳) := by
    intro x hx
    obtain ⟨𝒱, h𝒱, hx𝒱, h𝒱_sub⟩ := exists_isAffineOpen_mem_and_subset hx
    exact Set.mem_iUnion₂.mpr ⟨𝒱, ⟨h𝒱, h𝒱_sub⟩, hx𝒱⟩
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun 𝒱 _ ↦ 𝒱.isOpen) hcov
  have heq_set : (𝒰 : Set 𝒳) = ⋃ 𝒱 ∈ F, (𝒱 : Set 𝒳) :=
    Set.Subset.antisymm hF_cov (Set.iUnion₂_subset fun 𝒱 h𝒱 ↦ (hF_sub h𝒱).2)
  rw [reductionTube_def, heq_set, Set.preimage_iUnion₂]
  exact hF_fin.isClosed_biUnion fun 𝒱 h𝒱 ↦
    isClosed_preimage_reductionCenter_of_isAffineOpen h𝒳 (hF_sub h𝒱).1

/-- **Openness of Retrocompact Raynaud–Berthelot Formal Tubes**: for every closed subset `Z ⊆ 𝒳`
whose open complement `Zᶜ` is compact, `reductionTube h𝒳 Z` is open in
`X.BerkovichAnalytification K`. -/
theorem isOpen_reductionTube_of_isClosed_of_isCompact_compl (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {Z : Set 𝒳} (hZ : IsClosed Z) (hcomp : IsCompact Zᶜ) :
    IsOpen (reductionTube h𝒳 Z) := by
  rw [← isClosed_compl_iff, reductionTube_def, ← Set.preimage_compl]
  exact isClosed_reductionTube_of_isOpen_of_isCompact (𝒰 := ⟨Zᶜ, hZ.isOpen_compl⟩) h𝒳 hcomp

/-- For every affine open `𝒰` of a proper flat model `𝒳`, the complementary closed-locus tube
`reductionTube h𝒳 (𝒰 : Set 𝒳)ᶜ` is open in `X.BerkovichAnalytification K`. -/
theorem isOpen_reductionTube_compl_affineOpen (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {𝒰 : 𝒳.Opens} (h𝒰 : IsAffineOpen 𝒰) :
    IsOpen (reductionTube h𝒳 (𝒰 : Set 𝒳)ᶜ) :=
  (isClosed_preimage_reductionCenter_of_isAffineOpen h𝒳 h𝒰).isOpen_compl

end FormalTubes

end ZariskiRiemannAndFormalTubes

/-! ### 5. Semistable Skeleta, Common Model Metrics, Chambert–Loir Pairing & Separation -/

namespace SemistableCurveSkeleton

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
  {X : Scheme.{u}} [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of K))]
  {ι : Type v} {G : TauCeti.DualGraph.{u} ι}

/-- Any `K`-scheme admitting a `SemistableCurveSkeleton` has nonempty Berkovich analytification. -/
theorem nonempty_analytification (S : SemistableCurveSkeleton K X G) :
    Nonempty (X.BerkovichAnalytification K) :=
  ⟨S.embedding (Classical.arbitrary (DualGraph.SkeletonRealization G))⟩

/-- Any `K`-scheme admitting a `SemistableCurveSkeleton` has connected Berkovich analytification. -/
theorem connectedSpace_analytification (S : SemistableCurveSkeleton K X G) :
    ConnectedSpace (X.BerkovichAnalytification K) := by
  have : Nonempty (X.BerkovichAnalytification K) := S.nonempty_analytification
  refine connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty,
    isPreconnected_iff_subset_of_disjoint.mpr fun U V hU hV huniv hdisj ↦ ?_⟩
  rw [Set.univ_inter] at hdisj
  let skel : Set (X.BerkovichAnalytification K) := Set.range S.embedding
  have hskel_pre : IsPreconnected skel := by
    rw [show skel = S.embedding '' Set.univ from Set.image_univ.symm]
    exact isPreconnected_univ.image S.embedding S.embedding.continuous.continuousOn
  have hskel_sub := isPreconnected_iff_subset_of_disjoint.mp hskel_pre U V hU hV
    (fun p _ ↦ huniv (Set.mem_univ p))
    (Set.subset_empty_iff.mp (Set.inter_subset_right.trans_eq hdisj))
  have hpath : ∀ (W : Set (X.BerkovichAnalytification K)), IsOpen W → IsOpen Wᶜ →
      skel ⊆ W → Set.univ ⊆ W := by
    intro W hW hWc hSW p _
    let γ : C(I, X.BerkovichAnalytification K) :=
      ⟨fun t ↦ S.homotopy (t, p),
        S.homotopy.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hconnI := isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ
      (γ ⁻¹' W) (γ ⁻¹' Wᶜ) (hW.preimage γ.continuous) (hWc.preimage γ.continuous)
      (fun t _ ↦ by
        change γ t ∈ W ∨ γ t ∉ W
        exact em (γ t ∈ W))
      (by ext t; simp)
    rcases hconnI with h1 | h2
    · simpa [γ, S.homotopy_zero] using h1 (Set.mem_univ (0 : I))
    · exfalso
      have hmem1 : γ 1 ∈ W := by
        change S.homotopy (1, p) ∈ W
        rw [S.homotopy_one]
        exact hSW ⟨S.retraction p, rfl⟩
      exact h2 (Set.mem_univ (1 : I)) hmem1
  have hU_clopen : IsOpen Uᶜ := by
    have heq : Uᶜ = V := Set.Subset.antisymm
      (fun x hx ↦ (huniv (Set.mem_univ x)).resolve_left hx)
      (fun x hxV hxU ↦ Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxU, hxV⟩)
    rwa [heq]
  have hV_clopen : IsOpen Vᶜ := by
    have heq : Vᶜ = U := Set.Subset.antisymm
      (fun x hx ↦ (huniv (Set.mem_univ x)).resolve_right hx)
      (fun x hxU hxV ↦ Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxU, hxV⟩)
    rwa [heq]
  rcases hskel_sub with hSU | hSV
  · exact Or.inl (hpath U hU hU_clopen hSU)
  · exact Or.inr (hpath V hV hV_clopen hSV)

/-- **Retracted Skeleton Radon Pairing**: integrates a continuous function
`f : C(DualGraph.SkeletonRealization G, ℝ)` on the metric dual-graph skeleton against the
pushforward of a signed measure `ν` (such as `signedChambertLoirMeasure` or
`signedMongeAmpereMeasure`) along the strong deformation retraction `S.retraction`. -/
noncomputable def skeletonSignedPairing (S : SemistableCurveSkeleton K X G)
    (ν : SignedMeasure (X.BerkovichAnalytification K))
    (f : C(DualGraph.SkeletonRealization G, ℝ)) : ℝ :=
  ν.integralContinuous (f.comp S.retraction)

/-- Explicit definition of
`PaperLib.AlgebraicGeometry.SemistableCurveSkeleton.skeletonSignedPairing`. -/
theorem skeletonSignedPairing_def (S : SemistableCurveSkeleton K X G)
    (ν : SignedMeasure (X.BerkovichAnalytification K))
    (f : C(DualGraph.SkeletonRealization G, ℝ)) :
    S.skeletonSignedPairing ν f = ν.integralContinuous (f.comp S.retraction) := by
  rfl

/-- For any continuous function `g : C(X.BerkovichAnalytification K, ℝ)` invariant under
`S.embedding ∘ S.retraction`, integrating `g` against `ν` equals `S.skeletonSignedPairing` applied
to the skeleton restriction `g.comp S.embedding`. -/
theorem integralContinuous_eq_skeletonSignedPairing_of_retraction_invariant
    (S : SemistableCurveSkeleton K X G) (ν : SignedMeasure (X.BerkovichAnalytification K))
    (g : C(X.BerkovichAnalytification K, ℝ))
    (hinv : ∀ p : X.BerkovichAnalytification K, g (S.embedding (S.retraction p)) = g p) :
    ν.integralContinuous g = S.skeletonSignedPairing ν (g.comp S.embedding) := by
  rw [skeletonSignedPairing_def]
  congr 1
  ext p
  exact (hinv p).symm

end SemistableCurveSkeleton

section CommonModelMetricsAndWitnesses

/-- **Simultaneous Proper Flat Model Realization for Pairs of Algebraic Model Metrics**: on any
separated quasi-compact `K`-scheme `X`, any two algebraic (`ℤ`-model) continuous metrics `m₁` and
`m₂` are simultaneously induced by invertible sheaves `(ℒ₁, ℒ₂)` on a single common dominating
proper flat `K°`-model `(𝒳, j)`. -/
theorem exists_common_model_of_isAlgebraicModelMetric {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsSeparated (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsAlgebraicModelMetric K m₁) (hm₂ : IsAlgebraicModelMetric K m₂) :
    ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
      (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
      (ℒ₁ ℒ₂ : InvertibleSheaf 𝒳)
      (e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L₁)
      (e₂ : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L₂),
      IsInducedByModel h𝒳 ℒ₁ e₁ m₁ ∧ IsInducedByModel h𝒳 ℒ₂ e₂ m₂ := by
  obtain ⟨𝒳₁, _, j₁, h₁, ℳ₁, f₁, hind₁⟩ := hm₁
  obtain ⟨𝒳₂, _, j₂, h₂, ℳ₂, f₂, hind₂⟩ := hm₂
  obtain ⟨𝒳, _, j, h𝒳, π₁, π₂, hj₁, hj₂, hπ₁, hπ₂⟩ := exists_common_dominating_model h₁ h₂
  obtain ⟨e₁, hind₁'⟩ := hind₁.pullback_model h𝒳 π₁ hj₁ hπ₁
  obtain ⟨e₂, hind₂'⟩ := hind₂.pullback_model h𝒳 π₂ hj₂ hπ₂
  exact ⟨𝒳, inferInstance, j, h𝒳, (InvertibleSheaf.pullback π₁).obj ℳ₁,
    (InvertibleSheaf.pullback π₂).obj ℳ₂, e₁, e₂, hind₁', hind₂'⟩

/-- **Cross-Shard `p`-Adic Comparison Witness**: for every prime `p`,
1. `AffinoidBerkovichSpace ℚ_[p] ℚ_[p]` is nonempty, compact, Hausdorff, and homeomorphic to
   `Spa(ℚ_[p], ℚ_[p]°)ₛₑₚ`;
2. the Berkovich space of the rigidified Monsky–Washnitzer dagger algebra `W₁(ℚ_[p])` is nonempty,
   compact, and Hausdorff while its rigidification is a reduced rigid-analytic variety;
3. over `ℂ_[p]`, `AdicSpace.spaSepTilt` defines a continuous map between nonempty compact Hausdorff
   maximal-point quotients `Spa(ℂ_[p], ℂ_[p]°)ₛₑₚ → Spa(ℂ_[p]♭, ℂ_[p]♭⁺)ₛₑₚ`. -/
private theorem padic_rigid_berkovich_huber_tilt_witness (p : ℕ) [hp : Fact p.Prime] :
    let _ : Fact (TauCeti.IsAffinoidAlgebra ℚ_[p] ℚ_[p]) := ⟨TauCeti.isAffinoidAlgebra_self⟩
    let _ : Fact (TauCeti.IsAffinoidAlgebra ℚ_[p]
        (TauCeti.Dagger.completion ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p]))) :=
      ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
    Nonempty (BerkovichSeminorm.AffinoidBerkovichSpace ℚ_[p] ℚ_[p]) ∧
    Nonempty (TauCeti.ValuationSpectrum.SpaSep
      (le_refl (TauCeti.Huber.powerBoundedSubring ℚ_[p])) ≃ₜ
      BerkovichSeminorm.AffinoidBerkovichSpace ℚ_[p] ℚ_[p]) ∧
    Nonempty (BerkovichSeminorm.AffinoidBerkovichSpace ℚ_[p]
      (TauCeti.Dagger.completion ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p]))) ∧
    RigidAnalytic.IsRigidAnalyticVariety
      (DaggerSpace.daggerRigidification ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p])) ∧
    (let _ : TauCeti.Huber.IsUniform ℂ_[p] :=
       TauCeti.Perfectoid.IsPerfectoidTateRing.isUniform (p := p)
     let _ : NeZero p := ⟨hp.out.ne_zero⟩
     let _ : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
       ⟨AdicSpace.isTopologicallyNilpotent_natCast_of_perfectoid p ℂ_[p]⟩
     let _ : TauCeti.Huber.IsTateRing (TauCeti.Perfectoid.uniformTilt p ℂ_[p]) :=
       AdicSpace.isTateRing_uniformTilt_of_perfectoid p ℂ_[p]
     Continuous (AdicSpace.spaSepTilt p (TauCeti.Huber.Pair.powerBounded ℂ_[p]))) := by
  let _ : Fact (TauCeti.IsAffinoidAlgebra ℚ_[p] ℚ_[p]) := ⟨TauCeti.isAffinoidAlgebra_self⟩
  let _ : Fact (TauCeti.IsAffinoidAlgebra ℚ_[p]
      (TauCeti.Dagger.completion ℚ_[p] (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p]))) :=
    ⟨TauCeti.Dagger.isAffinoidAlgebra_completion⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TauCeti.Dagger.washnitzerAlgebra (Fin 1) ℚ_[p])
  obtain ⟨-, -, -, hvar⟩ := DaggerSpace.washnitzer_padic_rigidification_separation p
  let _ : TauCeti.Huber.IsUniform ℂ_[p] :=
    TauCeti.Perfectoid.IsPerfectoidTateRing.isUniform (p := p)
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
    ⟨AdicSpace.isTopologicallyNilpotent_natCast_of_perfectoid p ℂ_[p]⟩
  let _ : TauCeti.Huber.IsTateRing (TauCeti.Perfectoid.uniformTilt p ℂ_[p]) :=
    AdicSpace.isTateRing_uniformTilt_of_perfectoid p ℂ_[p]
  exact ⟨⟨RigidAnalytic.affinoidPointToBerkovich ℚ_[p] ℚ_[p] ⟨⊥, Ideal.bot_isMaximal⟩⟩,
    ⟨BerkovichSeminorm.spaSepHomeomorphAffinoidBerkovich ℚ_[p] ℚ_[p]⟩,
    ⟨RigidAnalytic.daggerPointToBerkovich ℚ_[p] _ ⟨m, hm⟩⟩,
    hvar,
    (AdicSpace.spaSepTilt p (TauCeti.Huber.Pair.powerBounded ℂ_[p])).continuous⟩

/-- **Sharpness Witness — Compact Tate Affinoid Disc vs Non-Compact Algebraic Affine Line**: over
any complete nontrivially normed ultrametric field `K`, the Berkovich affinoid space of the
1-variable Tate algebra `K⟨X⟩` is nonempty, compact, and Hausdorff, whereas the full schematic
Berkovich analytification `(𝔸¹_K)^{\mathrm{an}}` is non-compact, admits no proper flat `K°`-model,
and carries no integrable metric on its trivial invertible sheaf. -/
theorem compact_tateDisc_vs_noncompact_affineLine (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    let T1 := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)
    let _ : Fact (TauCeti.IsAffinoidAlgebra K T1) := ⟨TauCeti.isAffinoidAlgebra_tate⟩
    let _ : Scheme.Over (Spec (.of (Polynomial K))) (Spec (.of K)) :=
      ⟨Spec.map (CommRingCat.ofHom Polynomial.C)⟩
    Nonempty (BerkovichSeminorm.AffinoidBerkovichSpace K T1) ∧
    CompactSpace (BerkovichSeminorm.AffinoidBerkovichSpace K T1) ∧
    ¬ CompactSpace ((Spec (.of (Polynomial K))).BerkovichAnalytification K) ∧
    (∀ (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
      (j : Spec (.of (Polynomial K)) ⟶ 𝒳),
      ¬ IsProperFlatModelOver K (Spec (.of (Polynomial K))) 𝒳 j) ∧
    (∀ m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of (Polynomial K)))),
      ¬ IsIntegrableMetric K m) := by
  let T1 := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)
  let _ : Fact (TauCeti.IsAffinoidAlgebra K T1) := ⟨TauCeti.isAffinoidAlgebra_tate⟩
  let _ : Scheme.Over (Spec (.of (Polynomial K))) (Spec (.of K)) :=
    ⟨Spec.map (CommRingCat.ofHom Polynomial.C)⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T1
  refine ⟨⟨RigidAnalytic.affinoidPointToBerkovich K T1 ⟨m, hm⟩⟩,
    inferInstance,
    ?_,
    fun 𝒳 _ j ↦ not_isProperFlatModelOver_affineLine K 𝒳 j,
    not_isIntegrableMetric_affineLine K⟩
  have hnc := Scheme.not_compactSpace_berkovichAnalytification_affineLine K
  convert hnc

end CommonModelMetricsAndWitnesses

end AlgebraicGeometry

end PaperLib
