module

public import PaperLib.Analysis.Distribution.Colombeau.Constants
public import PaperLib.Analysis.Distribution.Colombeau.Seminorm
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.RingTheory.Congruence.Defs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Rapidly Decreasing and Tempered Colombeau Algebras

This module develops the rapidly decreasing smooth algebra $\mathcal{S}(\Omega)$
(`PaperLib.Colombeau.RapidDecaySmooth`), the slow-growth algebra $\mathcal{O}_M(\Omega)$
(`PaperLib.Colombeau.SlowGrowthSmooth`), $\mathcal{S}(\mathbb{R}^d) \simeq
\mathcal{S}_{\mathrm{Schwartz}}(\mathbb{R}^d)$
(`PaperLib.Colombeau.rapidDecaySmoothTopEquivSchwartz`), the characterization via
`Function.HasTemperateGrowth`
(`PaperLib.Colombeau.mem_slowGrowthSubalgebra_top_iff_hasTemperateGrowth`),
$\mathcal{G}_{\mathcal{S}}(\Omega)$ (`PaperLib.Colombeau.GenFunRapid`),
$\mathcal{G}_{\tau}(\Omega)$ (`PaperLib.Colombeau.GenFunTau`), the embedding
$\mathcal{G}_{\mathcal{S}}(\Omega) \hookrightarrow \mathcal{G}_{\tau}(\Omega)$
(`PaperLib.Colombeau.genFunRapidToTau`), and separation witnesses on $\mathbb{R}^d$.

## Main declarations

* `PaperLib.Colombeau.rapidDecaySubalgebra`, `PaperLib.Colombeau.RapidDecaySmooth`,
  `PaperLib.Colombeau.rapidDecaySmoothTopEquivSchwartz`, `PaperLib.Colombeau.slowGrowthSubalgebra`,
  `PaperLib.Colombeau.SlowGrowthSmooth`, `PaperLib.Colombeau.rapidDecayToSlowGrowth`,
  `PaperLib.Colombeau.mem_slowGrowthSubalgebra_top_iff_hasTemperateGrowth`,
  `PaperLib.Colombeau.rapidDecayToSlowGrowth_injective`.
* `PaperLib.Colombeau.moderateRapidSubalgebra`, `PaperLib.Colombeau.ModerateRapidNet`,
  `PaperLib.Colombeau.negligibleRapidSet`, `PaperLib.Colombeau.negligibleRapidRingCon`,
  `PaperLib.Colombeau.GenFunRapid`, `PaperLib.Colombeau.GenFunRapid.mk_eq_zero_iff`.
* `PaperLib.Colombeau.moderateTauSubalgebra`, `PaperLib.Colombeau.ModerateTauNet`,
  `PaperLib.Colombeau.negligibleTauIdeal`, `PaperLib.Colombeau.GenFunTau`,
  `PaperLib.Colombeau.GenFunTau.mk_eq_zero_iff`.
* `PaperLib.Colombeau.genFunRapidToTau`, `PaperLib.Colombeau.genFunRapidToTau_injective`,
  `PaperLib.Colombeau.gaussian_mem_rapidDecaySubalgebra`,
  `PaperLib.Colombeau.nontrivial_genFunRapid_top`, `PaperLib.Colombeau.nontrivial_genFunTau_top`.

## References

* J. F. Colombeau, *Multiplication of Distributions*, Lecture Notes in Mathematics,
  Springer, 1992 (DOI: `10.1007/bfb0088952`, ISBN: `978-3-540-56288-7`).
* M. Grosser, M. Kunzinger, M. Oberguggenberger, R. Steinbauer, *Geometric Theory of
  Generalized Functions with Applications to General Relativity*, Springer, 2001.
-/

public noncomputable section

open Filter Finset Set TopologicalSpace
open scoped ContDiff ENNReal NNReal SchwartzMap Topology

namespace PaperLib.Colombeau

/-! ### Auxiliary asymptotic bounds on `(0, 1]` `ℝ≥0∞`-valued nets -/

/-- A `(0, 1]` net `u : Set.Ioc (0 : ℝ) 1 → ℝ≥0∞` has moderate growth if
`u ε ≤ ENNReal.ofReal (C * ε⁻¹ ^ n)` eventually near `0⁺`. -/
@[expose] def IsModerateNetENN (u : Ioc (0 : ℝ) 1 → ℝ≥0∞) : Prop :=
  ∃ n : ℕ, ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
    ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → u ε ≤ ENNReal.ofReal (C * (ε : ℝ)⁻¹ ^ n)

/-- A `(0, 1]` net `u : Set.Ioc (0 : ℝ) 1 → ℝ≥0∞` is negligible if
`u ε ≤ ENNReal.ofReal (C * ε ^ p)` eventually near `0⁺` for every `p : ℕ`. -/
@[expose] def IsNegligibleNetENN (u : Ioc (0 : ℝ) 1 → ℝ≥0∞) : Prop :=
  ∀ p : ℕ, ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
    ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → u ε ≤ ENNReal.ofReal (C * (ε : ℝ) ^ p)

private lemma min_mem_Ioc_aux {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Ioc (0 : ℝ) 1)
    (h₂ : η₂ ∈ Ioc (0 : ℝ) 1) : min η₁ η₂ ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_min h₁.1 h₂.1, (min_le_left _ _).trans h₁.2⟩

lemma isModerateNetENN_zero : IsModerateNetENN (fun _ ↦ 0) :=
  ⟨0, 0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by simp⟩

lemma IsModerateNetENN.mono {u v : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hv : IsModerateNetENN v) (huv : ∀ ε, u ε ≤ v ε) : IsModerateNetENN u :=
  let ⟨n, C, hC, η, hη, hbd⟩ := hv; ⟨n, C, hC, η, hη, fun ε hε ↦ (huv ε).trans (hbd ε hε)⟩

lemma IsModerateNetENN.add {u v : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : IsModerateNetENN u) (hv : IsModerateNetENN v) :
    IsModerateNetENN (fun ε ↦ u ε + v ε) := by
  obtain ⟨n₁, C₁, hC₁, η₁, hη₁, h₁⟩ := hu; obtain ⟨n₂, C₂, hC₂, η₂, hη₂, h₂⟩ := hv
  refine ⟨max n₁ n₂, C₁ + C₂, add_nonneg hC₁ hC₂, min η₁ η₂,
    min_mem_Ioc_aux hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hε1 : 1 ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ ε.2.1).mpr ε.2.2
  calc u ε + v ε
      ≤ ENNReal.ofReal (C₁ * (ε : ℝ)⁻¹ ^ n₁) + ENNReal.ofReal (C₂ * (ε : ℝ)⁻¹ ^ n₂) :=
        add_le_add (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
    _ = ENNReal.ofReal (C₁ * (ε : ℝ)⁻¹ ^ n₁ + C₂ * (ε : ℝ)⁻¹ ^ n₂) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((C₁ + C₂) * (ε : ℝ)⁻¹ ^ max n₁ n₂) := ENNReal.ofReal_le_ofReal <| by
        have h1' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hε1 (le_max_left n₁ n₂)) hC₁
        have h2' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hε1 (le_max_right n₁ n₂)) hC₂
        linarith [show C₁ * (ε : ℝ)⁻¹ ^ max n₁ n₂ + C₂ * (ε : ℝ)⁻¹ ^ max n₁ n₂ =
          (C₁ + C₂) * (ε : ℝ)⁻¹ ^ max n₁ n₂ by ring]

lemma IsModerateNetENN.const_mul {c : ℝ} (hc : 0 ≤ c) {u : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : IsModerateNetENN u) : IsModerateNetENN (fun ε ↦ ENNReal.ofReal c * u ε) := by
  obtain ⟨n, C, hC, η, hη, hbd⟩ := hu
  refine ⟨n, c * C, mul_nonneg hc hC, η, hη, fun ε hε ↦ ?_⟩
  calc ENNReal.ofReal c * u ε ≤ ENNReal.ofReal c * ENNReal.ofReal (C * (ε : ℝ)⁻¹ ^ n) := by
        gcongr; exact hbd ε hε
    _ = ENNReal.ofReal (c * C * (ε : ℝ)⁻¹ ^ n) := by rw [← ENNReal.ofReal_mul hc, mul_assoc]

lemma IsModerateNetENN.mul {u v : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : IsModerateNetENN u) (hv : IsModerateNetENN v) :
    IsModerateNetENN (fun ε ↦ u ε * v ε) := by
  obtain ⟨n₁, C₁, hC₁, η₁, hη₁, h₁⟩ := hu; obtain ⟨n₂, C₂, hC₂, η₂, hη₂, h₂⟩ := hv
  refine ⟨n₁ + n₂, C₁ * C₂, mul_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc_aux hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
  calc u ε * v ε
      ≤ ENNReal.ofReal (C₁ * (ε : ℝ)⁻¹ ^ n₁) * ENNReal.ofReal (C₂ * (ε : ℝ)⁻¹ ^ n₂) :=
        mul_le_mul' (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
    _ = ENNReal.ofReal (C₁ * C₂ * (ε : ℝ)⁻¹ ^ (n₁ + n₂)) := by
        rw [← ENNReal.ofReal_mul (by positivity), pow_add]; ring_nf

lemma IsModerateNetENN.of_isModerateGrowth {g : Ioc (0 : ℝ) 1 → ℝ}
    (hg : IsModerateGrowth g) : IsModerateNetENN (fun ε ↦ ENNReal.ofReal (g ε)) :=
  let ⟨n, C, hC, η, hη, hbd⟩ := hg
  ⟨n, C, hC, η, hη, fun ε hε ↦ ENNReal.ofReal_le_ofReal (hbd ε hε)⟩

lemma isNegligibleNetENN_zero : IsNegligibleNetENN (fun _ ↦ 0) :=
  fun _ ↦ ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by simp⟩

lemma IsNegligibleNetENN.mono {u v : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hv : IsNegligibleNetENN v) (huv : ∀ ε, u ε ≤ v ε) : IsNegligibleNetENN u :=
  fun p ↦ let ⟨C, hC, η, hη, hbd⟩ := hv p; ⟨C, hC, η, hη, fun ε hε ↦ (huv ε).trans (hbd ε hε)⟩

lemma IsNegligibleNetENN.add {u v : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : IsNegligibleNetENN u) (hv : IsNegligibleNetENN v) :
    IsNegligibleNetENN (fun ε ↦ u ε + v ε) := fun p ↦ by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := hu p; obtain ⟨C₂, hC₂, η₂, hη₂, h₂⟩ := hv p
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc_aux hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
  calc u ε + v ε
      ≤ ENNReal.ofReal (C₁ * (ε : ℝ) ^ p) + ENNReal.ofReal (C₂ * (ε : ℝ) ^ p) :=
        add_le_add (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
    _ = ENNReal.ofReal ((C₁ + C₂) * (ε : ℝ) ^ p) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

lemma IsNegligibleNetENN.const_mul {c : ℝ} (hc : 0 ≤ c) {u : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : IsNegligibleNetENN u) : IsNegligibleNetENN (fun ε ↦ ENNReal.ofReal c * u ε) := fun p ↦ by
  obtain ⟨C, hC, η, hη, hbd⟩ := hu p
  refine ⟨c * C, mul_nonneg hc hC, η, hη, fun ε hε ↦ ?_⟩
  calc ENNReal.ofReal c * u ε ≤ ENNReal.ofReal c * ENNReal.ofReal (C * (ε : ℝ) ^ p) := by
        gcongr; exact hbd ε hε
    _ = ENNReal.ofReal (c * C * (ε : ℝ) ^ p) := by rw [← ENNReal.ofReal_mul hc, mul_assoc]

lemma IsModerateNetENN.mul_isNegligibleNetENN {u v : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : IsModerateNetENN u) (hv : IsNegligibleNetENN v) :
    IsNegligibleNetENN (fun ε ↦ u ε * v ε) := fun p ↦ by
  obtain ⟨n, C₁, hC₁, η₁, hη₁, h₁⟩ := hu; obtain ⟨C₂, hC₂, η₂, hη₂, h₂⟩ := hv (p + n)
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, min η₁ η₂, min_mem_Ioc_aux hη₁ hη₂, fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
  have hpow : (ε : ℝ)⁻¹ ^ n * (ε : ℝ) ^ (p + n) = (ε : ℝ) ^ p := by
    rw [pow_add, inv_pow]; field_simp [ε.2.1.ne']
  calc u ε * v ε
      ≤ ENNReal.ofReal (C₁ * (ε : ℝ)⁻¹ ^ n) * ENNReal.ofReal (C₂ * (ε : ℝ) ^ (p + n)) :=
        mul_le_mul' (h₁ ε (hε.trans (min_le_left _ _))) (h₂ ε (hε.trans (min_le_right _ _)))
    _ = ENNReal.ofReal (C₁ * C₂ * (ε : ℝ) ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; linarith [show C₁ * (ε : ℝ)⁻¹ ^ n * (C₂ * (ε : ℝ) ^ (p + n)) =
          C₁ * C₂ * ((ε : ℝ)⁻¹ ^ n * (ε : ℝ) ^ (p + n)) by ring,
          show C₁ * C₂ * ((ε : ℝ)⁻¹ ^ n * (ε : ℝ) ^ (p + n)) = C₁ * C₂ * (ε : ℝ) ^ p by rw [hpow]]

lemma IsNegligibleNetENN.mul_isModerateNetENN {u v : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : IsNegligibleNetENN u) (hv : IsModerateNetENN v) :
    IsNegligibleNetENN (fun ε ↦ u ε * v ε) := by
  simpa only [mul_comm] using hv.mul_isNegligibleNetENN hu

lemma IsNegligibleNetENN.of_isNegligibleGrowth {g : Ioc (0 : ℝ) 1 → ℝ}
    (hg : IsNegligibleGrowth g) : IsNegligibleNetENN (fun ε ↦ ENNReal.ofReal (g ε)) :=
  fun p ↦ let ⟨C, hC, η, hη, hbd⟩ := hg p
  ⟨C, hC, η, hη, fun ε hε ↦ ENNReal.ofReal_le_ofReal (hbd ε hε)⟩

private lemma isModerateNetENN_iff_isModerateGrowth {u : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : ∀ ε, u ε < ⊤) :
    IsModerateNetENN u ↔ IsModerateGrowth (fun ε ↦ (u ε).toReal) :=
  ⟨fun ⟨n, C, hC, η, hη, hbd⟩ ↦ ⟨n, C, hC, η, hη, fun ε hε ↦
      have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hbd ε hε)⟩,
   fun ⟨n, C, hC, η, hη, hbd⟩ ↦ ⟨n, C, hC, η, hη, fun ε hε ↦ by
      rw [← ENNReal.ofReal_toReal (hu ε).ne]; exact ENNReal.ofReal_le_ofReal (hbd ε hε)⟩⟩

private lemma isNegligibleNetENN_iff_isNegligibleGrowth {u : Ioc (0 : ℝ) 1 → ℝ≥0∞}
    (hu : ∀ ε, u ε < ⊤) :
    IsNegligibleNetENN u ↔ IsNegligibleGrowth (fun ε ↦ (u ε).toReal) :=
  ⟨fun h p ↦ let ⟨C, hC, η, hη, hbd⟩ := h p; ⟨C, hC, η, hη, fun ε hε ↦
      have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hbd ε hε)⟩,
   fun h p ↦ let ⟨C, hC, η, hη, hbd⟩ := h p; ⟨C, hC, η, hη, fun ε hε ↦ by
      rw [← ENNReal.ofReal_toReal (hu ε).ne]; exact ENNReal.ofReal_le_ofReal (hbd ε hε)⟩⟩

/-! ### 1. Rapidly decreasing and slow-growth smooth function algebras -/

section BaseFunctionAlgebras

variable {d : ℕ}

/-- The non-unital `𝕜`-subalgebra $\mathcal{S}(\Omega)$ of smooth functions on an open subset
`Ω ⊆ EuclideanSpace ℝ (Fin d)` whose weighted $C^\infty$ seminorms `colombeauSeminorm (q : ℤ) l f`
are finite for all `q l : ℕ`. -/
@[expose] def rapidDecaySubalgebra (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : NonUnitalSubalgebra 𝕜 (SmoothMap Ω 𝕜) where
  carrier := {f | ∀ q l : ℕ, colombeauSeminorm (q : ℤ) l f < ⊤}
  zero_mem' q l := by simp [colombeauSeminorm_zero]
  add_mem' {f g} hf hg q l :=
    (colombeauSeminorm_add_le (q : ℤ) l f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf q l, hg q l⟩)
  mul_mem' {f g} hf hg q l := by
    have hmul := colombeauSeminorm_mul_le (q : ℤ) 0 l f g
    rw [add_zero] at hmul
    exact hmul.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) (hf q l)) (hg 0 l))
  smul_mem' c {f} hf q l := by
    change colombeauSeminorm (q : ℤ) l (c • f) < ⊤
    rw [colombeauSeminorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf q l)

@[grind =]
lemma mem_rapidDecaySubalgebra_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : SmoothMap Ω 𝕜} :
    f ∈ rapidDecaySubalgebra Ω 𝕜 ↔ ∀ q l : ℕ, colombeauSeminorm (q : ℤ) l f < ⊤ :=
  Iff.rfl

/-- The non-unital `𝕜`-algebra $\mathcal{S}(\Omega)$ of rapidly decreasing smooth functions on
`Ω`. -/
@[expose] def RapidDecaySmooth (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Type _ :=
  rapidDecaySubalgebra Ω 𝕜

section RapidDecaySmoothInstances

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Non-unital commutative ring structure on `RapidDecaySmooth Ω 𝕜`. -/
instance instNonUnitalCommRingRapidDecaySmooth : NonUnitalCommRing (RapidDecaySmooth Ω 𝕜) :=
  (rapidDecaySubalgebra Ω 𝕜).toNonUnitalCommRing

/-- `𝕜`-module structure on `RapidDecaySmooth Ω 𝕜`. -/
instance instModuleRapidDecaySmooth : Module 𝕜 (RapidDecaySmooth Ω 𝕜) :=
  inferInstanceAs (Module 𝕜 (rapidDecaySubalgebra Ω 𝕜))

/-- Canonical `Inhabited` witness `0` on `RapidDecaySmooth Ω 𝕜`. -/
instance instInhabitedRapidDecaySmooth : Inhabited (RapidDecaySmooth Ω 𝕜) := ⟨0⟩

/-- Coercion from `RapidDecaySmooth Ω 𝕜` to `SmoothMap Ω 𝕜`. -/
instance instCoeOutRapidDecaySmooth : CoeOut (RapidDecaySmooth Ω 𝕜) (SmoothMap Ω 𝕜) :=
  ⟨Subtype.val⟩

/-- `FunLike` instance viewing `RapidDecaySmooth Ω 𝕜` as a function `Ω → 𝕜`. -/
instance instFunLikeRapidDecaySmooth : FunLike (RapidDecaySmooth Ω 𝕜) Ω 𝕜 where
  coe f x := (f : SmoothMap Ω 𝕜) x
  coe_injective _ _ h := Subtype.ext (SmoothMap.ext (fun x ↦ congrFun h x))

/-- Construct an element of `RapidDecaySmooth Ω 𝕜` from a smooth map in
`rapidDecaySubalgebra Ω 𝕜`. -/
@[expose] def RapidDecaySmooth.mk (f : SmoothMap Ω 𝕜) (hf : f ∈ rapidDecaySubalgebra Ω 𝕜) :
    RapidDecaySmooth Ω 𝕜 := ⟨f, hf⟩

lemma RapidDecaySmooth.coe_injective :
    Function.Injective (fun f : RapidDecaySmooth Ω 𝕜 ↦ (f : SmoothMap Ω 𝕜)) :=
  Subtype.val_injective

@[simp] lemma RapidDecaySmooth.coe_mk (f : SmoothMap Ω 𝕜) (hf : f ∈ rapidDecaySubalgebra Ω 𝕜) :
    ((RapidDecaySmooth.mk f hf : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜) = f := rfl
@[ext] lemma RapidDecaySmooth.ext {f g : RapidDecaySmooth Ω 𝕜} (h : ∀ x : Ω, f x = g x) :
    f = g := DFunLike.ext f g h
@[simp, norm_cast] lemma RapidDecaySmooth.coe_zero :
    ((0 : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜) = 0 := rfl
@[simp, norm_cast] lemma RapidDecaySmooth.coe_add (f g : RapidDecaySmooth Ω 𝕜) :
    ((f + g : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) + g := rfl
@[simp, norm_cast] lemma RapidDecaySmooth.coe_neg (f : RapidDecaySmooth Ω 𝕜) :
    ((-f : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜) = -(f : SmoothMap Ω 𝕜) := rfl
@[simp, norm_cast] lemma RapidDecaySmooth.coe_sub (f g : RapidDecaySmooth Ω 𝕜) :
    ((f - g : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) - g := rfl
@[simp, norm_cast] lemma RapidDecaySmooth.coe_mul (f g : RapidDecaySmooth Ω 𝕜) :
    ((f * g : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) * g := rfl
@[simp, norm_cast] lemma RapidDecaySmooth.coe_smul (c : 𝕜) (f : RapidDecaySmooth Ω 𝕜) :
    ((c • f : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜) = c • (f : SmoothMap Ω 𝕜) := rfl

lemma RapidDecaySmooth.seminorm_lt_top (f : RapidDecaySmooth Ω 𝕜) (q l : ℕ) :
    colombeauSeminorm (q : ℤ) l (f : SmoothMap Ω 𝕜) < ⊤ := f.2 q l

end RapidDecaySmoothInstances

/-- Canonical `𝕜`-linear isomorphism between `RapidDecaySmooth ⊤ 𝕜` and the Schwartz space
`𝓢(EuclideanSpace ℝ (Fin d), 𝕜)`. -/
@[expose] def rapidDecaySmoothTopEquivSchwartz (d : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    RapidDecaySmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜 ≃ₗ[𝕜]
      𝓢(EuclideanSpace ℝ (Fin d), 𝕜) where
  toFun f :=
    { toFun := fun x ↦ f ⟨x, Set.mem_univ x⟩
      smooth' := by
        have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ f ⟨x, Set.mem_univ x⟩) =
            (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜).extend := by
          ext x
          exact ((f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜).extend_apply_of_mem
            (Set.mem_univ x)).symm
        rw [heq]
        exact contDiffOn_univ.mp
          (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜).contDiffOn_extend
      decay' := fun k n ↦ by
        have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ f ⟨y, Set.mem_univ y⟩) =
            (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜).extend := by
          ext y
          exact ((f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜).extend_apply_of_mem
            (Set.mem_univ y)).symm
        rw [heq]
        have hsem : colombeauSeminorm (k : ℤ) n
            (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜) < ⊤ :=
          f.seminorm_lt_top k n
        have hprod_lt : (d : ℝ≥0∞) ^ n * colombeauSeminorm (k : ℤ) n
            (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜) < ⊤ :=
          ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top d)) hsem
        refine ⟨((d : ℝ≥0∞) ^ n * colombeauSeminorm (k : ℤ) n
            (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜)).toReal, fun x ↦ ?_⟩
        have hbd := colombeauSeminorm_iteratedFDeriv_apply_le (k : ℤ) (l := n) (m := n) le_rfl
          (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜) ⟨x, Set.mem_univ x⟩
        have hreal : (1 + ‖x‖) ^ (k : ℤ) * ‖iteratedFDeriv ℝ n
            (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜).extend x‖ ≤
            ((d : ℝ≥0∞) ^ n * colombeauSeminorm (k : ℤ) n
              (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜)).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hprod_lt.ne).mp hbd
        have hpow : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ (k : ℤ) := by
          rw [zpow_natCast]
          exact pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k
        exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hreal }
  invFun g :=
    RapidDecaySmooth.mk
      (SmoothMap.ofContDiff (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) g (g.smooth ⊤)) <| by
      rw [mem_rapidDecaySubalgebra_iff]
      intro q l
      rw [colombeauSeminorm_lt_top_iff]
      let S : ℝ :=
        2 ^ q * (Finset.Iic (q, l)).sup (fun p ↦ SchwartzMap.seminorm 𝕜 p.1 p.2) g
      refine ⟨S, mul_nonneg (by positivity) (apply_nonneg _ _), fun x α hα ↦ ?_⟩
      have hext : (SmoothMap.ofContDiff g (g.smooth ⊤) :
          SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜).extend = g := by
        ext y; rw [SmoothMap.extend_apply_of_mem _ (Set.mem_univ y), SmoothMap.ofContDiff_apply]
      rw [hext, zpow_natCast]
      calc (1 + ‖x.1‖) ^ q * ‖euclidPartialDeriv α g x.1‖
          ≤ (1 + ‖x.1‖) ^ q * ‖iteratedFDeriv ℝ α.degree g x.1‖ :=
            mul_le_mul_of_nonneg_left (norm_euclidPartialDeriv_le_norm_iteratedFDeriv α g x.1)
              (by positivity)
        _ ≤ S :=
            SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := 𝕜) (m := (q, l)) le_rfl hα g x.1
  left_inv := fun _ ↦ RapidDecaySmooth.ext fun _ ↦ rfl
  right_inv := fun _ ↦ SchwartzMap.ext fun _ ↦ rfl
  map_add' := fun _ _ ↦ SchwartzMap.ext fun _ ↦ rfl
  map_smul' := fun _ _ ↦ SchwartzMap.ext fun _ ↦ rfl

@[simp]
lemma rapidDecaySmoothTopEquivSchwartz_apply {𝕜 : Type*} [RCLike 𝕜]
    (f : RapidDecaySmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜)
    (x : EuclideanSpace ℝ (Fin d)) :
    rapidDecaySmoothTopEquivSchwartz d 𝕜 f x = f ⟨x, Set.mem_univ x⟩ := rfl

@[simp]
lemma rapidDecaySmoothTopEquivSchwartz_symm_apply {𝕜 : Type*} [RCLike 𝕜]
    (g : 𝓢(EuclideanSpace ℝ (Fin d), 𝕜)) (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    (rapidDecaySmoothTopEquivSchwartz d 𝕜).symm g x = g x.1 := rfl

private lemma colombeauSeminorm_const_le {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (l : ℕ) (r : 𝕜) :
    colombeauSeminorm 0 l (SmoothMap.const r : SmoothMap Ω 𝕜) ≤ ENNReal.ofReal ‖r‖ := by
  refine (colombeauSeminorm_le_iff 0 l (SmoothMap.const r) (norm_nonneg r)).mpr fun x α _ ↦ ?_
  have hev : (SmoothMap.const r : SmoothMap Ω 𝕜).extend =ᶠ[𝓝 x.1] (fun _ ↦ r) := by
    filter_upwards [Ω.isOpen.mem_nhds x.2] with y hy
    rw [(SmoothMap.const r : SmoothMap Ω 𝕜).extend_apply_of_mem hy, SmoothMap.const_apply]
  rw [zpow_zero, one_mul, euclidPartialDeriv_congr_of_eventuallyEq hev α,
    euclidPartialDeriv_const r α x.1]
  split_ifs <;> simp [norm_nonneg]

/-- The `𝕜`-subalgebra $\mathcal{O}_M(\Omega)$ of smooth functions of slow (polynomial) growth on
`Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[expose] def slowGrowthSubalgebra (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Subalgebra 𝕜 (SmoothMap Ω 𝕜) where
  carrier := {f | ∀ l : ℕ, ∃ q : ℕ, colombeauSeminorm (-(q : ℤ)) l f < ⊤}
  add_mem' {f g} hf hg l := by
    obtain ⟨q₁, h₁⟩ := hf l
    obtain ⟨q₂, h₂⟩ := hg l
    refine ⟨max q₁ q₂, (colombeauSeminorm_add_le (-((max q₁ q₂ : ℕ) : ℤ)) l f g).trans_lt ?_⟩
    exact ENNReal.add_lt_top.mpr
      ⟨(colombeauSeminorm_mono_q (by omega) l f).trans_lt h₁,
       (colombeauSeminorm_mono_q (by omega) l g).trans_lt h₂⟩
  mul_mem' {f g} hf hg l := by
    obtain ⟨q₁, h₁⟩ := hf l
    obtain ⟨q₂, h₂⟩ := hg l
    refine ⟨q₁ + q₂, ?_⟩
    have hmul := colombeauSeminorm_mul_le (-(q₁ : ℤ)) (-(q₂ : ℤ)) l f g
    rw [show -(q₁ : ℤ) + -(q₂ : ℤ) = -((q₁ + q₂ : ℕ) : ℤ) by omega] at hmul
    exact hmul.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) h₁) h₂)
  algebraMap_mem' r l := by
    refine ⟨0, ?_⟩
    change colombeauSeminorm (-(0 : ℤ)) l (SmoothMap.const r : SmoothMap Ω 𝕜) < ⊤
    rw [neg_zero]
    exact (colombeauSeminorm_const_le l r).trans_lt ENNReal.ofReal_lt_top

@[grind =]
lemma mem_slowGrowthSubalgebra_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : SmoothMap Ω 𝕜} :
    f ∈ slowGrowthSubalgebra Ω 𝕜 ↔ ∀ l : ℕ, ∃ q : ℕ, colombeauSeminorm (-(q : ℤ)) l f < ⊤ :=
  Iff.rfl

/-- The `𝕜`-algebra $\mathcal{O}_M(\Omega)$ of smooth functions of slow growth on `Ω`. -/
@[expose] def SlowGrowthSmooth (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Type _ :=
  slowGrowthSubalgebra Ω 𝕜

section SlowGrowthSmoothInstances

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Commutative ring structure on `SlowGrowthSmooth Ω 𝕜`. -/
instance instCommRingSlowGrowthSmooth : CommRing (SlowGrowthSmooth Ω 𝕜) :=
  (slowGrowthSubalgebra Ω 𝕜).toCommRing

/-- `𝕜`-algebra structure on `SlowGrowthSmooth Ω 𝕜`. -/
instance instAlgebraSlowGrowthSmooth : Algebra 𝕜 (SlowGrowthSmooth Ω 𝕜) :=
  (slowGrowthSubalgebra Ω 𝕜).algebra

/-- Canonical `Inhabited` witness `0` on `SlowGrowthSmooth Ω 𝕜`. -/
instance instInhabitedSlowGrowthSmooth : Inhabited (SlowGrowthSmooth Ω 𝕜) := ⟨0⟩

/-- Coercion from `SlowGrowthSmooth Ω 𝕜` to `SmoothMap Ω 𝕜`. -/
instance instCoeOutSlowGrowthSmooth : CoeOut (SlowGrowthSmooth Ω 𝕜) (SmoothMap Ω 𝕜) :=
  ⟨Subtype.val⟩

/-- `FunLike` instance viewing `SlowGrowthSmooth Ω 𝕜` as a function `Ω → 𝕜`. -/
instance instFunLikeSlowGrowthSmooth : FunLike (SlowGrowthSmooth Ω 𝕜) Ω 𝕜 where
  coe f x := (f : SmoothMap Ω 𝕜) x
  coe_injective _ _ h := Subtype.ext (SmoothMap.ext (fun x ↦ congrFun h x))

/-- Construct an element of `SlowGrowthSmooth Ω 𝕜` from a smooth map in
`slowGrowthSubalgebra Ω 𝕜`. -/
@[expose] def SlowGrowthSmooth.mk (f : SmoothMap Ω 𝕜) (hf : f ∈ slowGrowthSubalgebra Ω 𝕜) :
    SlowGrowthSmooth Ω 𝕜 := ⟨f, hf⟩

lemma SlowGrowthSmooth.coe_injective :
    Function.Injective (fun f : SlowGrowthSmooth Ω 𝕜 ↦ (f : SmoothMap Ω 𝕜)) :=
  Subtype.val_injective

@[simp] lemma SlowGrowthSmooth.coe_mk (f : SmoothMap Ω 𝕜) (hf : f ∈ slowGrowthSubalgebra Ω 𝕜) :
    ((SlowGrowthSmooth.mk f hf : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = f := rfl
@[ext] lemma SlowGrowthSmooth.ext {f g : SlowGrowthSmooth Ω 𝕜} (h : ∀ x : Ω, f x = g x) :
    f = g := DFunLike.ext f g h
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_zero :
    ((0 : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = 0 := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_one :
    ((1 : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = 1 := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_add (f g : SlowGrowthSmooth Ω 𝕜) :
    ((f + g : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) + g := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_neg (f : SlowGrowthSmooth Ω 𝕜) :
    ((-f : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = -(f : SmoothMap Ω 𝕜) := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_sub (f g : SlowGrowthSmooth Ω 𝕜) :
    ((f - g : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) - g := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_mul (f g : SlowGrowthSmooth Ω 𝕜) :
    ((f * g : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) * g := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_smul (c : 𝕜) (f : SlowGrowthSmooth Ω 𝕜) :
    ((c • f : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = c • (f : SmoothMap Ω 𝕜) := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_algebraMap (c : 𝕜) :
    ((algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜) c : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) =
      SmoothMap.const c := rfl
@[simp, norm_cast] lemma SlowGrowthSmooth.coe_pow (f : SlowGrowthSmooth Ω 𝕜) (n : ℕ) :
    ((f ^ n : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) ^ n :=
  (slowGrowthSubalgebra Ω 𝕜).coe_pow f n

lemma SlowGrowthSmooth.exists_seminorm_lt_top (f : SlowGrowthSmooth Ω 𝕜) (l : ℕ) :
    ∃ q : ℕ, colombeauSeminorm (-(q : ℤ)) l (f : SmoothMap Ω 𝕜) < ⊤ := f.2 l

end SlowGrowthSmoothInstances

/-- On `Ω = ⊤`, a smooth map `f : SmoothMap ⊤ 𝕜` belongs to `slowGrowthSubalgebra ⊤ 𝕜` if and
only if its extension `f.extend` has temperate growth (`Function.HasTemperateGrowth`). -/
theorem mem_slowGrowthSubalgebra_top_iff_hasTemperateGrowth {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜} :
    f ∈ slowGrowthSubalgebra (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 𝕜 ↔
      Function.HasTemperateGrowth f.extend := by
  rw [mem_slowGrowthSubalgebra_iff]
  constructor
  · intro hf
    refine ⟨contDiffOn_univ.mp f.contDiffOn_extend, fun n ↦ ?_⟩
    obtain ⟨q, hq⟩ := hf n
    have hprod_lt : (d : ℝ≥0∞) ^ n * colombeauSeminorm (-(q : ℤ)) n f < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top d)) hq
    refine ⟨q, ((d : ℝ≥0∞) ^ n * colombeauSeminorm (-(q : ℤ)) n f).toReal, fun x ↦ ?_⟩
    have hbd := colombeauSeminorm_iteratedFDeriv_apply_le (-(q : ℤ)) (l := n) (m := n) le_rfl
      f ⟨x, Set.mem_univ x⟩
    have hreal : (1 + ‖x‖) ^ (-(q : ℤ)) * ‖iteratedFDeriv ℝ n f.extend x‖ ≤
        ((d : ℝ≥0∞) ^ n * colombeauSeminorm (-(q : ℤ)) n f).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hprod_lt.ne).mp hbd
    have hpos : 0 < (1 + ‖x‖) ^ q := by positivity
    calc ‖iteratedFDeriv ℝ n f.extend x‖
        = ((1 + ‖x‖) ^ (-(q : ℤ)) * ‖iteratedFDeriv ℝ n f.extend x‖) * (1 + ‖x‖) ^ q := by
          rw [zpow_neg, zpow_natCast, mul_assoc, mul_comm ‖iteratedFDeriv ℝ n f.extend x‖,
            ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ ((d : ℝ≥0∞) ^ n * colombeauSeminorm (-(q : ℤ)) n f).toReal * (1 + ‖x‖) ^ q :=
          mul_le_mul_of_nonneg_right hreal hpos.le
  · intro hf l
    obtain ⟨q, C, hC, hbd⟩ := hf.norm_iteratedFDeriv_le_uniform l
    refine ⟨q, (colombeauSeminorm_lt_top_iff (-(q : ℤ)) l f).mpr ⟨C, hC, fun x α hα ↦ ?_⟩⟩
    have hpos : 0 < (1 + ‖x.1‖) ^ q := by positivity
    have hderiv : ‖euclidPartialDeriv α f.extend x.1‖ ≤ C * (1 + ‖x.1‖) ^ q :=
      (norm_euclidPartialDeriv_le_norm_iteratedFDeriv α f.extend x.1).trans (hbd α.degree hα x.1)
    calc (1 + ‖x.1‖) ^ (-(q : ℤ)) * ‖euclidPartialDeriv α f.extend x.1‖
        ≤ (1 + ‖x.1‖) ^ (-(q : ℤ)) * (C * (1 + ‖x.1‖) ^ q) :=
          mul_le_mul_of_nonneg_left hderiv (by positivity)
      _ = C := by
          rw [zpow_neg, zpow_natCast, mul_comm C, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Canonical non-unital `𝕜`-algebra inclusion `RapidDecaySmooth Ω 𝕜 →ₙₐ[𝕜] SlowGrowthSmooth Ω 𝕜`.
-/
@[expose] def rapidDecayToSlowGrowth (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    RapidDecaySmooth Ω 𝕜 →ₙₐ[𝕜] SlowGrowthSmooth Ω 𝕜 where
  toFun f :=
    SlowGrowthSmooth.mk (f : SmoothMap Ω 𝕜) fun l ↦ by
      refine ⟨0, ?_⟩
      rw [Nat.cast_zero, neg_zero]
      exact f.seminorm_lt_top 0 l
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

lemma rapidDecayToSlowGrowth_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (f : RapidDecaySmooth Ω 𝕜) :
    (rapidDecayToSlowGrowth Ω 𝕜 f : SmoothMap Ω 𝕜) = (f : SmoothMap Ω 𝕜) := rfl

@[simp]
lemma rapidDecayToSlowGrowth_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (f : RapidDecaySmooth Ω 𝕜) (x : Ω) :
    rapidDecayToSlowGrowth Ω 𝕜 f x = f x := rfl

/-- The canonical inclusion `rapidDecayToSlowGrowth` from rapidly decreasing smooth maps into
slow-growth smooth maps is injective. -/
theorem rapidDecayToSlowGrowth_injective (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    Function.Injective (rapidDecayToSlowGrowth Ω 𝕜) := fun _ _ h ↦ by
  ext x
  simpa only [rapidDecayToSlowGrowth_apply] using DFunLike.congr_fun h x

end BaseFunctionAlgebras

/-! ### 2. Rapidly decreasing Colombeau algebra `𝒢_𝒮(Ω) = ℰ_𝒮(Ω) / 𝒩_𝒮(Ω)` -/

section RapidColombeau

variable {d : ℕ}

/-- The non-unital `𝕜`-subalgebra $\mathcal{E}_{\mathcal{S}}(\Omega)$ of moderate nets
`Set.Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜`. -/
@[expose] def moderateRapidSubalgebra (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    NonUnitalSubalgebra 𝕜 (Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) where
  carrier := {f | ∀ q l : ℕ, IsModerateNetENN fun ε ↦
    colombeauSeminorm (q : ℤ) l (f ε : SmoothMap Ω 𝕜)}
  zero_mem' q l := by
    simpa only [Pi.zero_apply, RapidDecaySmooth.coe_zero, colombeauSeminorm_zero] using
      isModerateNetENN_zero
  add_mem' {f g} hf hg q l :=
    ((hf q l).add (hg q l)).mono fun ε ↦ by
      simpa only [Pi.add_apply, RapidDecaySmooth.coe_add] using
        colombeauSeminorm_add_le (q : ℤ) l (f ε : SmoothMap Ω 𝕜) (g ε : SmoothMap Ω 𝕜)
  mul_mem' {f g} hf hg q l := by
    refine (((hf q l).const_mul (c := (2 : ℝ) ^ l) (by positivity)).mul (hg 0 l)).mono fun ε ↦ ?_
    have hmul : colombeauSeminorm (q : ℤ) l ((f ε : SmoothMap Ω 𝕜) * (g ε : SmoothMap Ω 𝕜)) ≤
        (2 : ℝ≥0∞) ^ l * colombeauSeminorm (q : ℤ) l (f ε : SmoothMap Ω 𝕜) *
          colombeauSeminorm ((0 : ℕ) : ℤ) l (g ε : SmoothMap Ω 𝕜) := by
      simpa only [Nat.cast_zero, add_zero] using
        colombeauSeminorm_mul_le (q : ℤ) ((0 : ℕ) : ℤ) l
          (f ε : SmoothMap Ω 𝕜) (g ε : SmoothMap Ω 𝕜)
    exact hmul.trans_eq (by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_assoc])
  smul_mem' c {f} hf q l := by
    change IsModerateNetENN fun ε ↦
      colombeauSeminorm (q : ℤ) l ((c • f ε : RapidDecaySmooth Ω 𝕜) : SmoothMap Ω 𝕜)
    exact ((hf q l).const_mul (norm_nonneg c)).mono fun ε ↦ by
      rw [RapidDecaySmooth.coe_smul, colombeauSeminorm_smul]

@[grind =]
lemma mem_moderateRapidSubalgebra_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜} :
    f ∈ moderateRapidSubalgebra Ω 𝕜 ↔
      ∀ q l : ℕ, ∃ n : ℕ, ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          colombeauSeminorm (q : ℤ) l (f ε : SmoothMap Ω 𝕜) ≤
            ENNReal.ofReal (C * (ε : ℝ)⁻¹ ^ n) :=
  Iff.rfl

/-- Bridge characterizing `moderateRapidSubalgebra Ω 𝕜` via `IsModerateGrowth` of real-valued
seminorms. -/
theorem mem_moderateRapidSubalgebra_iff_isModerateGrowth
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜} :
    f ∈ moderateRapidSubalgebra Ω 𝕜 ↔
      ∀ q l : ℕ, IsModerateGrowth fun ε ↦
        (colombeauSeminorm (q : ℤ) l (f ε : SmoothMap Ω 𝕜)).toReal :=
  forall₂_congr fun q l ↦ isModerateNetENN_iff_isModerateGrowth fun ε ↦ (f ε).seminorm_lt_top q l

/-- The non-unital `𝕜`-algebra $\mathcal{E}_{\mathcal{S}}(\Omega)$ of moderate nets of
rapidly decreasing smooth functions. -/
@[expose] def ModerateRapidNet (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Type _ :=
  moderateRapidSubalgebra Ω 𝕜

section ModerateRapidNetInstances

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Non-unital commutative ring structure on `ModerateRapidNet Ω 𝕜`. -/
instance instNonUnitalCommRingModerateRapidNet : NonUnitalCommRing (ModerateRapidNet Ω 𝕜) :=
  (moderateRapidSubalgebra Ω 𝕜).toNonUnitalCommRing

/-- `𝕜`-module structure on `ModerateRapidNet Ω 𝕜`. -/
instance instModuleModerateRapidNet : Module 𝕜 (ModerateRapidNet Ω 𝕜) :=
  inferInstanceAs (Module 𝕜 (moderateRapidSubalgebra Ω 𝕜))

/-- Canonical `Inhabited` witness `0` on `ModerateRapidNet Ω 𝕜`. -/
instance instInhabitedModerateRapidNet : Inhabited (ModerateRapidNet Ω 𝕜) := ⟨0⟩

/-- Coercion from `ModerateRapidNet Ω 𝕜` to underlying nets
`Set.Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜`. -/
instance instCoeOutModerateRapidNet :
    CoeOut (ModerateRapidNet Ω 𝕜) (Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) :=
  ⟨Subtype.val⟩

lemma moderateConst_smul_mem_moderateRapid (c : ModerateConst 𝕜) (f : ModerateRapidNet Ω 𝕜) :
    (fun ε ↦ (c : Ioc (0 : ℝ) 1 → 𝕜) ε • (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) ε) ∈
      moderateRapidSubalgebra Ω 𝕜 := fun q l ↦
  ((IsModerateNetENN.of_isModerateGrowth c.2).mul (f.2 q l)).mono fun ε ↦ by
    rw [RapidDecaySmooth.coe_smul, colombeauSeminorm_smul]

/-- Pointwise scalar action of `ModerateConst 𝕜` on `ModerateRapidNet Ω 𝕜`. -/
instance instSMulModerateConstModerateRapidNet :
    SMul (ModerateConst 𝕜) (ModerateRapidNet Ω 𝕜) where
  smul c f := ⟨fun ε ↦ (c : Ioc (0 : ℝ) 1 → 𝕜) ε •
      (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) ε,
    moderateConst_smul_mem_moderateRapid c f⟩

/-- `ModerateConst 𝕜`-module structure on `ModerateRapidNet Ω 𝕜`. -/
instance instModuleModerateConstModerateRapidNet :
    Module (ModerateConst 𝕜) (ModerateRapidNet Ω 𝕜) where
  one_smul _ := Subtype.ext <| funext fun _ ↦ one_smul 𝕜 _
  mul_smul _ _ _ := Subtype.ext <| funext fun _ ↦ mul_smul _ _ _
  smul_zero _ := Subtype.ext <| funext fun _ ↦ smul_zero _
  smul_add _ _ _ := Subtype.ext <| funext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := Subtype.ext <| funext fun _ ↦ add_smul _ _ _
  zero_smul _ := Subtype.ext <| funext fun _ ↦ zero_smul 𝕜 _

/-- Scalar tower compatibility `𝕜 → ModerateConst 𝕜 → ModerateRapidNet Ω 𝕜`. -/
instance instIsScalarTowerModerateRapidNet :
    IsScalarTower 𝕜 (ModerateConst 𝕜) (ModerateRapidNet Ω 𝕜) where
  smul_assoc r _ _ := Subtype.ext <| funext fun _ ↦ smul_assoc r _ _

/-- Construct an element of `ModerateRapidNet Ω 𝕜` from a net in `moderateRapidSubalgebra Ω 𝕜`.
-/
@[expose] def ModerateRapidNet.mk (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜)
    (hf : f ∈ moderateRapidSubalgebra Ω 𝕜) : ModerateRapidNet Ω 𝕜 := ⟨f, hf⟩

@[simp] lemma ModerateRapidNet.coe_mk (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜)
    (hf : f ∈ moderateRapidSubalgebra Ω 𝕜) :
    ((ModerateRapidNet.mk f hf : ModerateRapidNet Ω 𝕜) :
      Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) = f := rfl

@[ext] lemma ModerateRapidNet.ext {f g : ModerateRapidNet Ω 𝕜}
    (h : (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) = g) : f = g := Subtype.ext h

@[simp, norm_cast] lemma ModerateRapidNet.coe_zero :
    ((0 : ModerateRapidNet Ω 𝕜) : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) = 0 := rfl
@[simp, norm_cast] lemma ModerateRapidNet.coe_add (f g : ModerateRapidNet Ω 𝕜) :
    ((f + g : ModerateRapidNet Ω 𝕜) : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) =
      (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) + g := rfl
@[simp, norm_cast] lemma ModerateRapidNet.coe_neg (f : ModerateRapidNet Ω 𝕜) :
    ((-f : ModerateRapidNet Ω 𝕜) : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) =
      -(f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) := rfl
@[simp, norm_cast] lemma ModerateRapidNet.coe_sub (f g : ModerateRapidNet Ω 𝕜) :
    ((f - g : ModerateRapidNet Ω 𝕜) : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) =
      (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) - g := rfl
@[simp, norm_cast] lemma ModerateRapidNet.coe_mul (f g : ModerateRapidNet Ω 𝕜) :
    ((f * g : ModerateRapidNet Ω 𝕜) : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) =
      (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) * g := rfl
@[simp, norm_cast] lemma ModerateRapidNet.coe_smul (r : 𝕜) (f : ModerateRapidNet Ω 𝕜) :
    ((r • f : ModerateRapidNet Ω 𝕜) : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) =
      r • (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) := rfl
@[simp, norm_cast] lemma ModerateRapidNet.coe_smul_moderateConst (c : ModerateConst 𝕜)
    (f : ModerateRapidNet Ω 𝕜) (ε : Ioc (0 : ℝ) 1) :
    ((c • f : ModerateRapidNet Ω 𝕜) : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) ε =
      (c : Ioc (0 : ℝ) 1 → 𝕜) ε • (f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) ε := rfl

end ModerateRapidNetInstances

/-- The set $\mathcal{N}_{\mathcal{S}}(\Omega)$ of negligible nets inside `ModerateRapidNet Ω 𝕜`.
-/
@[expose] def negligibleRapidSet (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Set (ModerateRapidNet Ω 𝕜) :=
  {f | ∀ q l : ℕ, IsNegligibleNetENN fun ε ↦
    colombeauSeminorm (q : ℤ) l ((f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) ε : SmoothMap Ω 𝕜)}

@[grind =]
lemma mem_negligibleRapidSet_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : ModerateRapidNet Ω 𝕜} :
    f ∈ negligibleRapidSet Ω 𝕜 ↔
      ∀ q l p : ℕ, ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          colombeauSeminorm (q : ℤ) l
              ((f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) ε : SmoothMap Ω 𝕜) ≤
            ENNReal.ofReal (C * (ε : ℝ) ^ p) :=
  ⟨fun h q l p ↦ h q l p, fun h q l p ↦ h q l p⟩

/-- Bridge characterizing `negligibleRapidSet Ω 𝕜` via `IsNegligibleGrowth` of real-valued
seminorms. -/
theorem mem_negligibleRapidSet_iff_isNegligibleGrowth
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : ModerateRapidNet Ω 𝕜} :
    f ∈ negligibleRapidSet Ω 𝕜 ↔
      ∀ q l : ℕ, IsNegligibleGrowth fun ε ↦
        (colombeauSeminorm (q : ℤ) l
          ((f : Ioc (0 : ℝ) 1 → RapidDecaySmooth Ω 𝕜) ε : SmoothMap Ω 𝕜)).toReal :=
  forall₂_congr fun q l ↦
    isNegligibleNetENN_iff_isNegligibleGrowth fun ε ↦ (f.1 ε).seminorm_lt_top q l

section NegligibleRapidHelpers

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

lemma add_mem_negligibleRapidSet {f g : ModerateRapidNet Ω 𝕜}
    (hf : f ∈ negligibleRapidSet Ω 𝕜) (hg : g ∈ negligibleRapidSet Ω 𝕜) :
    f + g ∈ negligibleRapidSet Ω 𝕜 := fun q l ↦
  ((hf q l).add (hg q l)).mono fun ε ↦ by
    simpa only [ModerateRapidNet.coe_add, Pi.add_apply, RapidDecaySmooth.coe_add] using
      colombeauSeminorm_add_le (q : ℤ) l (f.1 ε : SmoothMap Ω 𝕜) (g.1 ε : SmoothMap Ω 𝕜)

lemma mul_mem_negligibleRapidSet_left (a : ModerateRapidNet Ω 𝕜)
    {b : ModerateRapidNet Ω 𝕜} (hb : b ∈ negligibleRapidSet Ω 𝕜) :
    a * b ∈ negligibleRapidSet Ω 𝕜 := fun q l ↦ by
  refine (((a.2 q l).const_mul (c := (2 : ℝ) ^ l) (by positivity)).mul_isNegligibleNetENN
    (hb 0 l)).mono fun ε ↦ ?_
  have hmul : colombeauSeminorm (q : ℤ) l ((a.1 ε : SmoothMap Ω 𝕜) * (b.1 ε : SmoothMap Ω 𝕜)) ≤
      (2 : ℝ≥0∞) ^ l * colombeauSeminorm (q : ℤ) l (a.1 ε : SmoothMap Ω 𝕜) *
        colombeauSeminorm ((0 : ℕ) : ℤ) l (b.1 ε : SmoothMap Ω 𝕜) := by
    simpa only [Nat.cast_zero, add_zero] using
      colombeauSeminorm_mul_le (q : ℤ) ((0 : ℕ) : ℤ) l
        (a.1 ε : SmoothMap Ω 𝕜) (b.1 ε : SmoothMap Ω 𝕜)
  exact hmul.trans_eq (by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_assoc])

end NegligibleRapidHelpers

/-- The ring congruence on `ModerateRapidNet Ω 𝕜` identifying nets whose difference belongs to
`negligibleRapidSet Ω 𝕜`. -/
@[expose] def negligibleRapidRingCon (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : RingCon (ModerateRapidNet Ω 𝕜) where
  r a b := a - b ∈ negligibleRapidSet Ω 𝕜
  iseqv :=
    { refl := fun a _ _ ↦ by
        simpa only [sub_self, ModerateRapidNet.coe_zero, Pi.zero_apply, RapidDecaySmooth.coe_zero,
          colombeauSeminorm_zero] using isNegligibleNetENN_zero
      symm := fun hab q l ↦ by
        rw [← neg_sub]
        simpa only [ModerateRapidNet.coe_neg, Pi.neg_apply, RapidDecaySmooth.coe_neg,
          colombeauSeminorm_neg] using hab q l
      trans := fun hab hbc ↦ by
        rw [← sub_add_sub_cancel _ _ _]
        exact add_mem_negligibleRapidSet hab hbc }
  add' {w x y z} hwx hyz := by
    rw [show (w + y) - (x + z) = (w - x) + (y - z) by abel]
    exact add_mem_negligibleRapidSet hwx hyz
  mul' {w x y z} hwx hyz := by
    have hmul : w * y - x * z = y * (w - x) + x * (y - z) := by
      rw [mul_sub, mul_sub, mul_comm y w, mul_comm y x, sub_add_sub_cancel]
    rw [hmul]
    exact add_mem_negligibleRapidSet (mul_mem_negligibleRapidSet_left y hwx)
      (mul_mem_negligibleRapidSet_left x hyz)

@[simp, grind =]
lemma negligibleRapidRingCon_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {a b : ModerateRapidNet Ω 𝕜} :
    negligibleRapidRingCon Ω 𝕜 a b ↔ a - b ∈ negligibleRapidSet Ω 𝕜 := Iff.rfl

/-- The rapidly decreasing Colombeau algebra $\mathcal{G}_{\mathcal{S}}(\Omega) =
\mathcal{E}_{\mathcal{S}}(\Omega) / \mathcal{N}_{\mathcal{S}}(\Omega)$. -/
@[expose] def GenFunRapid (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Type _ :=
  (negligibleRapidRingCon Ω 𝕜).Quotient

section GenFunRapidInstances

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Non-unital commutative ring structure on `GenFunRapid Ω 𝕜`. -/
instance instNonUnitalCommRingGenFunRapid : NonUnitalCommRing (GenFunRapid Ω 𝕜) :=
  inferInstanceAs (NonUnitalCommRing (negligibleRapidRingCon Ω 𝕜).Quotient)

/-- Canonical `Inhabited` witness `0` on `GenFunRapid Ω 𝕜`. -/
instance instInhabitedGenFunRapid : Inhabited (GenFunRapid Ω 𝕜) :=
  inferInstanceAs (Inhabited (negligibleRapidRingCon Ω 𝕜).Quotient)

/-- Quotient projection `ℰ_𝒮(Ω) → 𝒢_𝒮(Ω)`. -/
@[expose] def GenFunRapid.mk (f : ModerateRapidNet Ω 𝕜) : GenFunRapid Ω 𝕜 := Quotient.mk'' f

lemma smul_negligibleRapidRingCon (r : 𝕜) {a b : ModerateRapidNet Ω 𝕜}
    (hab : negligibleRapidRingCon Ω 𝕜 a b) : negligibleRapidRingCon Ω 𝕜 (r • a) (r • b) := by
  rw [negligibleRapidRingCon_iff, ← smul_sub]
  exact fun q l ↦ ((hab q l).const_mul (norm_nonneg r)).mono fun ε ↦ by
    rw [ModerateRapidNet.coe_smul, Pi.smul_apply, RapidDecaySmooth.coe_smul,
      colombeauSeminorm_smul]

/-- Scalar multiplication by `𝕜` on `GenFunRapid Ω 𝕜`. -/
instance instSMulGenFunRapid : SMul 𝕜 (GenFunRapid Ω 𝕜) where
  smul := (negligibleRapidRingCon Ω 𝕜).smulAux smul_negligibleRapidRingCon

/-- `𝕜`-module structure on `GenFunRapid Ω 𝕜`. -/
instance instModuleGenFunRapid : Module 𝕜 (GenFunRapid Ω 𝕜) where
  one_smul x := Quotient.inductionOn' x fun f ↦ congrArg GenFunRapid.mk (one_smul 𝕜 f)
  mul_smul r s x := Quotient.inductionOn' x fun f ↦ congrArg GenFunRapid.mk (mul_smul r s f)
  smul_zero r := congrArg GenFunRapid.mk (smul_zero r)
  smul_add r x y := Quotient.inductionOn₂' x y fun f g ↦ congrArg GenFunRapid.mk (smul_add r f g)
  add_smul r s x := Quotient.inductionOn' x fun f ↦ congrArg GenFunRapid.mk (add_smul r s f)
  zero_smul x := Quotient.inductionOn' x fun f ↦ congrArg GenFunRapid.mk (zero_smul 𝕜 f)

lemma smul_moderateConst_well_defined (c : ModerateConst 𝕜) (f₁ f₂ : ModerateRapidNet Ω 𝕜)
    (hf : (negligibleRapidRingCon Ω 𝕜).toSetoid.r f₁ f₂) :
    (GenFunRapid.mk (c • f₁) : GenFunRapid Ω 𝕜) = GenFunRapid.mk (c • f₂) := by
  apply Quotient.sound'
  change c • f₁ - c • f₂ ∈ negligibleRapidSet Ω 𝕜
  rw [← smul_sub]
  exact fun q l ↦ ((IsModerateNetENN.of_isModerateGrowth c.2).mul_isNegligibleNetENN
    (hf q l)).mono fun ε ↦ by
    rw [ModerateRapidNet.coe_smul_moderateConst, RapidDecaySmooth.coe_smul, colombeauSeminorm_smul]

/-- Ring homomorphism realizing the `ModerateConst 𝕜` action on `GenFunRapid Ω 𝕜`. -/
@[expose] def smulModerateConstRingHom : ModerateConst 𝕜 →+* Module.End 𝕜 (GenFunRapid Ω 𝕜) where
  toFun c :=
    { toFun := Quotient.lift (fun f ↦ GenFunRapid.mk (c • f)) (smul_moderateConst_well_defined c)
      map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun f g ↦
        congrArg GenFunRapid.mk (smul_add c f g)
      map_smul' := fun r x ↦ Quotient.inductionOn' x fun f ↦
        congrArg GenFunRapid.mk (smul_comm c r f) }
  map_one' := LinearMap.ext fun x ↦ Quotient.inductionOn' x fun f ↦
    congrArg GenFunRapid.mk (one_smul (ModerateConst 𝕜) f)
  map_mul' c₁ c₂ := LinearMap.ext fun x ↦ Quotient.inductionOn' x fun f ↦
    congrArg GenFunRapid.mk (mul_smul c₁ c₂ f)
  map_zero' := LinearMap.ext fun x ↦ Quotient.inductionOn' x fun f ↦
    congrArg GenFunRapid.mk (zero_smul (ModerateConst 𝕜) f)
  map_add' c₁ c₂ := LinearMap.ext fun x ↦ Quotient.inductionOn' x fun f ↦
    congrArg GenFunRapid.mk (add_smul c₁ c₂ f)

/-- Ring homomorphism lifting the `ModerateConst 𝕜` action on `GenFunRapid Ω 𝕜` to `GenConst 𝕜`. -/
@[expose] def smulGenConstRingHom : GenConst 𝕜 →+* Module.End 𝕜 (GenFunRapid Ω 𝕜) :=
  Ideal.Quotient.lift (negligibleConstIdeal 𝕜) smulModerateConstRingHom fun c hc ↦ by
    ext x
    refine Quotient.inductionOn' x fun f ↦ ?_
    change GenFunRapid.mk (c • f) = 0
    refine Quotient.sound' ?_
    change (negligibleRapidRingCon Ω 𝕜) (c • f) 0
    rw [negligibleRapidRingCon_iff, sub_zero]
    rw [mem_negligibleConstIdeal_iff] at hc
    exact fun q l ↦ ((IsNegligibleNetENN.of_isNegligibleGrowth hc).mul_isModerateNetENN
      (f.2 q l)).mono fun ε ↦ by
      rw [ModerateRapidNet.coe_smul_moderateConst, RapidDecaySmooth.coe_smul,
        colombeauSeminorm_smul]

lemma smulGenConstRingHom_mk (c : ModerateConst 𝕜) :
    smulGenConstRingHom (Ω := Ω) (GenConst.mk c) = smulModerateConstRingHom c :=
  Ideal.Quotient.lift_mk _ _ _

/-- Scalar action of generalized constants `GenConst 𝕜` on `GenFunRapid Ω 𝕜`. -/
instance instSMulGenConstGenFunRapid : SMul (GenConst 𝕜) (GenFunRapid Ω 𝕜) where
  smul c x := smulGenConstRingHom c x

/-- `GenConst 𝕜`-module structure on `GenFunRapid Ω 𝕜`. -/
instance instModuleGenConstGenFunRapid : Module (GenConst 𝕜) (GenFunRapid Ω 𝕜) where
  one_smul x := by change smulGenConstRingHom 1 x = x; simp
  mul_smul c₁ c₂ x := show smulGenConstRingHom (c₁ * c₂) x =
      smulGenConstRingHom c₁ (smulGenConstRingHom c₂ x) by simp
  smul_zero c := map_zero (smulGenConstRingHom c)
  smul_add c x y := map_add (smulGenConstRingHom c) x y
  add_smul c₁ c₂ x := show smulGenConstRingHom (c₁ + c₂) x =
      smulGenConstRingHom c₁ x + smulGenConstRingHom c₂ x by simp
  zero_smul x := by change smulGenConstRingHom (0 : GenConst 𝕜) x = 0; simp

/-- Scalar tower compatibility `𝕜 → GenConst 𝕜 → GenFunRapid Ω 𝕜`. -/
instance instIsScalarTowerGenFunRapid : IsScalarTower 𝕜 (GenConst 𝕜) (GenFunRapid Ω 𝕜) where
  smul_assoc r c x := by
    refine c.induction_on fun a ↦ Quotient.inductionOn' x fun f ↦ ?_
    change smulGenConstRingHom (r • GenConst.mk a) (GenFunRapid.mk f) =
      r • smulGenConstRingHom (GenConst.mk a) (GenFunRapid.mk f)
    rw [← GenConst.mk_smul, smulGenConstRingHom_mk, smulGenConstRingHom_mk]
    exact congrArg GenFunRapid.mk (smul_assoc r a f)

lemma GenFunRapid.mk_def (f : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk f = Quotient.mk'' f := rfl

@[simp] lemma GenFunRapid.mk_zero : GenFunRapid.mk (0 : ModerateRapidNet Ω 𝕜) = 0 := rfl
@[simp] lemma GenFunRapid.mk_add (a b : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk (a + b) = GenFunRapid.mk a + GenFunRapid.mk b := rfl
@[simp] lemma GenFunRapid.mk_neg (a : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk (-a) = -GenFunRapid.mk a := rfl
@[simp] lemma GenFunRapid.mk_sub (a b : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk (a - b) = GenFunRapid.mk a - GenFunRapid.mk b := rfl
@[simp] lemma GenFunRapid.mk_mul (a b : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk (a * b) = GenFunRapid.mk a * GenFunRapid.mk b := rfl
@[simp] lemma GenFunRapid.mk_smul (r : 𝕜) (a : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk (r • a) = r • GenFunRapid.mk a := rfl
@[simp] lemma GenFunRapid.mk_smul_genConst (c : ModerateConst 𝕜) (a : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk (c • a) = GenConst.mk c • GenFunRapid.mk a := by
  change GenFunRapid.mk (c • a) = smulGenConstRingHom (GenConst.mk c) (GenFunRapid.mk a)
  rw [smulGenConstRingHom_mk]; rfl

@[simp, grind =]
lemma GenFunRapid.mk_eq_zero_iff (a : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk a = 0 ↔ a ∈ negligibleRapidSet Ω 𝕜 := by
  change (a : (negligibleRapidRingCon Ω 𝕜).Quotient) = ((0 : ModerateRapidNet Ω 𝕜) :
    (negligibleRapidRingCon Ω 𝕜).Quotient) ↔ _
  rw [RingCon.eq, negligibleRapidRingCon_iff, sub_zero]

lemma GenFunRapid.mk_eq_iff (a b : ModerateRapidNet Ω 𝕜) :
    GenFunRapid.mk a = GenFunRapid.mk b ↔ a - b ∈ negligibleRapidSet Ω 𝕜 := Quotient.eq''

lemma GenFunRapid.mk_surjective : Function.Surjective (GenFunRapid.mk (Ω := Ω) (𝕜 := 𝕜)) :=
  Quotient.mk''_surjective

@[elab_as_elim]
protected lemma GenFunRapid.induction_on {motive : GenFunRapid Ω 𝕜 → Prop} (x : GenFunRapid Ω 𝕜)
    (h : ∀ f : ModerateRapidNet Ω 𝕜, motive (GenFunRapid.mk f)) : motive x :=
  Quotient.inductionOn' x h

end GenFunRapidInstances

end RapidColombeau

/-! ### 3. Tempered Colombeau algebra `𝒢_τ(Ω) = ℰ_τ(Ω) / 𝒩_τ(Ω)` -/

section TauColombeau

variable {d : ℕ}

/-- The `𝕜`-subalgebra $\mathcal{E}_\tau(\Omega)$ of moderate nets
`Set.Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜`. -/
@[expose] def moderateTauSubalgebra (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    Subalgebra 𝕜 (Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) where
  carrier := {f | ∀ l : ℕ, ∃ q : ℕ, IsModerateNetENN fun ε ↦
    colombeauSeminorm (-(q : ℤ)) l (f ε : SmoothMap Ω 𝕜)}
  add_mem' {f g} hf hg l := by
    obtain ⟨q₁, h₁⟩ := hf l
    obtain ⟨q₂, h₂⟩ := hg l
    refine ⟨max q₁ q₂, ((h₁.mono fun ε ↦
        colombeauSeminorm_mono_q (Int.neg_le_neg (Int.ofNat_le.mpr (le_max_left q₁ q₂))) l _).add
      (h₂.mono fun ε ↦
        colombeauSeminorm_mono_q (Int.neg_le_neg (Int.ofNat_le.mpr (le_max_right q₁ q₂))) l
          _)).mono fun ε ↦ ?_⟩
    simpa only [Pi.add_apply, SlowGrowthSmooth.coe_add] using
      colombeauSeminorm_add_le (-((max q₁ q₂ : ℕ) : ℤ)) l
        (f ε : SmoothMap Ω 𝕜) (g ε : SmoothMap Ω 𝕜)
  mul_mem' {f g} hf hg l := by
    obtain ⟨q₁, h₁⟩ := hf l
    obtain ⟨q₂, h₂⟩ := hg l
    refine ⟨q₁ + q₂, (((h₁.const_mul (c := (2 : ℝ) ^ l) (by positivity)).mul h₂)).mono
      fun ε ↦ ?_⟩
    have hmul := colombeauSeminorm_mul_le (-(q₁ : ℤ)) (-(q₂ : ℤ)) l
      (f ε : SmoothMap Ω 𝕜) (g ε : SmoothMap Ω 𝕜)
    rw [show -(q₁ : ℤ) + -(q₂ : ℤ) = -((q₁ + q₂ : ℕ) : ℤ) by omega] at hmul
    exact hmul.trans_eq (by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_assoc])
  algebraMap_mem' r l := by
    refine ⟨0, (IsModerateNetENN.of_isModerateGrowth (isModerateGrowth_const ‖r‖)).mono
      fun ε ↦ ?_⟩
    change colombeauSeminorm (-(0 : ℤ)) l (SmoothMap.const r : SmoothMap Ω 𝕜) ≤ ENNReal.ofReal ‖r‖
    rw [neg_zero]
    exact colombeauSeminorm_const_le l r

@[grind =]
lemma mem_moderateTauSubalgebra_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜} :
    f ∈ moderateTauSubalgebra Ω 𝕜 ↔
      ∀ l : ℕ, ∃ q n : ℕ, ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          colombeauSeminorm (-(q : ℤ)) l (f ε : SmoothMap Ω 𝕜) ≤
            ENNReal.ofReal (C * (ε : ℝ)⁻¹ ^ n) :=
  Iff.rfl

/-- The `𝕜`-algebra $\mathcal{E}_\tau(\Omega)$ of moderate nets of slow-growth smooth functions.
-/
@[expose] def ModerateTauNet (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Type _ :=
  moderateTauSubalgebra Ω 𝕜

section ModerateTauNetInstances

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Commutative ring structure on `ModerateTauNet Ω 𝕜`. -/
instance instCommRingModerateTauNet : CommRing (ModerateTauNet Ω 𝕜) :=
  (moderateTauSubalgebra Ω 𝕜).toCommRing

/-- `𝕜`-algebra structure on `ModerateTauNet Ω 𝕜`. -/
instance instAlgebraModerateTauNet : Algebra 𝕜 (ModerateTauNet Ω 𝕜) :=
  (moderateTauSubalgebra Ω 𝕜).algebra

/-- Canonical `Inhabited` witness `0` on `ModerateTauNet Ω 𝕜`. -/
instance instInhabitedModerateTauNet : Inhabited (ModerateTauNet Ω 𝕜) := ⟨0⟩

/-- Coercion from `ModerateTauNet Ω 𝕜` to underlying nets
`Set.Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜`. -/
instance instCoeOutModerateTauNet :
    CoeOut (ModerateTauNet Ω 𝕜) (Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) :=
  ⟨Subtype.val⟩

lemma moderateConst_const_mem_moderateTau (c : ModerateConst 𝕜) :
    (fun ε ↦ algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜) ((c : Ioc (0 : ℝ) 1 → 𝕜) ε)) ∈
      moderateTauSubalgebra Ω 𝕜 := fun l ↦
  ⟨0, (IsModerateNetENN.of_isModerateGrowth c.2).mono fun ε ↦ by
    change colombeauSeminorm (-(0 : ℤ)) l
      (SmoothMap.const ((c : Ioc (0 : ℝ) 1 → 𝕜) ε) : SmoothMap Ω 𝕜) ≤
        ENNReal.ofReal ‖(c : Ioc (0 : ℝ) 1 → 𝕜) ε‖
    rw [neg_zero]
    exact colombeauSeminorm_const_le l _⟩

lemma moderateConst_smul_mem_moderateTau (c : ModerateConst 𝕜) (f : ModerateTauNet Ω 𝕜) :
    (fun ε ↦ (c : Ioc (0 : ℝ) 1 → 𝕜) ε • (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) ε) ∈
      moderateTauSubalgebra Ω 𝕜 := fun l ↦ by
  obtain ⟨q, hf⟩ := f.2 l
  exact ⟨q, ((IsModerateNetENN.of_isModerateGrowth c.2).mul hf).mono fun ε ↦ by
    rw [SlowGrowthSmooth.coe_smul, colombeauSeminorm_smul]⟩

/-- Pointwise scalar action of `ModerateConst 𝕜` on `ModerateTauNet Ω 𝕜`. -/
instance instSMulModerateConstModerateTauNet : SMul (ModerateConst 𝕜) (ModerateTauNet Ω 𝕜) where
  smul c f := ⟨fun ε ↦ (c : Ioc (0 : ℝ) 1 → 𝕜) ε •
      (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) ε,
    moderateConst_smul_mem_moderateTau c f⟩

/-- `ModerateConst 𝕜`-algebra structure on `ModerateTauNet Ω 𝕜`. -/
instance instAlgebraModerateConstModerateTauNet :
    Algebra (ModerateConst 𝕜) (ModerateTauNet Ω 𝕜) where
  algebraMap :=
    { toFun := fun c ↦ ⟨fun ε ↦ algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜)
          ((c : Ioc (0 : ℝ) 1 → 𝕜) ε), moderateConst_const_mem_moderateTau c⟩
      map_one' := Subtype.ext <| funext fun _ ↦ map_one (algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜))
      map_mul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦
        map_mul (algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜)) _ _
      map_zero' := Subtype.ext <| funext fun _ ↦ map_zero (algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜))
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦
        map_add (algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜)) _ _ }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := Subtype.ext <| funext fun _ ↦ Algebra.smul_def _ _

/-- Scalar tower compatibility `𝕜 → ModerateConst 𝕜 → ModerateTauNet Ω 𝕜`. -/
instance instIsScalarTowerModerateTauNet :
    IsScalarTower 𝕜 (ModerateConst 𝕜) (ModerateTauNet Ω 𝕜) where
  smul_assoc r _ _ := Subtype.ext <| funext fun _ ↦ smul_assoc r _ _

/-- Construct an element of `ModerateTauNet Ω 𝕜` from a net in `moderateTauSubalgebra Ω 𝕜`. -/
@[expose] def ModerateTauNet.mk (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜)
    (hf : f ∈ moderateTauSubalgebra Ω 𝕜) : ModerateTauNet Ω 𝕜 := ⟨f, hf⟩

@[simp] lemma ModerateTauNet.coe_mk (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜)
    (hf : f ∈ moderateTauSubalgebra Ω 𝕜) :
    ((ModerateTauNet.mk f hf : ModerateTauNet Ω 𝕜) :
      Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) = f := rfl
@[ext] lemma ModerateTauNet.ext {f g : ModerateTauNet Ω 𝕜}
    (h : (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) = g) : f = g := Subtype.ext h
@[simp, norm_cast] lemma ModerateTauNet.coe_zero :
    ((0 : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) = 0 := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_one :
    ((1 : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) = 1 := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_add (f g : ModerateTauNet Ω 𝕜) :
    ((f + g : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) =
      (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) + g := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_neg (f : ModerateTauNet Ω 𝕜) :
    ((-f : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) =
      -(f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_sub (f g : ModerateTauNet Ω 𝕜) :
    ((f - g : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) =
      (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) - g := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_mul (f g : ModerateTauNet Ω 𝕜) :
    ((f * g : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) =
      (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) * g := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_smul (r : 𝕜) (f : ModerateTauNet Ω 𝕜) :
    ((r • f : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) =
      r • (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_algebraMap (r : 𝕜) :
    ((algebraMap 𝕜 (ModerateTauNet Ω 𝕜) r : ModerateTauNet Ω 𝕜) :
      Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) =
      fun _ ↦ algebraMap 𝕜 (SlowGrowthSmooth Ω 𝕜) r := rfl
@[simp, norm_cast] lemma ModerateTauNet.coe_pow (f : ModerateTauNet Ω 𝕜) (n : ℕ) :
    ((f ^ n : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) =
      (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) ^ n :=
  (moderateTauSubalgebra Ω 𝕜).coe_pow f n
@[simp, norm_cast] lemma ModerateTauNet.coe_smul_moderateConst (c : ModerateConst 𝕜)
    (f : ModerateTauNet Ω 𝕜) (ε : Ioc (0 : ℝ) 1) :
    ((c • f : ModerateTauNet Ω 𝕜) : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) ε =
      (c : Ioc (0 : ℝ) 1 → 𝕜) ε • (f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) ε := rfl

end ModerateTauNetInstances

/-- The ideal $\mathcal{N}_\tau(\Omega)$ of negligible nets inside `ModerateTauNet Ω 𝕜`. -/
@[expose] def negligibleTauIdeal (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Ideal (ModerateTauNet Ω 𝕜) where
  carrier := {f | ∀ l : ℕ, ∃ q : ℕ, IsNegligibleNetENN fun ε ↦
    colombeauSeminorm (-(q : ℤ)) l
      ((f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) ε : SmoothMap Ω 𝕜)}
  zero_mem' l := ⟨0, by simpa only [ModerateTauNet.coe_zero, Pi.zero_apply,
    SlowGrowthSmooth.coe_zero, colombeauSeminorm_zero] using isNegligibleNetENN_zero⟩
  add_mem' {a b} ha hb l := by
    obtain ⟨q₁, h₁⟩ := ha l
    obtain ⟨q₂, h₂⟩ := hb l
    refine ⟨max q₁ q₂, ((h₁.mono fun ε ↦
        colombeauSeminorm_mono_q (Int.neg_le_neg (Int.ofNat_le.mpr (le_max_left q₁ q₂))) l _).add
      (h₂.mono fun ε ↦
        colombeauSeminorm_mono_q (Int.neg_le_neg (Int.ofNat_le.mpr (le_max_right q₁ q₂))) l
          _)).mono fun ε ↦ ?_⟩
    simpa only [ModerateTauNet.coe_add, Pi.add_apply, SlowGrowthSmooth.coe_add] using
      colombeauSeminorm_add_le (-((max q₁ q₂ : ℕ) : ℤ)) l
        (a.1 ε : SmoothMap Ω 𝕜) (b.1 ε : SmoothMap Ω 𝕜)
  smul_mem' c {x} hx l := by
    obtain ⟨q₁, hc⟩ := c.2 l
    obtain ⟨q₂, hx'⟩ := hx l
    refine ⟨q₁ + q₂, ((hc.const_mul (c := (2 : ℝ) ^ l) (by positivity)).mul_isNegligibleNetENN
      hx').mono fun ε ↦ ?_⟩
    have hmul := colombeauSeminorm_mul_le (-(q₁ : ℤ)) (-(q₂ : ℤ)) l
      (c.1 ε : SmoothMap Ω 𝕜) (x.1 ε : SmoothMap Ω 𝕜)
    rw [show -(q₁ : ℤ) + -(q₂ : ℤ) = -((q₁ + q₂ : ℕ) : ℤ) by omega] at hmul
    exact hmul.trans_eq (by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_assoc])

@[grind =]
lemma mem_negligibleTauIdeal_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f : ModerateTauNet Ω 𝕜} :
    f ∈ negligibleTauIdeal Ω 𝕜 ↔
      ∀ l : ℕ, ∃ q : ℕ, ∀ p : ℕ, ∃ C ≥ (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1,
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
          colombeauSeminorm (-(q : ℤ)) l
              ((f : Ioc (0 : ℝ) 1 → SlowGrowthSmooth Ω 𝕜) ε : SmoothMap Ω 𝕜) ≤
            ENNReal.ofReal (C * (ε : ℝ) ^ p) :=
  Iff.rfl

/-- The tempered Colombeau algebra $\mathcal{G}_\tau(\Omega) =
\mathcal{E}_\tau(\Omega) / \mathcal{N}_\tau(\Omega)$. -/
@[expose] def GenFunTau (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] : Type _ :=
  ModerateTauNet Ω 𝕜 ⧸ negligibleTauIdeal Ω 𝕜

section GenFunTauInstances

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Commutative ring structure on `GenFunTau Ω 𝕜`. -/
instance instCommRingGenFunTau : CommRing (GenFunTau Ω 𝕜) :=
  Ideal.Quotient.commRing (negligibleTauIdeal Ω 𝕜)

/-- `𝕜`-algebra structure on `GenFunTau Ω 𝕜`. -/
instance instAlgebraGenFunTau : Algebra 𝕜 (GenFunTau Ω 𝕜) :=
  Ideal.Quotient.algebra 𝕜 (I := negligibleTauIdeal Ω 𝕜)

/-- Canonical `Inhabited` witness `0` on `GenFunTau Ω 𝕜`. -/
instance instInhabitedGenFunTau : Inhabited (GenFunTau Ω 𝕜) := ⟨0⟩

lemma negligibleConst_le_comap_negligibleTauIdeal :
    negligibleConstIdeal 𝕜 ≤
      Ideal.comap (algebraMap (ModerateConst 𝕜) (ModerateTauNet Ω 𝕜))
        (negligibleTauIdeal Ω 𝕜) := by
  intro c hc l
  rw [mem_negligibleConstIdeal_iff] at hc
  refine ⟨0, (IsNegligibleNetENN.of_isNegligibleGrowth hc).mono fun ε ↦ ?_⟩
  change colombeauSeminorm (-(0 : ℤ)) l
    (SmoothMap.const ((c : Ioc (0 : ℝ) 1 → 𝕜) ε) : SmoothMap Ω 𝕜) ≤
      ENNReal.ofReal ‖(c : Ioc (0 : ℝ) 1 → 𝕜) ε‖
  rw [neg_zero]
  exact colombeauSeminorm_const_le l _

/-- `GenConst 𝕜`-algebra structure on `GenFunTau Ω 𝕜`. -/
instance instAlgebraGenConstGenFunTau : Algebra (GenConst 𝕜) (GenFunTau Ω 𝕜) :=
  Ideal.Quotient.algebraQuotientOfLEComap (R := ModerateConst 𝕜) (A := ModerateTauNet Ω 𝕜)
    (p := negligibleConstIdeal 𝕜) (P := negligibleTauIdeal Ω 𝕜)
    negligibleConst_le_comap_negligibleTauIdeal

/-- Quotient projection `ℰ_τ(Ω) → 𝒢_τ(Ω)`. -/
@[expose] def GenFunTau.mk (f : ModerateTauNet Ω 𝕜) : GenFunTau Ω 𝕜 :=
  Ideal.Quotient.mk (negligibleTauIdeal Ω 𝕜) f

/-- Scalar tower compatibility `𝕜 → GenConst 𝕜 → GenFunTau Ω 𝕜`. -/
instance instIsScalarTowerGenFunTau : IsScalarTower 𝕜 (GenConst 𝕜) (GenFunTau Ω 𝕜) where
  smul_assoc r c x := by
    refine c.induction_on fun a ↦ Quotient.inductionOn' x fun f ↦ ?_
    change (r • GenConst.mk a) • GenFunTau.mk f = r • (GenConst.mk a • GenFunTau.mk f)
    rw [← GenConst.mk_smul]
    change GenFunTau.mk ((r • a) • f) = r • GenFunTau.mk (a • f)
    rw [smul_assoc]
    rfl

lemma GenFunTau.mk_def (f : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk f = Ideal.Quotient.mk (negligibleTauIdeal Ω 𝕜) f := rfl

@[simp] lemma GenFunTau.mk_zero : GenFunTau.mk (0 : ModerateTauNet Ω 𝕜) = 0 := rfl
@[simp] lemma GenFunTau.mk_one : GenFunTau.mk (1 : ModerateTauNet Ω 𝕜) = 1 := rfl
@[simp] lemma GenFunTau.mk_add (a b : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk (a + b) = GenFunTau.mk a + GenFunTau.mk b := rfl
@[simp] lemma GenFunTau.mk_neg (a : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk (-a) = -GenFunTau.mk a := rfl
@[simp] lemma GenFunTau.mk_sub (a b : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk (a - b) = GenFunTau.mk a - GenFunTau.mk b := rfl
@[simp] lemma GenFunTau.mk_mul (a b : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk (a * b) = GenFunTau.mk a * GenFunTau.mk b := rfl
@[simp] lemma GenFunTau.mk_smul (r : 𝕜) (a : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk (r • a) = r • GenFunTau.mk a :=
  map_smul (Ideal.Quotient.mkₐ 𝕜 (negligibleTauIdeal Ω 𝕜)) r a
@[simp] lemma GenFunTau.mk_pow (a : ModerateTauNet Ω 𝕜) (n : ℕ) :
    GenFunTau.mk (a ^ n) = GenFunTau.mk a ^ n :=
  (Ideal.Quotient.mk (negligibleTauIdeal Ω 𝕜)).map_pow a n
@[simp] lemma GenFunTau.mk_smul_genConst (c : ModerateConst 𝕜) (a : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk (c • a) = GenConst.mk c • GenFunTau.mk a := rfl

@[simp, grind =]
lemma GenFunTau.mk_eq_zero_iff (a : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk a = 0 ↔ a ∈ negligibleTauIdeal Ω 𝕜 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma GenFunTau.mk_eq_iff (a b : ModerateTauNet Ω 𝕜) :
    GenFunTau.mk a = GenFunTau.mk b ↔ a - b ∈ negligibleTauIdeal Ω 𝕜 :=
  Ideal.Quotient.eq

lemma GenFunTau.mk_surjective : Function.Surjective (GenFunTau.mk (Ω := Ω) (𝕜 := 𝕜)) :=
  Ideal.Quotient.mk_surjective

@[elab_as_elim]
protected lemma GenFunTau.induction_on {motive : GenFunTau Ω 𝕜 → Prop} (x : GenFunTau Ω 𝕜)
    (h : ∀ f : ModerateTauNet Ω 𝕜, motive (GenFunTau.mk f)) : motive x :=
  Quotient.inductionOn' x h

end GenFunTauInstances

end TauColombeau

/-! ### 4. Canonical injective inclusion `𝒢_𝒮(Ω) ↪ 𝒢_τ(Ω)` -/

section RapidToTauInclusion

variable {d : ℕ}

private lemma rapidDecay_coe_eq_slowGrowth_coe {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (f : RapidDecaySmooth Ω 𝕜) :
    ((rapidDecayToSlowGrowth Ω 𝕜 f : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) =
      (f : SmoothMap Ω 𝕜) := rfl

lemma moderateRapid_to_tau_mem {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (f : ModerateRapidNet Ω 𝕜) :
    (fun ε ↦ rapidDecayToSlowGrowth Ω 𝕜 (f.1 ε)) ∈ moderateTauSubalgebra Ω 𝕜 := fun l ↦
  ⟨0, (f.2 0 l).mono fun ε ↦ by
    rw [rapidDecay_coe_eq_slowGrowth_coe, Nat.cast_zero, neg_zero]⟩

/-- Lift of `rapidDecayToSlowGrowth` to moderate nets. -/
@[expose] def moderateRapidToTauNet {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (f : ModerateRapidNet Ω 𝕜) : ModerateTauNet Ω 𝕜 :=
  ModerateTauNet.mk (fun ε ↦ rapidDecayToSlowGrowth Ω 𝕜 (f.1 ε)) (moderateRapid_to_tau_mem f)

lemma moderateRapidToTauNet_mem_negligibleTau_of_mem
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f : ModerateRapidNet Ω 𝕜} (hf : f ∈ negligibleRapidSet Ω 𝕜) :
    moderateRapidToTauNet f ∈ negligibleTauIdeal Ω 𝕜 := fun l ↦
  ⟨0, (hf 0 l).mono fun ε ↦ by
    change colombeauSeminorm (-(0 : ℤ)) l
        ((rapidDecayToSlowGrowth Ω 𝕜 (f.1 ε) : SlowGrowthSmooth Ω 𝕜) : SmoothMap Ω 𝕜) ≤
      colombeauSeminorm ((0 : ℕ) : ℤ) l (f.1 ε : SmoothMap Ω 𝕜)
    rw [rapidDecay_coe_eq_slowGrowth_coe, Nat.cast_zero, neg_zero]⟩

lemma genFunRapidToTau_well_defined {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (a b : ModerateRapidNet Ω 𝕜)
    (hab : (negligibleRapidRingCon Ω 𝕜).toSetoid.r a b) :
    GenFunTau.mk (moderateRapidToTauNet a) = GenFunTau.mk (moderateRapidToTauNet b) :=
  (GenFunTau.mk_eq_iff _ _).mpr <| by
    change moderateRapidToTauNet (a - b) ∈ negligibleTauIdeal Ω 𝕜
    exact moderateRapidToTauNet_mem_negligibleTau_of_mem hab

/-- Canonical non-unital `𝕜`-algebra inclusion `GenFunRapid Ω 𝕜 →ₙₐ[𝕜] GenFunTau Ω 𝕜`. -/
@[expose] def genFunRapidToTau (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    GenFunRapid Ω 𝕜 →ₙₐ[𝕜] GenFunTau Ω 𝕜 where
  toFun := Quotient.lift (fun f ↦ GenFunTau.mk (moderateRapidToTauNet f))
    genFunRapidToTau_well_defined
  map_zero' := rfl
  map_add' x y := Quotient.inductionOn₂' x y fun _ _ ↦ rfl
  map_mul' x y := Quotient.inductionOn₂' x y fun _ _ ↦ rfl
  map_smul' r x := Quotient.inductionOn' x fun a ↦ by
    change GenFunTau.mk (moderateRapidToTauNet (r • a)) =
      r • GenFunTau.mk (moderateRapidToTauNet a)
    rw [← GenFunTau.mk_smul]
    rfl

@[simp]
lemma genFunRapidToTau_mk {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (f : ModerateRapidNet Ω 𝕜) :
    genFunRapidToTau Ω 𝕜 (GenFunRapid.mk f) =
      GenFunTau.mk (ModerateTauNet.mk (fun ε ↦ rapidDecayToSlowGrowth Ω 𝕜 (f.1 ε))
        (moderateRapid_to_tau_mem f)) := rfl

lemma genFunRapidToTau_smul_genConst {Ω : Opens (EuclideanSpace ℝ (Fin d))} {𝕜 : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] (c : GenConst 𝕜) (x : GenFunRapid Ω 𝕜) :
    genFunRapidToTau Ω 𝕜 (c • x) = c • genFunRapidToTau Ω 𝕜 x := by
  refine c.induction_on fun a ↦ x.induction_on fun f ↦ ?_
  rw [← GenFunRapid.mk_smul_genConst, genFunRapidToTau_mk, genFunRapidToTau_mk,
    ← GenFunTau.mk_smul_genConst]
  rfl

/-- The canonical algebra inclusion `genFunRapidToTau` from `GenFunRapid Ω 𝕜` into
`GenFunTau Ω 𝕜` is injective, proved by geometric-mean interpolation between `-q₀` and
`2 * q + q₀`. -/
theorem genFunRapidToTau_injective (Ω : Opens (EuclideanSpace ℝ (Fin d))) (𝕜 : Type*)
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    Function.Injective (genFunRapidToTau Ω 𝕜) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine x.induction_on (fun f hf ↦ ?_) hx
  rw [genFunRapidToTau_mk, GenFunTau.mk_eq_zero_iff, mem_negligibleTauIdeal_iff] at hf
  rw [GenFunRapid.mk_eq_zero_iff, mem_negligibleRapidSet_iff]
  intro q l p
  obtain ⟨q₀, hneg⟩ := hf l
  obtain ⟨n, C₂, hC₂, η₂, hη₂, hbd₂⟩ := f.2 (2 * q + q₀) l
  obtain ⟨C₁, hC₁, η₁, hη₁, hbd₁⟩ := hneg (2 * p + n)
  refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_nonneg _, min η₁ η₂, min_mem_Ioc_aux hη₁ hη₂,
    fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ (ε : ℝ) := ε.2.1.le
  refine (colombeauSeminorm_le_iff (q : ℤ) l (f.1 ε : SmoothMap Ω 𝕜) (by positivity)).mpr
    fun x α hα ↦ ?_
  have hbd₁' := hbd₁ ε (hε.trans (min_le_left _ _))
  have hbd₂' := hbd₂ ε (hε.trans (min_le_right _ _))
  dsimp only at hbd₁' hbd₂'
  have h1 : (1 + ‖x.1‖) ^ (-(q₀ : ℤ)) *
      ‖euclidPartialDeriv α (f.1 ε : SmoothMap Ω 𝕜).extend x.1‖ ≤ C₁ * (ε : ℝ) ^ (2 * p + n) :=
    (colombeauSeminorm_le_iff (-(q₀ : ℤ)) l (f.1 ε : SmoothMap Ω 𝕜)
      (mul_nonneg hC₁ (pow_nonneg hε0 _))).mp hbd₁' x α hα
  have h2 : (1 + ‖x.1‖) ^ ((2 * q + q₀ : ℕ) : ℤ) *
      ‖euclidPartialDeriv α (f.1 ε : SmoothMap Ω 𝕜).extend x.1‖ ≤ C₂ * (ε : ℝ)⁻¹ ^ n :=
    (colombeauSeminorm_le_iff ((2 * q + q₀ : ℕ) : ℤ) l (f.1 ε : SmoothMap Ω 𝕜)
      (mul_nonneg hC₂ (pow_nonneg (inv_nonneg.mpr hε0) _))).mp hbd₂' x α hα
  have hw_pos : (0 : ℝ) < 1 + ‖x.1‖ := by positivity
  have hw_sq : ((1 + ‖x.1‖) ^ (q : ℤ)) ^ 2 =
      (1 + ‖x.1‖) ^ (-(q₀ : ℤ)) * (1 + ‖x.1‖) ^ ((2 * q + q₀ : ℕ) : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hw_pos.ne']
    congr 1; omega
  have hpow_eps : (ε : ℝ) ^ (2 * p + n) * (ε : ℝ)⁻¹ ^ n = ((ε : ℝ) ^ p) ^ 2 := by
    rw [pow_add, inv_pow, ← pow_mul, mul_comm 2 p, pow_mul]; field_simp [ε.2.1.ne']
  have hsq : ((1 + ‖x.1‖) ^ (q : ℤ) *
      ‖euclidPartialDeriv α (f.1 ε : SmoothMap Ω 𝕜).extend x.1‖) ^ 2 ≤
      (Real.sqrt (C₁ * C₂) * (ε : ℝ) ^ p) ^ 2 := by
    calc ((1 + ‖x.1‖) ^ (q : ℤ) *
          ‖euclidPartialDeriv α (f.1 ε : SmoothMap Ω 𝕜).extend x.1‖) ^ 2
        = ((1 + ‖x.1‖) ^ (-(q₀ : ℤ)) *
            ‖euclidPartialDeriv α (f.1 ε : SmoothMap Ω 𝕜).extend x.1‖) *
          ((1 + ‖x.1‖) ^ ((2 * q + q₀ : ℕ) : ℤ) *
            ‖euclidPartialDeriv α (f.1 ε : SmoothMap Ω 𝕜).extend x.1‖) := by
          rw [mul_pow, hw_sq]; ring
      _ ≤ (C₁ * (ε : ℝ) ^ (2 * p + n)) * (C₂ * (ε : ℝ)⁻¹ ^ n) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (C₁ * C₂) * ((ε : ℝ) ^ (2 * p + n) * (ε : ℝ)⁻¹ ^ n) := by ring
      _ = (C₁ * C₂) * ((ε : ℝ) ^ p) ^ 2 := by rw [hpow_eps]
      _ = (Real.sqrt (C₁ * C₂) * (ε : ℝ) ^ p) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₁ hC₂)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end RapidToTauInclusion

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

private lemma not_one_le_ofReal_mul_Ioc {C η : ℝ} (hC : 0 ≤ C) (hη : η ∈ Ioc (0 : ℝ) 1)
    (h : ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * (ε : ℝ) ^ 1)) :
    False := by
  have hden : 0 < 2 * (C + 1) := by positivity
  set ε₀ : ℝ := min η (1 / (2 * (C + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min hη.1 (div_pos one_pos hden)
  have hε₀_le : ε₀ ≤ η := min_le_left _ _
  have hle := h ⟨ε₀, ⟨hε₀_pos, hε₀_le.trans hη.2⟩⟩ hε₀_le
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity), pow_one] at hle
  have hmul : C * ε₀ ≤ 1 / 2 := calc
    C * ε₀ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
      mul_le_mul (by linarith) (min_le_right _ _) hε₀_pos.le (by positivity)
    _ = 1 / 2 := by field_simp
  linarith

/-- The unit complex Gaussian `x ↦ exp (-‖x‖²)` on `EuclideanSpace ℝ (Fin d)` belongs to
`rapidDecaySubalgebra ⊤ ℂ`. -/
theorem gaussian_mem_rapidDecaySubalgebra (d : ℕ) :
    SmoothMap.ofContDiff
        (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
        (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d)) (b := (1 : ℂ))
          (one_pos : (0 : ℝ) < (1 : ℂ).re))
        (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d)) (b := (1 : ℂ))
          (one_pos : (0 : ℝ) < (1 : ℂ).re)).smooth' ∈
      rapidDecaySubalgebra (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
  ((rapidDecaySmoothTopEquivSchwartz d ℂ).symm
    (SchwartzMap.gaussian (b := (1 : ℂ)) (one_pos : (0 : ℝ) < (1 : ℂ).re))).2

/-- `RapidDecaySmooth ⊤ ℂ` is nontrivial for every dimension `d : ℕ`. -/
instance instNontrivialRapidDecaySmoothTop (d : ℕ) :
    Nontrivial (RapidDecaySmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) := by
  let g := RapidDecaySmooth.mk _ (gaussian_mem_rapidDecaySubalgebra d)
  refine ⟨g, 0, fun h ↦ ?_⟩
  have h0 := DFunLike.congr_fun h ⟨0, Set.mem_univ 0⟩
  change (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ⟨0, Set.mem_univ 0⟩ =
    ((0 : RapidDecaySmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
      SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ⟨0, Set.mem_univ 0⟩ at h0
  simp only [g, RapidDecaySmooth.coe_mk, SmoothMap.ofContDiff_apply, SchwartzMap.gaussian_apply,
    norm_zero, RapidDecaySmooth.coe_zero, zero_apply] at h0
  norm_num at h0

/-- The rapidly decreasing Colombeau algebra `GenFunRapid ⊤ ℂ` is nontrivial for every `d : ℕ`. -/
theorem nontrivial_genFunRapid_top (d : ℕ) :
    Nontrivial (GenFunRapid (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) := by
  let g : RapidDecaySmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
    RapidDecaySmooth.mk _ (gaussian_mem_rapidDecaySubalgebra d)
  let gNet : ModerateRapidNet (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
    ModerateRapidNet.mk (fun _ ↦ g) fun q l ↦
      ⟨0, (colombeauSeminorm (q : ℤ) l
          (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ)).toReal,
        ENNReal.toReal_nonneg, 1, ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by
          dsimp only; rw [pow_zero, mul_one, ENNReal.ofReal_toReal (g.seminorm_lt_top q l).ne]⟩
  refine ⟨GenFunRapid.mk gNet, 0, fun h ↦ ?_⟩
  rw [GenFunRapid.mk_eq_zero_iff, mem_negligibleRapidSet_iff] at h
  obtain ⟨C, hC, η, hη, hbd⟩ := h 0 0 1
  refine not_one_le_ofReal_mul_Ioc hC hη fun ε hε ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ colombeauSeminorm (0 : ℤ) 0
      (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) := by
    have hpt := colombeauSeminorm_apply_le (0 : ℤ) (l := 0)
      (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ)
      ⟨0, Set.mem_univ 0⟩ (α := (0 : MultiIndex d)) (by simp)
    have hext : (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ).extend =
        fun x ↦ Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2) := by
      ext y; rw [SmoothMap.extend_apply_of_mem _ (Set.mem_univ y)]; simp [g]
    rw [hext, euclidPartialDeriv_zero, norm_zero, add_zero, zpow_zero, one_mul] at hpt
    simpa [ENNReal.ofReal_one] using hpt
  exact h1.trans (hbd ε hε)

/-- In `SlowGrowthSmooth ⊤ ℂ`, the unit `1` is nonzero for every dimension `d : ℕ`. -/
theorem one_ne_zero_slowGrowthSmooth_top (d : ℕ) :
    (1 : SlowGrowthSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ≠ 0 := fun h ↦ by
  have h0 := DFunLike.congr_fun h ⟨0, Set.mem_univ 0⟩
  change ((1 : SlowGrowthSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
      SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ⟨0, Set.mem_univ 0⟩ =
    ((0 : SlowGrowthSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
      SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ⟨0, Set.mem_univ 0⟩ at h0
  simp only [SlowGrowthSmooth.coe_one, SlowGrowthSmooth.coe_zero, one_apply, zero_apply] at h0
  exact one_ne_zero h0

/-- In `ModerateTauNet ⊤ ℂ`, the unit `1` is not negligible for any dimension `d : ℕ`. -/
theorem one_not_mem_negligibleTauIdeal_top (d : ℕ) :
    (1 : ModerateTauNet (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ∉
      negligibleTauIdeal (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ := by
  intro h; rw [mem_negligibleTauIdeal_iff] at h
  obtain ⟨q, hq⟩ := h 0; obtain ⟨C, hC, η, hη, hbd⟩ := hq 1
  refine not_one_le_ofReal_mul_Ioc hC hη fun ε hε ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ colombeauSeminorm (-(q : ℤ)) 0
      ((1 : SlowGrowthSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
        SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) := by
    have hpt := colombeauSeminorm_apply_le (-(q : ℤ)) (l := 0)
      ((1 : SlowGrowthSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
        SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ)
      ⟨0, Set.mem_univ 0⟩ (α := (0 : MultiIndex d)) (by simp)
    have hext : ((1 : SlowGrowthSmooth (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
        SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ).extend = fun _ ↦ (1 : ℂ) := by
      ext y; rw [SmoothMap.extend_apply_of_mem _ (Set.mem_univ y)]; rfl
    rwa [hext, euclidPartialDeriv_zero, norm_zero, add_zero, one_zpow, one_mul,
      norm_one, ENNReal.ofReal_one] at hpt
  exact h1.trans (hbd ε hε)

/-- The tempered Colombeau algebra `GenFunTau ⊤ ℂ` is nontrivial for every dimension `d : ℕ`. -/
theorem nontrivial_genFunTau_top (d : ℕ) :
    Nontrivial (GenFunTau (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :=
  Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.ne_top_iff_one _).mpr (one_not_mem_negligibleTauIdeal_top d))

/-- In positive dimension `1 ≤ d`, the constant map `1` does not belong to
`rapidDecaySubalgebra ⊤ ℂ`. -/
theorem one_not_mem_rapidDecaySubalgebra_top {d : ℕ} (hd : 1 ≤ d) :
    (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) ∉
      rapidDecaySubalgebra (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ := by
  intro h; have hlt := h 1 0
  have htop : colombeauSeminorm (1 : ℤ) 0
      (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) = ⊤ :=
    colombeauSeminorm_const_top_pos_eq_top hd (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [Nat.cast_one, htop] at hlt; exact lt_irrefl ⊤ hlt

end Witnesses

end PaperLib.Colombeau
