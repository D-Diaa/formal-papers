module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.ModelFunction

import Mathlib.Topology.UniformSpace.Dini
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Zhang Continuous Semipositive Metrics, Local Semipositivity, and Dini Convergence

Defines Zhang continuous semipositive metrics `IsContinuousSemipositive` (uniform limits of
semipositive `ℚ`-model metrics), locally globally continuous semipositive metrics
`IsLocallyGloballySemipositive` on proper `K`-schemes, and genuine local continuous semipositivity
`IsLocalContinuousSemipositive` via local uniform approximation by pullbacks of continuous
semipositive metrics along open immersions into proper `K`-schemes. Also proves Dini
monotone-limit convergence, closure under isomorphisms, tensor powers, constant twists, and open
immersions, and verifies concrete examples on `Spec K` and `𝔸¹_K`.

## Main declarations

- `PaperLib.AlgebraicGeometry.IsContinuousSemipositive`, `isContinuousSemipositive_iff`: Zhang
  continuous semipositive metrics.
- `PaperLib.AlgebraicGeometry.IsLocallyGloballySemipositive`, `isLocallyGloballySemipositive_iff`:
  local agreement with globally continuous semipositive metrics on proper `K`-schemes.
- `PaperLib.AlgebraicGeometry.IsLocalContinuousSemipositive`, `isLocalContinuousSemipositive_iff`:
  local continuous semipositivity on arbitrary `K`-schemes.
- `PaperLib.AlgebraicGeometry.isContinuousSemipositive_of_antitone_tendsto`: Dini convergence for
  antitone sequences of continuous semipositive metrics.
- `PaperLib.AlgebraicGeometry.IsContinuousSemipositive.pow`,
  `PaperLib.AlgebraicGeometry.IsContinuousSemipositive.twist_const`,
  `PaperLib.AlgebraicGeometry.IsContinuousSemipositive.exists_isProperFlatModelOver`,
  `PaperLib.AlgebraicGeometry.IsLocalContinuousSemipositive.ofIso`,
  `PaperLib.AlgebraicGeometry.IsLocalContinuousSemipositive.pow`,
  `PaperLib.AlgebraicGeometry.IsLocalContinuousSemipositive.pullback_of_isOpenImmersion`:
  closure properties and proper-model necessity.
- `PaperLib.AlgebraicGeometry.isContinuousSemipositive_spec_self`,
  `PaperLib.AlgebraicGeometry.isLocalContinuousSemipositive_spec_self`,
  `PaperLib.AlgebraicGeometry.isLocalContinuousSemipositive_trivialMetric_affineLine`:
  constructions on `Spec K` and the affine line `𝔸¹_K`.
-/

public section

universe u

open _root_.AlgebraicGeometry
open CategoryTheory Filter MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped Topology

namespace PaperLib.AlgebraicGeometry

/-! ### Part 1: Continuous and Local Semipositive Metrics -/

section ContinuousSemipositive

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- A continuous metric `m` on `L` is **(Zhang) continuous semipositive** if it is a uniform limit
of semipositive `ℚ`-model metrics on `L`, i.e., for every `ε > 0` there exists a semipositive model
metric `m₀` on `L` with `m₀.metricDist m < ε`. -/
@[expose]
def IsContinuousSemipositive {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ContinuousMetric K L,
    IsSemipositiveModelMetric K m₀ ∧ m₀.metricDist m < ε

/-- Characterization of `IsContinuousSemipositive` as uniform approximability by semipositive
model metrics. -/
@[grind =]
theorem isContinuousSemipositive_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsContinuousSemipositive K m ↔
      ∀ ε : ℝ, 0 < ε → ∃ m₀ : ContinuousMetric K L,
        IsSemipositiveModelMetric K m₀ ∧ m₀.metricDist m < ε := by rfl

/-- On a proper `K`-scheme `X`, a continuous metric `m` on `L` is **locally globally
semipositive** if `X` is proper over `Spec K` and every point `p ∈ X^{\mathrm{an}}` admits an open
neighborhood `V` on which `m` agrees with a globally continuous semipositive metric on `(X, L)`. -/
@[expose]
def IsLocallyGloballySemipositive {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) : Prop :=
  IsProper (X ↘ Spec (.of K)) ∧
    ∀ p : X.BerkovichAnalytification K,
      ∃ (V : Set (X.BerkovichAnalytification K)) (mp : ContinuousMetric K L),
        IsOpen V ∧ p ∈ V ∧ IsContinuousSemipositive K mp ∧ ∀ q ∈ V, m.relPotential mp q = 0

/-- Characterization of `IsLocallyGloballySemipositive` as properness of `X` together with local
agreement with globally continuous semipositive metrics on `(X, L)`. -/
@[grind =]
theorem isLocallyGloballySemipositive_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsLocallyGloballySemipositive K m ↔
      IsProper (X ↘ Spec (.of K)) ∧
        ∀ p : X.BerkovichAnalytification K,
          ∃ (V : Set (X.BerkovichAnalytification K)) (mp : ContinuousMetric K L),
            IsOpen V ∧ p ∈ V ∧ IsContinuousSemipositive K mp ∧
              ∀ q ∈ V, m.relPotential mp q = 0 := by rfl

/-- A continuous metric `m` on an invertible sheaf `L` over a `K`-scheme `X` is **locally
continuous semipositive** if every point `p ∈ X^{\mathrm{an}}` admits a Zariski open neighborhood
`U ⊆ X` and a Berkovich open neighborhood `V ⊆ U^{\mathrm{an}}` of `p` on which `m|_U` is
uniformly approximable by pullbacks of continuous semipositive metrics along open immersions from
`U` into proper `K`-schemes. -/
@[expose]
def IsLocalContinuousSemipositive {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) : Prop :=
  ∀ p : X.BerkovichAnalytification K,
    ∃ (U : X.Opens) (V : Set (X.BerkovichAnalytification K)),
      IsOpen V ∧ p ∈ V ∧ (∀ q ∈ V, q.point ∈ U) ∧
      ∀ ε : ℝ, 0 < ε →
        let _ : U.toScheme.Over (Spec (.of K)) := ⟨U.ι ≫ (X ↘ Spec (.of K))⟩
        have _ : U.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
        ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (_ : IsProper (Y ↘ Spec (.of K)))
          (ι : U.toScheme ⟶ Y) (_ : IsOpenImmersion ι) (_ : ι.IsOver (Spec (.of K)))
          (LY : InvertibleSheaf Y)
          (e : (InvertibleSheaf.pullback ι).obj LY ≅ (InvertibleSheaf.pullback U.ι).obj L)
          (mp : ContinuousMetric K LY),
          IsContinuousSemipositive K mp ∧
          ∀ q : U.toScheme.BerkovichAnalytification K, U.ι.berkovichMap K q ∈ V →
            |(m.pullback U.ι).relPotential ((mp.pullback ι).ofIso e) q| < ε

/-- Characterization of `IsLocalContinuousSemipositive` via local uniform approximation by
pullbacks of continuous semipositive metrics along open immersions into proper `K`-schemes. -/
@[grind =]
theorem isLocalContinuousSemipositive_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    IsLocalContinuousSemipositive K m ↔
      ∀ p : X.BerkovichAnalytification K,
        ∃ (U : X.Opens) (V : Set (X.BerkovichAnalytification K)),
          IsOpen V ∧ p ∈ V ∧ (∀ q ∈ V, q.point ∈ U) ∧
          ∀ ε : ℝ, 0 < ε →
            let _ : U.toScheme.Over (Spec (.of K)) := ⟨U.ι ≫ (X ↘ Spec (.of K))⟩
            have _ : U.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
            ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (_ : IsProper (Y ↘ Spec (.of K)))
              (ι : U.toScheme ⟶ Y) (_ : IsOpenImmersion ι) (_ : ι.IsOver (Spec (.of K)))
              (LY : InvertibleSheaf Y)
              (e : (InvertibleSheaf.pullback ι).obj LY ≅ (InvertibleSheaf.pullback U.ι).obj L)
              (mp : ContinuousMetric K LY),
              IsContinuousSemipositive K mp ∧
              ∀ q : U.toScheme.BerkovichAnalytification K, U.ι.berkovichMap K q ∈ V →
                |(m.pullback U.ι).relPotential ((mp.pullback ι).ofIso e) q| < ε := by rfl

variable {K}

/-- Every semipositive model metric is continuous semipositive. -/
theorem IsSemipositiveModelMetric.isContinuousSemipositive {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsSemipositiveModelMetric K m) : IsContinuousSemipositive K m := fun ε hε ↦
  ⟨m, hm, by rw [ContinuousMetric.metricDist_self]; exact hε⟩

/-- Any continuous semipositive metric on a `K`-scheme `X` induces a proper flat model of `X`
over `Spec K°`. -/
theorem IsContinuousSemipositive.exists_isProperFlatModelOver {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsContinuousSemipositive K m) :
    ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
      (j : X ⟶ 𝒳), IsProperFlatModelOver K X 𝒳 j := by
  obtain ⟨m₀, hm₀, _⟩ := hm 1 zero_lt_one
  obtain ⟨k, _, halg⟩ := (isSemipositiveModelMetric_iff K m₀).mp hm₀
  obtain ⟨𝒳, hOver, j, h𝒳, _⟩ := (isAlgebraicSemipositiveModelMetric_iff K (m₀.pow k)).mp halg
  exact ⟨𝒳, hOver, j, h𝒳⟩

/-- Every globally continuous semipositive metric is locally globally semipositive. -/
theorem IsContinuousSemipositive.isLocallyGloballySemipositive {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (hm : IsContinuousSemipositive K m) :
    IsLocallyGloballySemipositive K m := by
  obtain ⟨𝒳, _, j, h𝒳⟩ := hm.exists_isProperFlatModelOver
  exact ⟨h𝒳.isProper_over, fun _ ↦
    ⟨Set.univ, m, isOpen_univ, trivial, hm, fun _ _ ↦ by
      rw [ContinuousMetric.relPotential_self]; rfl⟩⟩

/-- Every locally globally semipositive metric is locally continuous semipositive. -/
theorem IsLocallyGloballySemipositive.isLocalContinuousSemipositive {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (hm : IsLocallyGloballySemipositive K m) :
    IsLocalContinuousSemipositive K m := by
  intro p
  obtain ⟨V, mp, hopen, hpV, hmp, heq⟩ := hm.2 p
  refine ⟨⊤, V, hopen, hpV, fun _ _ ↦ trivial, fun ε hε ↦ ?_⟩
  let _ : (⊤ : X.Opens).toScheme.Over (Spec (.of K)) := ⟨(⊤ : X.Opens).ι ≫ (X ↘ Spec (.of K))⟩
  have _ : (⊤ : X.Opens).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  refine ⟨X, inferInstance, hm.1, (⊤ : X.Opens).ι, inferInstance, inferInstance, L,
    Iso.refl _, mp, hmp, fun q hq ↦ ?_⟩
  rw [ContinuousMetric.ofIso_refl, ContinuousMetric.relPotential_pullback,
    ContinuousMap.comp_apply, heq _ hq, abs_zero]
  exact hε

/-- Every globally continuous semipositive metric is locally continuous semipositive. -/
theorem IsContinuousSemipositive.isLocalContinuousSemipositive {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsContinuousSemipositive K m) : IsLocalContinuousSemipositive K m :=
  hm.isLocallyGloballySemipositive.isLocalContinuousSemipositive

/-- Continuous semipositivity is preserved under transport along an isomorphism of invertible
sheaves. -/
theorem IsContinuousSemipositive.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} {m : ContinuousMetric K L₁}
    (hm : IsContinuousSemipositive K m) (e : L₁ ≅ L₂) :
    IsContinuousSemipositive K (m.ofIso e) := fun ε hε ↦ by
  obtain ⟨m₀, hm₀, hlt⟩ := hm ε hε
  exact ⟨m₀.ofIso e, hm₀.ofIso e, by rwa [ContinuousMetric.ofIso_metricDist]⟩

/-- Uniform limits of continuous semipositive metrics on a compact Berkovich space remain
continuous semipositive. -/
theorem IsContinuousSemipositive.of_tendsto_metricDist {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} {ms : ℕ → ContinuousMetric K L} {m : ContinuousMetric K L}
    (hsp : ∀ j, IsContinuousSemipositive K (ms j))
    (htend : Tendsto (fun j ↦ (ms j).metricDist m) atTop (𝓝 0)) :
    IsContinuousSemipositive K m := fun ε hε ↦ by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp htend (ε / 2) hhalf)
  have hj0 : (ms j).metricDist m < ε / 2 := by
    have h := hj j le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousMetric.metricDist_nonneg _ _)] at h
    exact h
  obtain ⟨m₀, hm₀, hm₀_lt⟩ := hsp j (ε / 2) hhalf
  refine ⟨m₀, hm₀, (ContinuousMetric.metricDist_triangle m₀ (ms j) m).trans_lt ?_⟩
  linarith

/-- On a compact Berkovich space, a continuous metric is continuous semipositive iff it is the
uniform limit of a sequence of semipositive model metrics. -/
theorem isContinuousSemipositive_iff_exists_tendsto_metricDist {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} :
    IsContinuousSemipositive K m ↔
      ∃ ms : ℕ → ContinuousMetric K L,
        (∀ j, IsSemipositiveModelMetric K (ms j)) ∧
        Tendsto (fun j ↦ (ms j).metricDist m) atTop (𝓝 0) := by
  refine ⟨fun hm ↦ ?_, fun ⟨ms, hsp, htend⟩ ↦
    IsContinuousSemipositive.of_tendsto_metricDist
      (fun j ↦ IsSemipositiveModelMetric.isContinuousSemipositive (hsp j)) htend⟩
  have hchoose : ∀ j : ℕ, ∃ m₀ : ContinuousMetric K L,
      IsSemipositiveModelMetric K m₀ ∧ m₀.metricDist m < ((j : ℝ) + 1)⁻¹ :=
    fun j ↦ hm _ (inv_pos.mpr (by positivity))
  choose ms hsp hlt using hchoose
  refine ⟨ms, hsp, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousMetric.metricDist_nonneg _ _)]
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 : ((j : ℝ) + 1)⁻¹ < ε := by
    rw [inv_lt_comm₀ hj_pos hε]
    have hjN : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  exact (hlt j).trans h1

omit [IsUltrametricDist K] in
private lemma metricDist_eq_norm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    (m₁ m₂ : ContinuousMetric K L) :
    m₁.metricDist m₂ = ‖m₁.relPotential m₂‖ := by
  refine le_antisymm (Real.iSup_le (fun p ↦ ?_) (norm_nonneg _))
    ((ContinuousMap.norm_le _ (ContinuousMetric.metricDist_nonneg m₁ m₂)).mpr fun p ↦ ?_)
  · simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (m₁.relPotential m₂) p
  · simpa only [Real.norm_eq_abs] using ContinuousMetric.abs_relPotential_le_metricDist m₁ m₂ p

/-- **Dini's Theorem for Continuous Semipositive Metrics**: on compact `X^{\mathrm{an}}`, if a
sequence of continuous semipositive metrics `ms j` has antitone relative potentials
`m.relPotential (ms j)` converging pointwise to `0`, then `ms j → m` uniformly and `m` is
continuous semipositive. -/
theorem isContinuousSemipositive_of_antitone_tendsto {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} {ms : ℕ → ContinuousMetric K L} {m : ContinuousMetric K L}
    (hsp : ∀ j, IsContinuousSemipositive K (ms j))
    (hanti : Antitone (fun j ↦ m.relPotential (ms j)))
    (hpt : ∀ p : X.BerkovichAnalytification K,
      Tendsto (fun j ↦ m.relPotential (ms j) p) atTop (𝓝 0)) :
    IsContinuousSemipositive K m := by
  have hdini : Tendsto (fun j ↦ m.relPotential (ms j)) atTop
      (𝓝 (0 : C(X.BerkovichAnalytification K, ℝ))) :=
    ContinuousMap.tendsto_of_antitone_of_pointwise hanti hpt
  have hdist : Tendsto (fun j ↦ (ms j).metricDist m) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun j ↦ ‖m.relPotential (ms j)‖) atTop (𝓝 0) := by
      simpa using hdini.norm
    refine hnorm.congr fun j ↦ ?_
    rw [ContinuousMetric.metricDist_symm, metricDist_eq_norm]
  exact IsContinuousSemipositive.of_tendsto_metricDist hsp hdist

/-- Positive tensor powers of a continuous semipositive metric remain continuous semipositive. -/
theorem IsContinuousSemipositive.pow {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsContinuousSemipositive K m) {k : ℕ} (hk : 0 < k) :
    IsContinuousSemipositive K (m.pow k) := fun ε hε ↦ by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨m₀, hm₀, hlt⟩ := hm (ε / k) (div_pos hε hk_pos)
  refine ⟨m₀.pow k, (isSemipositiveModelMetric_pow_iff m₀ hk).mpr hm₀, ?_⟩
  have hscale : (m₀.pow k).metricDist (m.pow k) = (k : ℝ) * m₀.metricDist m := by
    rw [ContinuousMetric.metricDist_def, ContinuousMetric.relPotential_pow,
      ContinuousMetric.metricDist_def, Real.mul_iSup_of_nonneg (Nat.cast_nonneg k)]
    refine congrArg iSup (funext fun p ↦ ?_)
    simp only [nsmul_eq_mul, ContinuousMap.coe_mul, ContinuousMap.coe_natCast, Pi.mul_apply,
      Pi.natCast_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  rw [hscale]
  exact (mul_lt_mul_of_pos_left hlt hk_pos).trans_eq (mul_div_cancel₀ ε hk_pos.ne')

private lemma exists_trivialization_nv {X : Scheme.{u}} (M : InvertibleSheaf X) (x : X) :
    ∃ (V : X.Opens) (s : Γ(M.obj, V)), x ∈ V ∧ V ≤ M.obj.nonvanishingLocus s := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  exact ⟨V, Scheme.Modules.trivializationGenerator M.obj t, hxV,
    by rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]⟩

omit [IsUltrametricDist K] in
private lemma pullback_ofIso_left {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂)
    (m : ContinuousMetric K L₁) :
    (m.ofIso e).pullback φ = (m.pullback φ).ofIso ((InvertibleSheaf.pullback φ).mapIso e) := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V, s, hpV, hs⟩ := exists_trivialization_nv L₁ (φ p.point)
  let eMod : L₁.obj ≅ L₂.obj :=
    ⟨e.hom.hom, e.inv.hom, congrArg (fun t ↦ t.hom) e.hom_inv_id,
      congrArg (fun t ↦ t.hom) e.inv_hom_id⟩
  let s₂ : Γ(L₂.obj, V) := e.hom.hom.app V s
  have hs₂ : V ≤ L₂.obj.nonvanishingLocus s₂ := by
    intro y hy
    have hmod := Scheme.Modules.nonvanishingLocus_hom_app eMod s
    change y ∈ L₂.obj.nonvanishingLocus (eMod.hom.app V s)
    rw [hmod]
    exact hs hy
  let s₂_pb : Γ(((InvertibleSheaf.pullback φ).obj L₂).obj, φ ⁻¹ᵁ V) :=
    φ.pullbackSections L₂.obj V s₂
  have hpb_nv : p.point ∈ ((InvertibleSheaf.pullback φ).obj L₂).obj.nonvanishingLocus s₂_pb := by
    have hnorm_pos : 0 < ((m.ofIso e).pullback φ).norm (φ ⁻¹ᵁ V) s₂_pb p := by
      rw [ContinuousMetric.pullback_norm_pullbackSections φ (m.ofIso e) s₂ hs₂ hpV,
        ContinuousMetric.ofIso_norm]
      have hinv : e.inv.hom.app V s₂ = s :=
        ModelMetric.app_hom_inv_self
          ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e) V s
      rw [hinv]
      exact m.norm_pos_of_mem_nonvanishingLocus V s (φ.berkovichMap K p) (hs hpV)
    exact ((m.ofIso e).pullback φ).norm_pos_iff.mp hnorm_pos
  refine ⟨φ ⁻¹ᵁ V, s₂_pb, hpb_nv, ?_⟩
  rw [ContinuousMetric.pullback_norm_pullbackSections φ (m.ofIso e) s₂ hs₂ hpV,
    ContinuousMetric.ofIso_norm, ContinuousMetric.ofIso_norm]
  have hinv_V : e.inv.hom.app V s₂ = s :=
    ModelMetric.app_hom_inv_self
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e) V s
  have hnat : ((InvertibleSheaf.pullback φ).mapIso e).inv.hom.app (φ ⁻¹ᵁ V) s₂_pb =
      φ.pullbackSections L₁.obj V s := by
    change ((Scheme.Modules.pullback φ).map e.inv.hom).app (φ ⁻¹ᵁ V)
        (φ.pullbackSections L₂.obj V s₂) = _
    rw [Scheme.Hom.pullbackSections_naturality, hinv_V]
  rw [hinv_V, hnat, ContinuousMetric.pullback_norm_pullbackSections φ m s hs hpV]

omit [IsUltrametricDist K] in
private lemma exists_localFramePair_le {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) (x : X) :
    ∃ (W : X.Opens) (e₁ : Γ(L₁.obj, W)) (e₂ : Γ(L₂.obj, W)),
      x ∈ W ∧ W ≤ L₁.obj.nonvanishingLocus e₁ ∧ W ≤ L₂.obj.nonvanishingLocus e₂ := by
  obtain ⟨V₁, t₁, hx₁⟩ := Scheme.Modules.exists_mem_trivialization L₁.obj x
  obtain ⟨V₂, t₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization L₂.obj x
  refine ⟨V₁ ⊓ V₂,
    L₁.obj.presheaf.map (homOfLE inf_le_left : V₁ ⊓ V₂ ⟶ V₁).op
      (Scheme.Modules.trivializationGenerator L₁.obj t₁),
    L₂.obj.presheaf.map (homOfLE inf_le_right : V₁ ⊓ V₂ ⟶ V₂).op
      (Scheme.Modules.trivializationGenerator L₂.obj t₂), ⟨hx₁, hx₂⟩, ?_, ?_⟩
  · rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl inf_le_left
  · rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl inf_le_right

omit [IsUltrametricDist K] in
private lemma tensorCongrLeft_inv_tensorSection {X : Scheme.{u}}
    {L₁ L₁' L₂ : InvertibleSheaf X} (e : L₁ ≅ L₁') (W : X.Opens)
    (s₁ : Γ(L₁'.obj, W)) (s₂ : Γ(L₂.obj, W)) :
    (ModelMetric.tensorCongrLeft (L₂ := L₂) e).inv.hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂) =
      ContinuousMetric.tensorSection W (e.inv.hom.app W s₁) s₂ := by
  change (ContinuousMetric.tensorObjIso L₁ L₂).inv.app W
    (((e.inv.hom ⊗ₘ 𝟙 L₂.obj).app W)
      ((ContinuousMetric.tensorObjIso L₁' L₂).hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂))) = _
  rw [ModelMetric.tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) e.inv.hom (𝟙 L₂.obj))
    ((show (Scheme.Modules.sectionsFunctor W).obj L₁'.obj from s₁) ⊗ₜ[Γ(X, W)]
      (show (Scheme.Modules.sectionsFunctor W).obj L₂.obj from s₂))
  exact congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app W) hnat.symm

omit [IsUltrametricDist K] in
private lemma tensorCongrRight_inv_tensorSection {X : Scheme.{u}}
    {L₁ L₂ L₂' : InvertibleSheaf X} (e : L₂ ≅ L₂') (W : X.Opens)
    (s₁ : Γ(L₁.obj, W)) (s₂ : Γ(L₂'.obj, W)) :
    (ModelMetric.tensorCongrRight (L₁ := L₁) e).inv.hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂) =
      ContinuousMetric.tensorSection W s₁ (e.inv.hom.app W s₂) := by
  change (ContinuousMetric.tensorObjIso L₁ L₂).inv.app W
    (((𝟙 L₁.obj ⊗ₘ e.inv.hom).app W)
      ((ContinuousMetric.tensorObjIso L₁ L₂').hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂))) = _
  rw [ModelMetric.tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) (𝟙 L₁.obj) e.inv.hom)
    ((show (Scheme.Modules.sectionsFunctor W).obj L₁.obj from s₁) ⊗ₜ[Γ(X, W)]
      (show (Scheme.Modules.sectionsFunctor W).obj L₂'.obj from s₂))
  exact congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app W) hnat.symm

omit [IsUltrametricDist K] in
private lemma tensorProduct_ofIso_left {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₁' L₂ : InvertibleSheaf X} (e : L₁ ≅ L₁')
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    (m₁.ofIso e).tensorProduct m₂ =
      (m₁.tensorProduct m₂).ofIso (ModelMetric.tensorCongrLeft e) := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, s₁, s₂, hpW, h₁, h₂⟩ := exists_localFramePair_le L₁' L₂ p.point
  refine ⟨W, ContinuousMetric.tensorSection W s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (h₁ hpW) (h₂ hpW), ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm,
    ContinuousMetric.ofIso_norm, tensorCongrLeft_inv_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection]

omit [IsUltrametricDist K] in
private lemma tensorProduct_ofIso_right {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ L₂' : InvertibleSheaf X} (e : L₂ ≅ L₂')
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    m₁.tensorProduct (m₂.ofIso e) =
      (m₁.tensorProduct m₂).ofIso (ModelMetric.tensorCongrRight e) := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, s₁, s₂, hpW, h₁, h₂⟩ := exists_localFramePair_le L₁ L₂' p.point
  refine ⟨W, ContinuousMetric.tensorSection W s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (h₁ hpW) (h₂ hpW), ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm,
    ContinuousMetric.ofIso_norm, tensorCongrRight_inv_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection]

private noncomputable def powCongrIso {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) : ∀ n : ℕ, L₁.npow n ≅ L₂.npow n
  | 0 => Iso.refl _
  | n + 1 => ModelMetric.tensorCongrLeft (powCongrIso e n) ≪≫ ModelMetric.tensorCongrRight e

omit [IsUltrametricDist K] in
private lemma pow_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂) (m : ContinuousMetric K L₁) (n : ℕ) :
    (m.ofIso e).pow n = (m.pow n).ofIso (powCongrIso e n) := by
  induction n with
  | zero => exact (ContinuousMetric.ofIso_refl _).symm
  | succ n ih =>
    change ((m.ofIso e).pow n).tensorProduct (m.ofIso e) = _
    rw [ih, tensorProduct_ofIso_right, tensorProduct_ofIso_left, ContinuousMetric.ofIso_ofIso]
    rfl

private noncomputable def pullbackPowIso {X Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X) :
    ∀ n : ℕ,
      (InvertibleSheaf.pullback φ).obj (L.npow n) ≅ ((InvertibleSheaf.pullback φ).obj L).npow n
  | 0 => ModelMetric.pullbackTrivialIso φ
  | n + 1 =>
    ModelMetric.pullbackTensorIso φ (L.npow n) L ≪≫
      ModelMetric.tensorCongrLeft (pullbackPowIso φ L n)

omit [IsUltrametricDist K] in
private lemma pullback_trivialMetric_eq {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] :
    (ContinuousMetric.trivialMetric K X).pullback φ =
      (ContinuousMetric.trivialMetric K Y).ofIso (ModelMetric.pullbackTrivialIso φ).symm := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  let s : Γ(((InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial X)).obj, φ ⁻¹ᵁ ⊤) :=
    φ.pullbackSections (InvertibleSheaf.trivial X).obj ⊤ (ModelMetric.trivialOneSection ⊤)
  have htop : (⊤ : X.Opens) ≤
      (InvertibleSheaf.trivial X).obj.nonvanishingLocus (ModelMetric.trivialOneSection ⊤) :=
    fun _ _ ↦ ModelMetric.trivialOneSection_nonvanishing ⊤ trivial
  have hs_eq : (ModelMetric.pullbackTrivialIso φ).hom.hom.app (φ ⁻¹ᵁ ⊤) s =
      ModelMetric.trivialOneSection (φ ⁻¹ᵁ ⊤) :=
    ModelMetric.pullbackTrivialIso_hom_pullbackSections_trivialOneSection φ ⊤
  have hlhs : ((ContinuousMetric.trivialMetric K X).pullback φ).norm (φ ⁻¹ᵁ ⊤) s p = 1 := by
    rw [ContinuousMetric.pullback_norm_pullbackSections φ _ _ htop trivial,
      ModelMetric.trivialMetric_norm_trivialOneSection ⊤ trivial]
  have hnv : p.point ∈
      (((InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial X)).obj).nonvanishingLocus s :=
    ((ContinuousMetric.trivialMetric K X).pullback φ).norm_pos_iff.mp (hlhs.symm ▸ zero_lt_one)
  refine ⟨φ ⁻¹ᵁ ⊤, s, hnv, ?_⟩
  rw [hlhs, ContinuousMetric.ofIso_norm, Iso.symm_inv, hs_eq,
    ModelMetric.trivialMetric_norm_trivialOneSection (φ ⁻¹ᵁ ⊤) trivial]

omit [IsUltrametricDist K] in
private lemma pullback_tensorProduct_eq {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    (m₁.tensorProduct m₂).pullback φ =
      ((m₁.pullback φ).tensorProduct (m₂.pullback φ)).ofIso
        (ModelMetric.pullbackTensorIso φ L₁ L₂).symm := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, e₁, e₂, hpW, h₁, h₂⟩ := exists_localFramePair_le L₁ L₂ (φ p.point)
  have h12 : W ≤ (L₁.tensorProduct L₂).obj.nonvanishingLocus
      (ContinuousMetric.tensorSection W e₁ e₂) :=
    fun _ hx ↦ ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (h₁ hx) (h₂ hx)
  let s : Γ(((InvertibleSheaf.pullback φ).obj (L₁.tensorProduct L₂)).obj, φ ⁻¹ᵁ W) :=
    φ.pullbackSections (L₁.tensorProduct L₂).obj W (ContinuousMetric.tensorSection W e₁ e₂)
  let t₁ : Γ(((InvertibleSheaf.pullback φ).obj L₁).obj, φ ⁻¹ᵁ W) :=
    φ.pullbackSections L₁.obj W e₁
  let t₂ : Γ(((InvertibleSheaf.pullback φ).obj L₂).obj, φ ⁻¹ᵁ W) :=
    φ.pullbackSections L₂.obj W e₂
  have hs_eq : (ModelMetric.pullbackTensorIso φ L₁ L₂).hom.hom.app (φ ⁻¹ᵁ W) s =
      ContinuousMetric.tensorSection (φ ⁻¹ᵁ W) t₁ t₂ :=
    ModelMetric.pullbackTensorIso_hom_pullbackSections_tensorSection φ L₁ L₂ W e₁ e₂
  have hlhs : ((m₁.tensorProduct m₂).pullback φ).norm (φ ⁻¹ᵁ W) s p =
      m₁.norm W e₁ (φ.berkovichMap K p) * m₂.norm W e₂ (φ.berkovichMap K p) := by
    rw [ContinuousMetric.pullback_norm_pullbackSections φ _ _ h12 hpW,
      ContinuousMetric.tensorProduct_norm_tensorSection]
  have hnv : p.point ∈
      (((InvertibleSheaf.pullback φ).obj (L₁.tensorProduct L₂)).obj).nonvanishingLocus s := by
    rw [← ((m₁.tensorProduct m₂).pullback φ).norm_pos_iff, hlhs]
    exact mul_pos (m₁.norm_pos_of_mem_nonvanishingLocus W e₁ _ (h₁ hpW))
      (m₂.norm_pos_of_mem_nonvanishingLocus W e₂ _ (h₂ hpW))
  refine ⟨φ ⁻¹ᵁ W, s, hnv, ?_⟩
  rw [hlhs, ContinuousMetric.ofIso_norm, Iso.symm_inv, hs_eq,
    ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.pullback_norm_pullbackSections φ m₁ e₁ h₁ hpW,
    ContinuousMetric.pullback_norm_pullbackSections φ m₂ e₂ h₂ hpW]

omit [IsUltrametricDist K] in
private lemma pullback_pow_eq {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) (n : ℕ) :
    (m.pow n).pullback φ =
      ((m.pullback φ).pow n).ofIso (pullbackPowIso φ L n).symm := by
  induction n with
  | zero => exact pullback_trivialMetric_eq φ
  | succ n ih =>
    change ((m.pow n).tensorProduct m).pullback φ = _
    rw [pullback_tensorProduct_eq φ (m.pow n) m, ih, tensorProduct_ofIso_left,
      ContinuousMetric.ofIso_ofIso]
    rfl

private noncomputable def pullbackCompIso {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (L : InvertibleSheaf X) :
    (InvertibleSheaf.pullback (g ≫ f)).obj L ≅
      (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback f).obj L) :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z)
    ((Scheme.Modules.pullbackComp g f).app L.obj).symm

omit [IsUltrametricDist K] in
private lemma pullback_comp_eq {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over Z (Spec (.of K))] (g : Z ⟶ Y) (f : Y ⟶ X)
    [Scheme.Hom.IsOver g (Spec (.of K))] [Scheme.Hom.IsOver f (Spec (.of K))]
    [Scheme.Hom.IsOver (g ≫ f) (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    (m.pullback f).pullback g =
      (m.pullback (g ≫ f)).ofIso (pullbackCompIso g f L) := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V, s, hpV, hs⟩ := exists_trivialization_nv L (f (g p.point))
  let sf : Γ(((InvertibleSheaf.pullback f).obj L).obj, f ⁻¹ᵁ V) :=
    f.pullbackSections L.obj V s
  have hsf_le : f ⁻¹ᵁ V ≤ ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus sf := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_pullbackSections]
    exact Set.preimage_mono hs
  let sg : Γ(((InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback f).obj L)).obj,
      g ⁻¹ᵁ (f ⁻¹ᵁ V)) :=
    g.pullbackSections ((InvertibleSheaf.pullback f).obj L).obj (f ⁻¹ᵁ V) sf
  have hsg_le : g ⁻¹ᵁ (f ⁻¹ᵁ V) ≤
      ((InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback f).obj L)).obj.nonvanishingLocus
        sg := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_pullbackSections]
    exact Set.preimage_mono hsf_le
  refine ⟨g ⁻¹ᵁ (f ⁻¹ᵁ V), sg, hsg_le hpV, ?_⟩
  have hinv : (pullbackCompIso g f L).inv.hom.app (g ⁻¹ᵁ (f ⁻¹ᵁ V)) sg =
      (g ≫ f).pullbackSections L.obj V s := by
    change ((Scheme.Modules.pullbackComp g f).hom.app L.obj).app (g ⁻¹ᵁ (f ⁻¹ᵁ V))
        (g.pullbackSections ((Scheme.Modules.pullback f).obj L.obj) (f ⁻¹ᵁ V)
          (f.pullbackSections L.obj V s)) = _
    have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom f L.obj V g (f ⁻¹ᵁ V) le_rfl le_rfl s
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h1
    rw [Scheme.Hom.pullbackSectionsLE_apply (g ≫ f) L.obj V (g ⁻¹ᵁ (f ⁻¹ᵁ V)) _ s] at h1
    refine h1.trans ?_
    change (((Scheme.Modules.pullback (g ≫ f)).obj L.obj).presheaf.map (𝟙 _)) _ = _
    simp only [CategoryTheory.Functor.map_id]
    rfl
  rw [ContinuousMetric.pullback_norm_pullbackSections g (m.pullback f) sf hsf_le hpV,
    ContinuousMetric.pullback_norm_pullbackSections f m s hs hpV,
    ContinuousMetric.ofIso_norm, hinv]
  change m.norm V s (f.berkovichMap K (g.berkovichMap K p)) =
    (m.pullback (g ≫ f)).norm ((g ≫ f) ⁻¹ᵁ V) ((g ≫ f).pullbackSections L.obj V s) p
  rw [ContinuousMetric.pullback_norm_pullbackSections (g ≫ f) m s hs hpV,
    Scheme.Hom.berkovichMap_comp, ContinuousMap.comp_apply]

private noncomputable def pullbackCongrIso {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g)
    (L : InvertibleSheaf X) :
    (InvertibleSheaf.pullback f).obj L ≅ (InvertibleSheaf.pullback g).obj L :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y)
    ((Scheme.Modules.pullbackCongr h).app L.obj)

omit [IsUltrametricDist K] in
private lemma pullback_congr {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {f g : Y ⟶ X}
    [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))] (h : f = g)
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    m.pullback g = (m.pullback f).ofIso (pullbackCongrIso h L) := by
  subst h
  ext U s p
  rw [ContinuousMetric.ofIso_norm]
  rfl

omit [IsUltrametricDist K] in
private lemma berkovichMap_congr {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {f g : Y ⟶ X}
    [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))] (h : f = g) :
    f.berkovichMap K = g.berkovichMap K := by
  subst h; rfl

/-- Local continuous semipositivity is preserved under transport along an isomorphism of
invertible sheaves. -/
theorem IsLocalContinuousSemipositive.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} {m : ContinuousMetric K L₁}
    (hm : IsLocalContinuousSemipositive K m) (e₀ : L₁ ≅ L₂) :
    IsLocalContinuousSemipositive K (m.ofIso e₀) := by
  intro p
  obtain ⟨U, V, hopen, hpV, hsub, happrox⟩ := hm p
  refine ⟨U, V, hopen, hpV, hsub, fun ε hε ↦ ?_⟩
  let _ : U.toScheme.Over (Spec (.of K)) := ⟨U.ι ≫ (X ↘ Spec (.of K))⟩
  have _ : U.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  obtain ⟨Y, hYov, hYp, ι, hι_open, hι_over, LY, e, mp, hmp, hlt⟩ := happrox ε hε
  refine ⟨Y, hYov, hYp, ι, hι_open, hι_over, LY,
    e ≪≫ (InvertibleSheaf.pullback U.ι).mapIso e₀, mp, hmp, fun q hq ↦ ?_⟩
  rw [pullback_ofIso_left U.ι e₀ m, ← ContinuousMetric.ofIso_ofIso,
    ContinuousMetric.ofIso_relPotential]
  exact hlt q hq

/-- Positive tensor powers preserve local continuous semipositivity. -/
theorem IsLocalContinuousSemipositive.pow {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsLocalContinuousSemipositive K m) {k : ℕ} (hk : 0 < k) :
    IsLocalContinuousSemipositive K (m.pow k) := by
  intro p
  obtain ⟨U, V, hopen, hpV, hsub, happrox⟩ := hm p
  refine ⟨U, V, hopen, hpV, hsub, fun ε hε ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let _ : U.toScheme.Over (Spec (.of K)) := ⟨U.ι ≫ (X ↘ Spec (.of K))⟩
  have _ : U.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  obtain ⟨Y, hYov, hYp, ι, hι_open, hι_over, LY, e, mp, hmp, hlt⟩ :=
    happrox (ε / k) (div_pos hε hk_pos)
  let ek : (InvertibleSheaf.pullback ι).obj (LY.npow k) ≅
      (InvertibleSheaf.pullback U.ι).obj (L.npow k) :=
    pullbackPowIso ι LY k ≪≫ powCongrIso e k ≪≫ (pullbackPowIso U.ι L k).symm
  refine ⟨Y, hYov, hYp, ι, hι_open, hι_over, LY.npow k, ek, mp.pow k, hmp.pow hk, fun q hq ↦ ?_⟩
  have hleft : (m.pow k).pullback U.ι =
      ((m.pullback U.ι).pow k).ofIso (pullbackPowIso U.ι L k).symm :=
    pullback_pow_eq U.ι m k
  have hright : ((mp.pow k).pullback ι).ofIso ek =
      (((mp.pullback ι).ofIso e).pow k).ofIso (pullbackPowIso U.ι L k).symm := by
    rw [pullback_pow_eq ι mp k, pow_ofIso e (mp.pullback ι) k, ContinuousMetric.ofIso_ofIso,
      ContinuousMetric.ofIso_ofIso]
    dsimp only [ek]
    rw [Iso.symm_self_id_assoc]
  rw [hleft, hright, ContinuousMetric.ofIso_relPotential, ContinuousMetric.relPotential_pow,
    ContinuousMap.smul_apply, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact (mul_lt_mul_of_pos_left (hlt q hq) hk_pos).trans_eq (mul_div_cancel₀ ε hk_pos.ne')

/-- Local continuous semipositivity pulls back along any `K`-open immersion `φ : Z ⟶ X`. -/
theorem IsLocalContinuousSemipositive.pullback_of_isOpenImmersion {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    (φ : Z ⟶ X) [IsOpenImmersion φ] [Scheme.Hom.IsOver φ (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsLocalContinuousSemipositive K m) :
    IsLocalContinuousSemipositive K (m.pullback φ) := by
  intro p
  obtain ⟨U, V, hopen, hpV, hsub, happrox⟩ := hm (φ.berkovichMap K p)
  let U' : Z.Opens := φ ⁻¹ᵁ U
  let V' : Set (Z.BerkovichAnalytification K) := φ.berkovichMap K ⁻¹' V
  refine ⟨U', V', hopen.preimage (φ.berkovichMap K).continuous, hpV,
    fun q hq ↦ hsub _ hq, fun ε hε ↦ ?_⟩
  let _ : U.toScheme.Over (Spec (.of K)) := ⟨U.ι ≫ (X ↘ Spec (.of K))⟩
  have _ : U.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ : U'.toScheme.Over (Spec (.of K)) := ⟨U'.ι ≫ (Z ↘ Spec (.of K))⟩
  have _ : U'.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  obtain ⟨Y, hYov, hYp, ι, hι_open, hι_over, LY, e, mp, hmp, hlt⟩ := happrox ε hε
  have hrange : Set.range (U'.ι ≫ φ) ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    have hz : (U'.ι ≫ φ) z ∈ U := z.2
    simpa [U.range_ι] using hz
  let ψ : U'.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (U'.ι ≫ φ) hrange
  have hψ_fac : ψ ≫ U.ι = U'.ι ≫ φ := IsOpenImmersion.lift_fac U.ι (U'.ι ≫ φ) hrange
  have hψ_open : IsOpenImmersion ψ := by
    have _ : IsOpenImmersion (ψ ≫ U.ι) := by rw [hψ_fac]; infer_instance
    exact IsOpenImmersion.of_comp ψ U.ι
  have hψ_over : ψ.IsOver (Spec (.of K)) := ⟨by
    change ψ ≫ U.ι ≫ (X ↘ Spec (.of K)) = U'.ι ≫ (Z ↘ Spec (.of K))
    rw [← Category.assoc, hψ_fac, Category.assoc, CategoryTheory.HomIsOver.comp_over]⟩
  have hcomp_over : (ψ ≫ ι).IsOver (Spec (.of K)) := inferInstance
  let e_U'_φ :
      (InvertibleSheaf.pullback ψ).obj ((InvertibleSheaf.pullback U.ι).obj L) ≅
        (InvertibleSheaf.pullback U'.ι).obj ((InvertibleSheaf.pullback φ).obj L) :=
    (pullbackCompIso ψ U.ι L).symm ≪≫
      pullbackCongrIso hψ_fac L ≪≫
      pullbackCompIso U'.ι φ L
  let e' : (InvertibleSheaf.pullback (ψ ≫ ι)).obj LY ≅
      (InvertibleSheaf.pullback U'.ι).obj ((InvertibleSheaf.pullback φ).obj L) :=
    pullbackCompIso ψ ι LY ≪≫ (InvertibleSheaf.pullback ψ).mapIso e ≪≫ e_U'_φ
  refine ⟨Y, hYov, hYp, ψ ≫ ι, IsOpenImmersion.comp ψ ι, hcomp_over, LY, e', mp, hmp,
    fun q hq ↦ ?_⟩
  have hleft : (m.pullback φ).pullback U'.ι =
      ((m.pullback U.ι).pullback ψ).ofIso e_U'_φ := by
    rw [pullback_comp_eq U'.ι φ m, pullback_comp_eq ψ U.ι m, pullback_congr hψ_fac,
      ContinuousMetric.ofIso_ofIso, ContinuousMetric.ofIso_ofIso]
    dsimp only [e_U'_φ]
    rw [Iso.self_symm_id_assoc]
  have hright : ((mp.pullback (ψ ≫ ι)).ofIso e') =
      (((mp.pullback ι).ofIso e).pullback ψ).ofIso e_U'_φ := by
    dsimp only [e']
    rw [← ContinuousMetric.ofIso_ofIso, ← ContinuousMetric.ofIso_ofIso,
      ← pullback_comp_eq ψ ι mp, pullback_ofIso_left ψ e (mp.pullback ι)]
  rw [hleft, hright, ContinuousMetric.ofIso_relPotential, ContinuousMetric.relPotential_pullback,
    ContinuousMap.comp_apply]
  refine hlt (ψ.berkovichMap K q) ?_
  have hq' : (φ.berkovichMap K) ((U'.ι.berkovichMap K) q) ∈ V := hq
  rw [← ContinuousMap.comp_apply (φ.berkovichMap K), ← Scheme.Hom.berkovichMap_comp,
    berkovichMap_congr hψ_fac.symm, Scheme.Hom.berkovichMap_comp, ContinuousMap.comp_apply] at hq'
  exact hq'

end ContinuousSemipositive

/-! ### Part 2: Constant Twists and Examples on `Spec K` and `𝔸¹_K` -/

/-- Over a nontrivially valued ultrametric field `K`, twisting a continuous semipositive metric by
any real constant `c` preserves `IsContinuousSemipositive`. -/
theorem IsContinuousSemipositive.twist_const {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (hm : IsContinuousSemipositive K m) (c : ℝ) :
    IsContinuousSemipositive K (m.twist (ContinuousMap.const _ c)) := fun ε hε ↦ by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; linarith
  let a : Kˣ := Units.mk0 x hx0
  have hlog : 0 < Real.log ‖(a : K)‖ := Real.log_pos hx
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨m₀, hm₀, hm₀_lt⟩ := hm (ε / 2) hhalf
  obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn
    (show (c - ε / 2) / Real.log ‖(a : K)‖ < (c + ε / 2) / Real.log ‖(a : K)‖ from
      div_lt_div_of_pos_right (by linarith) hlog)
  let c₀ : ℝ := (q : ℝ) * Real.log ‖(a : K)‖
  refine ⟨m₀.twist (ContinuousMap.const _ c₀), hm₀.twist_const_rat_mul_log_norm q a, ?_⟩
  have hrel : (m₀.twist (ContinuousMap.const _ c₀)).relPotential
      (m.twist (ContinuousMap.const _ c)) =
      m₀.relPotential m + ContinuousMap.const _ (c - c₀) := by
    ext p
    rw [← ContinuousMetric.relPotential_add_relPotential (m₀.twist _) m₀ (m.twist _),
      ContinuousMetric.relPotential_symm m₀ (m₀.twist _), ContinuousMetric.relPotential_twist,
      ← ContinuousMetric.relPotential_add_relPotential m₀ m (m.twist _),
      ContinuousMetric.relPotential_twist]
    simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply, ContinuousMap.const_apply]
    ring
  rw [metricDist_eq_norm, hrel]
  rw [metricDist_eq_norm] at hm₀_lt
  have hconst_le : ‖ContinuousMap.const (X.BerkovichAnalytification K) (c - c₀)‖ < ε / 2 := by
    rw [ContinuousMap.norm_lt_iff _ hhalf]
    intro _
    rw [ContinuousMap.const_apply, Real.norm_eq_abs, abs_lt]
    have h1 : c - ε / 2 < c₀ := (div_lt_iff₀ hlog).mp hq_lt
    have h2 : c₀ < c + ε / 2 := (lt_div_iff₀ hlog).mp hq_gt
    constructor <;> linarith
  exact (norm_add_le _ _).trans_lt (by linarith [hm₀_lt, hconst_le])

/-- Over a nontrivially valued ultrametric field `K`, every continuous metric on `𝒪_{Spec K}` is
globally continuous semipositive. -/
theorem isContinuousSemipositive_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    IsContinuousSemipositive K m := by
  let φ := (ContinuousMetric.trivialMetric K (Spec (.of K))).relPotential m
  have hm : m = (ContinuousMetric.trivialMetric K (Spec (.of K))).twist
      (ContinuousMap.const _ (φ default)) := by
    rw [← ContinuousMetric.twist_relPotential (ContinuousMetric.trivialMetric K (Spec (.of K))) m]
    congr 1; ext p; rw [Subsingleton.elim p default]; rfl
  rw [hm]
  exact (IsSemipositiveModelMetric.isContinuousSemipositive
    (isAlgebraicSemipositiveModelMetric_trivialMetric_spec_self
      K).isSemipositiveModelMetric).twist_const (φ default)

/-- Over a nontrivially valued ultrametric field `K`, every continuous metric on `𝒪_{Spec K}` is
locally continuous semipositive. -/
theorem isLocalContinuousSemipositive_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    IsLocalContinuousSemipositive K m :=
  (isContinuousSemipositive_spec_self K m).isLocalContinuousSemipositive

/-- On the affine line `𝔸¹_K = Spec K[X]`, the trivial metric on `𝒪_{𝔸¹_K}` is locally
continuous semipositive via the standard open immersion `𝔸¹_K ↪ ℙ¹_K`. -/
theorem isLocalContinuousSemipositive_trivialMetric_affineLine (K : Type u) [NormedField K]
    [IsUltrametricDist K] :
    IsLocalContinuousSemipositive K
      (ContinuousMetric.trivialMetric K (Spec (.of (Polynomial K)))) := by
  intro p
  refine ⟨⊤, Set.univ, isOpen_univ, trivial, fun _ _ ↦ trivial, fun ε hε ↦ ?_⟩
  let X := Spec (.of (Polynomial K))
  let _ : (⊤ : X.Opens).toScheme.Over (Spec (.of K)) := ⟨(⊤ : X.Opens).ι ≫ (X ↘ Spec (.of K))⟩
  have _ : (⊤ : X.Opens).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let ePoly := TauCeti.AlgebraicGeometry.projectiveLine.awayEquivPolynomial K 0
  let ι₀ : X ⟶ TauCeti.AlgebraicGeometry.projectiveLine K :=
    Spec.map ePoly.toRingEquiv.toCommRingCatIso.hom ≫
      TauCeti.AlgebraicGeometry.projectiveLine.awayι K 0
  have hι₀_over : ι₀.IsOver (Spec (.of K)) := ⟨by
    change Spec.map ePoly.toRingEquiv.toCommRingCatIso.hom ≫
        (TauCeti.AlgebraicGeometry.projectiveLine.awayι K 0 ≫
          (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))) =
        X ↘ Spec (.of K)
    rw [TauCeti.AlgebraicGeometry.projectiveLine.awayι_over,
      specOverSpec_over, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact ePoly.commutes a⟩
  have hι₀_open : IsOpenImmersion ι₀ := IsOpenImmersion.comp _ _
  let ι : (⊤ : X.Opens).toScheme ⟶ TauCeti.AlgebraicGeometry.projectiveLine K :=
    (⊤ : X.Opens).ι ≫ ι₀
  have hι_open : IsOpenImmersion ι := IsOpenImmersion.comp _ _
  have hι_over : ι.IsOver (Spec (.of K)) := inferInstance
  let e : (InvertibleSheaf.pullback ι).obj
        (InvertibleSheaf.trivial (TauCeti.AlgebraicGeometry.projectiveLine K)) ≅
      (InvertibleSheaf.pullback (⊤ : X.Opens).ι).obj (InvertibleSheaf.trivial X) :=
    ModelMetric.pullbackTrivialIso ι ≪≫ (ModelMetric.pullbackTrivialIso (⊤ : X.Opens).ι).symm
  have hmp : IsContinuousSemipositive K
      (ContinuousMetric.trivialMetric K (TauCeti.AlgebraicGeometry.projectiveLine K)) :=
    IsSemipositiveModelMetric.isContinuousSemipositive
      (isAlgebraicSemipositiveModelMetric_trivialMetric_projectiveLine K).isSemipositiveModelMetric
  refine ⟨TauCeti.AlgebraicGeometry.projectiveLine K, inferInstance,
    (isProperFlatModelOver_projectiveLine K).isProper_over, ι, hι_open, hι_over,
    InvertibleSheaf.trivial _, e,
    ContinuousMetric.trivialMetric K (TauCeti.AlgebraicGeometry.projectiveLine K), hmp,
    fun q _ ↦ ?_⟩
  have hlhs : (ContinuousMetric.trivialMetric K X).pullback (⊤ : X.Opens).ι =
      (ContinuousMetric.trivialMetric K (⊤ : X.Opens).toScheme).ofIso
        (ModelMetric.pullbackTrivialIso (⊤ : X.Opens).ι).symm :=
    pullback_trivialMetric_eq (⊤ : X.Opens).ι
  have hrhs : ((ContinuousMetric.trivialMetric K
        (TauCeti.AlgebraicGeometry.projectiveLine K)).pullback ι).ofIso e =
      (ContinuousMetric.trivialMetric K (⊤ : X.Opens).toScheme).ofIso
        (ModelMetric.pullbackTrivialIso (⊤ : X.Opens).ι).symm := by
    rw [pullback_trivialMetric_eq ι, ContinuousMetric.ofIso_ofIso]
    dsimp only [e]
    rw [Iso.symm_self_id_assoc]
  rw [hlhs, hrhs, ContinuousMetric.relPotential_self, ContinuousMap.zero_apply, abs_zero]
  exact hε

end PaperLib.AlgebraicGeometry
