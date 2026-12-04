module

public import PaperLib.Analysis.Complex.PreSchwarzian.Basic
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group

/-!
# Linear-Invariant Families, Order, Universal Families, and Logarithmic Derivatives

Develops the theory of normalized locally univalent functions ($\mathcal{LU}_0$), holomorphic
automorphisms of the open unit disc `Metric.ball (0 : ℂ) 1`, the Koebe transform, Pommerenke's
linear-invariant families (LIFs), their order $\alpha(\mathfrak{M})$, the universal
linear-invariant families $\mathfrak{U}_\alpha$, and the logarithmic derivative family
$\mathfrak{L}\mathfrak{M} = \{\log g' : g \in \mathfrak{M}\}$ (Pommerenke 1964, 1975).

## Main declarations

- `Complex.IsNormalizedLocallyUnivalent`: normalized locally univalent class $\mathcal{LU}_0$ on
  `Metric.ball (0 : ℂ) 1`, reusing `PaperLib.Complex.IsLocallyUnivalent`.
- `Complex.IsUnitDiscAutomorphism`: holomorphic automorphisms of `Metric.ball (0 : ℂ) 1`, with
  classification bridge to standard Möbius disc automorphisms.
- `Complex.koebeTransform`: the Koebe renormalization transform $g_\varphi$ of `g` by `φ`, with
  invariance of $\mathcal{LU}_0$, $\mathcal{S}$, and $\mathcal{C}$, composition law, and
  second-coefficient formula at Möbius shifts.
- `Complex.IsLinearInvariantFamily`, `Complex.lifOrder`, `Complex.universalLIF`: linear-invariant
  families, order, universal LIFs $\mathfrak{U}_\alpha$, evaluations $\alpha(\mathcal{S}) = 2$ and
  $\alpha(\mathcal{C}) = 1$, Pommerenke's lower bound $1 \le \alpha(\mathfrak{M})$, and the
  characterization $\mathfrak{U}_1 = \mathcal{C}$.
- `Complex.IsLogDerivOf`, `Complex.logDerivBranch`, `Complex.logDerivFamily`: normalized
  logarithmic derivative $\log g'$, existence and uniqueness on `Metric.ball (0 : ℂ) 1`, sharp
  $|c_n| \le 2/n$ coefficient bound on $\mathfrak{L}\mathcal{C}$, and extremal $z \mapsto
  -2 \log(1 - z)$.
-/

public section

namespace Complex
open PaperLib.Complex

open Filter Metric Set Topology

/-! ### Normalized locally univalent functions -/

section NormalizedLocallyUnivalent

/-- The normalized locally univalent class $\mathcal{LU}_0$ on `Metric.ball (0 : ℂ) 1`:
functions satisfying `Complex.IsNormalizedAnalytic` and `PaperLib.Complex.IsLocallyUnivalent`. -/
def IsNormalizedLocallyUnivalent (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ IsLocallyUnivalent f

/-- Definitional formula for `Complex.IsNormalizedLocallyUnivalent`. -/
theorem isNormalizedLocallyUnivalent_def {f : ℂ → ℂ} :
    IsNormalizedLocallyUnivalent f ↔ IsNormalizedAnalytic f ∧ IsLocallyUnivalent f :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsNormalizedLocallyUnivalent`. -/
@[simp, grind =]
theorem isNormalizedLocallyUnivalent_iff {f : ℂ → ℂ} :
    IsNormalizedLocallyUnivalent f ↔ IsNormalizedAnalytic f ∧ IsLocallyUnivalent f :=
  Iff.rfl

/-- Every function in `Complex.IsNormalizedLocallyUnivalent` is normalized analytic. -/
theorem IsNormalizedLocallyUnivalent.isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsNormalizedLocallyUnivalent f) : IsNormalizedAnalytic f :=
  hf.1

/-- Every function in `Complex.IsNormalizedLocallyUnivalent` is locally univalent. -/
theorem IsNormalizedLocallyUnivalent.isLocallyUnivalent {f : ℂ → ℂ}
    (hf : IsNormalizedLocallyUnivalent f) : IsLocallyUnivalent f :=
  hf.2

/-- Every function in `Complex.IsNormalizedLocallyUnivalent` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedLocallyUnivalent.differentiableOn {f : ℂ → ℂ}
    (hf : IsNormalizedLocallyUnivalent f) : DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.isNormalizedAnalytic.differentiableOn

/-- Every function in `Complex.IsNormalizedLocallyUnivalent` vanishes at `0`. -/
theorem IsNormalizedLocallyUnivalent.map_zero {f : ℂ → ℂ}
    (hf : IsNormalizedLocallyUnivalent f) : f 0 = 0 :=
  hf.isNormalizedAnalytic.map_zero

/-- Every function in `Complex.IsNormalizedLocallyUnivalent` has derivative `1` at `0`. -/
theorem IsNormalizedLocallyUnivalent.deriv_zero {f : ℂ → ℂ}
    (hf : IsNormalizedLocallyUnivalent f) : deriv f 0 = 1 :=
  hf.isNormalizedAnalytic.deriv_zero

/-- Every function in `Complex.IsNormalizedLocallyUnivalent` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedLocallyUnivalent.deriv_ne_zero {f : ℂ → ℂ}
    (hf : IsNormalizedLocallyUnivalent f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z ≠ 0 :=
  hf.isLocallyUnivalent.deriv_ne_zero hz

/-- Membership in `Complex.IsNormalizedLocallyUnivalent` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedLocallyUnivalent.congr {f₁ f₂ : ℂ → ℂ}
    (hf : IsNormalizedLocallyUnivalent f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsNormalizedLocallyUnivalent f₂ :=
  ⟨hf.isNormalizedAnalytic.congr heq, hf.isLocallyUnivalent.congr heq⟩

/-- Every normalized schlicht function belongs to `Complex.IsNormalizedLocallyUnivalent`. -/
theorem IsSchlicht.isNormalizedLocallyUnivalent {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsNormalizedLocallyUnivalent f :=
  ⟨hf.isNormalizedAnalytic, PaperLib.Complex.IsSchlicht.isLocallyUnivalent hf⟩

/-- Every analytic convex function belongs to `PaperLib.Complex.IsLocallyUnivalent`. -/
theorem IsConvexAnalytic.isLocallyUnivalent {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsLocallyUnivalent f :=
  isLocallyUnivalent_iff.mpr ⟨hf.isNormalizedAnalytic.differentiableOn, fun _ hz ↦
    hf.deriv_ne_zero hz⟩

/-- Every analytic convex function belongs to `Complex.IsNormalizedLocallyUnivalent`. -/
theorem IsConvexAnalytic.isNormalizedLocallyUnivalent {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsNormalizedLocallyUnivalent f :=
  ⟨hf.isNormalizedAnalytic, hf.isLocallyUnivalent⟩

/-- Positive witness: the identity map belongs to `Complex.IsNormalizedLocallyUnivalent`. -/
theorem isNormalizedLocallyUnivalent_id : IsNormalizedLocallyUnivalent id :=
  ⟨isNormalizedAnalytic_id, isLocallyUnivalent_id⟩

/-- Negative witness: `z ↦ z ^ 2` is not in `Complex.IsNormalizedLocallyUnivalent`. -/
theorem not_isNormalizedLocallyUnivalent_sq :
    ¬ IsNormalizedLocallyUnivalent (fun z : ℂ ↦ z ^ 2) :=
  fun hf ↦ not_isLocallyUnivalent_sq hf.isLocallyUnivalent

/-- Positive non-vacuity witness for `Complex.IsNormalizedLocallyUnivalent`. -/
theorem exists_isNormalizedLocallyUnivalent : ∃ f : ℂ → ℂ, IsNormalizedLocallyUnivalent f :=
  ⟨id, isNormalizedLocallyUnivalent_id⟩

/-- Negative non-tautology witness for `Complex.IsNormalizedLocallyUnivalent`. -/
theorem exists_not_isNormalizedLocallyUnivalent :
    ∃ f : ℂ → ℂ, ¬ IsNormalizedLocallyUnivalent f :=
  ⟨fun z ↦ z ^ 2, not_isNormalizedLocallyUnivalent_sq⟩

end NormalizedLocallyUnivalent

/-! ### Holomorphic unit-disc automorphisms and Koebe transform -/

section AutomorphismAndKoebe

/-- Holomorphic automorphisms of `Metric.ball (0 : ℂ) 1`: holomorphic self-maps admitting a
holomorphic two-sided inverse self-map on `Metric.ball (0 : ℂ) 1`. -/
def IsUnitDiscAutomorphism (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
    Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
    ∃ ψ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
        Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) ∧
        Set.LeftInvOn ψ φ (Metric.ball 0 1) ∧
        Set.RightInvOn ψ φ (Metric.ball 0 1)

/-- Definitional formula for `Complex.IsUnitDiscAutomorphism`. -/
theorem isUnitDiscAutomorphism_def {φ : ℂ → ℂ} :
    IsUnitDiscAutomorphism φ ↔
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ∃ ψ : ℂ → ℂ,
          DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
            Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) ∧
            Set.LeftInvOn ψ φ (Metric.ball 0 1) ∧
            Set.RightInvOn ψ φ (Metric.ball 0 1) :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsUnitDiscAutomorphism`. -/
@[simp, grind =]
theorem isUnitDiscAutomorphism_iff {φ : ℂ → ℂ} :
    IsUnitDiscAutomorphism φ ↔
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ∃ ψ : ℂ → ℂ,
          DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
            Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) ∧
            Set.LeftInvOn ψ φ (Metric.ball 0 1) ∧
            Set.RightInvOn ψ φ (Metric.ball 0 1) :=
  Iff.rfl

/-- Every holomorphic unit-disc automorphism is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscAutomorphism.differentiableOn {φ : ℂ → ℂ}
    (hφ : IsUnitDiscAutomorphism φ) : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
  hφ.1

/-- Every holomorphic unit-disc automorphism maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem IsUnitDiscAutomorphism.mapsTo {φ : ℂ → ℂ} (hφ : IsUnitDiscAutomorphism φ) :
    Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) :=
  hφ.2.1

/-- Every holomorphic unit-disc automorphism is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscAutomorphism.injOn {φ : ℂ → ℂ} (hφ : IsUnitDiscAutomorphism φ) :
    Set.InjOn φ (Metric.ball 0 1) := by
  obtain ⟨_, _, _, hleft, _⟩ := hφ.2.2
  exact hleft.injOn

/-- Every holomorphic unit-disc automorphism maps `Metric.ball (0 : ℂ) 1` onto itself. -/
theorem IsUnitDiscAutomorphism.image_ball {φ : ℂ → ℂ} (hφ : IsUnitDiscAutomorphism φ) :
    φ '' Metric.ball 0 1 = Metric.ball 0 1 := by
  refine hφ.mapsTo.image_subset.antisymm fun w hw ↦ ?_
  obtain ⟨ψ, _, hψmaps, _, hright⟩ := hφ.2.2
  exact ⟨ψ w, hψmaps hw, hright hw⟩

/-- Membership in `Complex.IsUnitDiscAutomorphism` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscAutomorphism.congr {φ₁ φ₂ : ℂ → ℂ} (hφ : IsUnitDiscAutomorphism φ₁)
    (heq : Set.EqOn φ₁ φ₂ (Metric.ball 0 1)) : IsUnitDiscAutomorphism φ₂ := by
  obtain ⟨hdiff, hmaps, ψ, hψdiff, hψmaps, hleft, hright⟩ := hφ
  refine ⟨hdiff.congr heq.symm, fun z hz ↦ heq hz ▸ hmaps hz, ψ, hψdiff, hψmaps,
    fun z hz ↦ by rw [← heq hz]; exact hleft hz,
    fun w hw ↦ by rw [← heq (hψmaps hw)]; exact hright hw⟩

/-- Composition of two holomorphic unit-disc automorphisms is a holomorphic unit-disc
automorphism. -/
theorem IsUnitDiscAutomorphism.comp {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsUnitDiscAutomorphism φ₁) (h₂ : IsUnitDiscAutomorphism φ₂) :
    IsUnitDiscAutomorphism (φ₁ ∘ φ₂) := by
  obtain ⟨hd₁, hm₁, ψ₁, hψd₁, hψm₁, hl₁, hr₁⟩ := h₁
  obtain ⟨hd₂, hm₂, ψ₂, hψd₂, hψm₂, hl₂, hr₂⟩ := h₂
  refine ⟨hd₁.comp hd₂ hm₂, hm₁.comp hm₂, ψ₂ ∘ ψ₁, hψd₂.comp hψd₁ hψm₁, hψm₂.comp hψm₁,
    fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [Function.comp_apply]
    rw [hl₁ (hm₂ hz), hl₂ hz]
  · simp only [Function.comp_apply]
    rw [hr₂ (hψm₁ hw), hr₁ hw]

/-- Positive witness: the identity map is a holomorphic unit-disc automorphism. -/
theorem isUnitDiscAutomorphism_id : IsUnitDiscAutomorphism id :=
  ⟨differentiableOn_id, mapsTo_id _, id, differentiableOn_id, mapsTo_id _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Negative witness: no constant function is a holomorphic unit-disc automorphism. -/
theorem not_isUnitDiscAutomorphism_const (c : ℂ) :
    ¬ IsUnitDiscAutomorphism (fun _ ↦ c) := by
  intro hφ
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hinj := hφ.injOn h0 hhalf rfl
  norm_num at hinj

/-- Positive non-vacuity witness for `Complex.IsUnitDiscAutomorphism`. -/
theorem exists_isUnitDiscAutomorphism : ∃ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ :=
  ⟨id, isUnitDiscAutomorphism_id⟩

/-- Negative non-tautology witness for `Complex.IsUnitDiscAutomorphism`. -/
theorem exists_not_isUnitDiscAutomorphism : ∃ φ : ℂ → ℂ, ¬ IsUnitDiscAutomorphism φ :=
  ⟨fun _ ↦ 0, not_isUnitDiscAutomorphism_const 0⟩

/-- Classification of holomorphic unit-disc automorphisms: every `φ` satisfying
`IsUnitDiscAutomorphism φ` agrees on `Metric.ball (0 : ℂ) 1` with a standard Möbius automorphism
`z ↦ (u : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z))` for some `u : Circle` and `‖a‖ < 1`. -/
theorem IsUnitDiscAutomorphism.exists_circle_ball_eqOn {φ : ℂ → ℂ}
    (hφ : IsUnitDiscAutomorphism φ) :
    ∃ (u : Circle) (a : ℂ), ‖a‖ < 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        φ z = (u : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) := by
  obtain ⟨hf, hfmaps, ψ, hg, hgmaps, hgf, hfg⟩ := hφ
  obtain ⟨u, a, _, ha_eq⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hf hg hfmaps hgmaps hgf hfg
  refine ⟨u, (a : ℂ), a.norm_lt_one, fun z hz ↦ ?_⟩
  let z' : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  calc φ z = φ (z' : ℂ) := by simp [z']
    _ = (TauCeti.unitDiscStandardAutomorphismEquiv u a z' : ℂ) := ha_eq z'
    _ = (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) := by
      rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk]

/-- Every holomorphic unit-disc automorphism has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscAutomorphism.deriv_ne_zero {φ : ℂ → ℂ}
    (hφ : IsUnitDiscAutomorphism φ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv φ z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hφ.differentiableOn isOpen_ball hφ.injOn hz

/-- Every standard Möbius disc automorphism `z ↦ (u : ℂ) * ((z - a) / (1 - conj a * z))` with
`u : Circle` and `‖a‖ < 1` is a holomorphic unit-disc automorphism. -/
theorem isUnitDiscAutomorphism_standard {u : Circle} {a : ℂ} (ha : ‖a‖ < 1) :
    IsUnitDiscAutomorphism (fun z : ℂ ↦ (u : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z))) := by
  let aD : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  let bD : Complex.UnitDisc := u • (-aD)
  let φ : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (aD : ℂ)) / (1 - starRingEnd ℂ (aD : ℂ) * z))
  let ψ : ℂ → ℂ := fun w ↦
    ((u⁻¹ : Circle) : ℂ) * ((w - (bD : ℂ)) / (1 - starRingEnd ℂ (bD : ℂ) * w))
  have hφ_coe : ∀ z : Complex.UnitDisc,
      φ (z : ℂ) = (TauCeti.unitDiscStandardAutomorphismEquiv u aD z : ℂ) := fun z ↦
    (TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply u aD z).symm
  have hψ_coe : ∀ w : Complex.UnitDisc,
      ψ (w : ℂ) = ((TauCeti.unitDiscStandardAutomorphismEquiv u aD).symm w : ℂ) := fun w ↦ by
    rw [TauCeti.unitDiscStandardAutomorphismEquiv_symm_eq]
    exact (TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply u⁻¹ bD w).symm
  have haD : (aD : ℂ) = a := Complex.UnitDisc.coe_mk a ha
  have hdiff_φ :
      DifferentiableOn ℂ (fun z : ℂ ↦ (u : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)))
        (Metric.ball 0 1) := by
    simpa only [haD] using TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u aD
  refine ⟨hdiff_φ, fun z hz ↦ ?_, ψ,
    TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u⁻¹ bD,
    fun w hw ↦ ?_, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · let zD : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
    have hmem : φ (zD : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [hφ_coe zD, mem_ball_zero_iff]
      exact (TauCeti.unitDiscStandardAutomorphismEquiv u aD zD).norm_lt_one
    simpa [φ, haD, zD] using hmem
  · let wD : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
    have hmem : ψ (wD : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [hψ_coe wD, mem_ball_zero_iff]
      exact ((TauCeti.unitDiscStandardAutomorphismEquiv u aD).symm wD).norm_lt_one
    simpa [wD] using hmem
  · let zD : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
    let yD : Complex.UnitDisc := TauCeti.unitDiscStandardAutomorphismEquiv u aD zD
    have heq : ψ (φ (zD : ℂ)) = (zD : ℂ) := by
      rw [hφ_coe zD, hψ_coe yD, (TauCeti.unitDiscStandardAutomorphismEquiv u aD).symm_apply_apply]
    simpa [φ, haD, zD] using heq
  · let wD : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
    let xD : Complex.UnitDisc := (TauCeti.unitDiscStandardAutomorphismEquiv u aD).symm wD
    have heq : φ (ψ (wD : ℂ)) = (wD : ℂ) := by
      rw [hψ_coe wD, hφ_coe xD, (TauCeti.unitDiscStandardAutomorphismEquiv u aD).apply_symm_apply]
    simpa [φ, haD, wD] using heq

/-- For every `z₀ ∈ Metric.ball (0 : ℂ) 1`, the Möbius shift
`w ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w)` is a holomorphic unit-disc automorphism. -/
theorem isUnitDiscAutomorphism_moebius_add {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    IsUnitDiscAutomorphism (fun w : ℂ ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w)) := by
  have ha : ‖-z₀‖ < 1 := by simpa [mem_ball_zero_iff] using hz₀
  refine (isUnitDiscAutomorphism_standard (u := 1) (a := -z₀) ha).congr fun w _ ↦ ?_
  simp [sub_neg_eq_add]

/-- Characterization of `Complex.IsUnitDiscAutomorphism`: a map `φ` is a holomorphic unit-disc
automorphism if and only if it agrees on `Metric.ball (0 : ℂ) 1` with a standard Möbius
automorphism. -/
theorem isUnitDiscAutomorphism_iff_exists_circle_ball {φ : ℂ → ℂ} :
    IsUnitDiscAutomorphism φ ↔
      ∃ (u : Circle) (a : ℂ), ‖a‖ < 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          φ z = (u : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) := by
  refine ⟨fun hφ ↦ hφ.exists_circle_ball_eqOn, ?_⟩
  rintro ⟨u, a, ha, heq⟩
  exact (isUnitDiscAutomorphism_standard ha).congr fun z hz ↦ (heq z hz).symm

/-- The Koebe renormalization transform of `g : ℂ → ℂ` by a disc map `φ : ℂ → ℂ`:
$g_\varphi(z) = \frac{g(\varphi(z)) - g(\varphi(0))}{g'(\varphi(0))\, \varphi'(0)}$. -/
noncomputable def koebeTransform (g φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (g (φ z) - g (φ 0)) / (deriv g (φ 0) * deriv φ 0)

/-- Function-level unfolding of `Complex.koebeTransform`. -/
theorem koebeTransform_def (g φ : ℂ → ℂ) :
    koebeTransform g φ = fun z ↦ (g (φ z) - g (φ 0)) / (deriv g (φ 0) * deriv φ 0) := by
  funext z
  rw [koebeTransform]

/-- Pointwise evaluation formula for `Complex.koebeTransform`. -/
@[simp, grind =]
theorem koebeTransform_apply (g φ : ℂ → ℂ) (z : ℂ) :
    koebeTransform g φ z = (g (φ z) - g (φ 0)) / (deriv g (φ 0) * deriv φ 0) := by
  rw [koebeTransform]

/-- Every Koebe transform vanishes at `0`. -/
theorem koebeTransform_zero (g φ : ℂ → ℂ) : koebeTransform g φ 0 = 0 := by
  simp

/-- The Koebe transform by `id` leaves normalized functions unchanged. -/
theorem koebeTransform_id {g : ℂ → ℂ} (hg0 : g 0 = 0) (hd0 : deriv g 0 = 1) :
    koebeTransform g id = g := by
  ext z
  simp [koebeTransform_apply, hg0, hd0]

/-- Derivative of `koebeTransform g φ` at `0` equals `1` when `g` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `deriv g (φ 0) ≠ 0` and `φ` is a unit-disc automorphism. -/
theorem deriv_koebeTransform_zero {g φ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hφ : IsUnitDiscAutomorphism φ)
    (hdg : deriv g (φ 0) ≠ 0) : deriv (koebeTransform g φ) 0 = 1 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdφ0 : deriv φ 0 ≠ 0 := hφ.deriv_ne_zero h0
  have hdg_at : HasDerivAt g (deriv g (φ 0)) (φ 0) :=
    (hg.differentiableAt (isOpen_ball.mem_nhds (hφ.mapsTo h0))).hasDerivAt
  have hdφ_at : HasDerivAt φ (deriv φ 0) 0 :=
    (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hk : HasDerivAt (koebeTransform g φ)
      ((deriv g (φ 0) * deriv φ 0) / (deriv g (φ 0) * deriv φ 0)) 0 := by
    rw [koebeTransform_def]
    exact ((hdg_at.comp 0 hdφ_at).sub_const (g (φ 0))).div_const (deriv g (φ 0) * deriv φ 0)
  rw [hk.deriv, div_self (mul_ne_zero hdg hdφ0)]

/-- Agreement of left arguments on `Metric.ball (0 : ℂ) 1` transfers `koebeTransform` whenever
`φ` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem koebeTransform_congr_left {g₁ g₂ φ : ℂ → ℂ}
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1))
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    Set.EqOn (koebeTransform g₁ φ) (koebeTransform g₂ φ) (Metric.ball 0 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : deriv g₁ (φ 0) = deriv g₂ (φ 0) :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hmaps h0))).deriv_eq
  intro z hz
  simp only [koebeTransform_apply, heq (hmaps hz), heq (hmaps h0), hd]

/-- Agreement of right arguments on `Metric.ball (0 : ℂ) 1` transfers `koebeTransform`. -/
theorem koebeTransform_congr_right {g φ₁ φ₂ : ℂ → ℂ}
    (heq : Set.EqOn φ₁ φ₂ (Metric.ball 0 1)) :
    Set.EqOn (koebeTransform g φ₁) (koebeTransform g φ₂) (Metric.ball 0 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : deriv φ₁ 0 = deriv φ₂ 0 :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq
  intro z hz
  simp only [koebeTransform_apply, heq hz, heq h0, hd]

/-- Composition law for Koebe transforms on `Metric.ball (0 : ℂ) 1`: for locally univalent `g`
and unit-disc automorphisms `φ, ψ`, `(g_φ)_ψ = g_{φ ∘ ψ}` on `Metric.ball (0 : ℂ) 1`. -/
theorem koebeTransform_koebeTransform_eqOn {g φ ψ : ℂ → ℂ}
    (hg : IsLocallyUnivalent g) (hφ : IsUnitDiscAutomorphism φ)
    (hψ : IsUnitDiscAutomorphism ψ) :
    Set.EqOn (koebeTransform (koebeTransform g φ) ψ) (koebeTransform g (φ ∘ ψ))
      (Metric.ball 0 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ0 : ψ 0 ∈ Metric.ball (0 : ℂ) 1 := hψ.mapsTo h0
  have hφ0 : φ 0 ∈ Metric.ball (0 : ℂ) 1 := hφ.mapsTo h0
  have hφψ0 : φ (ψ 0) ∈ Metric.ball (0 : ℂ) 1 := hφ.mapsTo hψ0
  set C : ℂ := deriv g (φ 0) * deriv φ 0
  have hC_ne : C ≠ 0 := mul_ne_zero (hg.deriv_ne_zero hφ0) (hφ.deriv_ne_zero h0)
  have hd_h : deriv (koebeTransform g φ) (ψ 0) =
      deriv g (φ (ψ 0)) * deriv φ (ψ 0) / C := by
    have hdg_at : HasDerivAt g (deriv g (φ (ψ 0))) (φ (ψ 0)) :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hφψ0)).hasDerivAt
    have hdφ_at : HasDerivAt φ (deriv φ (ψ 0)) (ψ 0) :=
      (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hψ0)).hasDerivAt
    have hk : HasDerivAt (koebeTransform g φ)
        (deriv g (φ (ψ 0)) * deriv φ (ψ 0) / C) (ψ 0) := by
      rw [koebeTransform_def]
      exact ((hdg_at.comp (ψ 0) hdφ_at).sub_const (g (φ 0))).div_const C
    exact hk.deriv
  have hd_comp : deriv (φ ∘ ψ) 0 = deriv φ (ψ 0) * deriv ψ 0 := by
    have hdφ_at : HasDerivAt φ (deriv φ (ψ 0)) (ψ 0) :=
      (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hψ0)).hasDerivAt
    have hdψ_at : HasDerivAt ψ (deriv ψ 0) 0 :=
      (hψ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    exact (hdφ_at.comp 0 hdψ_at).deriv
  have hdg_ne : deriv g (φ (ψ 0)) ≠ 0 := hg.deriv_ne_zero hφψ0
  have hdφ_ne : deriv φ (ψ 0) ≠ 0 := hφ.deriv_ne_zero hψ0
  have hdψ_ne : deriv ψ 0 ≠ 0 := hψ.deriv_ne_zero h0
  intro z _
  simp only [koebeTransform_apply, Function.comp_apply, hd_h, hd_comp]
  change ((g (φ (ψ z)) - g (φ 0)) / C - (g (φ (ψ 0)) - g (φ 0)) / C) /
      (deriv g (φ (ψ 0)) * deriv φ (ψ 0) / C * deriv ψ 0) =
    (g (φ (ψ z)) - g (φ (ψ 0))) / (deriv g (φ (ψ 0)) * (deriv φ (ψ 0) * deriv ψ 0))
  field_simp [hC_ne, hdg_ne, hdφ_ne, hdψ_ne]
  ring

/-- `Complex.IsNormalizedLocallyUnivalent` is invariant under the Koebe transform by any
unit-disc automorphism. -/
theorem IsNormalizedLocallyUnivalent.koebeTransform {g φ : ℂ → ℂ}
    (hg : IsNormalizedLocallyUnivalent g) (hφ : IsUnitDiscAutomorphism φ) :
    IsNormalizedLocallyUnivalent (Complex.koebeTransform g φ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hC_ne : deriv g (φ 0) * deriv φ 0 ≠ 0 :=
    mul_ne_zero (hg.deriv_ne_zero (hφ.mapsTo h0)) (hφ.deriv_ne_zero h0)
  have hdiff : DifferentiableOn ℂ (Complex.koebeTransform g φ) (Metric.ball 0 1) := by
    rw [koebeTransform_def]
    exact ((hg.differentiableOn.comp hφ.differentiableOn hφ.mapsTo).sub_const
      (g (φ 0))).div_const _
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (Complex.koebeTransform g φ) z ≠ 0 := by
    intro z hz
    have hdg_at : HasDerivAt g (deriv g (φ z)) (φ z) :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hφ.mapsTo hz))).hasDerivAt
    have hdφ_at : HasDerivAt φ (deriv φ z) z :=
      (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hk : HasDerivAt (Complex.koebeTransform g φ)
        (deriv g (φ z) * deriv φ z / (deriv g (φ 0) * deriv φ 0)) z := by
      rw [koebeTransform_def]
      exact ((hdg_at.comp z hdφ_at).sub_const (g (φ 0))).div_const _
    rw [hk.deriv]
    exact div_ne_zero (mul_ne_zero (hg.deriv_ne_zero (hφ.mapsTo hz)) (hφ.deriv_ne_zero hz)) hC_ne
  exact isNormalizedLocallyUnivalent_iff.mpr
    ⟨isNormalizedAnalytic_iff.mpr
      ⟨hdiff, koebeTransform_zero g φ,
        deriv_koebeTransform_zero hg.differentiableOn hφ (hg.deriv_ne_zero (hφ.mapsTo h0))⟩,
     isLocallyUnivalent_iff.mpr ⟨hdiff, hd_ne⟩⟩

/-- `Complex.IsSchlicht` is invariant under the Koebe transform by any unit-disc automorphism. -/
theorem IsSchlicht.koebeTransform {g φ : ℂ → ℂ}
    (hg : IsSchlicht g) (hφ : IsUnitDiscAutomorphism φ) :
    IsSchlicht (Complex.koebeTransform g φ) := by
  have hgLU := hg.isNormalizedLocallyUnivalent
  have hKLU := hgLU.koebeTransform hφ
  refine isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hKLU.isNormalizedAnalytic, ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hC_ne : deriv g (φ 0) * deriv φ 0 ≠ 0 :=
    mul_ne_zero (hgLU.deriv_ne_zero (hφ.mapsTo h0)) (hφ.deriv_ne_zero h0)
  intro z₁ hz₁ z₂ hz₂ heq
  simp only [koebeTransform_apply] at heq
  have hdiv := (div_left_inj₀ hC_ne).mp heq
  have hgeq : g (φ z₁) = g (φ z₂) := by linear_combination hdiv
  exact hφ.injOn hz₁ hz₂ (hg.injOn (hφ.mapsTo hz₁) (hφ.mapsTo hz₂) hgeq)

/-- `Complex.IsConvexAnalytic` is invariant under the Koebe transform by any unit-disc
automorphism. -/
theorem IsConvexAnalytic.koebeTransform {g φ : ℂ → ℂ}
    (hg : IsConvexAnalytic g) (hφ : IsUnitDiscAutomorphism φ) :
    IsConvexAnalytic (Complex.koebeTransform g φ) := by
  refine isConvexAnalytic_iff_isSchlicht_convex_image_ball.mpr
    ⟨hg.isSchlicht.koebeTransform hφ, ?_⟩
  have hconv := hg.convex_image_ball
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨z₁, hz₁, rfl⟩
  rcases hy with ⟨z₂, hz₂, rfl⟩
  obtain ⟨w, hw, hgw⟩ := hconv ⟨φ z₁, hφ.mapsTo hz₁, rfl⟩ ⟨φ z₂, hφ.mapsTo hz₂, rfl⟩ ha hb hab
  have hw_img : w ∈ φ '' Metric.ball 0 1 := by
    rw [hφ.image_ball]
    exact hw
  rcases hw_img with ⟨z₃, hz₃, rfl⟩
  refine ⟨z₃, hz₃, ?_⟩
  simp only [koebeTransform_apply, Complex.real_smul]
  set C : ℂ := deriv g (φ 0) * deriv φ 0
  have hsmul : g (φ z₃) = (a : ℂ) * g (φ z₁) + (b : ℂ) * g (φ z₂) := by
    simpa [Complex.real_smul] using hgw
  have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  rw [hsmul]
  calc ((a : ℂ) * g (φ z₁) + (b : ℂ) * g (φ z₂) - g (φ 0)) / C
      = ((a : ℂ) * g (φ z₁) + (b : ℂ) * g (φ z₂) - ((a : ℂ) + (b : ℂ)) * g (φ 0)) / C := by
        rw [habC, one_mul]
    _ = (a : ℂ) * ((g (φ z₁) - g (φ 0)) / C) + (b : ℂ) * ((g (φ z₂) - g (φ 0)) / C) := by ring

/-- Explicit second Taylor coefficient of the Koebe transform of a locally univalent function by
the Möbius shift `w ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w)`:
$a_2(g_{\varphi_{z_0}}) = \frac{1}{2}(1 - |z_0|^2) P_g(z_0) - \overline{z_0}$. -/
theorem taylorCoeffZero_two_koebeTransform_moebius_add {g : ℂ → ℂ}
    (hg : IsLocallyUnivalent g) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    taylorCoeffZero
        (koebeTransform g (fun w : ℂ ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w))) 2 =
      (1 / 2 : ℂ) * (1 - (‖z₀‖ : ℂ) ^ 2) * preSchwarzian g z₀ - starRingEnd ℂ z₀ := by
  let φ : ℂ → ℂ := fun w ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w)
  have hφ_aut : IsUnitDiscAutomorphism φ := isUnitDiscAutomorphism_moebius_add hz₀
  have hφ_eq : φ = fun w : ℂ ↦ (w - (-z₀)) / (1 - starRingEnd ℂ (-z₀) * w) := by
    ext w
    simp [φ, sub_neg_eq_add]
  have hz_norm : ‖-z₀‖ < 1 := by simpa [mem_ball_zero_iff] using hz₀
  have hconj_mul : starRingEnd ℂ z₀ * z₀ = (‖z₀‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  have hd_φ : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) w := by
    intro w hw
    have hd := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z₀) w
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw).le hz_norm)
    rw [← hφ_eq] at hd
    exact hd.congr_deriv (by simp [hconj_mul])
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hφ0 : φ 0 = z₀ := by simp [φ]
  have hdφ0 : deriv φ 0 = 1 - (‖z₀‖ : ℂ) ^ 2 := by
    simpa using (hd_φ 0 h0).deriv
  have h1_sub_ne : (1 : ℂ) - (‖z₀‖ : ℂ) ^ 2 ≠ 0 := by
    rw [← hdφ0]
    exact hφ_aut.deriv_ne_zero h0
  have hdg_ne : deriv g z₀ ≠ 0 := hg.deriv_ne_zero hz₀
  let C : ℂ := deriv g z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)
  have hC_ne : C ≠ 0 := mul_ne_zero hdg_ne h1_sub_ne
  have hd_F : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (koebeTransform g φ)
        ((deriv g ∘ φ) w * ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C) w := by
    intro w hw
    have hdg := (hg.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hφ_aut.mapsTo hw))).hasDerivAt
    have hcomp := (hdg.comp w (hd_φ w hw)).sub_const (g (φ 0))
    have hk := hcomp.div_const (deriv g (φ 0) * deriv φ 0)
    simpa only [koebeTransform_def, Function.comp_apply, hφ0, hdφ0] using hk
  have hev : deriv (koebeTransform g φ) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ (deriv g ∘ φ) w *
        ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw using (hd_F w hw).deriv
  have hdf2 : HasDerivAt (deriv g ∘ φ)
      (deriv (deriv g) z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) 0 := by
    have h1 : HasDerivAt (deriv g) (deriv (deriv g) (φ 0)) (φ 0) := by
      rw [hφ0]
      exact ((hg.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz₀)).hasDerivAt
    have h2 := h1.comp 0 (hd_φ 0 h0)
    rw [hφ0] at h2
    exact h2.congr_deriv (by simp)
  have hd_phi2 : HasDerivAt (fun w : ℂ ↦ (1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2)
      (-2 * starRingEnd ℂ z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) 0 := by
    have plin : HasDerivAt (fun w : ℂ ↦ 1 + starRingEnd ℂ z₀ * w) (starRingEnd ℂ z₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ z₀)).const_add 1
    have p2 : HasDerivAt (fun w : ℂ ↦ (1 + starRingEnd ℂ z₀ * w) ^ 2)
        (2 * (1 + starRingEnd ℂ z₀ * 0) ^ 1 * starRingEnd ℂ z₀) 0 := plin.pow 2
    exact ((hasDerivAt_const (0 : ℂ) ((1 : ℂ) - (‖z₀‖ : ℂ) ^ 2)).div p2
      (by norm_num)).congr_deriv (by ring)
  have hprod : HasDerivAt
      (fun w ↦ (deriv g ∘ φ) w * ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C)
      (((deriv (deriv g) z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) *
          ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * 0) ^ 2) +
        (deriv g ∘ φ) 0 * (-2 * starRingEnd ℂ z₀ * (1 - (‖z₀‖ : ℂ) ^ 2))) / C) 0 :=
    (hdf2.mul hd_phi2).div_const C
  rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hprod.deriv,
    preSchwarzian_apply]
  simp only [Function.comp_apply, hφ0, mul_zero, add_zero, one_pow, div_one, Nat.factorial_two,
    Nat.cast_ofNat]
  dsimp only [C]
  field_simp [h1_sub_ne, hdg_ne]
  ring

end AutomorphismAndKoebe

/-! ### Linear-invariant families, order, and universal families -/

section LinearInvariantFamilies

/-- A set `M : Set (ℂ → ℂ)` is a linear-invariant family (Pommerenke) if every `g ∈ M` belongs
to `Complex.IsNormalizedLocallyUnivalent` and `M` is closed under Koebe transforms by all
holomorphic unit-disc automorphisms. -/
def IsLinearInvariantFamily (M : Set (ℂ → ℂ)) : Prop :=
  (∀ g ∈ M, IsNormalizedLocallyUnivalent g) ∧
    ∀ g ∈ M, ∀ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ → koebeTransform g φ ∈ M

/-- Definitional formula for `Complex.IsLinearInvariantFamily`. -/
theorem isLinearInvariantFamily_def {M : Set (ℂ → ℂ)} :
    IsLinearInvariantFamily M ↔
      (∀ g ∈ M, IsNormalizedLocallyUnivalent g) ∧
        ∀ g ∈ M, ∀ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ → koebeTransform g φ ∈ M :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsLinearInvariantFamily`. -/
@[simp, grind =]
theorem isLinearInvariantFamily_iff {M : Set (ℂ → ℂ)} :
    IsLinearInvariantFamily M ↔
      (∀ g ∈ M, IsNormalizedLocallyUnivalent g) ∧
        ∀ g ∈ M, ∀ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ → koebeTransform g φ ∈ M :=
  Iff.rfl

/-- Every member of a linear-invariant family belongs to
`Complex.IsNormalizedLocallyUnivalent`. -/
theorem IsLinearInvariantFamily.isNormalizedLocallyUnivalent {M : Set (ℂ → ℂ)}
    (hM : IsLinearInvariantFamily M) {g : ℂ → ℂ} (hg : g ∈ M) :
    IsNormalizedLocallyUnivalent g :=
  hM.1 g hg

/-- A linear-invariant family is closed under the Koebe transform by any unit-disc
automorphism. -/
theorem IsLinearInvariantFamily.koebeTransform_mem {M : Set (ℂ → ℂ)}
    (hM : IsLinearInvariantFamily M) {g φ : ℂ → ℂ} (hg : g ∈ M)
    (hφ : IsUnitDiscAutomorphism φ) : koebeTransform g φ ∈ M :=
  hM.2 g hg φ hφ

/-- The order of a linear-invariant family `M`: $\alpha(\mathfrak{M}) = \sup_{g \in \mathfrak{M}}
|a_2(g)|$. -/
noncomputable def lifOrder (M : Set (ℂ → ℂ)) : ℝ :=
  sSup {‖taylorCoeffZero g 2‖ | g ∈ M}

/-- Definitional formula for `Complex.lifOrder`. -/
theorem lifOrder_def (M : Set (ℂ → ℂ)) :
    lifOrder M = sSup {‖taylorCoeffZero g 2‖ | g ∈ M} := by
  rw [lifOrder]

/-- The order `Complex.lifOrder M` is always nonnegative. -/
theorem lifOrder_nonneg (M : Set (ℂ → ℂ)) : 0 ≤ lifOrder M := by
  rw [lifOrder_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- For every `g ∈ M`, `‖taylorCoeffZero g 2‖ ≤ lifOrder M` provided the set of second-coefficient
norms is bounded above. -/
theorem IsLinearInvariantFamily.norm_taylorCoeffZero_two_le_lifOrder {M : Set (ℂ → ℂ)}
    (hBdd : BddAbove {‖taylorCoeffZero g 2‖ | g ∈ M}) {g : ℂ → ℂ} (hg : g ∈ M) :
    ‖taylorCoeffZero g 2‖ ≤ lifOrder M := by
  rw [lifOrder_def]
  exact le_csSup hBdd ⟨g, hg, rfl⟩

/-- The universal linear-invariant family $\mathfrak{U}_\alpha$ of order $\le \alpha$: functions
`g ∈ IsNormalizedLocallyUnivalent` whose Koebe transforms all satisfy $|a_2(g_\varphi)| \le \alpha$.
-/
def universalLIF (α : ℝ) : Set (ℂ → ℂ) :=
  {g | IsNormalizedLocallyUnivalent g ∧
    ∀ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ → ‖taylorCoeffZero (koebeTransform g φ) 2‖ ≤ α}

/-- Definitional formula for `Complex.universalLIF`. -/
theorem universalLIF_def (α : ℝ) :
    universalLIF α =
      {g | IsNormalizedLocallyUnivalent g ∧
        ∀ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ →
          ‖taylorCoeffZero (koebeTransform g φ) 2‖ ≤ α} := by
  rw [universalLIF]

/-- Membership characterization for `Complex.universalLIF`. -/
@[simp, grind =]
theorem mem_universalLIF_iff {α : ℝ} {g : ℂ → ℂ} :
    g ∈ universalLIF α ↔
      IsNormalizedLocallyUnivalent g ∧
        ∀ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ →
          ‖taylorCoeffZero (koebeTransform g φ) 2‖ ≤ α := by
  rw [universalLIF]
  rfl

/-- For every `α : ℝ`, `Complex.universalLIF α` is a linear-invariant family. -/
theorem isLinearInvariantFamily_universalLIF (α : ℝ) :
    IsLinearInvariantFamily (universalLIF α) := by
  refine isLinearInvariantFamily_iff.mpr ⟨fun _ hg ↦ hg.1, fun g hg φ hφ ↦ ?_⟩
  refine mem_universalLIF_iff.mpr ⟨hg.1.koebeTransform hφ, fun ψ hψ ↦ ?_⟩
  have heq := koebeTransform_koebeTransform_eqOn hg.1.isLocallyUnivalent hφ hψ
  have hev : koebeTransform (koebeTransform g φ) ψ =ᶠ[𝓝 (0 : ℂ)] koebeTransform g (φ ∘ ψ) :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq 2, ← taylorCoeffZero_def]
  exact hg.2 (φ ∘ ψ) (hφ.comp hψ)

/-- Every member of `Complex.universalLIF α` has `‖taylorCoeffZero g 2‖ ≤ α`. -/
theorem bddAbove_norm_taylorCoeffZero_two_of_mem_universalLIF {α : ℝ} {g : ℂ → ℂ}
    (hg : g ∈ universalLIF α) : ‖taylorCoeffZero g 2‖ ≤ α := by
  have hid := hg.2 id isUnitDiscAutomorphism_id
  rwa [koebeTransform_id hg.1.map_zero hg.1.deriv_zero] at hid

/-- The set of second-coefficient norms of `Complex.universalLIF α` is bounded above by `α`. -/
theorem bddAbove_norm_taylorCoeffZero_two_universalLIF (α : ℝ) :
    BddAbove {‖taylorCoeffZero g 2‖ | g ∈ universalLIF α} :=
  ⟨α, fun _ ⟨_, hg, h⟩ ↦ h ▸ bddAbove_norm_taylorCoeffZero_two_of_mem_universalLIF hg⟩

/-- The schlicht class `{g | IsSchlicht g}` is a linear-invariant family. -/
theorem isLinearInvariantFamily_setOf_isSchlicht :
    IsLinearInvariantFamily {g | IsSchlicht g} :=
  isLinearInvariantFamily_iff.mpr
    ⟨fun _ hg ↦ hg.isNormalizedLocallyUnivalent, fun _ hg _ hφ ↦ hg.koebeTransform hφ⟩

/-- The order of the schlicht family is `2`: `lifOrder {g | IsSchlicht g} = 2`. -/
theorem lifOrder_setOf_isSchlicht : lifOrder {g | IsSchlicht g} = 2 := by
  rw [lifOrder_def]
  have hle : ∀ g ∈ {g : ℂ → ℂ | IsSchlicht g}, ‖taylorCoeffZero g 2‖ ≤ 2 := fun g hg ↦ by
    simpa [taylorCoeffZero_def] using norm_iteratedDeriv_two_zero_div_two_le_two hg
  have hbdd : BddAbove {‖taylorCoeffZero g 2‖ | g ∈ {g : ℂ → ℂ | IsSchlicht g}} :=
    ⟨2, fun _ ⟨g, hg, heq⟩ ↦ heq ▸ hle g hg⟩
  refine le_antisymm (csSup_le ⟨‖taylorCoeffZero id 2‖, id, isSchlicht_id, rfl⟩
    fun _ ⟨g, hg, heq⟩ ↦ heq ▸ hle g hg) (le_csSup hbdd ⟨koebeFun, isSchlicht_koebeFun, ?_⟩)
  have hk2 := iteratedDeriv_two_rotatedKoebeFun_zero 0
  have hkeq : rotatedKoebeFun 0 = koebeFun := funext rotatedKoebeFun_zero
  rw [hkeq] at hk2
  rw [taylorCoeffZero_def]
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  rw [hk2]
  simp

/-- The analytic convex class `{g | IsConvexAnalytic g}` is a linear-invariant family. -/
theorem isLinearInvariantFamily_setOf_isConvexAnalytic :
    IsLinearInvariantFamily {g | IsConvexAnalytic g} :=
  isLinearInvariantFamily_iff.mpr
    ⟨fun _ hg ↦ hg.isNormalizedLocallyUnivalent, fun _ hg _ hφ ↦ hg.koebeTransform hφ⟩

/-- Every analytic convex function `g` satisfies `‖taylorCoeffZero g 2‖ ≤ 1`. -/
theorem norm_taylorCoeffZero_two_le_one_of_isConvexAnalytic {g : ℂ → ℂ}
    (hg : IsConvexAnalytic g) : ‖taylorCoeffZero g 2‖ ≤ 1 := by
  let p : ℂ → ℂ := fun z ↦ 1 + z * preSchwarzian g z
  have hgLU := hg.isLocallyUnivalent
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (differentiableOn_id.mul hgLU.differentiableOn_preSchwarzian)
  have hp_car : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, fun z hz ↦ by
      simpa [p, preSchwarzian_apply, mul_div_assoc] using
        (hg.re_one_add_mul_deriv_div_pos hz).le⟩, by simp [p]⟩
  have hd_p0 : deriv p 0 = 2 * taylorCoeffZero g 2 := by
    have hpre_at : HasDerivAt (fun z ↦ z * preSchwarzian g z) (preSchwarzian g 0) 0 := by
      have hpre := (hgLU.differentiableOn_preSchwarzian.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      simpa using (hasDerivAt_id (0 : ℂ)).fun_mul hpre
    have hp_at : HasDerivAt p (preSchwarzian g 0) 0 := by
      simpa [p] using hpre_at.const_add 1
    rw [hp_at.deriv, preSchwarzian_apply, hg.isNormalizedAnalytic.deriv_zero, div_one,
      taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_one]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  have hbd := hp_car.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hbd
  rw [hd_p0, norm_mul, Complex.norm_ofNat] at hbd
  linarith

/-- The extremal convex function `z ↦ z / (1 - z)` has second Taylor coefficient `1`. -/
theorem taylorCoeffZero_div_one_sub_two :
    taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) 2 = 1 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else 1) * z ^ n) (z / (1 - z)) := by
    intro z hz
    have hg := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left z
    rw [← div_eq_mul_inv] at hg
    have hg' : HasSum (fun n : ℕ ↦ (1 : ℂ) * z ^ (n + 1)) (z / (1 - z)) := by
      refine hg.congr_fun fun n ↦ ?_
      rw [one_mul, pow_succ']
    rw [← hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else 1) * z ^ n)]
    simpa [Nat.succ_ne_zero] using hg'
  simpa using taylorCoeffZero_eq_of_hasSum_on_ball hsum 2

/-- The order of the analytic convex family is `1`: `lifOrder {g | IsConvexAnalytic g} = 1`. -/
theorem lifOrder_setOf_isConvexAnalytic : lifOrder {g | IsConvexAnalytic g} = 1 := by
  rw [lifOrder_def]
  have hbdd : BddAbove {‖taylorCoeffZero g 2‖ | g ∈ {g : ℂ → ℂ | IsConvexAnalytic g}} :=
    ⟨1, fun _ ⟨g, hg, heq⟩ ↦ heq ▸ norm_taylorCoeffZero_two_le_one_of_isConvexAnalytic hg⟩
  refine le_antisymm
    (csSup_le ⟨‖taylorCoeffZero id 2‖, id, isConvexAnalytic_id, rfl⟩
      fun _ ⟨g, hg, heq⟩ ↦ heq ▸ norm_taylorCoeffZero_two_le_one_of_isConvexAnalytic hg)
    (le_csSup hbdd ⟨fun z ↦ z / (1 - z), isConvexAnalytic_div_one_sub, ?_⟩)
  rw [taylorCoeffZero_div_one_sub_two, norm_one]

private lemma circleIntegrable_of_continuousOn_sphere {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {c : ℂ} {r : ℝ} (hf : ContinuousOn f (Metric.sphere c |r|)) :
    CircleIntegrable f c r :=
  ((hf.comp (continuous_circleMap c r).continuousOn
    fun θ _ ↦ circleMap_mem_sphere' c r θ).mono (Set.subset_univ _)).intervalIntegrable

private lemma one_le_of_isNormalizedLocallyUnivalent_koebeTransform_le {g : ℂ → ℂ}
    (hg : IsNormalizedLocallyUnivalent g) {α : ℝ}
    (hbound : ∀ φ : ℂ → ℂ, IsUnitDiscAutomorphism φ →
      ‖taylorCoeffZero (koebeTransform g φ) 2‖ ≤ α) : 1 ≤ α := by
  have hle_r : ∀ r : ℝ, 0 < r → r < 1 → r ≤ α := fun r hr0 hr1 ↦ by
    let F : ℂ → ℂ := fun z ↦
      (1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * preSchwarzian g z - starRingEnd ℂ z
    have hF_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ α := fun z hz ↦ by
      have hcoeff := taylorCoeffZero_two_koebeTransform_moebius_add hg.isLocallyUnivalent hz
      dsimp only [F]
      rw [← hcoeff]
      exact hbound _ (isUnitDiscAutomorphism_moebius_add hz)
    let c : ℂ := ((1 - r ^ 2 : ℝ) / 2 : ℂ)
    let H : ℂ → ℂ := fun z ↦ c * (z * preSchwarzian g z)
    have hPre_diff : DifferentiableOn ℂ (fun z ↦ z * preSchwarzian g z) (Metric.ball 0 1) :=
      differentiableOn_id.mul hg.isLocallyUnivalent.differentiableOn_preSchwarzian
    have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
      (differentiableOn_const c).mul hPre_diff
    have hsub_cl : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_closedBall_zero_iff, abs_of_pos hr0] at hz
      exact mem_ball_zero_iff.mpr (hz.trans_lt hr1)
    have hr_abs_ne : |r| ≠ 0 := (abs_pos.mpr hr0.ne').ne'
    have hH_dc : DiffContOnCl ℂ H (Metric.ball 0 |r|) :=
      ⟨hH_diff.mono (ball_subset_closedBall.trans hsub_cl), by
        rw [closure_ball (0 : ℂ) hr_abs_ne]
        exact hH_diff.continuousOn.mono hsub_cl⟩
    have havg_H : Real.circleAverage H 0 r = 0 := by
      rw [hH_dc.circleAverage]
      simp [H]
    have hF_sphere : Set.EqOn (fun z ↦ z * F z)
        (fun z ↦ H z - ((r ^ 2 : ℝ) : ℂ)) (Metric.sphere 0 |r|) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
      have hcz : z * starRingEnd ℂ z = (r : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, ofReal_pow]
      dsimp only [F, H, c]
      rw [hz]
      push_cast
      rw [← hcz]
      ring
    have hH_cont : ContinuousOn H (Metric.sphere 0 |r|) :=
      hH_diff.continuousOn.mono (sphere_subset_closedBall.trans hsub_cl)
    have havg_zF : Real.circleAverage (fun z ↦ z * F z) 0 r = -((r ^ 2 : ℝ) : ℂ) := by
      rw [Real.circleAverage_congr_sphere hF_sphere,
        Real.circleAverage_fun_sub (circleIntegrable_of_continuousOn_sphere hH_cont)
          (circleIntegrable_const _ _ _),
        havg_H, Real.circleAverage_const, zero_sub]
    have hnorm_zF_cont : ContinuousOn (fun z ↦ ‖z * F z‖) (Metric.sphere 0 |r|) := by
      have hsub : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 :=
        sphere_subset_closedBall.trans hsub_cl
      have hF_cont : ContinuousOn F (Metric.ball 0 1) :=
        (((continuousOn_const.sub
          ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.pow 2)).const_mul
          (1 / 2 : ℂ)).mul
          hg.isLocallyUnivalent.differentiableOn_preSchwarzian.continuousOn).sub
          continuous_conj.continuousOn
      exact (continuousOn_id.mul (hF_cont.mono hsub)).norm
    have havg_le : r ^ 2 ≤ α * r := by
      have h1 : r ^ 2 = ‖Real.circleAverage (fun z ↦ z * F z) 0 r‖ := by
        rw [havg_zF, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
      rw [h1]
      refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
      refine Real.circleAverage_mono_on_of_le_circle
        (circleIntegrable_of_continuousOn_sphere hnorm_zF_cont) fun z hz ↦ ?_
      have hznorm : ‖z‖ = r := by
        simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
      have hzball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hznorm ▸ hr1)
      rw [norm_mul, hznorm]
      calc r * ‖F z‖ ≤ r * α := mul_le_mul_of_nonneg_left (hF_bd z hzball) hr0.le
        _ = α * r := mul_comm r α
    exact le_of_mul_le_mul_left (by nlinarith : r * r ≤ r * α) hr0
  by_contra hlt
  push Not at hlt
  set r : ℝ := (max α 0 + 1) / 2 with hr_def
  have hr0 : 0 < r := by rw [hr_def]; linarith [le_max_right α 0]
  have hr1 : r < 1 := by rw [hr_def]; linarith [max_lt hlt zero_lt_one]
  have hle := hle_r r hr0 hr1
  rw [hr_def] at hle
  linarith [le_max_left α 0]

/-- **Pommerenke's lower bound for the order of a linear-invariant family:** every nonempty
linear-invariant family `M` with bounded second coefficients satisfies `1 ≤ lifOrder M`. -/
theorem one_le_lifOrder_of_isLinearInvariantFamily {M : Set (ℂ → ℂ)}
    (hM : IsLinearInvariantFamily M) (hne : M.Nonempty)
    (hbdd : BddAbove {‖taylorCoeffZero g 2‖ | g ∈ M}) : 1 ≤ lifOrder M := by
  obtain ⟨g, hg⟩ := hne
  exact one_le_of_isNormalizedLocallyUnivalent_koebeTransform_le
    (hM.isNormalizedLocallyUnivalent hg) fun φ hφ ↦
      IsLinearInvariantFamily.norm_taylorCoeffZero_two_le_lifOrder hbdd
        (hM.koebeTransform_mem hg hφ)

/-- **Universal LIF characterization of convex maps ($\mathfrak{U}_1 = \mathcal{C}$):** a
function `g` belongs to `Complex.IsConvexAnalytic` if and only if `g ∈ universalLIF 1`. -/
theorem isConvexAnalytic_iff_mem_universalLIF_one {g : ℂ → ℂ} :
    IsConvexAnalytic g ↔ g ∈ universalLIF 1 := by
  refine ⟨fun hg ↦ mem_universalLIF_iff.mpr
    ⟨hg.isNormalizedLocallyUnivalent, fun φ hφ ↦
      norm_taylorCoeffZero_two_le_one_of_isConvexAnalytic (hg.koebeTransform hφ)⟩, fun hg ↦ ?_⟩
  obtain ⟨hgLU, hbound⟩ := mem_universalLIF_iff.mp hg
  let q : ℂ → ℂ := fun z ↦ 1 + z * preSchwarzian g z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      (differentiableOn_id.mul hgLU.isLocallyUnivalent.differentiableOn_preSchwarzian)
  have hq_nonneg : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (q z).re := fun z hz ↦ by
    have hcoeff := taylorCoeffZero_two_koebeTransform_moebius_add hgLU.isLocallyUnivalent hz
    have hle := hbound _ (isUnitDiscAutomorphism_moebius_add hz)
    rw [hcoeff] at hle
    let t : ℝ := 1 - ‖z‖ ^ 2
    let w : ℂ := preSchwarzian g z
    let u : ℂ := ((t / 2 : ℝ) : ℂ) * w - starRingEnd ℂ z
    have ht_pos : 0 < t := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have hu_sq : normSq u ≤ 1 := by
      rw [normSq_eq_norm_sq]
      have hu_le : ‖u‖ ≤ 1 := by
        convert hle using 2
        simp only [u, t, w]
        push_cast
        ring
      nlinarith [norm_nonneg u]
    have hu_expand : normSq u = (t ^ 2 / 4) * normSq w - t * (z * w).re + ‖z‖ ^ 2 := by
      have hconj : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
      have hprod : u * starRingEnd ℂ u =
          ((t ^ 2 / 4 : ℝ) : ℂ) * (w * starRingEnd ℂ w) -
            ((t / 2 : ℝ) : ℂ) * (z * w + starRingEnd ℂ (z * w)) + (‖z‖ : ℂ) ^ 2 := by
        dsimp only [u]
        rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, map_mul]
        push_cast
        calc (((t : ℂ) / 2) * w - starRingEnd ℂ z) * (((t : ℂ) / 2) * starRingEnd ℂ w - z)
            = ((t : ℂ) ^ 2 / 4) * (w * starRingEnd ℂ w) -
                ((t : ℂ) / 2) * (z * w + starRingEnd ℂ z * starRingEnd ℂ w) +
                starRingEnd ℂ z * z := by ring
          _ = _ := by rw [hconj]
      have hre : (u * starRingEnd ℂ u).re = normSq u := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      have hre_w : (w * starRingEnd ℂ w).re = normSq w := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      have hre_zw : (z * w + starRingEnd ℂ (z * w)).re = 2 * (z * w).re := by
        simp [add_re, conj_re]; ring
      rw [← hre, hprod]
      simp only [add_re, sub_re, re_ofReal_mul, hre_w, hre_zw, ← ofReal_pow, ofReal_re]
      ring
    have hmul_nonneg : 0 ≤ t * (q z).re := by
      have hqre : (q z).re = 1 + (z * w).re := by simp [q, w]
      rw [hqre]
      have hsq_nonneg : 0 ≤ (t ^ 2 / 4) * normSq w :=
        mul_nonneg (div_nonneg (sq_nonneg t) (by norm_num)) (normSq_nonneg w)
      dsimp only [t] at hu_expand hsq_nonneg ⊢
      linarith
    exact (mul_nonneg_iff_of_pos_left ht_pos).mp hmul_nonneg
  have hcar : IsNormalizedCaratheodory q := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hq_diff, hq_nonneg⟩, by simp [q]⟩
  refine isConvexAnalytic_iff.mpr ⟨hgLU.isNormalizedAnalytic, fun _ hz ↦ hgLU.deriv_ne_zero hz,
    fun z hz ↦ ?_⟩
  simpa [q, preSchwarzian_apply, mul_div_assoc] using hcar.re_pos hz

/-- Set equality $\mathfrak{U}_1 = \mathcal{C}$. -/
theorem universalLIF_one_eq_setOf_isConvexAnalytic :
    universalLIF 1 = {g | IsConvexAnalytic g} := by
  ext g
  exact isConvexAnalytic_iff_mem_universalLIF_one.symm

/-- For every `α < 1`, the universal linear-invariant family `Complex.universalLIF α` is empty. -/
theorem universalLIF_eq_empty_of_lt_one {α : ℝ} (hα : α < 1) : universalLIF α = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  have h1 : 1 ≤ α := one_le_of_isNormalizedLocallyUnivalent_koebeTransform_le hg.1 hg.2
  linarith

/-- Negative witness: `{id}` is not a linear-invariant family. -/
theorem not_isLinearInvariantFamily_singleton_id :
    ¬ IsLinearInvariantFamily ({id} : Set (ℂ → ℂ)) := by
  intro hM
  have hz₀ : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hmem : koebeTransform id (fun w : ℂ ↦ (w + (1 / 2 : ℂ)) /
      (1 + starRingEnd ℂ (1 / 2 : ℂ) * w)) ∈ ({id} : Set (ℂ → ℂ)) :=
    hM.koebeTransform_mem rfl (isUnitDiscAutomorphism_moebius_add hz₀)
  rw [Set.mem_singleton_iff] at hmem
  have hcoeff := taylorCoeffZero_two_koebeTransform_moebius_add isLocallyUnivalent_id hz₀
  rw [hmem, preSchwarzian_id, mul_zero, zero_sub] at hcoeff
  have hid2 : taylorCoeffZero id 2 = 0 := by
    simp [taylorCoeffZero_def, iteratedDeriv_succ]
  rw [hid2] at hcoeff
  norm_num at hcoeff

/-- Positive non-vacuity witness for `Complex.IsLinearInvariantFamily`. -/
theorem exists_isLinearInvariantFamily : ∃ M : Set (ℂ → ℂ), IsLinearInvariantFamily M :=
  ⟨{g | IsConvexAnalytic g}, isLinearInvariantFamily_setOf_isConvexAnalytic⟩

/-- Negative non-tautology witness for `Complex.IsLinearInvariantFamily`. -/
theorem exists_not_isLinearInvariantFamily : ∃ M : Set (ℂ → ℂ), ¬ IsLinearInvariantFamily M :=
  ⟨{id}, not_isLinearInvariantFamily_singleton_id⟩

/-- Positive non-vacuity witness for `Complex.universalLIF 1`. -/
theorem exists_mem_universalLIF_one : ∃ g : ℂ → ℂ, g ∈ universalLIF 1 :=
  ⟨id, isConvexAnalytic_iff_mem_universalLIF_one.mp isConvexAnalytic_id⟩

/-- Negative non-tautology witness for `Complex.universalLIF 1`. -/
theorem exists_not_mem_universalLIF_one : ∃ g : ℂ → ℂ, g ∉ universalLIF 1 :=
  ⟨fun _ ↦ 0, fun hg ↦
    not_isConvexAnalytic_const 0 (isConvexAnalytic_iff_mem_universalLIF_one.mpr hg)⟩

end LinearInvariantFamilies

/-! ### Logarithmic derivative family $\mathfrak{L}\mathfrak{M}$ -/

section LogDerivFamily

/-- Predicate `IsLogDerivOf g f`: `f` is a normalized holomorphic logarithm of `deriv g` on
`Metric.ball (0 : ℂ) 1`, meaning `DifferentiableOn ℂ f (Metric.ball 0 1)`, `f 0 = 0`, and
`Complex.exp (f z) = deriv g z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsLogDerivOf (g f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (f z) = deriv g z

/-- Definitional formula for `Complex.IsLogDerivOf`. -/
theorem isLogDerivOf_def {g f : ℂ → ℂ} :
    IsLogDerivOf g f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (f z) = deriv g z :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsLogDerivOf`. -/
@[simp, grind =]
theorem isLogDerivOf_iff {g f : ℂ → ℂ} :
    IsLogDerivOf g f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (f z) = deriv g z :=
  Iff.rfl

/-- If `IsLogDerivOf g f`, then `f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLogDerivOf.differentiableOn {g f : ℂ → ℂ} (hf : IsLogDerivOf g f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.1

/-- If `IsLogDerivOf g f`, then `f 0 = 0`. -/
theorem IsLogDerivOf.map_zero {g f : ℂ → ℂ} (hf : IsLogDerivOf g f) : f 0 = 0 :=
  hf.2.1

/-- If `IsLogDerivOf g f`, then `Complex.exp (f z) = deriv g z` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsLogDerivOf.exp_eq_deriv {g f : ℂ → ℂ} (hf : IsLogDerivOf g f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : Complex.exp (f z) = deriv g z :=
  hf.2.2 z hz

/-- `Complex.IsLogDerivOf` is preserved by agreement of both arguments on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsLogDerivOf.congr {g₁ g₂ f₁ f₂ : ℂ → ℂ} (hf : IsLogDerivOf g₁ f₁)
    (hg_eq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) (hf_eq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsLogDerivOf g₂ f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨hf.differentiableOn.congr hf_eq.symm, by rw [← hf_eq h0, hf.map_zero], fun z hz ↦ ?_⟩
  rw [← hf_eq hz, hf.exp_eq_deriv hz,
    (hg_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

/-- If `IsLogDerivOf g f`, then `deriv f z = preSchwarzian g z` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsLogDerivOf.deriv_eq_preSchwarzian {g f : ℂ → ℂ} (hf : IsLogDerivOf g f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z = preSchwarzian g z := by
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hev : (fun w ↦ Complex.exp (f w)) =ᶠ[𝓝 z] deriv g :=
    Filter.eventually_of_mem hball fun w hw ↦ hf.exp_eq_deriv hw
  have hLHS : HasDerivAt (fun w ↦ Complex.exp (f w)) (Complex.exp (f z) * deriv f z) z :=
    (hf.differentiableOn.differentiableAt hball).hasDerivAt.cexp
  have hEq : Complex.exp (f z) * deriv f z = deriv (deriv g) z :=
    hLHS.deriv.symm.trans hev.deriv_eq
  rw [preSchwarzian_apply, ← hf.exp_eq_deriv hz, ← hEq,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Every `g ∈ IsNormalizedLocallyUnivalent` admits a normalized holomorphic logarithm of
`deriv g` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedLocallyUnivalent.exists_isLogDerivOf {g : ℂ → ℂ}
    (hg : IsNormalizedLocallyUnivalent g) : ∃ f : ℂ → ℂ, IsLogDerivOf g f := by
  have hgd : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) :=
    hg.differentiableOn.deriv isOpen_ball
  obtain ⟨H, hH⟩ :=
    ((hgd.deriv isOpen_ball).div hgd fun _ hz ↦ hg.deriv_ne_zero hz).isExactOn_ball
  let f : ℂ → ℂ := fun z ↦ H z - H 0
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (deriv (deriv g) z / deriv g z) z := fun z hz ↦
    (hH z hz).sub_const (H 0)
  let k : ℂ → ℂ := fun z ↦ deriv g z * Complex.exp (-f z)
  have hk_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦
    (((hgd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hf_d z hz).neg.cexp).congr_deriv
      (by have := hg.deriv_ne_zero hz; field_simp [this]; ring)
  have hk0 : k 0 = 1 := by simp [k, f, hg.deriv_zero]
  refine ⟨f, fun z hz ↦ (hf_d z hz).differentiableAt.differentiableWithinAt,
    by simp [f], fun z hz ↦ ?_⟩
  have hkz : deriv g z * Complex.exp (-f z) = 1 :=
    (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hk_d w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hk_d w hw).deriv) hz (mem_ball_self one_pos)).trans hk0
  rw [← one_mul (Complex.exp (f z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

/-- Uniqueness of the normalized holomorphic logarithm of `deriv g` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLogDerivOf.eqOn_ball {g f₁ f₂ : ℂ → ℂ} (h₁ : IsLogDerivOf g f₁)
    (h₂ : IsLogDerivOf g f₂) : Set.EqOn f₁ f₂ (Metric.ball 0 1) := by
  let d : ℂ → ℂ := fun z ↦ f₁ z - f₂ z
  have hd_diff : DifferentiableOn ℂ d (Metric.ball 0 1) :=
    h₁.differentiableOn.sub h₂.differentiableOn
  have hexp_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (d z) = 1 := fun z hz ↦ by
    rw [show d z = f₁ z - f₂ z by rfl, Complex.exp_sub, h₁.exp_eq_deriv hz, h₂.exp_eq_deriv hz,
      div_self (by rw [← h₁.exp_eq_deriv hz]; exact Complex.exp_ne_zero _)]
  have hd_deriv_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv d z = 0 := fun z hz ↦ by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hcexp : HasDerivAt (fun w ↦ Complex.exp (d w)) (Complex.exp (d z) * deriv d z) z :=
      (hd_diff.differentiableAt hball).hasDerivAt.cexp
    have hev : (fun w ↦ Complex.exp (d w)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem hball hexp_one
    have heq := hcexp.deriv.symm.trans (hev.deriv_eq.trans (deriv_const z (1 : ℂ)))
    exact (mul_eq_zero.mp heq).resolve_left (Complex.exp_ne_zero _)
  intro z hz
  have hdz : d z = d 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hd_diff hd_deriv_zero hz (mem_ball_self one_pos)
  have hd0 : d 0 = 0 := by simp [d, h₁.map_zero, h₂.map_zero]
  exact sub_eq_zero.mp (hdz.trans hd0)

/-- Canonical branch `log g'` on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, chosen via
`Classical.choose` when `∃ f, IsLogDerivOf g f` and defaulting to `0` otherwise. -/
noncomputable def logDerivBranch (g : ℂ → ℂ) : ℂ → ℂ := by
  classical exact if h : ∃ f : ℂ → ℂ, IsLogDerivOf g f then Classical.choose h else 0

/-- For `g ∈ Complex.IsNormalizedLocallyUnivalent`, `Complex.logDerivBranch g` satisfies
`Complex.IsLogDerivOf g (logDerivBranch g)`. -/
theorem IsNormalizedLocallyUnivalent.isLogDerivOf_logDerivBranch {g : ℂ → ℂ}
    (hg : IsNormalizedLocallyUnivalent g) : IsLogDerivOf g (logDerivBranch g) := by
  classical
  have hex : ∃ f : ℂ → ℂ, IsLogDerivOf g f := hg.exists_isLogDerivOf
  simp only [logDerivBranch, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Every `f` satisfying `IsLogDerivOf g f` agrees with `Complex.logDerivBranch g` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsLogDerivOf.eqOn_logDerivBranch {g f : ℂ → ℂ} (hf : IsLogDerivOf g f) :
    Set.EqOn f (logDerivBranch g) (Metric.ball 0 1) := by
  classical
  have hex : ∃ f' : ℂ → ℂ, IsLogDerivOf g f' := ⟨f, hf⟩
  have hspec : IsLogDerivOf g (logDerivBranch g) := by
    simp only [logDerivBranch, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  exact hf.eqOn_ball hspec

/-- The logarithmic derivative family
$\mathfrak{L}\mathfrak{M} = \{\log g' : g \in \mathfrak{M}\}$ associated to `M : Set (ℂ → ℂ)`. -/
def logDerivFamily (M : Set (ℂ → ℂ)) : Set (ℂ → ℂ) :=
  {f | ∃ g ∈ M, IsLogDerivOf g f}

/-- Definitional formula for `Complex.logDerivFamily`. -/
theorem logDerivFamily_def (M : Set (ℂ → ℂ)) :
    logDerivFamily M = {f | ∃ g ∈ M, IsLogDerivOf g f} := by
  rw [logDerivFamily]

/-- Membership characterization for `Complex.logDerivFamily`. -/
@[simp, grind =]
theorem mem_logDerivFamily_iff {M : Set (ℂ → ℂ)} {f : ℂ → ℂ} :
    f ∈ logDerivFamily M ↔ ∃ g ∈ M, IsLogDerivOf g f := by
  rw [logDerivFamily]
  rfl

/-- **Logarithmic derivative coefficient bound for convex functions:** for every
`g ∈ Complex.IsConvexAnalytic` and `f` with `IsLogDerivOf g f`, the Taylor coefficients of `f` at
`0` satisfy `‖taylorCoeffZero f n‖ ≤ 2 / (n : ℝ)` for every `n ≥ 1`. -/
theorem norm_taylorCoeffZero_le_two_div_of_isLogDerivOf_isConvexAnalytic {g f : ℂ → ℂ}
    (hg : IsConvexAnalytic g) (hf : IsLogDerivOf g f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ 2 / (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let p : ℂ → ℂ := fun z ↦ 1 + z * deriv f z
  have hdf_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (differentiableOn_id.mul hdf_diff)
  have hp_eq : Set.EqOn p (fun z ↦ 1 + z * preSchwarzian g z) (Metric.ball 0 1) := fun z hz ↦ by
    dsimp only [p]
    rw [hf.deriv_eq_preSchwarzian hz]
  have hp_car : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, fun z hz ↦ by
      rw [hp_eq hz]
      dsimp only
      rw [preSchwarzian_apply, ← mul_div_assoc]
      exact (hg.re_one_add_mul_deriv_div_pos hz).le⟩, by simp [p]⟩
  have hp_coeff : taylorCoeffZero p (k + 1) =
      ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) := by
    have hderiv_id : iteratedDeriv (k + 1) p 0 =
        iteratedDeriv (k + 1) (fun z : ℂ ↦ z * deriv f z) 0 := by
      have hconst : ContDiffAt ℂ (k + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 := contDiffAt_const
      have hmul_cd : ContDiffAt ℂ (k + 1) (fun z : ℂ ↦ z * deriv f z) 0 :=
        ((differentiableOn_id.mul hdf_diff).analyticAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt.of_le le_top
      have hc0 : iteratedDeriv (k + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := by
        simp [iteratedDeriv_const]
      change iteratedDeriv (k + 1) ((fun _ : ℂ ↦ (1 : ℂ)) + fun z : ℂ ↦ z * deriv f z) 0 = _
      rw [iteratedDeriv_add hconst hmul_cd, hc0, zero_add]
    rw [taylorCoeffZero_def, hderiv_id, ← taylorCoeffZero_def,
      taylorCoeffZero_id_mul_succ hdf_diff k, taylorCoeffZero_deriv f k]
  have hbd := hp_car.norm_iteratedDeriv_zero_div_factorial_le (n := k + 1) (Nat.succ_pos k)
  rw [← taylorCoeffZero_def, hp_coeff, norm_mul, Complex.norm_natCast] at hbd
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < (k + 1 : ℕ))).mpr hbd

/-- The extremal convex function `z ↦ z / (1 - z)` has normalized logarithmic derivative
`z ↦ -2 * Complex.log (1 - z)`. -/
theorem isLogDerivOf_div_one_sub_neg_two_log :
    IsLogDerivOf (fun z : ℂ ↦ z / (1 - z)) (fun z : ℂ ↦ -2 * Complex.log (1 - z)) := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun _ hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := fun z hz ↦
    Or.inl (by
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm z, mem_ball_zero_iff.mp hz])
  have hdf_log : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ -2 * Complex.log (1 - w)) (2 * (1 - z)⁻¹) z := fun z hz ↦
    (((Complex.hasDerivAt_log (hslit z hz)).comp z
      ((hasDerivAt_id z).const_sub (1 : ℂ))).const_mul (-2 : ℂ)).congr_deriv (by ring)
  have hdg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ w / (1 - w)) (((1 - z) ^ 2)⁻¹) z := fun z hz ↦
    ((hasDerivAt_id z).fun_div ((hasDerivAt_id z).const_sub (1 : ℂ)) (hne z hz)).congr_deriv
      (by simp only [id_eq]; field_simp [hne z hz]; ring)
  refine isLogDerivOf_iff.mpr ⟨fun z hz ↦ (hdf_log z hz).differentiableAt.differentiableWithinAt,
    by simp, fun z hz ↦ ?_⟩
  rw [(hdg z hz).deriv, show (-2 : ℂ) * Complex.log (1 - z) =
    -(Complex.log (1 - z) + Complex.log (1 - z)) by ring, Complex.exp_neg, Complex.exp_add,
    Complex.exp_log (hne z hz), sq]

/-- Power series expansion of `z ↦ -2 * Complex.log (1 - z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_neg_two_log_one_sub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (2 / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)) (-2 * Complex.log (1 - z)) := by
  have hlog := (Complex.hasSum_taylorSeries_neg_log' (mem_ball_zero_iff.mp hz)).mul_left (2 : ℂ)
  rw [show (-2 : ℂ) * Complex.log (1 - z) = 2 * -Complex.log (1 - z) by ring]
  refine hlog.congr_fun fun n ↦ ?_
  push_cast
  ring

/-- Exact Taylor coefficients of `z ↦ -2 * Complex.log (1 - z)` at `0` for positive indices. -/
theorem taylorCoeffZero_neg_two_log_one_sub_succ (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ -2 * Complex.log (1 - z)) (n + 1) =
      2 / ((n + 1 : ℕ) : ℂ) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ) else 2 / (m : ℂ)) * z ^ m)
        (-2 * Complex.log (1 - z)) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1]
    simpa [Nat.succ_ne_zero] using hasSum_neg_two_log_one_sub hz
  simpa using taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

/-- Sharpness evaluation:
`‖taylorCoeffZero (fun z ↦ -2 * Complex.log (1 - z)) (n + 1)‖ = 2 / (n + 1)`. -/
theorem norm_taylorCoeffZero_neg_two_log_one_sub_succ (n : ℕ) :
    ‖taylorCoeffZero (fun z : ℂ ↦ -2 * Complex.log (1 - z)) (n + 1)‖ =
      2 / ((n + 1 : ℕ) : ℝ) := by
  rw [taylorCoeffZero_neg_two_log_one_sub_succ, norm_div, Complex.norm_ofNat,
    Complex.norm_natCast]

/-- Positive non-vacuity witness for `Complex.IsLogDerivOf`. -/
theorem exists_isLogDerivOf : ∃ g f : ℂ → ℂ, IsLogDerivOf g f :=
  ⟨id, fun _ ↦ 0, differentiableOn_const 0, rfl, fun _ _ ↦ by simp⟩

/-- Negative non-tautology witness for `Complex.IsLogDerivOf`. -/
theorem exists_not_isLogDerivOf : ∃ g f : ℂ → ℂ, ¬ IsLogDerivOf g f :=
  ⟨id, fun _ ↦ 1, fun h ↦ one_ne_zero h.map_zero⟩

/-- Positive non-vacuity witness for `logDerivFamily {g | IsConvexAnalytic g}`. -/
theorem exists_mem_logDerivFamily_setOf_isConvexAnalytic :
    ∃ f : ℂ → ℂ, f ∈ logDerivFamily {g | IsConvexAnalytic g} :=
  ⟨fun _ ↦ 0, id, isConvexAnalytic_id, differentiableOn_const 0, rfl, fun _ _ ↦ by simp⟩

/-- Negative non-tautology witness: the constant `1` does not belong to
`logDerivFamily {g | IsConvexAnalytic g}`. -/
theorem not_mem_logDerivFamily_setOf_isConvexAnalytic_const_one :
    (fun _ : ℂ ↦ (1 : ℂ)) ∉ logDerivFamily {g | IsConvexAnalytic g} := by
  rintro ⟨_, _, hf⟩
  exact one_ne_zero hf.map_zero

end LogDerivFamily

end Complex
