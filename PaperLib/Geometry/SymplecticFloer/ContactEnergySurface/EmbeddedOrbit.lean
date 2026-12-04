module

public import PaperLib.Geometry.SymplecticFloer.WeinsteinConjecture.Basic

import TauCeti.Geometry.Contact.PeriodBound
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Embedded Closed Reeb Orbits, Minimal Periods, and ECH Weyl Obstruction

This module develops foundations under standard Lean axioms for embedded (simple) closed Reeb
orbits and pairs of
geometrically distinct closed Reeb orbits on contact manifolds, extracted from
`PaperLib.Geometry.SymplecticFloer.ContactEnergySurface`:

1. **Embedded closed Reeb orbits**: `SmoothForm.IsEmbeddedClosedReebOrbit`,
   `SmoothForm.HasEmbeddedClosedReebOrbit`, and
   `SmoothForm.HasTwoGeometricallyDistinctClosedReebOrbits`, with definitional and `@[simp]` APIs.
2. **Scaling and diffeomorphism invariance**: nonzero constant rescaling and smooth diffeomorphism
   pullback preserve and reflect both single and pairs of geometrically distinct embedded closed
   Reeb orbits.
3. **Under standard Lean axioms, minimal-period reduction**: on any compact boundaryless Hausdorff
   smooth manifold, a
   contact form admits a closed Reeb orbit if and only if it admits an embedded closed Reeb orbit
   of minimal positive period
   (`SmoothForm.IsContactForm.hasClosedReebOrbit_iff_hasEmbeddedClosedReebOrbit`).
4. **ECH Weyl-asymptotics obstruction**: a strictly increasing real sequence with $c_k / \sqrt{k}$
   converging cannot consist solely of integer multiples of a single positive period
   (`not_subset_multiples_of_ech_weyl_asymptotics`).

## Main declarations

- `TauCeti.injOn_Ioc_neg_of_periodic`
- `TauCeti.SmoothForm.IsEmbeddedClosedReebOrbit` (`_def`, `_iff`)
- `TauCeti.SmoothForm.HasEmbeddedClosedReebOrbit` (`_def`, `_iff`, `.hasClosedReebOrbit`)
- `TauCeti.SmoothForm.HasTwoGeometricallyDistinctClosedReebOrbits` (`_def`, `_iff`,
  `.hasEmbeddedClosedReebOrbit`, `.hasClosedReebOrbit`)
- `TauCeti.SmoothForm.IsContactForm.hasEmbeddedClosedReebOrbit_smul_iff`
- `TauCeti.SmoothForm.IsContactForm.hasTwoGeometricallyDistinctClosedReebOrbits_smul_iff`
- `TauCeti.SmoothForm.IsContactForm.hasClosedReebOrbit_iff_hasEmbeddedClosedReebOrbit`
- `TauCeti.SmoothForm.IsContactForm.hasEmbeddedClosedReebOrbit_mpullback_iff`
- `TauCeti.SmoothForm.IsContactForm.hasTwoGeometricallyDistinctClosedReebOrbits_mpullback_iff`
- `TauCeti.not_subset_multiples_of_ech_weyl_asymptotics`
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- A `T`-periodic curve injective on `[0, T)` is also injective on `(-T, 0]`. -/
theorem injOn_Ioc_neg_of_periodic {X : Type*} {γ : ℝ → X} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T) (hinj : Set.InjOn γ (Ico 0 T)) :
    Set.InjOn γ (Ioc (-T) 0) := by
  intro u₁ hu₁ u₂ hu₂ heq
  rcases eq_or_lt_of_le hu₁.2 with rfl | h1 <;> rcases eq_or_lt_of_le hu₂.2 with rfl | h2
  · rfl
  · linarith [hinj ⟨le_rfl, hT⟩ ⟨by linarith [hu₂.1], by linarith⟩ (heq.trans (hper u₂).symm),
      hu₂.1]
  · linarith [hinj ⟨by linarith [hu₁.1], by linarith⟩ ⟨le_rfl, hT⟩ ((hper u₁).trans heq), hu₁.1]
  · exact add_right_cancel (hinj ⟨by linarith [hu₁.1], by linarith⟩
      ⟨by linarith [hu₂.1], by linarith⟩ ((hper u₁).trans (heq.trans (hper u₂).symm)))

namespace SmoothForm
section EmbeddedAPI

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- A curve $\gamma \colon \mathbb{R} \to M$ with period $T > 0$ is an **embedded (simple) closed
Reeb orbit** of $\alpha \in \Omega^1(M)$ if it is a global integral curve of $R_\alpha$, is
$T$-periodic, and is injective on $[0, T)$. -/
def IsEmbeddedClosedReebOrbit (α : SmoothForm I M ℝ 1) (γ : ℝ → M) (T : ℝ) : Prop :=
  0 < T ∧ IsMIntegralCurve γ α.reebVectorField ∧ Function.Periodic γ T ∧
    Set.InjOn γ (Set.Ico 0 T)

/-- Definitional unfolding of `IsEmbeddedClosedReebOrbit`. -/
theorem isEmbeddedClosedReebOrbit_def (α : SmoothForm I M ℝ 1) (γ : ℝ → M) (T : ℝ) :
    α.IsEmbeddedClosedReebOrbit γ T ↔
      0 < T ∧ IsMIntegralCurve γ α.reebVectorField ∧ Function.Periodic γ T ∧
        Set.InjOn γ (Set.Ico 0 T) := Iff.rfl

/-- Characterization of `IsEmbeddedClosedReebOrbit`. -/
@[simp, grind =]
theorem isEmbeddedClosedReebOrbit_iff {α : SmoothForm I M ℝ 1} {γ : ℝ → M} {T : ℝ} :
    α.IsEmbeddedClosedReebOrbit γ T ↔
      0 < T ∧ IsMIntegralCurve γ α.reebVectorField ∧ Function.Periodic γ T ∧
        Set.InjOn γ (Set.Ico 0 T) := Iff.rfl

/-- A smooth one-form $\alpha \in \Omega^1(M)$ **admits an embedded closed Reeb orbit** if there
exist $\gamma \colon \mathbb{R} \to M$ and $T > 0$ forming a simple closed Reeb orbit. -/
def HasEmbeddedClosedReebOrbit (α : SmoothForm I M ℝ 1) : Prop :=
  ∃ γ T, α.IsEmbeddedClosedReebOrbit γ T

/-- Definitional unfolding of `HasEmbeddedClosedReebOrbit`. -/
theorem hasEmbeddedClosedReebOrbit_def (α : SmoothForm I M ℝ 1) :
    α.HasEmbeddedClosedReebOrbit ↔ ∃ γ T, α.IsEmbeddedClosedReebOrbit γ T := Iff.rfl

/-- Characterization of `HasEmbeddedClosedReebOrbit`. -/
@[simp, grind =]
theorem hasEmbeddedClosedReebOrbit_iff {α : SmoothForm I M ℝ 1} :
    α.HasEmbeddedClosedReebOrbit ↔ ∃ γ T, α.IsEmbeddedClosedReebOrbit γ T := Iff.rfl

/-- Every embedded closed Reeb orbit is in particular a closed Reeb orbit. -/
theorem HasEmbeddedClosedReebOrbit.hasClosedReebOrbit {α : SmoothForm I M ℝ 1}
    (h : α.HasEmbeddedClosedReebOrbit) : α.HasClosedReebOrbit := by
  obtain ⟨γ, T, hT, hγ, hper, -⟩ := h
  exact hasClosedReebOrbit_iff.2 ⟨T, γ, hT, hγ, hper⟩

/-- A smooth one-form $\alpha \in \Omega^1(M)$ **admits two geometrically distinct closed Reeb
orbits** if it carries two embedded closed Reeb orbits whose images in $M$ are disjoint. -/
def HasTwoGeometricallyDistinctClosedReebOrbits (α : SmoothForm I M ℝ 1) : Prop :=
  ∃ γ₁ T₁ γ₂ T₂, α.IsEmbeddedClosedReebOrbit γ₁ T₁ ∧ α.IsEmbeddedClosedReebOrbit γ₂ T₂ ∧
    Disjoint (Set.range γ₁) (Set.range γ₂)

/-- Definitional unfolding of `HasTwoGeometricallyDistinctClosedReebOrbits`. -/
theorem hasTwoGeometricallyDistinctClosedReebOrbits_def (α : SmoothForm I M ℝ 1) :
    α.HasTwoGeometricallyDistinctClosedReebOrbits ↔
      ∃ γ₁ T₁ γ₂ T₂, α.IsEmbeddedClosedReebOrbit γ₁ T₁ ∧ α.IsEmbeddedClosedReebOrbit γ₂ T₂ ∧
        Disjoint (Set.range γ₁) (Set.range γ₂) := Iff.rfl

/-- Characterization of `HasTwoGeometricallyDistinctClosedReebOrbits`. -/
@[simp, grind =]
theorem hasTwoGeometricallyDistinctClosedReebOrbits_iff {α : SmoothForm I M ℝ 1} :
    α.HasTwoGeometricallyDistinctClosedReebOrbits ↔
      ∃ γ₁ T₁ γ₂ T₂, α.IsEmbeddedClosedReebOrbit γ₁ T₁ ∧ α.IsEmbeddedClosedReebOrbit γ₂ T₂ ∧
        Disjoint (Set.range γ₁) (Set.range γ₂) := Iff.rfl

/-- Two geometrically distinct closed Reeb orbits imply an embedded closed Reeb orbit. -/
theorem HasTwoGeometricallyDistinctClosedReebOrbits.hasEmbeddedClosedReebOrbit
    {α : SmoothForm I M ℝ 1} (h : α.HasTwoGeometricallyDistinctClosedReebOrbits) :
    α.HasEmbeddedClosedReebOrbit := by
  obtain ⟨γ₁, T₁, -, -, h₁, -, -⟩ := h; exact ⟨γ₁, T₁, h₁⟩

/-- Two geometrically distinct closed Reeb orbits imply a closed Reeb orbit. -/
theorem HasTwoGeometricallyDistinctClosedReebOrbits.hasClosedReebOrbit
    {α : SmoothForm I M ℝ 1} (h : α.HasTwoGeometricallyDistinctClosedReebOrbits) :
    α.HasClosedReebOrbit :=
  h.hasEmbeddedClosedReebOrbit.hasClosedReebOrbit

private theorem IsContactForm.isEmbeddedClosedReebOrbit_smul {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {c : ℝ} (hc : c ≠ 0) {γ : ℝ → M} {T : ℝ}
    (h : α.IsEmbeddedClosedReebOrbit γ T) :
    (c • α).IsEmbeddedClosedReebOrbit (γ ∘ (· * c⁻¹)) (|c| * T) := by
  obtain ⟨hT, hγ, hper, hinj⟩ := h
  refine ⟨mul_pos (abs_pos.2 hc) hT, ?_, fun t ↦ ?_, fun s₁ hs₁ s₂ hs₂ heq ↦ ?_⟩
  · rw [show (c • α).reebVectorField = c⁻¹ • α.reebVectorField from
      funext (hα.reebVectorField_smul hc)]
    exact hγ.comp_mul c⁻¹
  · simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · rw [show (t + |c| * T) * c⁻¹ = t * c⁻¹ - T by rw [abs_of_neg hcneg]; field_simp [hc]; ring]
      exact hper.sub_eq (t * c⁻¹)
    · rw [show (t + |c| * T) * c⁻¹ = t * c⁻¹ + T by rw [abs_of_pos hcpos]; field_simp [hc]]
      exact hper (t * c⁻¹)
  · simp only [Function.comp_apply] at heq
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · rw [abs_of_neg hcneg] at hs₁ hs₂
      have hmem : ∀ s ∈ Ico 0 (-c * T), s * c⁻¹ ∈ Ioc (-T) 0 := fun s hs ↦
        ⟨by
          have h1 := mul_lt_mul_of_pos_right hs.2 (inv_pos.2 (neg_pos.2 hcneg))
          rw [mul_comm (-c) T, mul_assoc, mul_inv_cancel₀ (neg_ne_zero.2 hc), mul_one,
            inv_neg, mul_neg] at h1
          linarith, mul_nonpos_of_nonneg_of_nonpos hs.1 (inv_nonpos.2 hcneg.le)⟩
      exact mul_right_cancel₀ (inv_ne_zero hc)
        (injOn_Ioc_neg_of_periodic hT hper hinj (hmem s₁ hs₁) (hmem s₂ hs₂) heq)
    · rw [abs_of_pos hcpos] at hs₁ hs₂
      have hmem : ∀ s ∈ Ico 0 (c * T), s * c⁻¹ ∈ Ico 0 T := fun s hs ↦
        ⟨mul_nonneg hs.1 (inv_nonneg.2 hcpos.le), by
          have h1 := mul_lt_mul_of_pos_right hs.2 (inv_pos.2 hcpos)
          rwa [mul_comm c T, mul_assoc, mul_inv_cancel₀ hc, mul_one] at h1⟩
      exact mul_right_cancel₀ (inv_ne_zero hc) (hinj (hmem s₁ hs₁) (hmem s₂ hs₂) heq)

/-- Nonzero constant rescaling preserves and reflects embedded closed Reeb orbits. -/
theorem IsContactForm.hasEmbeddedClosedReebOrbit_smul_iff {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {c : ℝ} (hc : c ≠ 0) :
    (c • α).HasEmbeddedClosedReebOrbit ↔ α.HasEmbeddedClosedReebOrbit := by
  refine ⟨fun ⟨γ, T, h⟩ ↦ ?_, fun ⟨γ, T, h⟩ ↦ ⟨_, _, hα.isEmbeddedClosedReebOrbit_smul hc h⟩⟩
  have h1 := ((isContactForm_smul_iff hc).2 hα).isEmbeddedClosedReebOrbit_smul (inv_ne_zero hc) h
  rw [inv_smul_smul₀ hc] at h1; exact ⟨_, _, h1⟩

/-- Nonzero constant rescaling preserves and reflects two geometrically distinct embedded closed
Reeb orbits. -/
theorem IsContactForm.hasTwoGeometricallyDistinctClosedReebOrbits_smul_iff
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {c : ℝ} (hc : c ≠ 0) :
    (c • α).HasTwoGeometricallyDistinctClosedReebOrbits ↔
      α.HasTwoGeometricallyDistinctClosedReebOrbits := by
  have hfwd : ∀ {β : SmoothForm I M ℝ 1}, β.IsContactForm → ∀ {k : ℝ}, k ≠ 0 →
      β.HasTwoGeometricallyDistinctClosedReebOrbits →
        (k • β).HasTwoGeometricallyDistinctClosedReebOrbits := by
    intro β hβ k hk ⟨γ₁, T₁, γ₂, T₂, h₁, h₂, hdisj⟩
    have hsurj : Function.Surjective (fun t : ℝ ↦ t * k⁻¹) := fun y ↦ ⟨y * k, by field_simp [hk]⟩
    refine ⟨γ₁ ∘ (· * k⁻¹), |k| * T₁, γ₂ ∘ (· * k⁻¹), |k| * T₂,
      hβ.isEmbeddedClosedReebOrbit_smul hk h₁, hβ.isEmbeddedClosedReebOrbit_smul hk h₂, ?_⟩
    rwa [Set.range_comp, Set.range_comp, hsurj.range_eq, Set.image_univ, Set.image_univ]
  refine ⟨fun h ↦ ?_, hfwd hα hc⟩
  have h1 := hfwd ((isContactForm_smul_iff hc).2 hα) (inv_ne_zero hc) h
  rwa [inv_smul_smul₀ hc] at h1

end EmbeddedAPI

section MinimalPeriod

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

/-- **standard Lean axioms Minimal-Period Theorem.** On a compact boundaryless Hausdorff smooth
manifold, a
contact form admits a closed Reeb orbit if and only if it admits an embedded (simple) closed Reeb
orbit of minimal positive period. -/
theorem IsContactForm.hasClosedReebOrbit_iff_hasEmbeddedClosedReebOrbit
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    α.HasClosedReebOrbit ↔ α.HasEmbeddedClosedReebOrbit := by
  refine ⟨fun hclosed ↦ ?_, HasEmbeddedClosedReebOrbit.hasClosedReebOrbit⟩
  obtain ⟨T, γ, hT, hγ, hper⟩ := hasClosedReebOrbit_iff.1 hclosed
  have hv := hα.contMDiff_reebVectorField.of_le (m := 1) (by simp)
  let hc := isCompleteVectorField_of_compactSpace hv
  let ϕ := globalFlow α.reebVectorField hv hc
  have hflow (t : ℝ) : ϕ t (γ 0) = γ t := globalFlow_eq_of_isMIntegralCurve hv hc hγ t
  have hshift (a b : ℝ) : γ (a + b) = ϕ a (γ b) := by
    rw [← hflow (a + b), ← hflow b, Flow.map_add]
  have hper_of_eq {t₁ t₂ : ℝ} (heq : γ t₁ = γ t₂) : Function.Periodic γ (t₂ - t₁) := fun u ↦ by
    calc γ (u + (t₂ - t₁)) = γ ((u - t₁) + t₂) := by congr 1; ring
      _ = ϕ (u - t₁) (γ t₂) := hshift (u - t₁) t₂
      _ = ϕ (u - t₁) (γ t₁) := by rw [heq]
      _ = γ ((u - t₁) + t₁) := (hshift (u - t₁) t₁).symm
      _ = γ u := by congr 1; ring
  obtain ⟨ε, hε, hbound⟩ := hα.exists_pos_period_le
  let P : Set ℝ := Icc ε T ∩ {t : ℝ | γ t = γ 0}
  have hP_compact : IsCompact P :=
    isCompact_Icc.inter_right (isClosed_eq hγ.continuous continuous_const)
  have hT_mem : T ∈ P :=
    ⟨⟨hbound γ hγ T hT hper, le_rfl⟩, by simpa only [mem_ofPred_eq, zero_add] using hper 0⟩
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ := hP_compact.exists_isMinOn ⟨T, hT_mem⟩ continuousOn_id
  refine ⟨γ, T₀, lt_of_lt_of_le hε hT₀_mem.1.1, hγ,
    by simpa only [sub_zero] using hper_of_eq hT₀_mem.2.symm, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_⟩
  have hno_lt : ∀ {a b : ℝ}, a ∈ Ico 0 T₀ → b ∈ Ico 0 T₀ → γ a = γ b → a < b → False := by
    intro a b ha hb hab hlt
    have hd_per := hper_of_eq hab
    have hd_mem : b - a ∈ P :=
      ⟨⟨hbound γ hγ (b - a) (sub_pos.2 hlt) hd_per,
          le_trans (by linarith [ha.1, hb.2]) hT₀_mem.1.2⟩,
        by simpa only [mem_ofPred_eq, zero_add] using hd_per 0⟩
    have hle : T₀ ≤ b - a := hT₀_min hd_mem
    linarith [ha.1, hb.2]
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact (hno_lt ht₁ ht₂ heq hlt).elim
  · rfl
  · exact (hno_lt ht₂ ht₁ heq.symm hgt).elim

end MinimalPeriod

section EmbeddedPullbackInvariance

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']

private theorem mpullback_symm_comp_self (ψ : M ≃ₘ⟮I, I'⟯ M') (α : SmoothForm I' M' ℝ 1) :
    SmoothForm.mpullback ψ.symm ψ.symm.contMDiff (SmoothForm.mpullback ψ ψ.contMDiff α) = α := by
  rw [← LinearMap.comp_apply, ← mpullback_comp]
  exact Subtype.ext <| by
    rw [coe_mpullback, show (ψ : M → M') ∘ ψ.symm = id from funext ψ.apply_symm_apply,
      TauCeti.mpullback_id]

private theorem IsContactForm.isEmbeddedClosedReebOrbit_of_mpullback [FiniteDimensional ℝ E]
    (ψ : M ≃ₘ⟮I, I'⟯ M') {α : SmoothForm I' M' ℝ 1} (hα : α.IsContactForm) {γ : ℝ → M} {T : ℝ}
    (h : (SmoothForm.mpullback ψ ψ.contMDiff α).IsEmbeddedClosedReebOrbit γ T) :
    α.IsEmbeddedClosedReebOrbit (ψ ∘ γ) T := by
  obtain ⟨hT, hγ, hper, hinj⟩ := h
  refine ⟨hT, ?_, fun t ↦ congrArg ψ (hper t),
    fun a ha b hb hab ↦ hinj ha hb (ψ.injective hab)⟩
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact hγ.map_of_mfderiv_eq (fun t _ ↦ (ψ.contMDiff (γ t)).mdifferentiableAt (by simp))
    (fun t _ ↦ hα.mfderiv_reebVectorField_mpullback ψ ψ.contMDiff
      (fun _ ↦ (ψ.isInvertible_mfderiv (by simp)).bijective) (γ t))

/-- Pulling back along a smooth diffeomorphism preserves and reflects embedded closed Reeb
orbits. -/
theorem IsContactForm.hasEmbeddedClosedReebOrbit_mpullback_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (ψ : M ≃ₘ⟮I, I'⟯ M')
    {α : SmoothForm I' M' ℝ 1} (hα : α.IsContactForm) :
    (SmoothForm.mpullback ψ ψ.contMDiff α).HasEmbeddedClosedReebOrbit ↔
      α.HasEmbeddedClosedReebOrbit := by
  refine ⟨fun ⟨γ, T, h⟩ ↦ ⟨_, _, hα.isEmbeddedClosedReebOrbit_of_mpullback ψ h⟩,
    fun ⟨γ, T, h⟩ ↦ ?_⟩
  have hβ := (ψ.isContactForm_mpullback_iff α).2 hα
  exact ⟨_, _, hβ.isEmbeddedClosedReebOrbit_of_mpullback ψ.symm
    ((mpullback_symm_comp_self ψ α).symm ▸ h)⟩

/-- Pulling back along a smooth diffeomorphism preserves and reflects two geometrically distinct
embedded closed Reeb orbits. -/
theorem IsContactForm.hasTwoGeometricallyDistinctClosedReebOrbits_mpullback_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (ψ : M ≃ₘ⟮I, I'⟯ M') {α : SmoothForm I' M' ℝ 1} (hα : α.IsContactForm) :
    (SmoothForm.mpullback ψ ψ.contMDiff α).HasTwoGeometricallyDistinctClosedReebOrbits ↔
      α.HasTwoGeometricallyDistinctClosedReebOrbits := by
  refine ⟨fun ⟨γ₁, T₁, γ₂, T₂, h₁, h₂, hdisj⟩ ↦ ?_,
    fun ⟨γ₁, T₁, γ₂, T₂, h₁, h₂, hdisj⟩ ↦ ?_⟩
  · refine ⟨ψ ∘ γ₁, T₁, ψ ∘ γ₂, T₂, hα.isEmbeddedClosedReebOrbit_of_mpullback ψ h₁,
      hα.isEmbeddedClosedReebOrbit_of_mpullback ψ h₂, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    exact Set.disjoint_left.1 hdisj ⟨t₁, rfl⟩ ⟨t₂, ψ.injective ht₂⟩
  · have hβ := (ψ.isContactForm_mpullback_iff α).2 hα
    have hcomp := mpullback_symm_comp_self ψ α
    refine ⟨ψ.symm ∘ γ₁, T₁, ψ.symm ∘ γ₂, T₂,
      hβ.isEmbeddedClosedReebOrbit_of_mpullback ψ.symm (hcomp.symm ▸ h₁),
      hβ.isEmbeddedClosedReebOrbit_of_mpullback ψ.symm (hcomp.symm ▸ h₂), Set.disjoint_left.2 ?_⟩
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    exact Set.disjoint_left.1 hdisj ⟨t₁, rfl⟩ ⟨t₂, ψ.symm.injective ht₂⟩

end EmbeddedPullbackInvariance
end SmoothForm

/-- **standard Lean axioms ECH Weyl-asymptotics arithmetic obstruction.** A strictly increasing
real sequence
$(c_k)_{k \in \mathbb{N}}$ with $c_k / \sqrt{k} \to L \in \mathbb{R}$ cannot consist solely of
integer multiples $\{m T \mid m \in \mathbb{N}\}$ of a single $T > 0$. -/
theorem not_subset_multiples_of_ech_weyl_asymptotics {c : ℕ → ℝ} {L T : ℝ}
    (hmono : StrictMono c)
    (hweyl : Filter.Tendsto (fun k : ℕ ↦ c k / Real.sqrt k) Filter.atTop (nhds L))
    (hT : 0 < T) :
    ¬ ∀ k : ℕ, ∃ m : ℕ, c k = m * T := by
  intro hmult; choose m hm using hmult
  have hm_mono : StrictMono m := fun i j hij ↦
    Nat.cast_lt.1 (lt_of_mul_lt_mul_right (by rw [← hm i, ← hm j]; exact hmono hij) hT.le)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hweyl.eventually (Iio_mem_nhds (by linarith : L < L + 1)))
  obtain ⟨M, hM⟩ := exists_nat_gt ((max L 0 + 1) / T)
  let k : ℕ := max (max N 1) (M * M)
  have hkN : N ≤ k := le_trans (le_max_left N 1) (le_max_left _ _)
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_right N 1) (le_max_left _ _))))
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg M)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show M ^ 2 ≤ k by rw [sq]; exact le_max_right _ _))
  have hdiv_ge : Real.sqrt (k : ℝ) * T ≤ c k / Real.sqrt (k : ℝ) := by
    rw [le_div_iff₀ hsqrt_pos, mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg k), hm k]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm_mono.id_le k)) hT.le
  have hM_gt : L + 1 < (M : ℝ) * T := by
    have h1 := mul_lt_mul_of_pos_right hM hT; rw [div_mul_cancel₀ _ hT.ne'] at h1
    linarith [le_max_left L 0]
  linarith [hN k hkN, hdiv_ge, mul_le_mul_of_nonneg_right hM_le_sqrt hT.le]

end TauCeti
