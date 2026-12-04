module

public import PaperLib.Geometry.SymplecticFloer.ContactEnergySurface.EmbeddedOrbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb

import TauCeti.Analysis.Calculus.IntervalIntegral.Periodic

/-!
# Reeb-to-Hamiltonian Orbit Transfer and Star-Shaped / Convex Energy Surfaces

This module develops the (under standard Lean axioms) transfer from embedded closed Reeb orbits to
embedded periodic
Hamiltonian orbits on regular contact-type energy surfaces, together with the (Lean with standard
axioms) theory of
star-shaped and convex energy surfaces in symplectic vector spaces:

1. **Embedded periodic Hamiltonian orbits**: `SmoothTwoForm.IsEmbeddedPeriodicHamiltonianOrbit`
   with definitional and `@[simp]` characterizations.
2. **Contact-type regular level sets & orbit transfer**:
   `IsContactType.isContactForm_mpullback_regularLevel` and the `SmoothTwoForm.IsNondegenerate`
   orbit-transfer theorems
   `exists_embeddedPeriodicHamiltonianOrbit_of_isEmbeddedClosedReebOrbit` and
   `exists_two_geometrically_distinct_hamiltonianOrbits_of_hasTwo`.
3. **Star-shaped and convex energy surfaces**: `IsStarShapedEnergySurface` (`_def`, `_iff`,
   `not_isStarShapedEnergySurface_zero`, `.isRegularValue`, `.isRestrictedContactType`),
   `isStarShapedEnergySurface_of_convexOn`, and the shifted radial primitive
   `SymplecticForm.shiftedRadialPrimitive`.

## Main declarations

- `TauCeti.SmoothTwoForm.IsEmbeddedPeriodicHamiltonianOrbit` (`_def`, `_iff`)
- `TauCeti.IsContactType.isContactForm_mpullback_regularLevel`
- Under `TauCeti.SmoothTwoForm.IsNondegenerate`:
  `exists_embeddedPeriodicHamiltonianOrbit_of_isEmbeddedClosedReebOrbit`,
  `exists_two_geometrically_distinct_hamiltonianOrbits_of_hasTwo`
- `TauCeti.IsStarShapedEnergySurface` (`_def`, `_iff`, `not_isStarShapedEnergySurface_zero`,
  `.isRegularValue`, `.isRestrictedContactType`)
- `TauCeti.isStarShapedEnergySurface_of_convexOn`
- `TauCeti.SymplecticForm.shiftedRadialPrimitive` (`_apply`, `mextDeriv_shiftedRadialPrimitive`,
  `constSmooth_interior_shiftedRadial`)
-/

public section
noncomputable section

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Embedded Periodic Hamiltonian Orbits and Reeb-to-Hamiltonian Transfer -/

namespace SmoothTwoForm
section PeriodicHamiltonianOrbitDef

variable {E H_sp M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H_sp]
  {I : ModelWithCorners ℝ E H_sp} [TopologicalSpace M] [ChartedSpace H_sp M] [IsManifold I ∞ M]

/-- A curve $\gamma \colon \mathbb{R} \to M$ with period $T > 0$ is an **embedded periodic
Hamiltonian orbit** of $(M, \sigma, H)$ on $H^{-1}(c)$ if it stays on $H^{-1}(c)$, is a global
integral curve of $X_H$, is $T$-periodic, and is injective on $[0, T)$. -/
def IsEmbeddedPeriodicHamiltonianOrbit (σ : SmoothTwoForm I M) (H : M → ℝ) (c : ℝ)
    (γ : ℝ → M) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t, H (γ t) = c) ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField H) ∧
    Function.Periodic γ T ∧ Set.InjOn γ (Set.Ico 0 T)

/-- Definitional unfolding of `IsEmbeddedPeriodicHamiltonianOrbit`. -/
theorem isEmbeddedPeriodicHamiltonianOrbit_def (σ : SmoothTwoForm I M) (H : M → ℝ) (c : ℝ)
    (γ : ℝ → M) (T : ℝ) :
    σ.IsEmbeddedPeriodicHamiltonianOrbit H c γ T ↔
      0 < T ∧ (∀ t, H (γ t) = c) ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField H) ∧
        Function.Periodic γ T ∧ Set.InjOn γ (Set.Ico 0 T) := Iff.rfl

/-- Characterization of `IsEmbeddedPeriodicHamiltonianOrbit`. -/
@[simp, grind =]
theorem isEmbeddedPeriodicHamiltonianOrbit_iff {σ : SmoothTwoForm I M} {H : M → ℝ} {c : ℝ}
    {γ : ℝ → M} {T : ℝ} :
    σ.IsEmbeddedPeriodicHamiltonianOrbit H c γ T ↔
      0 < T ∧ (∀ t, H (γ t) = c) ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField H) ∧
        Function.Periodic γ T ∧ Set.InjOn γ (Set.Ico 0 T) := Iff.rfl

end PeriodicHamiltonianOrbitDef
end SmoothTwoForm

section ContactTypeRegularLevel

variable {E H_sp M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_sp] {I : ModelWithCorners ℝ E H_sp} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H_sp M] [IsManifold I ∞ M]

/-- **Contact form on a regular contact-type energy surface (under standard Lean axioms).** If the
inclusion of a
regular level $S = H^{-1}(c)$ is of contact type for a nondegenerate two-form $\sigma$ with
primitive $\alpha$, then $\iota^*\alpha$ is a contact form on $S$. -/
theorem IsContactType.isContactForm_mpullback_regularLevel
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) ∞ H) {c : ℝ} (hreg : IsRegularValue I 𝓘(ℝ) H c)
    {α : SmoothForm I M ℝ 1} :
    let cS := regularLevelChartedSpace (n := finrank ℝ E - 1)
      (fun x _ ↦ (hH x).of_le (by simp)) hreg (by rw [finrank_self])
    IsContactType 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) σ.1 α.1
      (Subtype.val : {x : M // H x = c} → M) →
      have mS : IsManifold 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) ∞ {x : M // H x = c} :=
        isManifold_regularLevel (n := finrank ℝ E - 1) (by simp) (fun x _ ↦ hH x) hreg
          (by rw [finrank_self])
      (SmoothForm.mpullback (Subtype.val : {x : M // H x = c} → M)
        (isSmoothEmbedding_coe_regularLevel (n := finrank ℝ E - 1) (m := ∞) (by simp)
          (fun x _ ↦ hH x) hreg (by rw [finrank_self])).contMDiff α).IsContactForm := by
  intro cS hct mS
  have hemb := isSmoothEmbedding_coe_regularLevel (n := finrank ℝ E - 1) (m := ∞) (by simp)
    (fun x _ ↦ hH x) hreg (by rw [finrank_self])
  by_cases hne : Nonempty {x : M // H x = c}
  · obtain ⟨s₀⟩ := hne
    have hdim_ge : 1 ≤ finrank ℝ E := by
      have h := (hreg.isRegularPoint s₀.2).finrank_ker_mfderiv_add_finrank
      rw [finrank_self] at h; omega
    refine hct.isContactForm_mpullback hσ hemb.contMDiff
      (fun s ↦ hemb.isImmersion.mfderiv_injective (by simp) s) ?_
    rw [finrank_fin_fun]; omega
  · exact SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun s ↦ (hne ⟨s⟩).elim

namespace SmoothTwoForm

/-- **standard Lean axioms Reeb-to-Hamiltonian Orbit Transfer Lemma.** On a regular
contact-type energy surface
$S = H^{-1}(c)$ of a smooth Hamiltonian $H$ on $(M, \sigma)$ with nondegenerate $\sigma$, every
embedded closed Reeb orbit $\gamma \colon \mathbb{R} \to S$ of $\iota^*\alpha$ reparametrizes to
an embedded periodic Hamiltonian orbit $\eta \colon \mathbb{R} \to M$ of $X_H$ on $H^{-1}(c)$ with
the exact same geometric image $\mathrm{range}(\eta) = \iota(\mathrm{range}(\gamma))$. -/
theorem IsNondegenerate.exists_embeddedPeriodicHamiltonianOrbit_of_isEmbeddedClosedReebOrbit
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) ∞ H) {c : ℝ} (hreg : IsRegularValue I 𝓘(ℝ) H c)
    {α : SmoothForm I M ℝ 1} :
    let cS := regularLevelChartedSpace (n := finrank ℝ E - 1)
      (fun x _ ↦ (hH x).of_le (by simp)) hreg (by rw [finrank_self])
    have mS : IsManifold 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) ∞ {x : M // H x = c} :=
      isManifold_regularLevel (n := finrank ℝ E - 1) (by simp) (fun x _ ↦ hH x) hreg
        (by rw [finrank_self])
    IsContactType 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) σ.1 α.1
      (Subtype.val : {x : M // H x = c} → M) →
      ∀ {γ : ℝ → {x : M // H x = c}} {T : ℝ},
        (SmoothForm.mpullback (Subtype.val : {x : M // H x = c} → M)
          (isSmoothEmbedding_coe_regularLevel (n := finrank ℝ E - 1) (m := ∞) (by simp)
            (fun x _ ↦ hH x) hreg (by rw [finrank_self])).contMDiff
          α).IsEmbeddedClosedReebOrbit γ T →
        ∃ (η : ℝ → M) (T' : ℝ),
          σ.IsEmbeddedPeriodicHamiltonianOrbit H c η T' ∧
            Set.range η = Subtype.val '' Set.range γ := by
  intro cS mS hct γ T hγ_orb
  obtain ⟨hT, hγ, hper, hinj⟩ := SmoothForm.isEmbeddedClosedReebOrbit_iff.1 hγ_orb
  have hι := (isSmoothEmbedding_coe_regularLevel (n := finrank ℝ E - 1) (m := ∞) (by simp)
    (fun x _ ↦ hH x) hreg (by rw [finrank_self])).contMDiff
  let αS := SmoothForm.mpullback (Subtype.val : {x : M // H x = c} → M) hι α
  have hαS : αS.IsContactForm := IsContactType.isContactForm_mpullback_regularLevel hσ hH hreg hct
  obtain ⟨U, -, hιU, hdα, Z, hZ, hZα, hZι⟩ := isContactType_iff.1 hct
  let f : {x : M // H x = c} → ℝ := fun s ↦ -mvfderiv I H s.1 (Z s.1)
  have hf_eq (s : {x : M // H x = c}) : α.1 s.1 ![σ.hamiltonianVectorField H s.1] = f s := by
    have hint : α.1 s.1 ![σ.hamiltonianVectorField H s.1] =
        σ.1 s.1 ![Z s.1, σ.hamiltonianVectorField H s.1] := by
      simpa only [RoughForm.interior_apply] using
        congrArg (fun a ↦ a ![σ.hamiltonianVectorField H s.1])
          (hZα s.1 (hιU (mem_range_self s))).symm
    have hskew : σ.1 s.1 ![Z s.1, σ.hamiltonianVectorField H s.1] =
        -σ.1 s.1 ![σ.hamiltonianVectorField H s.1, Z s.1] := by
      have h1 := (σ.1 s.1).map_swap ![σ.hamiltonianVectorField H s.1, Z s.1] Fin.zero_ne_one
      rwa [show ![σ.hamiltonianVectorField H s.1, Z s.1] ∘ Equiv.swap (0 : Fin 2) 1 =
        ![Z s.1, σ.hamiltonianVectorField H s.1] by ext i; fin_cases i <;> rfl] at h1
    rw [hint, hskew, hσ.apply_hamiltonianVectorField]
  have hf_ne (s : {x : M // H x = c}) : f s ≠ 0 := fun h0 ↦
    (isTransverseAlong_iff.1 hZι s) <| by
      rw [range_mfderiv_coe_regularLevel (fun x _ ↦ (hH x).of_le (by simp)) hreg
        (by rw [finrank_self]) s, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ← mvfderiv_apply_eq_mfderiv_apply]
      exact neg_eq_zero.1 h0
  have hmf_reeb (s : {x : M // H x = c}) :
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) I (Subtype.val : {x : M // H x = c} → M) s
          (αS.reebVectorField s) = (f s)⁻¹ • σ.hamiltonianVectorField H s.1 := by
    have hneg_pull : SmoothForm.mpullback (Subtype.val : {x : M // H x = c} → M) hι (-α) = -αS :=
      map_neg _ α
    have hneg_contact :
        (SmoothForm.mpullback (Subtype.val : {x : M // H x = c} → M) hι (-α)).IsContactForm := by
      rw [hneg_pull, ← neg_one_smul ℝ]
      exact (SmoothForm.isContactForm_smul_iff (by norm_num)).2 hαS
    have hdneg : mextDeriv (-α).1 s.1 = -σ.1 s.1 := by
      have h1 : mextDeriv (-α).1 = -mextDeriv α.1 := by
        rw [← mextDerivₗ_apply, map_neg, NegMemClass.coe_neg, mextDerivₗ_apply]
      rw [h1, Pi.neg_apply, hdα s.1 (hιU (mem_range_self s))]
    have hK : (mfderiv 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) I
          (Subtype.val : {x : M // H x = c} → M) s).range = (mvfderiv I H s.1).ker := by
      rw [range_mfderiv_coe_regularLevel (fun x _ ↦ (hH x).of_le (by simp)) hreg
        (by rw [finrank_self]) s]; rfl
    have hval_neg : (-α).1 s.1 ![σ.hamiltonianVectorField H s.1] = -f s := by
      change -(α.1 s.1 ![σ.hamiltonianVectorField H s.1]) = -f s; rw [hf_eq]
    have hmain := hσ.mfderiv_reebVectorField_mpullback hι hneg_contact hdneg hK
    rw [show (SmoothForm.mpullback (Subtype.val : {x : M // H x = c} → M) hι (-α)).reebVectorField s
        = -αS.reebVectorField s from hneg_pull ▸ hαS.reebVectorField_neg s,
      map_neg, hval_neg, inv_neg, neg_smul] at hmain
    exact neg_injective hmain
  let h : ℝ → ℝ := fun t ↦ f (γ t)
  have hh_cont : Continuous h :=
    ((hH.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp
      (hZ.continuousOn.comp_continuous (continuous_subtype_val.comp hγ.continuous)
        (fun t ↦ hιU (mem_range_self (γ t))))).neg
  have hh_ne : ∀ t, h t ≠ 0 := fun t ↦ hf_ne (γ t)
  have hh_per : Function.Periodic h T := fun t ↦ by simp only [h, hper t]
  have hsign : ∀ t, SignType.sign (h t) = SignType.sign (h 0) := fun t ↦
    isPreconnected_univ.sign_eq_of_continuousOn hh_cont.continuousOn (fun u _ ↦ hh_ne u)
      trivial trivial
  have hmap_ic : ∀ (ψ : ℝ → ℝ), (∀ s, HasDerivAt ψ (h (ψ s)) s) →
      IsMIntegralCurve (Subtype.val ∘ γ ∘ ψ) (σ.hamiltonianVectorField H) := fun ψ hψd s ↦ by
    have h2 := ((hι (γ (ψ s))).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hγ (ψ s)).comp s (hψd s).hasFDerivAt.hasMFDerivAt)
    refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) I (Subtype.val : {x : M // H x = c} → M)
        (γ (ψ s)) (((1 : ℝ) • h (ψ s)) • αS.reebVectorField (γ (ψ s))) =
      (1 : ℝ) • σ.hamiltonianVectorField H (γ (ψ s)).1
    rw [one_smul, one_smul, map_smul, hmf_reeb (γ (ψ s)), smul_smul,
      mul_inv_cancel₀ (hf_ne (γ (ψ s))), one_smul]
  rcases (hh_ne 0).lt_or_gt with hneg0 | hpos0
  · have hk_pos : ∀ t, 0 < -h t := fun t ↦
      neg_pos.2 (sign_eq_neg_one_iff.1 ((hsign t).trans (sign_neg hneg0)))
    have hk_per : Function.Periodic (fun t ↦ -h t) T := fun t ↦ by simp only [hh_per t]
    obtain ⟨ψ, hψ0, ⟨T', hT'ne, hψT'⟩, hψd⟩ :=
      hk_per.exists_homeomorph_hasDerivAt_of_pos hT hh_cont.neg hk_pos
    have hψ_mono : StrictMono ψ := strictMono_of_hasDerivAt_pos hψd (fun s ↦ hk_pos (ψ s))
    have hT'_pos : 0 < T' := by
      by_contra hle; linarith [hψ_mono (lt_of_le_of_ne (not_lt.1 hle) hT'ne),
        show ψ T' = T by simpa [hψ0] using hψT' 0]
    let ψ' : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans ψ
    have hψ'_deriv : ∀ s, HasDerivAt ψ' (h (ψ' s)) s := fun s ↦ by
      have h0 : HasDerivAt (fun u : ℝ ↦ ψ (-u)) (-h (ψ (-s)) * -1) s :=
        (hψd (-s)).comp s (hasDerivAt_neg s)
      rw [mul_neg_one, neg_neg] at h0; exact h0
    have hψ'_shift : ∀ s, ψ' (s + T') = ψ' s - T := fun s ↦ by
      have h1 := hψT' (-s - T'); rw [show -s - T' + T' = -s by ring] at h1
      change ψ (-(s + T')) = ψ (-s) - T; rw [neg_add, ← sub_eq_add_neg]; linarith
    have hψ'_negT : ψ' T' = -T := by simpa [ψ', hψ0] using hψ'_shift 0
    refine ⟨Subtype.val ∘ γ ∘ ψ', T', ⟨hT'_pos, fun s ↦ (γ (ψ' s)).2, hmap_ic ψ' hψ'_deriv,
      fun s ↦ by
        simp only [Function.comp_apply, hψ'_shift]; exact congrArg Subtype.val (hper.sub_eq _),
      fun s₁ hs₁ s₂ hs₂ heq ↦ ψ'.injective (injOn_Ioc_neg_of_periodic hT hper hinj
        ⟨hψ'_negT ▸ hψ_mono (neg_lt_neg hs₁.2), hψ0 ▸ hψ_mono.monotone (neg_nonpos.2 hs₁.1)⟩
        ⟨hψ'_negT ▸ hψ_mono (neg_lt_neg hs₂.2), hψ0 ▸ hψ_mono.monotone (neg_nonpos.2 hs₂.1)⟩
        (Subtype.val_injective heq))⟩, ?_⟩
    rw [Set.range_comp, Set.range_comp, ψ'.surjective.range_eq, Set.image_univ]
  · have hh_pos : ∀ t, 0 < h t := fun t ↦ sign_eq_one_iff.1 ((hsign t).trans (sign_pos hpos0))
    obtain ⟨ψ, hψ0, ⟨T', hT'ne, hψT'⟩, hψd⟩ :=
      hh_per.exists_homeomorph_hasDerivAt_of_pos hT hh_cont hh_pos
    have hψ_mono : StrictMono ψ := strictMono_of_hasDerivAt_pos hψd (fun s ↦ hh_pos (ψ s))
    have hψT : ψ T' = T := by simpa [hψ0] using hψT' 0
    have hT'_pos : 0 < T' := by
      by_contra hle; linarith [hψ_mono (lt_of_le_of_ne (not_lt.1 hle) hT'ne)]
    refine ⟨Subtype.val ∘ γ ∘ ψ, T', ⟨hT'_pos, fun s ↦ (γ (ψ s)).2, hmap_ic ψ hψd,
      fun s ↦ by simp only [Function.comp_apply, hψT']; exact congrArg Subtype.val (hper (ψ s)),
      fun s₁ hs₁ s₂ hs₂ heq ↦ ψ.injective (hinj ⟨hψ0 ▸ hψ_mono.monotone hs₁.1, hψT ▸ hψ_mono hs₁.2⟩
        ⟨hψ0 ▸ hψ_mono.monotone hs₂.1, hψT ▸ hψ_mono hs₂.2⟩ (Subtype.val_injective heq))⟩, ?_⟩
    rw [Set.range_comp, Set.range_comp, ψ.surjective.range_eq, Set.image_univ]

/-- **Under standard Lean axioms, transfer of two geometrically distinct orbits.** Disjoint
embedded closed Reeb
orbits on a regular contact-type energy surface $H^{-1}(c)$ reparametrize to geometrically distinct
embedded periodic Hamiltonian orbits of $X_H$ on $H^{-1}(c)$. -/
theorem IsNondegenerate.exists_two_geometrically_distinct_hamiltonianOrbits_of_hasTwo
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) ∞ H) {c : ℝ} (hreg : IsRegularValue I 𝓘(ℝ) H c)
    {α : SmoothForm I M ℝ 1} :
    let cS := regularLevelChartedSpace (n := finrank ℝ E - 1)
      (fun x _ ↦ (hH x).of_le (by simp)) hreg (by rw [finrank_self])
    have mS : IsManifold 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) ∞ {x : M // H x = c} :=
      isManifold_regularLevel (n := finrank ℝ E - 1) (by simp) (fun x _ ↦ hH x) hreg
        (by rw [finrank_self])
    IsContactType 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) σ.1 α.1
      (Subtype.val : {x : M // H x = c} → M) →
      (SmoothForm.mpullback (Subtype.val : {x : M // H x = c} → M)
        (isSmoothEmbedding_coe_regularLevel (n := finrank ℝ E - 1) (m := ∞) (by simp)
          (fun x _ ↦ hH x) hreg (by rw [finrank_self])).contMDiff
        α).HasTwoGeometricallyDistinctClosedReebOrbits →
      ∃ γ₁ T₁ γ₂ T₂,
        σ.IsEmbeddedPeriodicHamiltonianOrbit H c γ₁ T₁ ∧
        σ.IsEmbeddedPeriodicHamiltonianOrbit H c γ₂ T₂ ∧
        Disjoint (Set.range γ₁) (Set.range γ₂) := by
  intro cS mS hct htwo
  obtain ⟨γ₁, T₁, γ₂, T₂, h₁, h₂, hdisj⟩ :=
    SmoothForm.hasTwoGeometricallyDistinctClosedReebOrbits_iff.1 htwo
  obtain ⟨η₁, T₁', hη₁, hrange₁⟩ :=
    hσ.exists_embeddedPeriodicHamiltonianOrbit_of_isEmbeddedClosedReebOrbit hH hreg hct h₁
  obtain ⟨η₂, T₂', hη₂, hrange₂⟩ :=
    hσ.exists_embeddedPeriodicHamiltonianOrbit_of_isEmbeddedClosedReebOrbit hH hreg hct h₂
  refine ⟨η₁, T₁', η₂, T₂', hη₁, hη₂, Set.disjoint_left.2 ?_⟩
  rw [hrange₁, hrange₂]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact Set.disjoint_left.1 hdisj ha (Subtype.val_injective hab ▸ hb)

end SmoothTwoForm
end ContactTypeRegularLevel

/-! ### 2. standard Lean axioms Star-Shaped and Convex Energy Surfaces -/

section StarShapedConvex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A level set $H^{-1}(c)$ in a real normed space $V$ is **star-shaped about $p_0 \in V$** if
the outward radial derivative $dH_x(x - p_0)$ is strictly positive whenever $H(x) = c$. -/
def IsStarShapedEnergySurface (H : V → ℝ) (c : ℝ) (p₀ : V) : Prop :=
  ∀ x : V, H x = c → 0 < fderiv ℝ H x (x - p₀)

/-- Definitional unfolding of `IsStarShapedEnergySurface`. -/
theorem isStarShapedEnergySurface_def (H : V → ℝ) (c : ℝ) (p₀ : V) :
    IsStarShapedEnergySurface H c p₀ ↔ ∀ x : V, H x = c → 0 < fderiv ℝ H x (x - p₀) := Iff.rfl

/-- Characterization of `IsStarShapedEnergySurface`. -/
@[simp, grind =]
theorem isStarShapedEnergySurface_iff {H : V → ℝ} {c : ℝ} {p₀ : V} :
    IsStarShapedEnergySurface H c p₀ ↔ ∀ x : V, H x = c → 0 < fderiv ℝ H x (x - p₀) := Iff.rfl

/-- Negative witness: the constant zero function is not a star-shaped energy surface at level
`0`. -/
theorem not_isStarShapedEnergySurface_zero (p₀ : V) :
    ¬ IsStarShapedEnergySurface (fun _ : V ↦ (0 : ℝ)) 0 p₀ := fun h ↦ by
  have h0 := h p₀ rfl
  simp at h0

/-- Every star-shaped energy level is a regular value of $H$. -/
theorem IsStarShapedEnergySurface.isRegularValue {H : V → ℝ} {c : ℝ} {p₀ : V}
    (hstar : IsStarShapedEnergySurface H c p₀) :
    IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ) H c := by
  rw [isRegularValue_iff]; intro x hx; rw [isRegularPoint_iff_mvfderiv_ne_zero]; intro h0
  have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ ↦ L (x - p₀)) h0
  rw [mvfderiv_eq_fderiv] at h1
  change fderiv ℝ H x (x - p₀) = 0 at h1; linarith [hstar x hx]

/-- **Convex energy surfaces are star-shaped (under standard Lean axioms).** If $H \colon V \to
\mathbb{R}$ is
differentiable and convex on $V$, and $H(p_0) < c$, then $H^{-1}(c)$ is star-shaped about $p_0$. -/
theorem isStarShapedEnergySurface_of_convexOn {H : V → ℝ} (hH : Differentiable ℝ H)
    (hconv : ConvexOn ℝ Set.univ H) {c : ℝ} {p₀ : V} (hp₀ : H p₀ < c) :
    IsStarShapedEnergySurface H c p₀ := by
  intro x hx
  let g : ℝ → ℝ := fun t ↦ H (x + t • (p₀ - x))
  have hg_deriv : HasDerivAt g (fderiv ℝ H x (p₀ - x)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (p₀ - x)) (p₀ - x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (p₀ - x)).const_add x
    have hHx : HasFDerivAt H (fderiv ℝ H x) (x + (0 : ℝ) • (p₀ - x)) := by
      simpa using (hH x).hasFDerivAt
    simpa only [Function.comp_def, g] using hHx.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ H x (p₀ - x))) :=
    ((hasDerivAt_iff_tendsto_slope_zero.1 hg_deriv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr'
      (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul, zero_add, div_eq_inv_mul])
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t - g 0) / t ≤ H p₀ - c := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : x + t • (p₀ - x) = (1 - t) • x + t • p₀ := by module
    have hcv := hconv.2 (mem_univ x) (mem_univ p₀) (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])
      ht.1.le (by ring)
    simp only [smul_eq_mul] at hcv
    have hgt : g t ≤ (1 - t) * c + t * H p₀ := by simpa only [g, hcomb, hx] using hcv
    rw [show g 0 = c by simp [g, hx], div_le_iff₀ ht.1]; linarith
  have hneg_le : fderiv ℝ H x (p₀ - x) ≤ H p₀ - c := le_of_tendsto hslope hle_ev
  rw [show p₀ - x = -(x - p₀) by abel, map_neg] at hneg_le; linarith

namespace SymplecticForm

private theorem mfderiv_sub_const (p₀ x : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ y - p₀) x = ContinuousLinearMap.id ℝ V :=
  ((hasFDerivAt_id x).sub_const p₀).hasMFDerivAt.mfderiv

variable [FiniteDimensional ℝ V] (Ω : SymplecticForm V)

/-- The **shifted radial primitive** $\alpha_{p_0, x}(v) = \frac{1}{2}\Omega(x - p_0, v)$ of a
linear symplectic form $\Omega$ centered at $p_0 \in V$. -/
def shiftedRadialPrimitive (p₀ : V) : SmoothForm 𝓘(ℝ, V) V ℝ 1 :=
  SmoothForm.mpullback (fun x : V ↦ x - p₀) (contDiff_id.sub contDiff_const).contMDiff
    Ω.radialPrimitive

/-- Evaluation formula $\alpha_{p_0, x}(v) = \frac{1}{2}\Omega(x - p_0, v)$. -/
@[simp]
theorem shiftedRadialPrimitive_apply (p₀ x : V) (v : TangentSpace 𝓘(ℝ, V) x) :
    (Ω.shiftedRadialPrimitive p₀).1 x ![v] = 2⁻¹ * Ω (x - p₀) v := by
  have hv : (fun i ↦ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ y - p₀) x (![v] i)) = ![v] := by
    funext i; fin_cases i; rw [mfderiv_sub_const]; rfl
  rw [shiftedRadialPrimitive, SmoothForm.mpullback_apply, hv]
  exact Ω.radialPrimitive_apply (x - p₀) v

/-- Exterior derivative of the shifted radial primitive: $d\alpha_{p_0} = \Omega$. -/
@[simp]
theorem mextDeriv_shiftedRadialPrimitive (p₀ : V) :
    mextDeriv (Ω.shiftedRadialPrimitive p₀).1 = Ω.constSmooth.1 := by
  have hrad : IsSmoothBundleForm (I := 𝓘(ℝ, V)) (F := ℝ) (V := Bundle.Trivial V ℝ) 1
      Ω.radialPrimitive.1 :=
    (isSmoothBundleForm_def 1 _).mpr (Ω.radialPrimitive.contMDiff.of_le (by simp))
  have hsub : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) 2 (fun x : V ↦ x - p₀) :=
    (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun x : V ↦ x - p₀)).contMDiff.of_le (by simp)
  rw [shiftedRadialPrimitive, SmoothForm.coe_mpullback, ← mpullback_mextDeriv hsub hrad,
    mextDeriv_radialPrimitive]
  funext x; ext v; rw [mpullback_apply]
  have hv : (fun i ↦ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ y - p₀) x (v i)) = v := by
    funext i; rw [mfderiv_sub_const]; rfl
  rw [hv, show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
  exact ((SmoothBundleForm.eval₂_apply Ω.constSmooth (x - p₀) (v 0) (v 1)).symm.trans
    (Ω.constSmooth_apply (x - p₀) (v 0) (v 1))).trans
    ((SmoothBundleForm.eval₂_apply Ω.constSmooth x (v 0) (v 1)).symm.trans
      (Ω.constSmooth_apply x (v 0) (v 1))).symm

/-- Contraction of $\Omega$ with $Z_{p_0}(x) = \frac{1}{2}(x - p_0)$ equals $\alpha_{p_0}$. -/
theorem constSmooth_interior_shiftedRadial (p₀ : V) :
    RoughForm.interior (I := 𝓘(ℝ, V)) (fun x : V ↦ (2⁻¹ : ℝ) • (x - p₀)) Ω.constSmooth.1 =
      (Ω.shiftedRadialPrimitive p₀).1 := by
  funext x; ext v
  refine (RoughForm.interior_apply _ _ x v).trans ?_
  rw [show v = ![v 0] by funext i; fin_cases i; rfl, shiftedRadialPrimitive_apply]
  refine ((SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (Ω.constSmooth_apply _ _ _)).trans ?_
  exact (LinearMap.map_smul₂ Ω.toBilinForm _ (x - p₀) (v 0)).trans (smul_eq_mul _ _)

end SymplecticForm

/-- **Star-shaped energy surfaces are of restricted contact type (under standard Lean axioms).**
On any
finite-dimensional real symplectic vector space $(V, \Omega)$, every star-shaped energy level
$H^{-1}(c)$ of a smooth Hamiltonian $H \colon V \to \mathbb{R}$ is of restricted contact type for
$\Omega$ via `Ω.shiftedRadialPrimitive p₀` and $Z_{p_0}(x) = \frac{1}{2}(x - p_0)$. -/
theorem IsStarShapedEnergySurface.isRestrictedContactType
    [FiniteDimensional ℝ V] (Ω : SymplecticForm V)
    {H : V → ℝ} (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ H)
    {c : ℝ} {p₀ : V} (hstar : IsStarShapedEnergySurface H c p₀) :
    let cS := regularLevelChartedSpace (n := finrank ℝ V - 1)
      (fun x _ ↦ (hH x).of_le (by simp)) hstar.isRegularValue (by rw [finrank_self])
    IsRestrictedContactType 𝓘(ℝ, Fin (finrank ℝ V - 1) → ℝ)
      Ω.constSmooth.1 (Ω.shiftedRadialPrimitive p₀).1
      (Subtype.val : {x : V // H x = c} → V) := by
  intro cS
  refine isRestrictedContactType_iff.2 ⟨Ω.mextDeriv_shiftedRadialPrimitive p₀,
    fun x ↦ (2⁻¹ : ℝ) • (x - p₀),
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const.smul (contDiff_id.sub contDiff_const)),
    Ω.constSmooth_interior_shiftedRadial p₀, ?_⟩
  refine (isTransverseAlong_coe_scalarRegularLevel_iff (fun x _ ↦ (hH x).of_le (by simp))
    hstar.isRegularValue).2 fun x hx ↦ ?_
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ H x ((2⁻¹ : ℝ) • (x - p₀)) ≠ 0
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero two_ne_zero) (hstar x hx).ne'

end StarShapedConvex

end TauCeti
