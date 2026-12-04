/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceTower

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompleteChainStop
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceChain
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveGlobal

/-!
# Global Embedded Resolution of 3-Dimensional Complete Hypersurfaces

This module assembles the complete proof of embedded resolution of singularities for a prime
hypersurface `Spec (S ⧸ (f)) ↪ Spec S` in a 3-dimensional complete regular local ring `S`
admitting a derivation `E : Derivation ℤ S S` with `E f ∉ (f)`:

1. `exists_embeddedBlowupTower_drop_maxMult`: combines Phase I curve regularization
   (`SpaceCurveGlobal.exists_embeddedBlowupTower_allEquimultipleCurvesRegular`), the macro-step
   active-chain extractor (`HypersurfaceChain`), and 3D active-chain termination
   (`CompleteChainStop.no_infinite_dim3_equimultiple_chain`) to strictly drop the maximum
   multiplicity `m ≥ 2` by at least `1`.
2. `exists_embeddedBlowupTower_multAt_le_one`: descends by induction on the uniform multiplicity
   bound `M` until `multAt H w ≤ 1` everywhere, yielding regularity of the strict transform.
3. `exists_blowup_regular_of_complete_hypersurface_dim_three`: collapses the embedded blowup tower
   via `HypersurfaceTower.exists_single_blowup_of_embedded_tower` to a single nonzero ideal
   `J : Ideal (S ⧸ (f))` whose blowup is regular of Krull dimension `≤ 2`.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section GlobalMultiplicityDescent

/-- **One multiplicity-drop phase (`m ≥ 2`)**: given an embedded 3-dimensional hypersurface `H`
proper over a complete Noetherian local base `Spec S` with `∀ w, multAt H w ≤ m`, there exists a
finite embedded blowup tower to `H₂` with `∀ w, multAt H₂ w ≤ m - 1`, preserving `EquidimThree`,
`HasNonemptyOpenRegular`, `HasNonvanishingDerivation`, and properness over `Spec S`. -/
private theorem exists_embeddedBlowupTower_drop_maxMult
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S]
    {W X : Scheme.{u}} {ι : X ⟶ W} (H : EmbeddedHypersurface W X ι)
    (hEq3 : EquidimThree W) {m : ℕ} (hm : 2 ≤ m) (hmax : ∀ w : W, multAt H w ≤ m)
    (π : W ⟶ Spec (.of S)) [IsProper π]
    (hregX : HasNonemptyOpenRegular X) (hD : HasNonvanishingDerivation H) :
    ∃ (W₂ X₂ : Scheme.{u}) (ι₂ : X₂ ⟶ W₂) (H₂ : EmbeddedHypersurface W₂ X₂ ι₂),
      IsEmbeddedBlowupTower H₂ H ∧
      (∀ w : W₂, multAt H₂ w ≤ m - 1) ∧
      EquidimThree W₂ ∧
      HasNonemptyOpenRegular X₂ ∧
      HasNonvanishingDerivation H₂ ∧
      ∃ π₂ : W₂ ⟶ Spec (.of S), IsProper π₂ := by
  obtain ⟨W₁, X₁, ι₁, H₁, htw₁, hmax₁, hEq3₁, hregX₁, ⟨π₁, hprop₁⟩, hall₁⟩ :=
    exists_embeddedBlowupTower_allEquimultipleCurvesRegular H hEq3 hm hmax π hregX
  have hD₁ : HasNonvanishingDerivation H₁ :=
    HasNonvanishingDerivation.of_embeddedBlowupTower htw₁ hD
  let st₁ : SubphaseState S m :=
    { W := W₁, X := X₁, ι := ι₁, H := H₁, πS := π₁, hproper := hprop₁,
      hEq := hEq3₁, hregX := hregX₁, hD := hD₁, hmax := hmax₁, hregCurves := hall₁ }
  obtain ⟨st₂, htw₂, hlt₂⟩ :=
    PaperLib.AlgebraicGeometry.exists_embeddedBlowupTower_empty_equimultipleLocus_of_no_chain hm st₁
      (fun A _ _ hdim φ _ f hf hprime hE hN1 hpow isPt hpt0 hinf_pt hnoAlg hnoForm excNext
        hpt_step curveCenter hcurve_step hexc_mem ↦
          no_infinite_dim3_equimultiple_chain hm A hdim φ f hf hprime hE hN1 hpow isPt hpt0
            hinf_pt hnoAlg hnoForm excNext hpt_step
            (fun n hn ↦ by
              cases n with
              | zero => exact absurd hpt0 hn
              | succ k =>
                obtain ⟨hp_prime, hp_dim, hp_reg, hf_p, rest⟩ := hcurve_step (k + 1) hn
                exact ⟨curveCenter (k + 1) hn, hp_prime, hp_dim, hp_reg, hf_p,
                  (fun _ heq ↦ by cases heq; exact hexc_mem k hn), rest⟩))
  exact ⟨st₂.W, st₂.X, st₂.ι, st₂.H,
    PaperLib.AlgebraicGeometry.IsEmbeddedBlowupTower.trans htw₂ htw₁,
    fun w ↦ by have := hlt₂ w; omega,
    st₂.hEq, st₂.hregX, st₂.hD, ⟨st₂.πS, st₂.hproper⟩⟩

/-- **Complete multiplicity descent to `multAt ≤ 1`**: iterating
`exists_embeddedBlowupTower_drop_maxMult` descends from any uniform bound `M` to `multAt ≤ 1`. -/
private theorem exists_embeddedBlowupTower_multAt_le_one
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S] :
    ∀ (M : ℕ) {W X : Scheme.{u}} {ι : X ⟶ W} (H : EmbeddedHypersurface W X ι),
      EquidimThree W → (∀ w : W, multAt H w ≤ M) →
      ∀ (π : W ⟶ Spec (.of S)) [IsProper π],
        HasNonemptyOpenRegular X → HasNonvanishingDerivation H →
        ∃ (W' X' : Scheme.{u}) (ι' : X' ⟶ W') (H' : EmbeddedHypersurface W' X' ι'),
          IsEmbeddedBlowupTower H' H ∧ ∀ w : W', multAt H' w ≤ 1 := by
  intro M
  induction M with
  | zero =>
    intro W X ι H _ hmax _ _ _ _
    exact ⟨W, X, ι, H, .refl, fun w ↦ le_trans (hmax w) (by omega)⟩
  | succ k ih =>
    intro W X ι H hEq3 hmax π _ hregX hD
    by_cases hk : k = 0
    · subst hk
      exact ⟨W, X, ι, H, .refl, hmax⟩
    · have hm : 2 ≤ k + 1 := by omega
      obtain ⟨W₁, X₁, ι₁, H₁, htw₁, hmax₁, hEq3₁, hregX₁, hD₁, ⟨π₁, hprop₁⟩⟩ :=
        exists_embeddedBlowupTower_drop_maxMult H hEq3 hm hmax π hregX hD
      have hmax₁' : ∀ w : W₁, multAt H₁ w ≤ k := fun w ↦ by
        have := hmax₁ w; omega
      obtain ⟨W', X', ι', H', htw₂, hle1⟩ := ih H₁ hEq3₁ hmax₁' π₁ hregX₁ hD₁
      exact ⟨W', X', ι', H',
        PaperLib.AlgebraicGeometry.IsEmbeddedBlowupTower.trans htw₂ htw₁, hle1⟩

/-- **Embedded Resolution of 3-Dimensional Complete Hypersurfaces**: for any 3-dimensional complete
regular local ring `S`, prime element `f ∈ maximalIdeal S`, and derivation
`E : Derivation ℤ S S` with `E f ∉ Ideal.span {f}`, there exists a nonzero ideal
`J : Ideal (S ⧸ Ideal.span {f})` whose blowup is regular of Krull dimension `≤ 2`. -/
theorem exists_blowup_regular_of_complete_hypersurface_dim_three
    (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : ringKrullDim S = 3) {f : S} (hf : Prime f) (hfm : f ∈ maximalIdeal S)
    (hder : ∃ E : Derivation ℤ S S, E f ∉ Ideal.span {f}) :
    let B := S ⧸ Ideal.span {f}
    ∃ (J : Ideal B), J ≠ ⊥ ∧
      IsRegular (Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ∧
      topologicalKrullDim (Scheme.IdealSheafData.ofIdealTop
        (J.map (Scheme.ΓSpecIso (.of B)).inv.hom)).blowup ≤ 2 := by
  obtain ⟨E, hEf⟩ := hder
  let H₀ := EmbeddedHypersurface.ofPrime hdim hf hfm
  have hEq₀ : EquidimThree (Spec (.of S)) := EquidimThree.ofSpecLocal hdim
  have hregX₀ : HasNonemptyOpenRegular (Spec (.of (S ⧸ Ideal.span {f}))) :=
    HasNonemptyOpenRegular.of_derivation hf E hEf
  have hD₀ : HasNonvanishingDerivation H₀ := HasNonvanishingDerivation.ofPrime hdim hf hfm E hEf
  obtain ⟨M, hM⟩ :=
    PaperLib.AlgebraicGeometry.exists_max_multAt H₀
      (isClosed_equimultipleLocus_complete H₀ (𝟙 (Spec (.of S))) hregX₀)
  obtain ⟨W_n, X_n, ι_n, H_n, htw, hle1⟩ :=
    exists_embeddedBlowupTower_multAt_le_one M H₀ hEq₀ hM (𝟙 (Spec (.of S))) hregX₀ hD₀
  exact exists_single_blowup_of_embedded_tower S hdim hf hfm H_n htw
    (isRegular_of_forall_multAt_le_one H_n hle1)

end GlobalMultiplicityDescent

end AlgebraicGeometry
