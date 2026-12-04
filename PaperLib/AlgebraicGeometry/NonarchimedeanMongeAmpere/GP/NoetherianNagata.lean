module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.NagataDomination
public import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic

import PaperLib.AlgebraicGeometry.Compactification.Existence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.NagataPieces
import PaperLib.AlgebraicGeometry.Scheme.Compactification.NagataSeparation
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Gluing.Separated

/-!
# Noetherian Nagata Compactification for Integral Schemes (Deligne's Proof)

This module establishes Nagata compactification for separated finite-type morphisms
`f : X ⟶ Spec R₀` from an integral scheme `X` to the spectrum of a Noetherian ring `R₀`:

1. **Gluing two dense compactifications** (`glue_denseCompactification`): given nonempty opens
   `U₁, U₂ ⊆ X` with schematically dense compactifications `C₁` of `U₁ ⟶ Spec R₀` and `C₂` of
   `U₂ ⟶ Spec R₀`, produces a schematically dense compactification of `(U₁ ⊔ U₂) ⟶ Spec R₀` via
   Deligne's blowup separation (`NagataSeparation`), two-stage blowup domination
   (`NagataPieces`), and separated pushout gluing dominated by a proper third blowup `R''`.
2. **Noetherian integral Nagata compactification**
   (`exists_denseCompactification_of_isIntegral_isNoetherian`): finite induction over a finite
   nonempty affine open cover of `X`, starting from quasi-affine projective compactifications.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti PaperLib.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

private lemma comp_apply_eq {X Y Z : Scheme.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g : X ⟶ Z}
    (h : f₁ ≫ f₂ = g) (x : X) : f₂ (f₁ x) = g x := by
  rw [← Scheme.Hom.comp_apply, h]

private lemma comp_apply_eq_comp {X Y₁ Y₂ Z : Scheme.{u}}
    {f₁ : X ⟶ Y₁} {f₂ : Y₁ ⟶ Z} {g₁ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    (h : f₁ ≫ f₂ = g₁ ≫ g₂) (x : X) : f₂ (f₁ x) = g₂ (g₁ x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]

/-! ### Part 3: Gluing two dense compactifications (Piece C) -/

section Gluing

/-- **Gluing two dense compactifications (Piece C)**: given nonempty opens `U₁, U₂ ⊆ X` of an
integral separated finite-type `Spec R₀`-scheme `X` (`R₀` Noetherian) admitting schematically dense
compactifications over `Spec R₀`, their union `U₁ ⊔ U₂` also admits a schematically dense
compactification over `Spec R₀`. -/
theorem glue_denseCompactification {R₀ : Type u} [CommRing R₀] [IsNoetherianRing R₀]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R₀)) [IsSeparated f]
    [LocallyOfFiniteType f] (U₁ U₂ : X.Opens) [Nonempty U₁] [Nonempty U₂]
    (C₁ : DenseCompactification (U₁.ι ≫ f)) (C₂ : DenseCompactification (U₂.ι ≫ f)) :
    Nonempty (DenseCompactification ((U₁ ⊔ U₂ : X.Opens).ι ≫ f)) := by
  let U₁₂ : X.Opens := U₁ ⊓ U₂
  let i₁ : U₁₂.toScheme ⟶ U₁.toScheme := X.homOfLE inf_le_left
  let i₂ : U₁₂.toScheme ⟶ U₂.toScheme := X.homOfLE inf_le_right
  obtain ⟨Q₁, Q₂, R', J₁, _, _, _, pQ₁, pQ₂, pR', _, _, _, _,
    aR', b₂, _, _, _, E₁, O₂, A₁, A₂, _, u₁, u₂, _, _,
    j₁'', j₂'', _, _, jB, _, ψ₁, _, hA₁₂_top, hO₂_eq, hA₁_iff, hE₁_iff, hCart_A₂,
    hψ₁_q₁', hψ₁_u₁, hu_p, hu₂, haR'_p, hb₂_p, hb₂_O₂,
    hj₁''_p, hj₂''_p, hi₁_j₁'', hi₂_j₂'', hj₁''_pre, hj₂''_pre⟩ :=
    exists_gluing_pieces f U₁ U₂ C₁ C₂
  let Q₁' := J₁.blowup
  let q₁' : Q₁' ⟶ Q₁ := J₁.blowupToBase
  let pQ₁' : Q₁' ⟶ Spec (.of R₀) := q₁' ≫ pQ₁
  let B : R'.Opens := A₁ ⊓ A₂
  let ι_BA₂ : B.toScheme ⟶ A₂.toScheme := R'.homOfLE inf_le_right
  have _ : IsLocallyNoetherian (Spec (.of R₀)) := inferInstance
  have _ : IsLocallyNoetherian Q₁' := LocallyOfFiniteType.isLocallyNoetherian pQ₁'
  have _ : IsLocallyNoetherian Q₂ := LocallyOfFiniteType.isLocallyNoetherian pQ₂
  have _ : IsLocallyNoetherian R' := LocallyOfFiniteType.isLocallyNoetherian pR'
  have _ : CompactSpace Q₁' := compactSpace_of_quasiCompact pQ₁'
  have _ : CompactSpace Q₂ := compactSpace_of_quasiCompact pQ₂
  have _ : CompactSpace R' := compactSpace_of_quasiCompact pR'
  have _ : NoetherianSpace Q₁' := noetherianSpace_of_isLocallyNoetherian_compact
  have _ : NoetherianSpace Q₂ := noetherianSpace_of_isLocallyNoetherian_compact
  have _ : NoetherianSpace R' := noetherianSpace_of_isLocallyNoetherian_compact
  have _ : NoetherianSpace E₁.toScheme := E₁.ι.isOpenEmbedding.isInducing.noetherianSpace
  have _ : NoetherianSpace O₂.toScheme := O₂.ι.isOpenEmbedding.isInducing.noetherianSpace
  -- Step 4a: Form the glued scheme `P := pushout u₁ u₂` over `Spec R₀`.
  let P : Scheme.{u} := pushout u₁ u₂
  let pE₁ : E₁.toScheme ⟶ Spec (.of R₀) := E₁.ι ≫ pQ₁'
  let pO₂ : O₂.toScheme ⟶ Spec (.of R₀) := O₂.ι ≫ pQ₂
  let pP : P ⟶ Spec (.of R₀) := pushout.desc pE₁ pO₂ hu_p
  have _ : LocallyOfFiniteType pP := LocallyOfFiniteType.pushout_desc u₁ u₂ pE₁ pO₂ hu_p
  have _ : QuasiCompact pP := QuasiCompact.pushout_desc u₁ u₂ pE₁ pO₂ hu_p
  -- Step 4b: Blow up `R'` along `I'' := J₁.comap aR'` to obtain proper `R''` dominating `Q₁', Q₂`.
  let I'' : R'.IdealSheafData := J₁.comap aR'
  have hI''_prop : IsProper I''.blowupToBase :=
    I''.isProper_blowupToBase fun V ↦ (IsLocallyNoetherian.component_noetherian V).noetherian _
  let R'' : Scheme.{u} := I''.blowup
  let c₀ : R'' ⟶ R' := I''.blowupToBase
  let c₁ : R'' ⟶ Q₁' := J₁.blowupMap aR'
  let c₂ : R'' ⟶ Q₂ := c₀ ≫ b₂
  have hc₁_q₁' : c₁ ≫ q₁' = c₀ ≫ aR' := J₁.blowupMap_blowupToBase aR'
  have hc₁_p : c₁ ≫ pQ₁' = c₀ ≫ pR' := by
    dsimp only [pQ₁']
    rw [← Category.assoc, hc₁_q₁', Category.assoc, haR'_p]
  have hc₂_p : c₂ ≫ pQ₂ = c₀ ≫ pR' := by
    dsimp only [c₂]
    rw [Category.assoc, hb₂_p]
  have _ : IsProper c₁ := by
    have _ : IsProper (c₁ ≫ pQ₁') := hc₁_p.symm ▸ inferInstance
    exact IsProper.of_comp c₁ pQ₁'
  have _ : IsProper c₂ := inferInstance
  -- Section `σ : A₂ ⟶ R''` of `c₀` over `A₂`, showing `IsIso (c₀ ∣_ A₂)` and surjectivity.
  have hCart_I''A₂ : (I''.comap A₂.ι).IsEffectiveCartier := by
    dsimp only [I'']
    rw [← comap_comp]
    exact hCart_A₂
  let σ : A₂.toScheme ⟶ R'' := I''.blowupLift A₂.ι hCart_I''A₂
  have hσ_c₀ : σ ≫ c₀ = A₂.ι := I''.blowupLift_blowupToBase _ _
  have hσ_c₁ : σ ≫ c₁ = ψ₁ := by
    refine J₁.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, hc₁_q₁', ← Category.assoc, hσ_c₀, hψ₁_q₁']
    · rw [Category.assoc, hc₁_q₁', ← Category.assoc, hσ_c₀]
      exact hCart_A₂
  have hσ_range : Set.range σ ⊆ Set.range (c₀ ⁻¹ᵁ A₂).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    change c₀ (σ a) ∈ A₂
    rw [comp_apply_eq hσ_c₀ a]
    exact a.2
  let σ' : A₂.toScheme ⟶ (c₀ ⁻¹ᵁ A₂).toScheme := IsOpenImmersion.lift (c₀ ⁻¹ᵁ A₂).ι σ hσ_range
  have hσ' : σ' ≫ (c₀ ⁻¹ᵁ A₂).ι = σ := IsOpenImmersion.lift_fac _ _ _
  have hc₀_A₂_iso : IsIso (c₀ ∣_ A₂) := by
    refine ⟨⟨σ', ?_, ?_⟩⟩
    · apply (cancel_mono (c₀ ⁻¹ᵁ A₂).ι).mp
      rw [Category.id_comp, Category.assoc, hσ']
      have hbase : ((c₀ ∣_ A₂) ≫ σ) ≫ I''.blowupToBase = (c₀ ⁻¹ᵁ A₂).ι ≫ I''.blowupToBase := by
        change ((c₀ ∣_ A₂) ≫ σ) ≫ c₀ = (c₀ ⁻¹ᵁ A₂).ι ≫ c₀
        rw [Category.assoc, hσ_c₀, morphismRestrict_ι]
      refine I''.blowup_hom_ext hbase ?_
      rw [hbase, comap_comp]
      exact I''.isEffectiveCartier_comap_blowupToBase.comap (c₀ ⁻¹ᵁ A₂).ι
    · apply (cancel_mono A₂.ι).mp
      rw [Category.id_comp, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσ', hσ_c₀]
  have _ : IsDominant c₀ := by
    have _ : IsDominant (σ ≫ c₀) := by
      rw [hσ_c₀]; exact isDominant_of_isOpenImmersion_of_nonempty A₂.ι
    exact isDominant_of_comp_left σ c₀
  have _ : IsDominant c₁ := by
    have _ : IsDominant (σ ≫ c₁) := by
      rw [hσ_c₁]; exact isDominant_of_isOpenImmersion_of_nonempty ψ₁
    exact isDominant_of_comp_left σ c₁
  have _ : IsDominant c₂ := inferInstance
  have hc₁_surj : Function.Surjective c₁ := surjective_of_isProper_of_isDominant c₁
  have hc₂_surj : Function.Surjective c₂ := surjective_of_isProper_of_isDominant c₂
  -- Step 4c: Separatedness of `pP` via `IsSeparated.pushout_desc_iff`.
  let U_E : R''.Opens := c₁ ⁻¹ᵁ E₁
  let U_O : R''.Opens := c₂ ⁻¹ᵁ O₂
  have hUEO_eq : U_E ⊓ U_O = c₀ ⁻¹ᵁ B := by
    apply le_antisymm
    · rintro x ⟨hxE, hxO⟩
      refine ⟨?_, ?_⟩
      · change c₀ x ∈ A₁
        rw [hA₁_iff, ← comp_apply_eq_comp hc₁_q₁' x]
        exact (hE₁_iff (c₁ x)).mp hxE
      · by_contra hnot
        have hmem : c₂ x ∈ b₂ '' (A₂ : Set R')ᶜ := ⟨c₀ x, hnot, rfl⟩
        have hxO' : c₂ x ∈ (b₂ '' (A₂ : Set R')ᶜ)ᶜ := hO₂_eq ▸ hxO
        exact hxO' hmem
    · rintro x ⟨hxA₁, hxA₂⟩
      refine ⟨?_, ?_⟩
      · change c₁ x ∈ E₁
        rw [hE₁_iff, comp_apply_eq_comp hc₁_q₁' x]
        exact (hA₁_iff (c₀ x)).mp hxA₁
      · exact hb₂_O₂ (c₀ x) hxA₂
  have hσB_range : Set.range (ι_BA₂ ≫ σ) ⊆ Set.range (c₀ ⁻¹ᵁ B).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨b, rfl⟩
    change c₀ (σ (ι_BA₂ b)) ∈ B
    rw [comp_apply_eq hσ_c₀ (ι_BA₂ b)]
    change (ι_BA₂ ≫ A₂.ι) b ∈ B
    rw [Scheme.homOfLE_ι]
    exact b.2
  let σB : B.toScheme ⟶ (c₀ ⁻¹ᵁ B).toScheme :=
    IsOpenImmersion.lift (c₀ ⁻¹ᵁ B).ι (ι_BA₂ ≫ σ) hσB_range
  have hσB : σB ≫ (c₀ ⁻¹ᵁ B).ι = ι_BA₂ ≫ σ := IsOpenImmersion.lift_fac _ _ _
  have hc₀_B_inv : (c₀ ∣_ B) ≫ σB = 𝟙 (c₀ ⁻¹ᵁ B).toScheme := by
    apply (cancel_mono (c₀ ⁻¹ᵁ B).ι).mp
    rw [Category.id_comp, Category.assoc, hσB]
    have hbase : ((c₀ ∣_ B) ≫ ι_BA₂ ≫ σ) ≫ I''.blowupToBase =
        (c₀ ⁻¹ᵁ B).ι ≫ I''.blowupToBase := by
      change ((c₀ ∣_ B) ≫ ι_BA₂ ≫ σ) ≫ c₀ = (c₀ ⁻¹ᵁ B).ι ≫ c₀
      rw [Category.assoc, Category.assoc, hσ_c₀, Scheme.homOfLE_ι, morphismRestrict_ι]
    refine I''.blowup_hom_ext hbase ?_
    rw [hbase, comap_comp]
    exact I''.isEffectiveCartier_comap_blowupToBase.comap (c₀ ⁻¹ᵁ B).ι
  have hc₀_B_iso : IsIso (c₀ ∣_ B) := by
    refine ⟨⟨σB, hc₀_B_inv, ?_⟩⟩
    apply (cancel_mono B.ι).mp
    rw [Category.id_comp, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσB,
      Category.assoc, hσ_c₀, Scheme.homOfLE_ι]
  have hc₀_B_u₁ : (c₀ ∣_ B) ≫ u₁ ≫ E₁.ι = (c₀ ⁻¹ᵁ B).ι ≫ c₁ := by
    rw [← hψ₁_u₁, ← hσ_c₁]
    have h1 : (c₀ ∣_ B) ≫ (ι_BA₂ ≫ σ) ≫ c₁ = (c₀ ⁻¹ᵁ B).ι ≫ c₁ := by
      rw [← hσB, ← Category.assoc, ← Category.assoc, hc₀_B_inv, Category.id_comp]
    simpa only [Category.assoc] using h1
  have hc₀_B_u₂ : (c₀ ∣_ B) ≫ u₂ ≫ O₂.ι = (c₀ ⁻¹ᵁ B).ι ≫ c₂ := by
    rw [hu₂, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  let c₁₂ : R'' ⟶ pullback pQ₁' pQ₂ := pullback.lift c₁ c₂ (hc₁_p.trans hc₂_p.symm)
  have _ : IsProper c₁₂ := by
    have _ : IsProper (c₁₂ ≫ pullback.fst pQ₁' pQ₂) := by
      rw [pullback.lift_fst]; infer_instance
    exact IsProper.of_comp c₁₂ (pullback.fst pQ₁' pQ₂)
  let ι_EO : pullback pE₁ pO₂ ⟶ pullback pQ₁' pQ₂ :=
    pullback.map pE₁ pO₂ pQ₁' pQ₂ E₁.ι O₂.ι (𝟙 (Spec (.of R₀)))
      (by rw [Category.comp_id]) (by rw [Category.comp_id])
  have _ : IsOpenImmersion ι_EO := inferInstance
  have hι_EO_range : ι_EO.opensRange =
      pullback.fst pQ₁' pQ₂ ⁻¹ᵁ E₁ ⊓ pullback.snd pQ₁' pQ₂ ⁻¹ᵁ O₂ := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨?_, ?_⟩
      · change pullback.fst pQ₁' pQ₂ (ι_EO w) ∈ E₁
        rw [comp_apply_eq_comp (pullback.lift_fst _ _ _ :
          ι_EO ≫ pullback.fst pQ₁' pQ₂ = pullback.fst pE₁ pO₂ ≫ E₁.ι) w]
        exact (pullback.fst pE₁ pO₂ w).2
      · change pullback.snd pQ₁' pQ₂ (ι_EO w) ∈ O₂
        rw [comp_apply_eq_comp (pullback.lift_snd _ _ _ :
          ι_EO ≫ pullback.snd pQ₁' pQ₂ = pullback.snd pE₁ pO₂ ≫ O₂.ι) w]
        exact (pullback.snd pE₁ pO₂ w).2
    · rintro ⟨hp1, hp2⟩
      let W : (pullback pQ₁' pQ₂).Opens :=
        pullback.fst pQ₁' pQ₂ ⁻¹ᵁ E₁ ⊓ pullback.snd pQ₁' pQ₂ ⁻¹ᵁ O₂
      have hW1 : Set.range (W.ι ≫ pullback.fst pQ₁' pQ₂) ⊆ Set.range E₁.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨⟨q, hq1, _⟩, rfl⟩
        exact hq1
      have hW2 : Set.range (W.ι ≫ pullback.snd pQ₁' pQ₂) ⊆ Set.range O₂.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨⟨q, _, hq2⟩, rfl⟩
        exact hq2
      let l₁ := IsOpenImmersion.lift E₁.ι (W.ι ≫ pullback.fst pQ₁' pQ₂) hW1
      let l₂ := IsOpenImmersion.lift O₂.ι (W.ι ≫ pullback.snd pQ₁' pQ₂) hW2
      have hl : l₁ ≫ pE₁ = l₂ ≫ pO₂ := by
        dsimp only [pE₁, pO₂]
        rw [← Category.assoc l₁, IsOpenImmersion.lift_fac, ← Category.assoc l₂,
          IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, pullback.condition]
      let sW : W.toScheme ⟶ pullback pE₁ pO₂ := pullback.lift l₁ l₂ hl
      have hsW : sW ≫ ι_EO = W.ι := by
        apply pullback.hom_ext
        · simp [sW, ι_EO, l₁]
        · simp [sW, ι_EO, l₂]
      exact ⟨sW ⟨p, hp1, hp2⟩, comp_apply_eq hsW ⟨p, hp1, hp2⟩⟩
  have hc₁₂_pre : c₁₂ ⁻¹ᵁ ι_EO.opensRange = c₀ ⁻¹ᵁ B := by
    rw [← hUEO_eq]
    ext x
    change c₁₂ x ∈ ι_EO.opensRange ↔ _
    rw [hι_EO_range]
    change (pullback.fst pQ₁' pQ₂ (c₁₂ x) ∈ E₁ ∧ pullback.snd pQ₁' pQ₂ (c₁₂ x) ∈ O₂) ↔
      (c₁ x ∈ E₁ ∧ c₂ x ∈ O₂)
    rw [comp_apply_eq (pullback.lift_fst c₁ c₂ _) x, comp_apply_eq (pullback.lift_snd c₁ c₂ _) x]
  have hc₁₂_range : Set.range ((c₀ ⁻¹ᵁ B).ι ≫ c₁₂) ⊆ Set.range ι_EO := by
    rintro _ ⟨x, rfl⟩
    change c₁₂ ((c₀ ⁻¹ᵁ B).ι x) ∈ ι_EO.opensRange
    have hx : x.1 ∈ c₁₂ ⁻¹ᵁ ι_EO.opensRange := hc₁₂_pre.symm ▸ x.2
    exact hx
  let c₁₂' : (c₀ ⁻¹ᵁ B).toScheme ⟶ pullback pE₁ pO₂ :=
    IsOpenImmersion.lift ι_EO ((c₀ ⁻¹ᵁ B).ι ≫ c₁₂) hc₁₂_range
  have hc₁₂' : c₁₂' ≫ ι_EO = (c₀ ⁻¹ᵁ B).ι ≫ c₁₂ := IsOpenImmersion.lift_fac _ _ _
  have hc₁₂'_pb : IsPullback c₁₂' (c₀ ⁻¹ᵁ B).ι ι_EO c₁₂ :=
    IsOpenImmersion.isPullback c₁₂' (c₀ ⁻¹ᵁ B).ι ι_EO c₁₂ hc₁₂'.symm
      (by rw [hc₁₂_pre, Scheme.Opens.opensRange_ι])
  have _ : IsProper c₁₂' := MorphismProperty.of_isPullback hc₁₂'_pb.flip inferInstance
  let δ : B.toScheme ⟶ pullback pE₁ pO₂ := pullback.lift u₁ u₂ hu_p
  have hc₀_δ : (c₀ ∣_ B) ≫ δ = c₁₂' := by
    apply (cancel_mono ι_EO).mp
    rw [hc₁₂']
    apply pullback.hom_ext
    · simp only [δ, ι_EO, c₁₂, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        hc₀_B_u₁]
    · simp only [δ, ι_EO, c₁₂, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        hc₀_B_u₂]
  have _ : IsProper δ := by
    have hδ : δ = inv (c₀ ∣_ B) ≫ c₁₂' := by rw [← hc₀_δ, IsIso.inv_hom_id_assoc]
    rw [hδ]; infer_instance
  have hδ_imm : IsImmersion δ := by
    let pB : B.toScheme ⟶ Spec (.of R₀) := u₁ ≫ pE₁
    have hpB_eq : pB = u₂ ≫ pO₂ := hu_p
    let g : B.toScheme ⟶ pullback pB pO₂ :=
      pullback.lift (𝟙 B.toScheme) u₂ (by rw [Category.id_comp, hpB_eq])
    let m : pullback pB pO₂ ⟶ pullback pE₁ pO₂ :=
      pullback.map pB pO₂ pE₁ pO₂ u₁ (𝟙 O₂.toScheme) (𝟙 (Spec (.of R₀)))
        (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
    have hgm : g ≫ m = δ := by
      apply pullback.hom_ext <;> simp [g, m, δ]
    have _ : IsOpenImmersion m := inferInstance
    let μ : pullback pB pO₂ ⟶ pullback pO₂ pO₂ :=
      pullback.map pB pO₂ pO₂ pO₂ u₂ (𝟙 O₂.toScheme) (𝟙 (Spec (.of R₀)))
        (by rw [Category.comp_id]; exact hpB_eq) (by rw [Category.id_comp, Category.comp_id])
    have hsq : g ≫ μ = u₂ ≫ pullback.diagonal pO₂ := by
      apply pullback.hom_ext <;> simp [g, μ]
    have hpb : IsPullback g u₂ μ (pullback.diagonal pO₂) := by
      refine IsPullback.of_isLimit (c := PullbackCone.mk g u₂ hsq)
        (PullbackCone.IsLimit.mk hsq (fun s ↦ s.fst ≫ pullback.fst pB pO₂) (fun s ↦ ?_)
          (fun s ↦ ?_) (fun s t ht1 _ ↦ ?_))
      · apply pullback.hom_ext
        · simp [g]
        · simp only [g, Category.assoc, pullback.lift_snd]
          have h1 := congrArg (· ≫ pullback.fst pO₂ pO₂) s.condition
          have h2 := congrArg (· ≫ pullback.snd pO₂ pO₂) s.condition
          simp only [μ, Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h1 h2
          exact h1.trans h2.symm
      · have h1 := congrArg (· ≫ pullback.fst pO₂ pO₂) s.condition
        simpa [μ, Category.assoc] using h1
      · have h := congrArg (· ≫ pullback.fst pB pO₂) ht1
        simpa [g, Category.assoc] using h
    have _ : IsClosedImmersion g :=
      MorphismProperty.of_isPullback hpb.flip
        (inferInstance : IsClosedImmersion (pullback.diagonal pO₂))
    rw [← hgm]; infer_instance
  have hδ_closed : IsClosedImmersion δ :=
    IsClosedImmersion.of_isPreimmersion δ δ.isClosedMap.isClosed_range
  have _ : IsSeparated pP := (IsSeparated.pushout_desc_iff u₁ u₂ pE₁ pO₂ hu_p).mpr hδ_closed
  -- Step 4d: Universal closedness of `pP` via surjective map `π : R'' ⟶ P`.
  have hUEO_top : U_E ⊔ U_O = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : c₀ x ∈ A₁
    · refine Or.inl ?_
      change c₁ x ∈ E₁
      rw [hE₁_iff, comp_apply_eq_comp hc₁_q₁' x]
      exact (hA₁_iff (c₀ x)).mp hx
    · refine Or.inr ?_
      have hxA₂ : c₀ x ∈ A₂ := by
        have h := SetLike.ext_iff.mp hA₁₂_top (c₀ x)
        rcases h.mpr trivial with h1 | h2
        · exact (hx h1).elim
        · exact h2
      exact hb₂_O₂ (c₀ x) hxA₂
  have _ : IsIso (Scheme.pushoutOpensDesc U_E U_O) := Scheme.isIso_pushoutOpensDesc U_E U_O hUEO_top
  let e_EO : (U_E ⊓ U_O : R''.Opens).toScheme ≅ (c₀ ⁻¹ᵁ B).toScheme := R''.isoOfEq hUEO_eq
  have hglue : R''.homOfLE (inf_le_left : U_E ⊓ U_O ≤ U_E) ≫ (c₁ ∣_ E₁) ≫ pushout.inl u₁ u₂ =
      R''.homOfLE (inf_le_right : U_E ⊓ U_O ≤ U_O) ≫ (c₂ ∣_ O₂) ≫ pushout.inr u₁ u₂ := by
    have hL : R''.homOfLE (inf_le_left : U_E ⊓ U_O ≤ U_E) ≫ (c₁ ∣_ E₁) =
        e_EO.hom ≫ (c₀ ∣_ B) ≫ u₁ := by
      apply (cancel_mono E₁.ι).mp
      rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc,
        Category.assoc, Category.assoc, hc₀_B_u₁, ← Category.assoc, Scheme.isoOfEq_hom_ι]
    have hR : R''.homOfLE (inf_le_right : U_E ⊓ U_O ≤ U_O) ≫ (c₂ ∣_ O₂) =
        e_EO.hom ≫ (c₀ ∣_ B) ≫ u₂ := by
      apply (cancel_mono O₂.ι).mp
      rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc,
        Category.assoc, Category.assoc, hc₀_B_u₂, ← Category.assoc e_EO.hom, Scheme.isoOfEq_hom_ι]
    rw [← Category.assoc, hL, Category.assoc, Category.assoc, pushout.condition,
      ← Category.assoc (c₀ ∣_ B), ← Category.assoc e_EO.hom, ← hR, Category.assoc]
  let π : R'' ⟶ P :=
    inv (Scheme.pushoutOpensDesc U_E U_O) ≫
      pushout.desc ((c₁ ∣_ E₁) ≫ pushout.inl u₁ u₂) ((c₂ ∣_ O₂) ≫ pushout.inr u₁ u₂) hglue
  have hπ_E : U_E.ι ≫ π = (c₁ ∣_ E₁) ≫ pushout.inl u₁ u₂ := by
    rw [← Scheme.inl_pushoutOpensDesc U_E U_O, Category.assoc]
    dsimp only [π]
    rw [← Category.assoc (Scheme.pushoutOpensDesc U_E U_O), IsIso.hom_inv_id, Category.id_comp,
      pushout.inl_desc]
  have hπ_O : U_O.ι ≫ π = (c₂ ∣_ O₂) ≫ pushout.inr u₁ u₂ := by
    rw [← Scheme.inr_pushoutOpensDesc U_E U_O, Category.assoc]
    dsimp only [π]
    rw [← Category.assoc (Scheme.pushoutOpensDesc U_E U_O), IsIso.hom_inv_id, Category.id_comp,
      pushout.inr_desc]
  have hπ_pP : π ≫ pP = c₀ ≫ pR' := by
    apply (cancel_epi (Scheme.pushoutOpensDesc U_E U_O)).mp
    apply pushout.hom_ext
    · rw [← Category.assoc, Scheme.inl_pushoutOpensDesc, ← Category.assoc, hπ_E,
        Category.assoc, pushout.inl_desc, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, hc₁_p, ← Category.assoc, Scheme.inl_pushoutOpensDesc_assoc, Category.assoc]
    · rw [← Category.assoc, Scheme.inr_pushoutOpensDesc, ← Category.assoc, hπ_O,
        Category.assoc, pushout.inr_desc, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, hc₂_p, ← Category.assoc, Scheme.inr_pushoutOpensDesc_assoc, Category.assoc]
  have hπ_surj : Function.Surjective π := by
    intro p
    have hcov :=
      SetLike.ext_iff.mp (Scheme.opensRange_pushout_inl_sup_opensRange_pushout_inr u₁ u₂) p
    rcases hcov.mpr trivial with ⟨e, rfl⟩ | ⟨o, rfl⟩
    · obtain ⟨x, hx⟩ := hc₁_surj (E₁.ι e)
      have hxE : x ∈ U_E := by change c₁ x ∈ E₁; rw [hx]; exact e.2
      refine ⟨x, ?_⟩
      have h1 : π x = pushout.inl u₁ u₂ ((c₁ ∣_ E₁) ⟨x, hxE⟩) := by
        have ha := comp_apply_eq_comp hπ_E ⟨x, hxE⟩
        exact ha
      have h2 : (c₁ ∣_ E₁) ⟨x, hxE⟩ = e := by
        apply E₁.ι.isOpenEmbedding.injective
        exact (comp_apply_eq_comp (morphismRestrict_ι c₁ E₁) ⟨x, hxE⟩).trans hx
      rw [h1, h2]
    · obtain ⟨x, hx⟩ := hc₂_surj (O₂.ι o)
      have hxO : x ∈ U_O := by change c₂ x ∈ O₂; rw [hx]; exact o.2
      refine ⟨x, ?_⟩
      have h1 : π x = pushout.inr u₁ u₂ ((c₂ ∣_ O₂) ⟨x, hxO⟩) := by
        have ha := comp_apply_eq_comp hπ_O ⟨x, hxO⟩
        exact ha
      have h2 : (c₂ ∣_ O₂) ⟨x, hxO⟩ = o := by
        apply O₂.ι.isOpenEmbedding.injective
        exact (comp_apply_eq_comp (morphismRestrict_ι c₂ O₂) ⟨x, hxO⟩).trans hx
      rw [h1, h2]
  have _ : Surjective π := ⟨hπ_surj⟩
  have _ : UniversallyClosed (π ≫ pP) := hπ_pP.symm ▸ inferInstance
  have _ : UniversallyClosed pP := UniversallyClosed.of_comp_surjective π pP
  have _ : IsProper pP := ⟨⟩
  -- Step 4e: Open immersion `j : (U₁ ⊔ U₂) ⟶ P` and dense replacement.
  let eU : pushout i₁ i₂ ≅ (U₁ ⊔ U₂ : X.Opens).toScheme :=
    IsOpenImmersion.isoOfRangeEq (Scheme.pushoutOpensDesc U₁ U₂) (U₁ ⊔ U₂ : X.Opens).ι (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_pushoutOpensDesc, Scheme.Opens.range_ι])
  have heU_hom : eU.hom ≫ (U₁ ⊔ U₂ : X.Opens).ι = Scheme.pushoutOpensDesc U₁ U₂ :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let j₀_map : pushout i₁ i₂ ⟶ P :=
    pushout.map i₁ i₂ u₁ u₂ j₁'' j₂'' jB hi₁_j₁'' hi₂_j₂''
  have hpb₁ : IsPullback jB i₁ u₁ j₁'' :=
    IsOpenImmersion.isPullback jB i₁ u₁ j₁'' hi₁_j₁'' hj₁''_pre
  have hpb₂ : IsPullback jB i₂ u₂ j₂'' :=
    IsOpenImmersion.isPullback jB i₂ u₂ j₂'' hi₂_j₂'' hj₂''_pre
  have hpb_inl : IsPullback j₁'' (pushout.inl i₁ i₂) (pushout.inl u₁ u₂) j₀_map :=
    Scheme.isPullback_pushout_map_inl_of_isPullback u₁ u₂ i₁ i₂ j₁'' j₂'' jB
      hi₁_j₁''.symm hi₂_j₂''.symm hpb₂
  have hpb_inr : IsPullback j₂'' (pushout.inr i₁ i₂) (pushout.inr u₁ u₂) j₀_map :=
    Scheme.isPullback_pushout_map_inr_of_isPullback u₁ u₂ i₁ i₂ j₁'' j₂'' jB
      hi₁_j₁''.symm hi₂_j₂''.symm hpb₁
  have _ : IsOpenImmersion j₀_map := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsOpenImmersion)
      (Scheme.pushoutOpenCover u₁ u₂) ?_
    rintro (_ | _)
    · let hiso := hpb_inl.flip.isoPullback
      have h : pullback.snd j₀_map (pushout.inl u₁ u₂) = hiso.inv ≫ j₁'' := by
        rw [Iso.eq_inv_comp]; exact IsPullback.isoPullback_hom_snd hpb_inl.flip
      change IsOpenImmersion (pullback.snd j₀_map (pushout.inl u₁ u₂))
      rw [h]; infer_instance
    · let hiso := hpb_inr.flip.isoPullback
      have h : pullback.snd j₀_map (pushout.inr u₁ u₂) = hiso.inv ≫ j₂'' := by
        rw [Iso.eq_inv_comp]; exact IsPullback.isoPullback_hom_snd hpb_inr.flip
      change IsOpenImmersion (pullback.snd j₀_map (pushout.inr u₁ u₂))
      rw [h]; infer_instance
  let j : (U₁ ⊔ U₂ : X.Opens).toScheme ⟶ P := eU.inv ≫ j₀_map
  have _ : IsOpenImmersion j := inferInstance
  have _ : CompactSpace C₁.obj.Xbar := compactSpace_of_quasiCompact C₁.obj.p
  have _ : CompactSpace C₂.obj.Xbar := compactSpace_of_quasiCompact C₂.obj.p
  have hCU₁ : CompactSpace U₁.toScheme := compactSpace_of_quasiCompact C₁.obj.j
  have hCU₂ : CompactSpace U₂.toScheme := compactSpace_of_quasiCompact C₂.obj.j
  have _ : CompactSpace (U₁ ⊔ U₂ : X.Opens).toScheme := by
    have h1 : IsCompact (U₁ : Set X) := isCompact_iff_compactSpace.mpr hCU₁
    have h2 : IsCompact (U₂ : Set X) := isCompact_iff_compactSpace.mpr hCU₂
    exact isCompact_iff_compactSpace.mp (h1.union h2)
  have _ : IsLocallyNoetherian (U₁ ⊔ U₂ : X.Opens).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((U₁ ⊔ U₂ : X.Opens).ι ≫ f)
  have _ : NoetherianSpace (U₁ ⊔ U₂ : X.Opens).toScheme :=
    noetherianSpace_of_isLocallyNoetherian_compact
  have hj_p : j ≫ pP = (U₁ ⊔ U₂ : X.Opens).ι ≫ f := by
    apply (cancel_epi eU.hom).mp
    rw [← Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, heU_hom]
    apply pushout.hom_ext
    · dsimp only [j₀_map]
      rw [← Category.assoc, pushout.inl_desc, Category.assoc, pushout.inl_desc,
        ← Category.assoc, Scheme.inl_pushoutOpensDesc_assoc, Category.assoc, hj₁''_p]
    · dsimp only [j₀_map]
      rw [← Category.assoc, pushout.inr_desc, Category.assoc, pushout.inr_desc,
        ← Category.assoc, Scheme.inr_pushoutOpensDesc_assoc, Category.assoc, hj₂''_p]
  exact ⟨Compactification.denseReplacement (Compactification.ofHom j pP hj_p)⟩

end Gluing

/-! ### Part 4: Noetherian integral Nagata compactification -/

section NoetherianNagata

private noncomputable def denseCompactification_of_iso {X Y S : Scheme.{u}} {f : X ⟶ S}
    (e : Y ≅ X) (C : DenseCompactification (e.hom ≫ f)) : DenseCompactification f :=
  let j' : X ⟶ C.obj.Xbar := e.inv ≫ C.obj.j
  have hj'_p : j' ≫ C.obj.p = f := by
    dsimp only [j']
    rw [Category.assoc, C.obj.obj.ι_π, Iso.inv_hom_id_assoc]
  have _ : IsOpenImmersion j' := inferInstance
  have _ : IsSchemeTheoreticallyDominant j' := inferInstance
  ⟨Compactification.ofHom j' C.obj.p hj'_p,
    (denseCompactificationProperty_iff f _).mpr inferInstance⟩

/-- **Noetherian Integral Nagata Compactification** (Deligne's proof): every separated
finite-type morphism `f : X ⟶ Spec R₀` from an integral scheme `X` to the spectrum of a Noetherian
ring `R₀` admits a schematically dense compactification over `Spec R₀`. -/
theorem exists_denseCompactification_of_isIntegral_isNoetherian {R₀ : Type u} [CommRing R₀]
    [IsNoetherianRing R₀] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R₀))
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f] :
    Nonempty (DenseCompactification f) := by
  have _ : CompactSpace X := compactSpace_of_quasiCompact f
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := by
    intro x _
    have hx := SetLike.ext_iff.mp (iSup_affineOpens_eq_top X) x
    obtain ⟨U, hU⟩ := Opens.mem_iSup.mp (hx.mpr trivial)
    exact Set.mem_iUnion.mpr ⟨U, hU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens ↦ (U.1 : Set X))
    (fun U ↦ U.1.isOpen) hcov
  have ht_top : t.sup Subtype.val = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact (Finset.le_sup (f := Subtype.val) hVt : V.1 ≤ t.sup Subtype.val) hxV
  have ht_ne : ∃ V ∈ t, (V.1 : Set X).Nonempty := by
    obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (Classical.arbitrary X)))
    exact ⟨V, hVt, ⟨Classical.arbitrary X, hxV⟩⟩
  -- Induct on finite collections of affine opens containing at least one nonempty chart.
  have hind : ∀ (r : Finset X.affineOpens), (∃ V ∈ r, (V.1 : Set X).Nonempty) →
      Nonempty (DenseCompactification ((r.sup Subtype.val).ι ≫ f)) := by
    intro r
    refine Finset.cons_induction (motive := fun r ↦
        (∃ V ∈ r, (V.1 : Set X).Nonempty) →
          Nonempty (DenseCompactification ((r.sup Subtype.val).ι ≫ f)))
      (fun ⟨_, hV, _⟩ ↦ (Finset.notMem_empty _ hV).elim) (fun U r' hUr' ih hne ↦ ?_) r
    by_cases hU : (U.1 : Set X).Nonempty
    · by_cases hr' : ∃ W ∈ r', (W.1 : Set X).Nonempty
      · have _ : IsAffine U.1.toScheme := U.2
        have _ : Nonempty U.1 := hU.to_subtype
        obtain ⟨C₁, _⟩ := exists_isProjectiveOver_denseCompactification_of_isQuasiAffine (U.1.ι ≫ f)
        obtain ⟨C₂⟩ := ih hr'
        have _ : Nonempty (r'.sup Subtype.val : X.Opens) := by
          obtain ⟨W, hWr', x, hxW⟩ := hr'
          exact ⟨⟨x, (Finset.le_sup (f := Subtype.val) hWr') hxW⟩⟩
        obtain ⟨C₁₂⟩ := glue_denseCompactification f U.1 (r'.sup Subtype.val) C₁ C₂
        let e : (U.1 ⊔ r'.sup Subtype.val : X.Opens).toScheme ≅
            ((r'.cons U hUr').sup Subtype.val).toScheme :=
          X.isoOfEq (Finset.sup_cons (f := Subtype.val) (h := hUr')).symm
        have he : e.hom ≫ ((r'.cons U hUr').sup Subtype.val).ι ≫ f =
            (U.1 ⊔ r'.sup Subtype.val : X.Opens).ι ≫ f := by
          rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
        exact ⟨denseCompactification_of_iso e (he.symm ▸ C₁₂)⟩
      · have hr'_bot : r'.sup Subtype.val = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have h : r'.sup Subtype.val ≤ (⊥ : X.Opens) :=
            Finset.sup_le fun W hWr' y hy ↦ (hr' ⟨W, hWr', ⟨y, hy⟩⟩).elim
          exact h hx
        have heq : (r'.cons U hUr').sup Subtype.val = U.1 := by
          rw [Finset.sup_cons, hr'_bot, sup_bot_eq]
        have _ : IsAffine U.1.toScheme := U.2
        obtain ⟨D, _⟩ := exists_isProjectiveOver_denseCompactification_of_isQuasiAffine (U.1.ι ≫ f)
        let e : U.1.toScheme ≅ ((r'.cons U hUr').sup Subtype.val).toScheme :=
          X.isoOfEq heq.symm
        have he : e.hom ≫ ((r'.cons U hUr').sup Subtype.val).ι ≫ f = U.1.ι ≫ f := by
          rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
        exact ⟨denseCompactification_of_iso e (he.symm ▸ D)⟩
    · have hU_bot : U.1 = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        exact (hU ⟨x, hx⟩).elim
      have hr' : ∃ W ∈ r', (W.1 : Set X).Nonempty := by
        obtain ⟨W, hWmem, hWne⟩ := hne
        rcases Finset.mem_cons.mp hWmem with rfl | hWr'
        · exact (hU hWne).elim
        · exact ⟨W, hWr', hWne⟩
      have heq : (r'.cons U hUr').sup Subtype.val = r'.sup Subtype.val := by
        rw [Finset.sup_cons, hU_bot, bot_sup_eq]
      obtain ⟨C₂⟩ := ih hr'
      let e : (r'.sup Subtype.val).toScheme ≅ ((r'.cons U hUr').sup Subtype.val).toScheme :=
        X.isoOfEq heq.symm
      have he : e.hom ≫ ((r'.cons U hUr').sup Subtype.val).ι ≫ f =
          (r'.sup Subtype.val).ι ≫ f := by
        rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
      exact ⟨denseCompactification_of_iso e (he.symm ▸ C₂)⟩
  obtain ⟨Ct⟩ := hind t ht_ne
  let eTop : (t.sup Subtype.val).toScheme ≅ X := X.isoOfEq ht_top ≪≫ X.topIso
  have heTop : eTop.hom ≫ f = (t.sup Subtype.val).ι ≫ f := by
    dsimp only [eTop]
    rw [Iso.trans_hom, Category.assoc, Scheme.topIso_hom, Scheme.isoOfEq_hom_ι_assoc]
  exact ⟨denseCompactification_of_iso eTop (heTop.symm ▸ Ct)⟩

end NoetherianNagata

end AlgebraicGeometry
