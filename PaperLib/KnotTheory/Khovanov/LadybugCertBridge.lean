module

public import PaperLib.KnotTheory.Khovanov.LadybugTransport
public import PaperLib.KnotTheory.Khovanov.LadybugBridge
public import PaperLib.KnotTheory.Khovanov.LadybugCerts

/-!
# Three-Step Path Transport and Certificate Lifting for Planar Ladybug Coherence

This module establishes the `3`-step chain equivalence framework (`PDCodeThreePath`,
`PDCodeThreeCubeCoherentAt`) for `pdLadybugMatch`, proves its closure under `S₃` crossing
permutations, `ResolutionEquiv` transport, and `resolveCrossing` reduction, and lifts the
kernel-verified `checkCert3` tables from `LadybugCerts` to `PDCodeThreeCubeCoherentAt` on
normalized `PDCode 3` lifts.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. **27** (2014),
  983–1042, Lemmas 5.5 and 5.7 (doi:10.1090/s0894-0347-2014-00785-2).
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. **24** (2020), 623–718, Prop. 6.1 (doi:10.2140/gt.2020.24.623).
-/

public section

noncomputable section

open Finset TauCeti TauCeti.PDCode TauCeti.Khovanov

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Three-Step Path Fibers and `3`-Cube Hexagon Coherence -/

/-- `3`-step chain of intermediate enhanced circle labelings along `S ⋖ T ⋖ U ⋖ W`. -/
@[ext] structure PDCodeThreePath {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U W : Finset (Fin n)} (h1 : S ⋖ T) (h2 : T ⋖ U) (h3 : U ⋖ W)
    (lW : D.ResolvedCircle (cubeState W) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) where
  /-- Circle labeling at the first intermediate cube vertex `T`. -/
  mid1 : D.ResolvedCircle (cubeState T) → Bool
  /-- Circle labeling at the second intermediate cube vertex `U`. -/
  mid2 : D.ResolvedCircle (cubeState U) → Bool
  /-- Valid Khovanov edge step along `S ⋖ T`. -/
  step1 : IsKhovanovEdgeStep D hD h1 lS mid1
  /-- Valid Khovanov edge step along `T ⋖ U`. -/
  step2 : IsKhovanovEdgeStep D hD h2 mid1 mid2
  /-- Valid Khovanov edge step along `U ⋖ W`. -/
  step3 : IsKhovanovEdgeStep D hD h3 mid2 lW

/-- Apply `pdLadybugMatch` on the bottom `2`-face `S ⋖ T₁, T₂ ⋖ U`, keeping the `U`-label fixed. -/
@[expose] def threePathStepBot {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁₂ : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂₁ : T₂ ⋖ U) (hU : U ⋖ W)
    (lW : D.ResolvedCircle (cubeState W) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    PDCodeThreePath D hD h₁ h₁₂ hU lW lS ≃ PDCodeThreePath D hD h₂ h₂₁ hU lW lS where
  toFun p :=
    let q := pdLadybugMatch D hD h₁ h₁₂ h₂ h₂₁ p.mid2 lS ⟨p.mid1, p.step1, p.step2⟩
    ⟨q.1, p.mid2, q.2.1, q.2.2, p.step3⟩
  invFun p :=
    let q := pdLadybugMatch D hD h₂ h₂₁ h₁ h₁₂ p.mid2 lS ⟨p.mid1, p.step1, p.step2⟩
    ⟨q.1, p.mid2, q.2.1, q.2.2, p.step3⟩
  left_inv p := by
    apply PDCodeThreePath.ext
    · dsimp only
      rw [← pdLadybugMatch_symm]
      exact congrArg Subtype.val
        ((pdLadybugMatch D hD h₁ h₁₂ h₂ h₂₁ p.mid2 lS).symm_apply_apply ⟨p.mid1, p.step1, p.step2⟩)
    · rfl
  right_inv p := by
    apply PDCodeThreePath.ext
    · dsimp only
      rw [← pdLadybugMatch_symm]
      exact congrArg Subtype.val
        ((pdLadybugMatch D hD h₂ h₂₁ h₁ h₁₂ p.mid2 lS).symm_apply_apply ⟨p.mid1, p.step1, p.step2⟩)
    · rfl

/-- Apply `pdLadybugMatch` on the top `2`-face `T ⋖ U₁, U₂ ⋖ W`, keeping the `T`-label fixed. -/
@[expose] def threePathStepTop {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U₁ U₂ W : Finset (Fin n)}
    (hT : S ⋖ T) (h₁ : T ⋖ U₁) (h₁' : U₁ ⋖ W) (h₂ : T ⋖ U₂) (h₂' : U₂ ⋖ W)
    (lW : D.ResolvedCircle (cubeState W) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    PDCodeThreePath D hD hT h₁ h₁' lW lS ≃ PDCodeThreePath D hD hT h₂ h₂' lW lS where
  toFun p :=
    let q := pdLadybugMatch D hD h₁ h₁' h₂ h₂' lW p.mid1 ⟨p.mid2, p.step2, p.step3⟩
    ⟨p.mid1, q.1, p.step1, q.2.1, q.2.2⟩
  invFun p :=
    let q := pdLadybugMatch D hD h₂ h₂' h₁ h₁' lW p.mid1 ⟨p.mid2, p.step2, p.step3⟩
    ⟨p.mid1, q.1, p.step1, q.2.1, q.2.2⟩
  left_inv p := by
    apply PDCodeThreePath.ext
    · rfl
    · dsimp only
      rw [← pdLadybugMatch_symm]
      exact congrArg Subtype.val
        ((pdLadybugMatch D hD h₁ h₁' h₂ h₂' lW p.mid1).symm_apply_apply ⟨p.mid2, p.step2, p.step3⟩)
  right_inv p := by
    apply PDCodeThreePath.ext
    · rfl
    · dsimp only
      rw [← pdLadybugMatch_symm]
      exact congrArg Subtype.val
        ((pdLadybugMatch D hD h₂ h₂' h₁ h₁' lW p.mid1).symm_apply_apply ⟨p.mid2, p.step2, p.step3⟩)

private lemma threePathStepBot_symm {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₁₂ : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂₁ : T₂ ⋖ U) (hU : U ⋖ W)
    (lW : D.ResolvedCircle (cubeState W) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    (threePathStepBot D hD h₁ h₁₂ h₂ h₂₁ hU lW lS).symm =
      threePathStepBot D hD h₂ h₂₁ h₁ h₁₂ hU lW lS := rfl

private lemma threePathStepTop_symm {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T U₁ U₂ W : Finset (Fin n)}
    (hT : S ⋖ T) (h₁ : T ⋖ U₁) (h₁' : U₁ ⋖ W) (h₂ : T ⋖ U₂) (h₂' : U₂ ⋖ W)
    (lW : D.ResolvedCircle (cubeState W) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    (threePathStepTop D hD hT h₁ h₁' h₂ h₂' lW lS).symm =
      threePathStepTop D hD hT h₂ h₂' h₁ h₁' lW lS := rfl

private lemma equiv_trans_eq_of_cycle_id {α β γ δ ε ζ : Type*}
    (f1 : α ≃ β) (f2 : β ≃ γ) (f3 : γ ≃ δ)
    (g1 : α ≃ ε) (g2 : ε ≃ ζ) (g3 : ζ ≃ δ)
    (hcyc : ∀ p, g1.symm (g2.symm (g3.symm (f3 (f2 (f1 p))))) = p) :
    g1.trans (g2.trans g3) = f1.trans (f2.trans f3) := by
  apply Equiv.ext; intro p
  have h1 := congrArg (g3 ∘ g2 ∘ g1) (hcyc p)
  simpa [Function.comp_apply, Equiv.trans_apply] using h1.symm

private lemma equiv_trans_swap23 {α β γ δ ε ζ : Type*}
    (f1 : α ≃ β) (f2 : β ≃ γ) (f3 : γ ≃ δ)
    (g1 : α ≃ ε) (g2 : ε ≃ ζ) (g3 : ζ ≃ δ)
    (heq : g1.trans (g2.trans g3) = f1.trans (f2.trans f3)) :
    g1.symm.trans (f1.trans f2) = g2.trans (g3.trans f3.symm) := by
  apply Equiv.ext; intro p
  have h1 := Equiv.congr_fun heq (g1.symm p)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1
  have h2 := congrArg f3.symm h1
  simp only [Equiv.symm_apply_apply] at h2
  exact h2.symm

private lemma equiv_trans_swap12 {α β γ δ ε ζ : Type*}
    (f1 : α ≃ β) (f2 : β ≃ γ) (f3 : γ ≃ δ)
    (g1 : α ≃ ε) (g2 : ε ≃ ζ) (g3 : ζ ≃ δ)
    (heq : g1.trans (g2.trans g3) = f1.trans (f2.trans f3)) :
    f2.trans (f3.trans g3.symm) = f1.symm.trans (g1.trans g2) := by
  apply Equiv.ext; intro p
  have h1 := Equiv.congr_fun heq (f1.symm p)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1
  have h2 := congrArg g3.symm h1
  simp only [Equiv.symm_apply_apply] at h2
  exact h2.symm

/-- Pure `PDCode`-level `3`-cube ladybug hexagon coherence predicate on a `3`-subcube. -/
@[expose] def PDCodeThreeCubeCoherentAt {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W) : Prop :=
  ∀ (lW : D.ResolvedCircle (cubeState W) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool),
    ((threePathStepTop D hD h₁ h₁₂ h₁₂₃ h₁₃ h₁₃₂ lW lS).trans
      ((threePathStepBot D hD h₁ h₁₃ h₃ h₃₁ h₁₃₂ lW lS).trans
        (threePathStepTop D hD h₃ h₃₁ h₁₃₂ h₃₂ h₂₃₁ lW lS))) =
    ((threePathStepBot D hD h₁ h₁₂ h₂ h₂₁ h₁₂₃ lW lS).trans
      ((threePathStepTop D hD h₂ h₂₁ h₁₂₃ h₂₃ h₂₃₁ lW lS).trans
        (threePathStepBot D hD h₂ h₂₃ h₃ h₃₂ h₂₃₁ lW lS)))

lemma pdThreeCube_of_cycle_id {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W)
    (hcyc : ∀ (lW : D.ResolvedCircle (cubeState W) → Bool)
      (lS : D.ResolvedCircle (cubeState S) → Bool)
      (p : PDCodeThreePath D hD h₁ h₁₂ h₁₂₃ lW lS),
      let p1 := threePathStepBot D hD h₁ h₁₂ h₂ h₂₁ h₁₂₃ lW lS p
      let p2 := threePathStepTop D hD h₂ h₂₁ h₁₂₃ h₂₃ h₂₃₁ lW lS p1
      let p3 := threePathStepBot D hD h₂ h₂₃ h₃ h₃₂ h₂₃₁ lW lS p2
      let p4 := threePathStepTop D hD h₃ h₃₂ h₂₃₁ h₃₁ h₁₃₂ lW lS p3
      let p5 := threePathStepBot D hD h₃ h₃₁ h₁ h₁₃ h₁₃₂ lW lS p4
      let p6 := threePathStepTop D hD h₁ h₁₃ h₁₃₂ h₁₂ h₁₂₃ lW lS p5
      p6 = p) :
    PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁ :=
  fun lW lS ↦ equiv_trans_eq_of_cycle_id _ _ _ _ _ _ (hcyc lW lS)

lemma pdThreeCube_swap23 {n : ℕ} {D : PDCode n} {hD : D.IsPlanar}
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    {h₁ : S ⋖ T₁} {h₂ : S ⋖ T₂} {h₃ : S ⋖ T₃}
    {h₁₂ : T₁ ⋖ U₁₂} {h₂₁ : T₂ ⋖ U₁₂}
    {h₁₃ : T₁ ⋖ U₁₃} {h₃₁ : T₃ ⋖ U₁₃}
    {h₂₃ : T₂ ⋖ U₂₃} {h₃₂ : T₃ ⋖ U₂₃}
    {h₁₂₃ : U₁₂ ⋖ W} {h₁₃₂ : U₁₃ ⋖ W} {h₂₃₁ : U₂₃ ⋖ W}
    (hcoh : PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁) :
    PDCodeThreeCubeCoherentAt D hD h₁ h₃ h₂ h₁₃ h₃₁ h₁₂ h₂₁ h₃₂ h₂₃ h₁₃₂ h₁₂₃ h₂₃₁ :=
  fun lW lS ↦ equiv_trans_swap23 _ _ _ _ _ _ (hcoh lW lS)

lemma pdThreeCube_swap12 {n : ℕ} {D : PDCode n} {hD : D.IsPlanar}
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    {h₁ : S ⋖ T₁} {h₂ : S ⋖ T₂} {h₃ : S ⋖ T₃}
    {h₁₂ : T₁ ⋖ U₁₂} {h₂₁ : T₂ ⋖ U₁₂}
    {h₁₃ : T₁ ⋖ U₁₃} {h₃₁ : T₃ ⋖ U₁₃}
    {h₂₃ : T₂ ⋖ U₂₃} {h₃₂ : T₃ ⋖ U₂₃}
    {h₁₂₃ : U₁₂ ⋖ W} {h₁₃₂ : U₁₃ ⋖ W} {h₂₃₁ : U₂₃ ⋖ W}
    (hcoh : PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁) :
    PDCodeThreeCubeCoherentAt D hD h₂ h₁ h₃ h₂₁ h₁₂ h₂₃ h₃₂ h₁₃ h₃₁ h₁₂₃ h₂₃₁ h₁₃₂ :=
  fun lW lS ↦ equiv_trans_swap12 _ _ _ _ _ _ (hcoh lW lS)

/-- Equivalence of `PDCodeThreePath` induced by a `ResolutionEquiv`. -/
private def resolutionEquiv_threePathEquiv {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {S T U W : Finset (Fin n)} (h1 : S ⋖ T) (h2 : T ⋖ U) (h3 : U ⋖ W)
    (lW : D.ResolvedCircle (cubeState W) → Bool)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    PDCodeThreePath D hD h1 h2 h3 lW lS ≃
      PDCodeThreePath D' hD' (covBy_map_equiv E.crossingEquiv h1)
        (covBy_map_equiv E.crossingEquiv h2) (covBy_map_equiv E.crossingEquiv h3)
        (lW ∘ (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv W)).resolvedCircleCongr.symm)
        (lS ∘ (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv S)).resolvedCircleCongr.symm)
    where
  toFun p :=
    let eT := (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv T)).resolvedCircleCongr.symm
    let eU := (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv U)).resolvedCircleCongr.symm
    ⟨p.mid1 ∘ eT, p.mid2 ∘ eU,
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h1 lS p.mid1).mp p.step1,
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h2 p.mid1 p.mid2).mp p.step2,
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h3 p.mid2 lW).mp p.step3⟩
  invFun p :=
    let eT := (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv T)).resolvedCircleCongr
    let eU := (E.smoothingEquiv (cubeState_map_equiv E.crossingEquiv U)).resolvedCircleCongr
    ⟨p.mid1 ∘ eT, p.mid2 ∘ eU,
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h1 lS (p.mid1 ∘ eT)).mpr (by
        have h : (p.mid1 ∘ eT) ∘ eT.symm = p.mid1 := by funext x; simp
        rw [h]; exact p.step1),
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h2 (p.mid1 ∘ eT) (p.mid2 ∘ eU)).mpr (by
        have h1' : (p.mid1 ∘ eT) ∘ eT.symm = p.mid1 := by funext x; simp
        have h2' : (p.mid2 ∘ eU) ∘ eU.symm = p.mid2 := by funext x; simp
        rw [h1', h2']; exact p.step2),
      (resolutionEquiv_isKhovanovEdgeStep E hD hD' h3 (p.mid2 ∘ eU) lW).mpr (by
        have h : (p.mid2 ∘ eU) ∘ eU.symm = p.mid2 := by funext x; simp
        rw [h]; exact p.step3)⟩
  left_inv p := by
    apply PDCodeThreePath.ext <;> (funext x; simp)
  right_inv p := by
    apply PDCodeThreePath.ext <;> (funext x; simp)

/-- Transport `PDCodeThreeCubeCoherentAt` backward across a `ResolutionEquiv` preserving the
right-turn half-edge at at least one active crossing of every `2`-face. -/
lemma pdThreeCube_transport {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W)
    (hrt : ∀ {A B₁ B₂ C : Finset (Fin n)}, A ⋖ B₁ → B₁ ⋖ C → A ⋖ B₂ → B₂ ⋖ C → B₁ ≠ B₂ →
      ∃ c : Fin n, (c ∉ A ∧ (insert c A = B₁ ∨ insert c A = B₂)) ∧
        E.halfEdgeEquiv (D.crossing c (pdRightTurnSlot D A c)) =
          D'.crossing (E.crossingEquiv c)
            (pdRightTurnSlot D' (A.map E.crossingEquiv.toEmbedding) (E.crossingEquiv c)))
    (hcoh' : PDCodeThreeCubeCoherentAt D' hD'
      (covBy_map_equiv E.crossingEquiv h₁) (covBy_map_equiv E.crossingEquiv h₂)
      (covBy_map_equiv E.crossingEquiv h₃) (covBy_map_equiv E.crossingEquiv h₁₂)
      (covBy_map_equiv E.crossingEquiv h₂₁) (covBy_map_equiv E.crossingEquiv h₁₃)
      (covBy_map_equiv E.crossingEquiv h₃₁) (covBy_map_equiv E.crossingEquiv h₂₃)
      (covBy_map_equiv E.crossingEquiv h₃₂) (covBy_map_equiv E.crossingEquiv h₁₂₃)
      (covBy_map_equiv E.crossingEquiv h₁₃₂) (covBy_map_equiv E.crossingEquiv h₂₃₁)) :
    PDCodeThreeCubeCoherentAt D hD h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁ := by
  intro lW lS
  have hbot : ∀ {A B₁ B₂ C X : Finset (Fin n)}
      (g₁ : A ⋖ B₁) (g₁' : B₁ ⋖ C) (g₂ : A ⋖ B₂) (g₂' : B₂ ⋖ C) (gC : C ⋖ X)
      (lX : D.ResolvedCircle (cubeState X) → Bool) (lA : D.ResolvedCircle (cubeState A) → Bool)
      (p : PDCodeThreePath D hD g₁ g₁' gC lX lA),
      resolutionEquiv_threePathEquiv E hD hD' g₂ g₂' gC lX lA
        (threePathStepBot D hD g₁ g₁' g₂ g₂' gC lX lA p) =
      threePathStepBot D' hD' (covBy_map_equiv E.crossingEquiv g₁)
        (covBy_map_equiv E.crossingEquiv g₁') (covBy_map_equiv E.crossingEquiv g₂)
        (covBy_map_equiv E.crossingEquiv g₂') (covBy_map_equiv E.crossingEquiv gC) _ _
        (resolutionEquiv_threePathEquiv E hD hD' g₁ g₁' gC lX lA p) := by
    intro A B₁ B₂ C X g₁ g₁' g₂ g₂' gC lX lA p
    apply PDCodeThreePath.ext
    · exact congrArg Subtype.val (pdLadybugMatch_transport E hD hD' g₁ g₁' g₂ g₂' p.mid2 lA
        (hrt g₁ g₁' g₂ g₂') ⟨p.mid1, p.step1, p.step2⟩)
    · rfl
  have htop : ∀ {A B C₁ C₂ X : Finset (Fin n)}
      (gB : A ⋖ B) (g₁ : B ⋖ C₁) (g₁' : C₁ ⋖ X) (g₂ : B ⋖ C₂) (g₂' : C₂ ⋖ X)
      (lX : D.ResolvedCircle (cubeState X) → Bool) (lA : D.ResolvedCircle (cubeState A) → Bool)
      (p : PDCodeThreePath D hD gB g₁ g₁' lX lA),
      resolutionEquiv_threePathEquiv E hD hD' gB g₂ g₂' lX lA
        (threePathStepTop D hD gB g₁ g₁' g₂ g₂' lX lA p) =
      threePathStepTop D' hD' (covBy_map_equiv E.crossingEquiv gB)
        (covBy_map_equiv E.crossingEquiv g₁) (covBy_map_equiv E.crossingEquiv g₁')
        (covBy_map_equiv E.crossingEquiv g₂) (covBy_map_equiv E.crossingEquiv g₂') _ _
        (resolutionEquiv_threePathEquiv E hD hD' gB g₁ g₁' lX lA p) := by
    intro A B C₁ C₂ X gB g₁ g₁' g₂ g₂' lX lA p
    apply PDCodeThreePath.ext
    · rfl
    · exact congrArg Subtype.val (pdLadybugMatch_transport E hD hD' g₁ g₁' g₂ g₂' lX p.mid1
        (hrt g₁ g₁' g₂ g₂') ⟨p.mid2, p.step2, p.step3⟩)
  apply Equiv.ext; intro p
  apply (resolutionEquiv_threePathEquiv E hD hD' h₃ h₃₂ h₂₃₁ lW lS).injective
  simp only [Equiv.trans_apply]
  rw [htop, hbot, htop, hbot, htop, hbot]
  exact Equiv.congr_fun (hcoh' _ _)
    (resolutionEquiv_threePathEquiv E hD hD' h₁ h₁₂ h₁₂₃ lW lS p)

/-- Equivalence of `PDCodeThreePath` induced by `D.resolveCrossing c t`. -/
private def resolveCrossing_threePathEquiv {n : ℕ} (D : PDCode (n + 1)) (hD : D.IsPlanar)
    (c : Fin (n + 1)) (t : Bool) {S T U W : Finset (Fin n)}
    (h1 : S ⋖ T) (h2 : T ⋖ U) (h3 : U ⋖ W)
    (lW : D.ResolvedCircle (cubeState (resolveCrossingVertex c t W)) → Bool)
    (lS : D.ResolvedCircle (cubeState (resolveCrossingVertex c t S)) → Bool) :
    PDCodeThreePath (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD) h1 h2 h3
      (lW ∘ resolveCircleEquiv D c t W) (lS ∘ resolveCircleEquiv D c t S) ≃
    PDCodeThreePath D hD (covBy_resolveCrossingVertex c t h1)
      (covBy_resolveCrossingVertex c t h2) (covBy_resolveCrossingVertex c t h3) lW lS where
  toFun p :=
    let eT := (resolveCircleEquiv D c t T).symm
    let eU := (resolveCircleEquiv D c t U).symm
    ⟨p.mid1 ∘ eT, p.mid2 ∘ eU,
      (resolveCrossing_isKhovanovEdgeStep D hD c t h1 lS (p.mid1 ∘ eT)).mp (by
        have h : (p.mid1 ∘ eT) ∘ resolveCircleEquiv D c t T = p.mid1 := by funext x; simp [eT]
        rw [h]; exact p.step1),
      (resolveCrossing_isKhovanovEdgeStep D hD c t h2 (p.mid1 ∘ eT) (p.mid2 ∘ eU)).mp (by
        have h1' : (p.mid1 ∘ eT) ∘ resolveCircleEquiv D c t T = p.mid1 := by funext x; simp [eT]
        have h2' : (p.mid2 ∘ eU) ∘ resolveCircleEquiv D c t U = p.mid2 := by funext x; simp [eU]
        rw [h1', h2']; exact p.step2),
      (resolveCrossing_isKhovanovEdgeStep D hD c t h3 (p.mid2 ∘ eU) lW).mp (by
        have h : (p.mid2 ∘ eU) ∘ resolveCircleEquiv D c t U = p.mid2 := by funext x; simp [eU]
        rw [h]; exact p.step3)⟩
  invFun p :=
    ⟨p.mid1 ∘ resolveCircleEquiv D c t T, p.mid2 ∘ resolveCircleEquiv D c t U,
      (resolveCrossing_isKhovanovEdgeStep D hD c t h1 lS p.mid1).mpr p.step1,
      (resolveCrossing_isKhovanovEdgeStep D hD c t h2 p.mid1 p.mid2).mpr p.step2,
      (resolveCrossing_isKhovanovEdgeStep D hD c t h3 p.mid2 lW).mpr p.step3⟩
  left_inv p := by
    apply PDCodeThreePath.ext <;> (funext x; simp)
  right_inv p := by
    apply PDCodeThreePath.ext <;> (funext x; simp)

/-- Lift `PDCodeThreeCubeCoherentAt` from `D.resolveCrossing c t` to `D`. -/
private lemma pdLadybugMatch_val_congr {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    {lU lU' : D.ResolvedCircle (cubeState U) → Bool}
    {lS lS' : D.ResolvedCircle (cubeState S) → Bool}
    (hU : lU = lU') (hS : lS = lS')
    (q : PDCodeFaceFiber D hD h₁ h₁' lU lS) :
    (pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU lS q).1 =
      (pdLadybugMatch D hD h₁ h₁' h₂ h₂' lU' lS' ⟨q.1, hS ▸ q.2.1, hU ▸ q.2.2⟩).1 := by
  subst hU hS; rfl

lemma pdThreeCube_resolveCrossing {n : ℕ} (D : PDCode (n + 1)) (hD : D.IsPlanar)
    (c : Fin (n + 1)) (t : Bool) {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W)
    (hcoh : PDCodeThreeCubeCoherentAt (D.resolveCrossing c t) (IsPlanar.resolveCrossing D c t hD)
      h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁) :
    PDCodeThreeCubeCoherentAt D hD
      (covBy_resolveCrossingVertex c t h₁) (covBy_resolveCrossingVertex c t h₂)
      (covBy_resolveCrossingVertex c t h₃) (covBy_resolveCrossingVertex c t h₁₂)
      (covBy_resolveCrossingVertex c t h₂₁) (covBy_resolveCrossingVertex c t h₁₃)
      (covBy_resolveCrossingVertex c t h₃₁) (covBy_resolveCrossingVertex c t h₂₃)
      (covBy_resolveCrossingVertex c t h₃₂) (covBy_resolveCrossingVertex c t h₁₂₃)
      (covBy_resolveCrossingVertex c t h₁₃₂) (covBy_resolveCrossingVertex c t h₂₃₁) := by
  intro lW lS
  have hD' := IsPlanar.resolveCrossing D c t hD
  have hbot : ∀ {A B₁ B₂ C X : Finset (Fin n)}
      (g₁ : A ⋖ B₁) (g₁' : B₁ ⋖ C) (g₂ : A ⋖ B₂) (g₂' : B₂ ⋖ C) (gC : C ⋖ X)
      (lX : D.ResolvedCircle (cubeState (resolveCrossingVertex c t X)) → Bool)
      (lA : D.ResolvedCircle (cubeState (resolveCrossingVertex c t A)) → Bool)
      (p : PDCodeThreePath (D.resolveCrossing c t) hD' g₁ g₁' gC
        (lX ∘ resolveCircleEquiv D c t X) (lA ∘ resolveCircleEquiv D c t A)),
      resolveCrossing_threePathEquiv D hD c t g₂ g₂' gC lX lA
        (threePathStepBot (D.resolveCrossing c t) hD' g₁ g₁' g₂ g₂' gC _ _ p) =
      threePathStepBot D hD (covBy_resolveCrossingVertex c t g₁)
        (covBy_resolveCrossingVertex c t g₁') (covBy_resolveCrossingVertex c t g₂)
        (covBy_resolveCrossingVertex c t g₂') (covBy_resolveCrossingVertex c t gC) lX lA
        (resolveCrossing_threePathEquiv D hD c t g₁ g₁' gC lX lA p) := by
    rintro A B₁ B₂ C X g₁ g₁' g₂ g₂' gC lX lA ⟨l1, l2, h1, h2, h3⟩
    obtain ⟨l2', rfl⟩ : ∃ l2', l2' ∘ resolveCircleEquiv D c t C = l2 :=
      ⟨l2 ∘ (resolveCircleEquiv D c t C).symm, funext fun x ↦ by simp⟩
    have hrc := pdLadybugMatch_resolveCrossing D hD c t g₁ g₁' g₂ g₂' l2' lA ⟨l1, h1, h2⟩
    have hval := congrArg Subtype.val hrc
    apply PDCodeThreePath.ext
    · dsimp only [resolveCrossing_threePathEquiv, threePathStepBot, Equiv.coe_fn_mk]
      have hl2 : l2' = (l2' ∘ resolveCircleEquiv D c t C) ∘ (resolveCircleEquiv D c t C).symm :=
        funext fun x ↦ by simp
      rw [resolveCrossingFaceFiberEquiv_coe_apply] at hval
      exact hval.trans (pdLadybugMatch_val_congr D hD _ _ _ _ hl2 rfl _)
    · rfl
  have htop : ∀ {A B C₁ C₂ X : Finset (Fin n)}
      (gB : A ⋖ B) (g₁ : B ⋖ C₁) (g₁' : C₁ ⋖ X) (g₂ : B ⋖ C₂) (g₂' : C₂ ⋖ X)
      (lX : D.ResolvedCircle (cubeState (resolveCrossingVertex c t X)) → Bool)
      (lA : D.ResolvedCircle (cubeState (resolveCrossingVertex c t A)) → Bool)
      (p : PDCodeThreePath (D.resolveCrossing c t) hD' gB g₁ g₁'
        (lX ∘ resolveCircleEquiv D c t X) (lA ∘ resolveCircleEquiv D c t A)),
      resolveCrossing_threePathEquiv D hD c t gB g₂ g₂' lX lA
        (threePathStepTop (D.resolveCrossing c t) hD' gB g₁ g₁' g₂ g₂' _ _ p) =
      threePathStepTop D hD (covBy_resolveCrossingVertex c t gB)
        (covBy_resolveCrossingVertex c t g₁) (covBy_resolveCrossingVertex c t g₁')
        (covBy_resolveCrossingVertex c t g₂) (covBy_resolveCrossingVertex c t g₂') lX lA
        (resolveCrossing_threePathEquiv D hD c t gB g₁ g₁' lX lA p) := by
    rintro A B C₁ C₂ X gB g₁ g₁' g₂ g₂' lX lA ⟨l1, l2, h1, h2, h3⟩
    obtain ⟨l1', rfl⟩ : ∃ l1', l1' ∘ resolveCircleEquiv D c t B = l1 :=
      ⟨l1 ∘ (resolveCircleEquiv D c t B).symm, funext fun x ↦ by simp⟩
    have hrc := pdLadybugMatch_resolveCrossing D hD c t g₁ g₁' g₂ g₂' lX l1' ⟨l2, h2, h3⟩
    have hval := congrArg Subtype.val hrc
    apply PDCodeThreePath.ext
    · rfl
    · dsimp only [resolveCrossing_threePathEquiv, threePathStepTop, Equiv.coe_fn_mk]
      have hl1 : l1' = (l1' ∘ resolveCircleEquiv D c t B) ∘ (resolveCircleEquiv D c t B).symm :=
        funext fun x ↦ by simp
      rw [resolveCrossingFaceFiberEquiv_coe_apply] at hval
      exact hval.trans (pdLadybugMatch_val_congr D hD _ _ _ _ rfl hl1 _)
  apply Equiv.ext; intro p
  let e0 := resolveCrossing_threePathEquiv D hD c t h₁ h₁₂ h₁₂₃ lW lS
  obtain ⟨p₀, rfl⟩ := e0.surjective p
  simp only [Equiv.trans_apply]
  have h1 := Equiv.congr_fun
    (hcoh (lW ∘ resolveCircleEquiv D c t W) (lS ∘ resolveCircleEquiv D c t S)) p₀
  have h2 := congrArg (resolveCrossing_threePathEquiv D hD c t h₃ h₃₂ h₂₃₁ lW lS) h1
  simp only [Equiv.trans_apply] at h2
  rw [htop, hbot, htop, hbot, htop, hbot] at h2
  exact h2

/-! ### 2. Lifting `checkCert3` Certificates to `PDCode 3` Hexagon Coherence -/

private lemma testBit_one_shiftLeft (a c : ℕ) : (1 <<< a).testBit c = (a == c) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ c
  · have h1 : (1 : ℕ).testBit (c - a) = (c - a == 0) := by
      cases hc : c - a with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ]
    rw [decide_eq_true h, Bool.true_and, h1]
    by_cases heq : a = c
    · subst heq; simp
    · have hne : c - a ≠ 0 := by omega
      simp [heq, hne]
  · rw [decide_eq_false h, Bool.false_and]
    have hne : a ≠ c := by omega
    simp [beq_eq_false_iff_ne.mpr hne]

private lemma foldl_or_shift_testBit (P : ℕ → Bool) (f : ℕ → ℕ) (xs : List ℕ) (init c : ℕ) :
    (xs.foldl (fun acc x ↦ if P x then acc ||| (1 <<< f x) else acc) init).testBit c =
      (init.testBit c || xs.any (fun x ↦ P x && (f x == c))) := by
  induction xs generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    cases hP : P a
    · simp
    · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, Bool.true_and, Bool.or_assoc]

private lemma foldl_or_shift_lt (P : ℕ → Bool) (f : ℕ → ℕ) (k : ℕ) (xs : List ℕ) (init : ℕ)
    (hinit : init < 2 ^ k) (hxs : ∀ x ∈ xs, P x = true → f x < k) :
    xs.foldl (fun acc x ↦ if P x then acc ||| (1 <<< f x) else acc) init < 2 ^ k := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    apply ih
    · cases hP : P a
      · exact hinit
      · simp only [↓reduceIte]
        have hfa : f a < k := hxs a List.mem_cons_self hP
        have hsh : 1 <<< f a < 2 ^ k := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by decide) hfa
        exact Nat.or_lt_two_pow hinit hsh
    · intro x hx hPx
      exact hxs x (List.mem_cons_of_mem a hx) hPx

/-- Bitmask encoding of the crossing-circle labels of `l` with respect to table `rep`. -/
private def labelMask {D : PDCode 3} {S : Finset (Fin 3)} (rep : List ℕ)
    (l : D.ResolvedCircle (cubeState S) → Bool) : ℕ :=
  (List.range 12).foldl
    (fun acc x ↦
      if (if hx : x < 12 then l (.inl ⟦⟨x, hx⟩⟧) else false) then
        acc ||| (1 <<< rep.getD x 0)
      else acc) 0

private lemma labelMask_testBit {D : PDCode 3} {S : Finset (Fin 3)} {rep : List ℕ}
    (hrep : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
      rep.getD x.val 0 = rep.getD y.val 0)
    (l : D.ResolvedCircle (cubeState S) → Bool) (x : Fin 12) :
    (labelMask rep l).testBit (rep.getD x.val 0) = l (.inl ⟦x⟧) := by
  unfold labelMask
  rw [foldl_or_shift_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hl : l (.inl ⟦x⟧)
  · rw [Bool.eq_false_iff]; intro h
    rw [List.any_eq_true] at h
    obtain ⟨y, hy, hcond⟩ := h
    rw [List.mem_range] at hy
    simp only [Bool.and_eq_true, beq_iff_eq, hy, ↓reduceDIte] at hcond
    have hq : (⟦⟨y, hy⟩⟧ : D.CrossingCircle (cubeState S)) = ⟦x⟧ := (hrep ⟨y, hy⟩ x).mpr hcond.2
    rw [hq, hl] at hcond
    exact Bool.noConfusion hcond.1
  · rw [List.any_eq_true]
    exact ⟨x.val, List.mem_range.mpr x.isLt, by simp [x.isLt, hl]⟩

private lemma labelMask_lt {D : PDCode 3} {S : Finset (Fin 3)} {k : ℕ} {rep : List ℕ}
    (hlt : ∀ x : Fin 12, rep.getD x.val 0 < k)
    (l : D.ResolvedCircle (cubeState S) → Bool) :
    labelMask rep l < 1 <<< k := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact foldl_or_shift_lt _ _ k (List.range 12) 0 (Nat.two_pow_pos k) fun x hx _ ↦
    hlt ⟨x, List.mem_range.mp hx⟩

private lemma labelMask_eq_iff {D : PDCode 3} {S : Finset (Fin 3)} {rep : List ℕ}
    (hrep : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
      rep.getD x.val 0 = rep.getD y.val 0)
    {l₁ l₂ : D.ResolvedCircle (cubeState S) → Bool}
    (hinr : ∀ j, l₁ (.inr j) = l₂ (.inr j)) :
    labelMask rep l₁ = labelMask rep l₂ ↔ l₁ = l₂ := by
  constructor
  · intro hm; funext C
    rcases C with C | j
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep C
      rw [← labelMask_testBit hrep l₁ x, ← labelMask_testBit hrep l₂ x, hm]
    · exact hinr j
  · intro heq; rw [heq]

private lemma crossing3_val_eq (D : PDCode 3) (hh : D.halfEdge = 1) (a : Fin 3) (s : Fin 4) :
    (D.crossing a s).val = 4 * a.val + s.val := by
  rw [D.crossing_apply, hh, Equiv.Perm.one_apply, crossingSlotEquiv_apply_val a s, add_comm]

private lemma stepMasksR_base_testBit {D : PDCode 3}
    {S : Finset (Fin 3)} {repS repT : List ℕ}
    (hrepS : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
      repS.getD x.val 0 = repS.getD y.val 0)
    (lS : D.ResolvedCircle (cubeState S) → Bool) (c : ℕ) :
    ((List.range 12).foldl
      (fun acc x ↦ if (labelMask repS lS).testBit (repS.getD x 0)
        then acc ||| (1 <<< repT.getD x 0) else acc) 0).testBit c =
    (List.range 12).any (fun x ↦
      (if hx : x < 12 then lS (.inl ⟦⟨x, hx⟩⟧) else false) && (repT.getD x 0 == c)) := by
  rw [foldl_or_shift_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨x, hx, hcond⟩
    refine ⟨x, hx, ?_⟩
    simp only [hx, ↓reduceDIte]
    rwa [labelMask_testBit hrepS lS ⟨x, hx⟩] at hcond
  · rintro ⟨x, hx, hcond⟩
    refine ⟨x, hx, ?_⟩
    simp only [hx, ↓reduceDIte] at hcond
    rwa [labelMask_testBit hrepS lS ⟨x, hx⟩]

private lemma stepMasksR_spec (D : PDCode 3) (hD : D.IsPlanar) (hh : D.halfEdge = 1)
    {S T : Finset (Fin 3)} {a : Fin 3} (h : S ⋖ T) (haS : a ∉ S) (hT : insert a S = T)
    {kS kT : ℕ} {repS repT : List ℕ}
    (_hrepS_lt : ∀ x : Fin 12, repS.getD x.val 0 < kS)
    (hrepS : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
      repS.getD x.val 0 = repS.getD y.val 0)
    (_hrepT_lt : ∀ x : Fin 12, repT.getD x.val 0 < kT)
    (hrepT : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState T)) = ⟦y⟧ ↔
      repT.getD x.val 0 = repT.getD y.val 0)
    (lS : D.ResolvedCircle (cubeState S) → Bool)
    (lT : D.ResolvedCircle (cubeState T) → Bool) :
    IsKhovanovEdgeStep D hD h lS lT ↔
      (∀ j, lT (.inr j) = lS (.inr j)) ∧
      labelMask repT lT ∈ stepMasksR repS repT a.val (labelMask repS lS) := by
  have hst : ∀ j, j ≠ a → cubeState S j = cubeState T j :=
    cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc : cubeState S a ≠ cubeState T a :=
    cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  have hc0_val : (D.crossing a 0).val = 4 * a.val := by
    rw [crossing3_val_eq D hh a 0]; rfl
  have hc2_val : (D.crossing a 2).val = 4 * a.val + 2 := by
    rw [crossing3_val_eq D hh a 2]; rfl
  have hrS0 : (labelMask repS lS).testBit (repS.getD (4 * a.val) 0) =
      lS (.inl ⟦D.crossing a 0⟧) := by
    rw [← hc0_val]; exact labelMask_testBit hrepS lS (D.crossing a 0)
  have hrS2 : (labelMask repS lS).testBit (repS.getD (4 * a.val + 2) 0) =
      lS (.inl ⟦D.crossing a 2⟧) := by
    rw [← hc2_val]; exact labelMask_testBit hrepS lS (D.crossing a 2)
  set base := (List.range 12).foldl
    (fun acc x ↦ if (labelMask repS lS).testBit (repS.getD x 0)
      then acc ||| (1 <<< repT.getD x 0) else acc) 0
  have hbase_bit : ∀ y : Fin 12,
      base.testBit (repT.getD y.val 0) = true ↔
      ∃ x : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState T)) = ⟦y⟧ ∧ lS (.inl ⟦x⟧) = true := by
    intro y
    rw [stepMasksR_base_testBit (repT := repT) hrepS lS (repT.getD y.val 0),
      List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hcond⟩
      have hx12 : x < 12 := List.mem_range.mp hx
      simp only [hx12, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨⟨x, hx12⟩, (hrepT ⟨x, hx12⟩ y).mpr hcond.2, hcond.1⟩
    · rintro ⟨x, hxy, hlx⟩
      exact ⟨x.val, List.mem_range.mpr x.isLt, by
        simp only [x.isLt, ↓reduceDIte, Fin.eta, hlx, (hrepT x y).mp hxy, beq_self_eq_true,
          Bool.and_self]⟩
  have hbase_outside : ∀ c : ℕ, (∀ x : Fin 12, repT.getD x.val 0 ≠ c) →
      base.testBit c = false := by
    intro c hc_out
    rw [stepMasksR_base_testBit (repT := repT) hrepS lS c, Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨x, hx, hcond⟩
    have hx12 : x < 12 := List.mem_range.mp hx
    simp only [hx12, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hcond
    exact hc_out ⟨x, hx12⟩ hcond.2
  have hmask_outside : ∀ (l : D.ResolvedCircle (cubeState T) → Bool) (c : ℕ),
      (∀ x : Fin 12, repT.getD x.val 0 ≠ c) →
      (labelMask repT l).testBit c = false := by
    intro l c hc_out
    unfold labelMask
    rw [foldl_or_shift_testBit]
    simp only [Nat.zero_testBit, Bool.false_or]
    rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
    rcases h with ⟨x, hx, hcond⟩
    have hx12 : x < 12 := List.mem_range.mp hx
    simp only [hx12, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hcond
    exact hc_out ⟨x, hx12⟩ hcond.2
  rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc with hmerge | hsplit
  · -- Merge case: `rS0 ≠ rS2`.
    have hne_c : (⟦D.crossing a 0⟧ : D.CrossingCircle (cubeState S)) ≠ ⟦D.crossing a 2⟧ :=
      (D.card_circlesAt_eq_two_iff _ a).mp hmerge
    have hne_r : (repS.getD (4 * a.val) 0 != repS.getD (4 * a.val + 2) 0) = true := by
      rw [bne_iff_ne, ← hc2_val, ← hc0_val]
      intro heq; exact hne_c ((hrepS _ _).mpr heq)
    have hstep_eq : stepMasksR repS repT a.val (labelMask repS lS) =
        if lS (.inl ⟦D.crossing a 0⟧) && lS (.inl ⟦D.crossing a 2⟧) then [] else [base] := by
      rw [stepMasksR_def]
      simp only [hne_r, ↓reduceIte, hrS0, hrS2]; rfl
    have ht1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hmerge
    have hbase_eq : base = labelMask repT
        (fun C ↦ decide (∃ C', D.saddleResolvedCircleMap hst ht1 C' = C ∧ lS C' = true)) := by
      apply Nat.eq_of_testBit_eq; intro c
      by_cases hex : ∃ y : Fin 12, repT.getD y.val 0 = c
      · obtain ⟨y, rfl⟩ := hex
        rw [labelMask_testBit hrepT _ y]
        apply Bool.eq_iff_iff.mpr
        rw [hbase_bit y, decide_eq_true_eq]
        constructor
        · rintro ⟨x, hxy, hlx⟩
          refine ⟨.inl ⟦x⟧, ?_, hlx⟩
          rw [D.saddleResolvedCircleMap_inl hst ht1 ⟦x⟧, D.saddleCircleMap_mk hst ht1 x, hxy]
        · rintro ⟨C', hmap, hlC'⟩
          rcases C' with C' | j
          · obtain ⟨x, rfl⟩ := Quotient.exists_rep C'
            rw [D.saddleResolvedCircleMap_inl hst ht1 ⟦x⟧, D.saddleCircleMap_mk hst ht1 x] at hmap
            exact ⟨x, Sum.inl.inj hmap, hlC'⟩
          · rw [D.saddleResolvedCircleMap_inr] at hmap
            cases hmap
      · push Not at hex
        rw [hbase_outside c hex, hmask_outside _ c hex]
    rw [isKhovanovEdgeStep_iff_merge D hD h haS hT hmerge lS lT, hstep_eq]
    cases h0 : lS (.inl ⟦D.crossing a 0⟧) <;> cases h2 : lS (.inl ⟦D.crossing a 2⟧)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, hbase_eq]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨fun j ↦ by rw [h]; simp [D.saddleResolvedCircleMap_inr], by rw [h]⟩,
        fun ⟨hinr, hm⟩ ↦ ⟨by simp, (labelMask_eq_iff hrepT fun j ↦ by
          rw [hinr j]; simp [D.saddleResolvedCircleMap_inr]).mp hm⟩⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, hbase_eq]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨fun j ↦ by rw [h]; simp [D.saddleResolvedCircleMap_inr], by rw [h]⟩,
        fun ⟨hinr, hm⟩ ↦ ⟨by simp, (labelMask_eq_iff hrepT fun j ↦ by
          rw [hinr j]; simp [D.saddleResolvedCircleMap_inr]).mp hm⟩⟩
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, hbase_eq]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨fun j ↦ by rw [h]; simp [D.saddleResolvedCircleMap_inr], by rw [h]⟩,
        fun ⟨hinr, hm⟩ ↦ ⟨by simp, (labelMask_eq_iff hrepT fun j ↦ by
          rw [hinr j]; simp [D.saddleResolvedCircleMap_inr]).mp hm⟩⟩
    · simp
  · -- Split case: `rS0 = rS2`.
    have hts : ∀ j, j ≠ a → cubeState T j = cubeState S j := fun j hj ↦ (hst j hj).symm
    have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm hsplit
    have heq_c : (⟦D.crossing a 0⟧ : D.CrossingCircle (cubeState S)) = ⟦D.crossing a 2⟧ := by
      by_contra hne
      have h2 := (D.card_circlesAt_eq_two_iff _ a).mpr hne
      omega
    have heq_r : (repS.getD (4 * a.val) 0 != repS.getD (4 * a.val + 2) 0) = false := by
      rw [bne_eq_false_iff_eq, ← hc2_val, ← hc0_val]
      exact (hrepS _ _).mp heq_c
    have hstep_eq : stepMasksR repS repT a.val (labelMask repS lS) =
        if lS (.inl ⟦D.crossing a 0⟧) then [base]
        else [base ||| (1 <<< repT.getD (4 * a.val) 0),
              base ||| (1 <<< repT.getD (4 * a.val + 2) 0)] := by
      rw [stepMasksR_def]
      simp only [heq_r, Bool.false_eq_true, ↓reduceIte, hrS0]; rfl
    let lbase : D.ResolvedCircle (cubeState T) → Bool :=
      fun C ↦ lS (D.saddleResolvedCircleMap hts hs1 C)
    have hbase_eq : base = labelMask repT lbase := by
      apply Nat.eq_of_testBit_eq; intro c
      by_cases hex : ∃ y : Fin 12, repT.getD y.val 0 = c
      · obtain ⟨y, rfl⟩ := hex
        rw [labelMask_testBit hrepT lbase y]
        apply Bool.eq_iff_iff.mpr
        rw [hbase_bit y]
        constructor
        · rintro ⟨x, hxy, hlx⟩
          have hm : D.saddleResolvedCircleMap hts hs1 (.inl ⟦y⟧) = .inl ⟦x⟧ := by
            rw [← hxy, D.saddleResolvedCircleMap_inl hts hs1 ⟦x⟧, D.saddleCircleMap_mk hts hs1 x]
          change lS (D.saddleResolvedCircleMap hts hs1 (.inl ⟦y⟧)) = true
          rw [hm]; exact hlx
        · intro hly
          refine ⟨y, rfl, ?_⟩
          change lS (D.saddleResolvedCircleMap hts hs1 (.inl ⟦y⟧)) = true at hly
          rwa [D.saddleResolvedCircleMap_inl hts hs1 ⟦y⟧, D.saddleCircleMap_mk hts hs1 y] at hly
      · push Not at hex
        rw [hbase_outside c hex, hmask_outside _ c hex]
    have hupd_mask : ∀ (s : Fin 4),
        base ||| (1 <<< repT.getD (4 * a.val + s.val) 0) =
          labelMask repT (Function.update lbase (.inl ⟦D.crossing a s⟧) true) := by
      intro s
      have hs_val : (D.crossing a s).val = 4 * a.val + s.val := crossing3_val_eq D hh a s
      rw [hbase_eq, ← hs_val]
      apply Nat.eq_of_testBit_eq; intro c
      rw [Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hex : ∃ y : Fin 12, repT.getD y.val 0 = c
      · obtain ⟨y, rfl⟩ := hex
        rw [labelMask_testBit hrepT lbase y, labelMask_testBit hrepT _ y]
        by_cases hy : (⟦y⟧ : D.CrossingCircle (cubeState T)) = ⟦D.crossing a s⟧
        · have hr : repT.getD (D.crossing a s).val 0 = repT.getD y.val 0 :=
            ((hrepT y (D.crossing a s)).mp hy).symm
          simp only [hy, hr, Function.update_self, beq_self_eq_true, Bool.or_true]
        · have hr : repT.getD (D.crossing a s).val 0 ≠ repT.getD y.val 0 :=
            fun heq ↦ hy ((hrepT y (D.crossing a s)).mpr heq.symm)
          have hinl : (.inl ⟦y⟧ : D.ResolvedCircle (cubeState T)) ≠ .inl ⟦D.crossing a s⟧ :=
            fun h' ↦ hy (Sum.inl.inj h')
          simp only [Function.update_of_ne hinl, beq_eq_false_iff_ne.mpr hr, Bool.or_false]
      · push Not at hex
        have hne : repT.getD (D.crossing a s).val 0 ≠ c := hex (D.crossing a s)
        rw [hmask_outside _ c hex, hmask_outside _ c hex]
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.or_false]
    rw [isKhovanovEdgeStep_iff_split D hD h haS hT hsplit lS lT, hstep_eq]
    cases h0 : lS (.inl ⟦D.crossing a 0⟧)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      have h0m := hupd_mask 0
      have h2m := hupd_mask 2
      simp only [Fin.val_zero, add_zero, Fin.val_two] at h0m h2m
      rw [h0m, h2m]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨fun j ↦ by simp [D.saddleResolvedCircleMap_inr], Or.inl rfl⟩
        · exact ⟨fun j ↦ by simp [D.saddleResolvedCircleMap_inr], Or.inr rfl⟩
      · rintro ⟨hinr, hm | hm⟩
        · left; exact (labelMask_eq_iff hrepT (fun j ↦ by
            rw [hinr j]; simp [D.saddleResolvedCircleMap_inr])).mp hm
        · right; exact (labelMask_eq_iff hrepT (fun j ↦ by
            rw [hinr j]; simp [D.saddleResolvedCircleMap_inr])).mp hm
    · simp only [↓reduceIte, List.mem_singleton, hbase_eq]
      constructor
      · rintro rfl
        exact ⟨fun j ↦ by simp [D.saddleResolvedCircleMap_inr], rfl⟩
      · rintro ⟨hinr, hm⟩
        exact (labelMask_eq_iff hrepT (fun j ↦ by
          rw [hinr j]; simp [D.saddleResolvedCircleMap_inr])).mp hm

private lemma stepMasksR_nodup {D : PDCode 3} (hD : D.IsPlanar) (hh : D.halfEdge = 1)
    {S T : Finset (Fin 3)} {a : Fin 3} (h : S ⋖ T) (haS : a ∉ S) (hT : insert a S = T)
    {repS repT : List ℕ}
    (hrepS : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
      repS.getD x.val 0 = repS.getD y.val 0)
    (hrepT : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState T)) = ⟦y⟧ ↔
      repT.getD x.val 0 = repT.getD y.val 0)
    (lS : D.ResolvedCircle (cubeState S) → Bool) :
    (stepMasksR repS repT a.val (labelMask repS lS)).Nodup := by
  have hst := cubeState_eq_of_covBy h haS (hT ▸ mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem haS (hT ▸ mem_insert_self a S)
  have hc0_val : (D.crossing a 0).val = 4 * a.val := by
    rw [crossing3_val_eq D hh a 0]; rfl
  have hc2_val : (D.crossing a 2).val = 4 * a.val + 2 := by
    rw [crossing3_val_eq D hh a 2]; rfl
  rw [stepMasksR_def]
  dsimp only
  split_ifs with hne hb hb
  · exact List.nodup_nil
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · rw [List.nodup_cons, List.mem_singleton]
    refine ⟨?_, List.nodup_singleton _⟩
    intro heq
    have hsplit : #(D.circlesAt (cubeState T) a) = 2 := by
      rcases hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc with hm | hs
      · exfalso; apply hne
        rw [bne_iff_ne, ← hc2_val, ← hc0_val]
        intro h'; exact (D.card_circlesAt_eq_two_iff _ a).mp hm ((hrepS _ _).mpr h')
      · exact hs
    have hc02 : (⟦D.crossing a 0⟧ : D.CrossingCircle (cubeState T)) ≠ ⟦D.crossing a 2⟧ :=
      (D.card_circlesAt_eq_two_iff _ a).mp hsplit
    have hr02 : repT.getD (4 * a.val) 0 ≠ repT.getD (4 * a.val + 2) 0 := by
      rw [← hc2_val, ← hc0_val]
      intro h'; exact hc02 ((hrepT _ _).mpr h')
    have hts : ∀ j, j ≠ a → cubeState T j = cubeState S j := fun j hj ↦ (hst j hj).symm
    have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm hsplit
    have hb0 : lS (.inl ⟦D.crossing a 0⟧) = false := by
      have := labelMask_testBit hrepS lS (D.crossing a 0)
      rw [hc0_val] at this
      exact this.symm.trans (Bool.eq_false_iff.mpr hb)
    have hbase0 : ((List.range 12).foldl
        (fun acc x ↦ if (labelMask repS lS).testBit (repS.getD x 0)
          then acc ||| (1 <<< repT.getD x 0) else acc) 0).testBit (repT.getD (4 * a.val) 0) =
        false := by
      rw [stepMasksR_base_testBit (repT := repT) hrepS lS, Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      rcases h with ⟨x, hx, hcond⟩
      have hx12 : x < 12 := List.mem_range.mp hx
      simp only [hx12, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hcond
      have hqT : (⟦⟨x, hx12⟩⟧ : D.CrossingCircle (cubeState T)) = ⟦D.crossing a 0⟧ :=
        (hrepT ⟨x, hx12⟩ (D.crossing a 0)).mpr (by rw [hc0_val]; exact hcond.2)
      have hqS : (⟦⟨x, hx12⟩⟧ : D.CrossingCircle (cubeState S)) = ⟦D.crossing a 0⟧ := by
        have hm := congrArg (D.saddleResolvedCircleMap hts hs1)
          (congrArg Sum.inl hqT : (.inl ⟦⟨x, hx12⟩⟧ : D.ResolvedCircle (cubeState T)) =
            .inl ⟦D.crossing a 0⟧)
        rw [D.saddleResolvedCircleMap_inl hts hs1 ⟦⟨x, hx12⟩⟧,
          D.saddleCircleMap_mk hts hs1 ⟨x, hx12⟩,
          D.saddleResolvedCircleMap_inl hts hs1 ⟦D.crossing a 0⟧,
          D.saddleCircleMap_mk hts hs1 (D.crossing a 0)] at hm
        exact Sum.inl.inj hm
      rw [hqS, hb0] at hcond
      exact Bool.noConfusion hcond.1
    have hbit := congrArg (fun n ↦ n.testBit (repT.getD (4 * a.val) 0)) heq
    simp only [Nat.testBit_or, testBit_one_shiftLeft, beq_self_eq_true, Bool.or_true,
      hbase0, Bool.false_or] at hbit
    exact hr02 (beq_iff_eq.mp hbit.symm).symm

/-- Construct a labeling `l` realizing any bitmask `m` in `stepMasksR repS repT a (labelMask lS)`.
-/
private lemma exists_edgeStep_of_mem_stepMasksR (D : PDCode 3) (hD : D.IsPlanar)
    (hh : D.halfEdge = 1) {S T : Finset (Fin 3)} {a : Fin 3} (h : S ⋖ T) (haS : a ∉ S)
    (hT : insert a S = T) {kS kT : ℕ} {repS repT : List ℕ}
    (hrepS_lt : ∀ x : Fin 12, repS.getD x.val 0 < kS)
    (hrepS : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
      repS.getD x.val 0 = repS.getD y.val 0)
    (hrepT_lt : ∀ x : Fin 12, repT.getD x.val 0 < kT)
    (hrepT : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState T)) = ⟦y⟧ ↔
      repT.getD x.val 0 = repT.getD y.val 0)
    (lS : D.ResolvedCircle (cubeState S) → Bool) {m : ℕ}
    (hm : m ∈ stepMasksR repS repT a.val (labelMask repS lS)) :
    ∃ lT : D.ResolvedCircle (cubeState T) → Bool,
      IsKhovanovEdgeStep D hD h lS lT ∧ labelMask repT lT = m := by
  let lT : D.ResolvedCircle (cubeState T) → Bool := fun C ↦
    match C with
    | .inl c => Quotient.lift (fun x : Fin 12 ↦ m.testBit (repT.getD x.val 0))
        (fun x y hxy ↦ by
          have : repT.getD x.val 0 = repT.getD y.val 0 :=
            (hrepT x y).mp (Quotient.sound hxy)
          rw [this]) c
    | .inr j => lS (.inr j)
  have hlT_mask : labelMask repT lT = m := by
    have hlt_m : ∀ c : ℕ, (∀ x : Fin 12, repT.getD x.val 0 ≠ c) → m.testBit c = false := by
      intro c hc_out
      have hbase_out : ((List.range 12).foldl
          (fun acc x ↦ if (labelMask repS lS).testBit (repS.getD x 0)
            then acc ||| (1 <<< repT.getD x 0) else acc) 0).testBit c = false := by
        rw [stepMasksR_base_testBit (repT := repT) hrepS lS c, Bool.eq_false_iff]
        intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨x, hx, hcond⟩
        have hx12 : x < 12 := List.mem_range.mp hx
        simp only [hx12, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hcond
        exact hc_out ⟨x, hx12⟩ hcond.2
      rw [stepMasksR_def] at hm
      dsimp only at hm
      split_ifs at hm
      · exact (List.not_mem_nil hm).elim
      · rw [List.mem_singleton.mp hm]; exact hbase_out
      · rw [List.mem_singleton.mp hm]; exact hbase_out
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have h0_ne : repT.getD (4 * a.val) 0 ≠ c := by
          have := crossing3_val_eq D hh a 0
          rw [show (4 * a.val : ℕ) = (D.crossing a 0).val by omega]
          exact hc_out (D.crossing a 0)
        have h2_ne : repT.getD (4 * a.val + 2) 0 ≠ c := by
          have := crossing3_val_eq D hh a 2
          rw [show (4 * a.val + 2 : ℕ) = (D.crossing a 2).val by omega]
          exact hc_out (D.crossing a 2)
        rcases hm with rfl | rfl
        · simp only [Nat.testBit_or, testBit_one_shiftLeft, hbase_out,
            beq_eq_false_iff_ne.mpr h0_ne, Bool.or_false]
        · simp only [Nat.testBit_or, testBit_one_shiftLeft, hbase_out,
            beq_eq_false_iff_ne.mpr h2_ne, Bool.or_false]
    apply Nat.eq_of_testBit_eq; intro c
    by_cases hex : ∃ x : Fin 12, repT.getD x.val 0 = c
    · obtain ⟨x, rfl⟩ := hex
      rw [labelMask_testBit hrepT lT x]; rfl
    · push Not at hex
      rw [hlt_m c hex]
      unfold labelMask
      rw [foldl_or_shift_testBit]
      simp only [Nat.zero_testBit, Bool.false_or]
      rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
      rcases h with ⟨x, hx, hcond⟩
      have hx12 : x < 12 := List.mem_range.mp hx
      simp only [hx12, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hcond
      exact hex ⟨x, hx12⟩ hcond.2
  refine ⟨lT, (stepMasksR_spec D hD hh h haS hT hrepS_lt hrepS hrepT_lt hrepT lS lT).mpr
    ⟨fun _ ↦ rfl, hlT_mask.symm ▸ hm⟩, hlT_mask⟩

private lemma applyFaceR_spec (D : PDCode 3) (hD : D.IsPlanar) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true)
    {A B₁ B₂ C : Finset (Fin 3)} {a b : Fin 3}
    (h₁ : A ⋖ B₁) (h₁' : B₁ ⋖ C) (h₂ : A ⋖ B₂) (h₂' : B₂ ⋖ C)
    (haA : a ∉ A) (hB₁ : insert a A = B₁) (hbA : b ∉ A) (hB₂ : insert b A = B₂)
    (hab : a ≠ b) (hC₁ : insert b B₁ = C) (hC₂ : insert a B₂ = C)
    {kA kB₁ kB₂ kC : ℕ} {repA repB₁ repB₂ repC : List ℕ}
    (hrepA_lt : ∀ x : Fin 12, repA.getD x.val 0 < kA)
    (hrepA : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState A)) = ⟦y⟧ ↔
      repA.getD x.val 0 = repA.getD y.val 0)
    (hrepB₁_lt : ∀ x : Fin 12, repB₁.getD x.val 0 < kB₁)
    (hrepB₁ : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState B₁)) = ⟦y⟧ ↔
      repB₁.getD x.val 0 = repB₁.getD y.val 0)
    (hrepB₂_lt : ∀ x : Fin 12, repB₂.getD x.val 0 < kB₂)
    (hrepB₂ : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState B₂)) = ⟦y⟧ ↔
      repB₂.getD x.val 0 = repB₂.getD y.val 0)
    (hrepC_lt : ∀ x : Fin 12, repC.getD x.val 0 < kC)
    (hrepC : ∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState C)) = ⟦y⟧ ↔
      repC.getD x.val 0 = repC.getD y.val 0)
    (lC : D.ResolvedCircle (cubeState C) → Bool)
    (lA : D.ResolvedCircle (cubeState A) → Bool)
    (q : PDCodeFaceFiber D hD h₁ h₁' lC lA) {m2 : ℕ}
    (happ : applyFaceR repA repB₁ repB₂ repC a.val b.val
      (labelMask repA lA) (labelMask repB₁ q.1) (labelMask repC lC) = some m2) :
    labelMask repB₂ (pdLadybugMatch D hD h₁ h₁' h₂ h₂' lC lA q).1 = m2 := by
  have hbB₁ : b ∉ B₁ := by rw [← hB₁, mem_insert]; push Not; exact ⟨hab.symm, hbA⟩
  have haB₂ : a ∉ B₂ := by rw [← hB₂, mem_insert]; push Not; exact ⟨hab, haA⟩
  have hBne : B₁ ≠ B₂ := fun heq ↦ by
    have : a ∈ B₂ := heq ▸ hB₁ ▸ mem_insert_self a A
    exact haB₂ this
  have hinr_CA : ∀ j, lC (.inr j) = lA (.inr j) := fun j ↦
    (isKhovanovEdgeStep_inr D hD h₁' q.2.2 j).trans
      (isKhovanovEdgeStep_inr D hD h₁ q.2.1 j)
  let fib1 := (stepMasksR repA repB₁ a.val (labelMask repA lA)).filter
    (fun m ↦ (stepMasksR repB₁ repC b.val m).contains (labelMask repC lC))
  let fib2 := (stepMasksR repA repB₂ b.val (labelMask repA lA)).filter
    (fun m ↦ (stepMasksR repB₂ repC a.val m).contains (labelMask repC lC))
  have hmem_fib2 : ∀ r : PDCodeFaceFiber D hD h₂ h₂' lC lA,
      labelMask repB₂ r.1 ∈ fib2 := fun r ↦ by
    simp only [fib2, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨((stepMasksR_spec D hD hh h₂ hbA hB₂ hrepA_lt hrepA hrepB₂_lt hrepB₂ lA r.1).1
        r.2.1).2,
      ((stepMasksR_spec D hD hh h₂' haB₂ hC₂ hrepB₂_lt hrepB₂ hrepC_lt hrepC r.1 lC).1
        r.2.2).2⟩
  have hfib1_to_el : ∀ m ∈ fib1, ∃ r : PDCodeFaceFiber D hD h₁ h₁' lC lA,
      labelMask repB₁ r.1 = m := fun m hm ↦ by
    simp only [fib1, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hm
    obtain ⟨lB, hstep1, rfl⟩ := exists_edgeStep_of_mem_stepMasksR D hD hh h₁ haA hB₁
      hrepA_lt hrepA hrepB₁_lt hrepB₁ lA hm.1
    have hstep2 : IsKhovanovEdgeStep D hD h₁' lB lC :=
      (stepMasksR_spec D hD hh h₁' hbB₁ hC₁ hrepB₁_lt hrepB₁ hrepC_lt hrepC lB lC).2
        ⟨fun j ↦ (hinr_CA j).trans (isKhovanovEdgeStep_inr D hD h₁ hstep1 j).symm, hm.2⟩
    exact ⟨⟨lB, hstep1, hstep2⟩, rfl⟩
  let r := pdLadybugMatch D hD h₁ h₁' h₂ h₂' lC lA q
  have hr_mem : labelMask repB₂ r.1 ∈ fib2 := hmem_fib2 r
  rw [applyFaceR_def] at happ
  change (if fib1.length != fib2.length || !fib1.contains (labelMask repB₁ q.1) then none
    else match fib1, fib2 with
    | [_], [m2'] => some m2'
    | [m1a, m1b], [m2a, m2b] =>
      let c0 := 4 * min a.val b.val
      let v1a := m1a.testBit (repB₁.getD c0 0)
      let v1b := m1b.testBit (repB₁.getD c0 0)
      let v2a := m2a.testBit (repB₂.getD c0 0)
      let v2b := m2b.testBit (repB₂.getD c0 0)
      if v1a == v1b || v2a == v2b then none
      else if (labelMask repB₁ q.1).testBit (repB₁.getD c0 0) == v2a then some m2a else some m2b
    | _, _ => none) = some m2 at happ
  by_cases hbad : (fib1.length != fib2.length || !fib1.contains (labelMask repB₁ q.1)) = true
  · simp only [hbad, ↓reduceIte] at happ; cases happ
  · have hbad_f : (fib1.length != fib2.length || !fib1.contains (labelMask repB₁ q.1)) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbad_f, Bool.false_eq_true, ↓reduceIte] at happ
    cases hf1 : fib1 with
    | nil => rw [hf1] at happ; cases happ
    | cons m1a t1 =>
      cases t1 with
      | nil =>
        cases hf2 : fib2 with
        | nil => rw [hf1, hf2] at happ; cases happ
        | cons m2a t2 =>
          cases t2 with
          | nil =>
            rw [hf1, hf2] at happ
            have hm2 : m2a = m2 := Option.some.inj happ
            rw [hf2, List.mem_singleton] at hr_mem
            exact hr_mem.trans hm2
          | cons _ _ => rw [hf1, hf2] at happ; cases happ
      | cons m1b t1' =>
        cases t1' with
        | nil =>
          cases hf2 : fib2 with
          | nil => rw [hf1, hf2] at happ; cases happ
          | cons m2a t2 =>
            cases t2 with
            | nil => rw [hf1, hf2] at happ; cases happ
            | cons m2b t2' =>
              cases t2' with
              | nil =>
                rw [hf1, hf2] at happ
                dsimp only at happ
                split_ifs at happ with hdup hpick
                · have hm2 : m2a = m2 := Option.some.inj happ
                  have hnd1 : fib1.Nodup :=
                    (stepMasksR_nodup hD hh h₁ haA hB₁ hrepA hrepB₁ lA).filter _
                  rw [hf1, List.nodup_cons, List.mem_singleton] at hnd1
                  have hns : ¬ Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lC lA) := by
                    intro hsub
                    obtain ⟨r1, hr1⟩ := hfib1_to_el m1a (by rw [hf1]; simp)
                    obtain ⟨r2, hr2⟩ := hfib1_to_el m1b (by rw [hf1]; simp)
                    exact hnd1.1 (hr1.symm.trans ((congrArg (fun x ↦ labelMask repB₁ x.1)
                      (hsub.elim r1 r2)).trans hr2))
                  let cmin : Fin 3 := min a b
                  have hcmin_val : (D.crossing cmin (pdRightTurnSlot D A cmin)).val =
                      4 * min a.val b.val := by
                    have hnotA : cmin ∉ A := by
                      dsimp only [cmin]
                      rcases min_choice a b with hmin | hmin <;> rw [hmin] <;> assumption
                    have hsc : D.smoothingChoice (cubeState A) cmin = true := by
                      rw [D.smoothingChoice_of_true (by simp [cubeState_apply, hnotA]), ho cmin]
                    have hslot : pdRightTurnSlot D A cmin = 0 := by
                      simp only [pdRightTurnSlot_def, hsc, ↓reduceIte]
                    rw [hslot, crossing3_val_eq D hh cmin 0, Fin.val_zero, add_zero]
                    dsimp only [cmin]
                    rcases min_choice a b with hmin | hmin
                    · have hle : a.val ≤ b.val := Fin.le_def.mp (min_eq_left_iff.mp hmin)
                      rw [hmin, Nat.min_eq_left hle]
                    · have hle : b.val ≤ a.val := Fin.le_def.mp (min_eq_right_iff.mp hmin)
                      rw [hmin, Nat.min_eq_right hle]
                  have heval_eq :
                      (labelMask repB₂ r.1).testBit (repB₂.getD (4 * min a.val b.val) 0) =
                      (labelMask repB₁ q.1).testBit (repB₁.getD (4 * min a.val b.val) 0) := by
                    rw [← hcmin_val, labelMask_testBit hrepB₂ r.1 _,
                      labelMask_testBit hrepB₁ q.1 _]
                    exact pdLadybugMatch_eval_eq D hD h₁ h₁' h₂ h₂' haA hB₁ hbA hB₂ hBne hns
                      cmin (min_choice a b) q
                  have hv2_ne : m2a.testBit (repB₂.getD (4 * min a.val b.val) 0) ≠
                      m2b.testBit (repB₂.getD (4 * min a.val b.val) 0) := by
                    simp only [Bool.or_eq_true, beq_iff_eq] at hdup
                    push Not at hdup
                    exact hdup.2
                  rw [hf2, List.mem_cons, List.mem_singleton] at hr_mem
                  rcases hr_mem with hra | hrb
                  · exact hra.trans hm2
                  · exfalso
                    rw [hrb] at heval_eq
                    rw [beq_iff_eq] at hpick
                    exact hv2_ne (heval_eq.trans hpick).symm
                · have hm2 : m2b = m2 := Option.some.inj happ
                  have hnd1 : fib1.Nodup :=
                    (stepMasksR_nodup hD hh h₁ haA hB₁ hrepA hrepB₁ lA).filter _
                  rw [hf1, List.nodup_cons, List.mem_singleton] at hnd1
                  have hns : ¬ Subsingleton (PDCodeFaceFiber D hD h₁ h₁' lC lA) := by
                    intro hsub
                    obtain ⟨r1, hr1⟩ := hfib1_to_el m1a (by rw [hf1]; simp)
                    obtain ⟨r2, hr2⟩ := hfib1_to_el m1b (by rw [hf1]; simp)
                    exact hnd1.1 (hr1.symm.trans ((congrArg (fun x ↦ labelMask repB₁ x.1)
                      (hsub.elim r1 r2)).trans hr2))
                  let cmin : Fin 3 := min a b
                  have hcmin_val : (D.crossing cmin (pdRightTurnSlot D A cmin)).val =
                      4 * min a.val b.val := by
                    have hnotA : cmin ∉ A := by
                      dsimp only [cmin]
                      rcases min_choice a b with hmin | hmin <;> rw [hmin] <;> assumption
                    have hsc : D.smoothingChoice (cubeState A) cmin = true := by
                      rw [D.smoothingChoice_of_true (by simp [cubeState_apply, hnotA]), ho cmin]
                    have hslot : pdRightTurnSlot D A cmin = 0 := by
                      simp only [pdRightTurnSlot_def, hsc, ↓reduceIte]
                    rw [hslot, crossing3_val_eq D hh cmin 0, Fin.val_zero, add_zero]
                    dsimp only [cmin]
                    rcases min_choice a b with hmin | hmin
                    · have hle : a.val ≤ b.val := Fin.le_def.mp (min_eq_left_iff.mp hmin)
                      rw [hmin, Nat.min_eq_left hle]
                    · have hle : b.val ≤ a.val := Fin.le_def.mp (min_eq_right_iff.mp hmin)
                      rw [hmin, Nat.min_eq_right hle]
                  have heval_eq :
                      (labelMask repB₂ r.1).testBit (repB₂.getD (4 * min a.val b.val) 0) =
                      (labelMask repB₁ q.1).testBit (repB₁.getD (4 * min a.val b.val) 0) := by
                    rw [← hcmin_val, labelMask_testBit hrepB₂ r.1 _,
                      labelMask_testBit hrepB₁ q.1 _]
                    exact pdLadybugMatch_eval_eq D hD h₁ h₁' h₂ h₂' haA hB₁ hbA hB₂ hBne hns
                      cmin (min_choice a b) q
                  rw [hf2, List.mem_cons, List.mem_singleton] at hr_mem
                  rcases hr_mem with hra | hrb
                  · exfalso
                    rw [hra] at heval_eq
                    exact hpick (beq_iff_eq.mpr heval_eq.symm)
                  · exact hrb.trans hm2
              | cons _ _ => rw [hf1, hf2] at happ; cases happ
        | cons _ _ => rw [hf1] at happ; cases happ

/-- A verified `checkCert3` table implies `3`-cube hexagon coherence on the standard `PDCode 3`
cube `(∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2})`. -/
lemma checkCert3_hexagon (D : PDCode 3) (hD : D.IsPlanar) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (reps : List (ℕ × List ℕ))
    (hcert : checkCert3 (edgePairsNat D, reps) = true) :
    PDCodeThreeCubeCoherentAt D hD
      (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
      (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {0, 1})
      (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2})
      (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({2} : Finset (Fin 3)) ⋖ {1, 2})
      (by decide : ({0, 1} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({0, 2} : Finset (Fin 3)) ⋖ {0, 1, 2})
      (by decide : ({1, 2} : Finset (Fin 3)) ⋖ {0, 1, 2}) := by
  rw [checkCert3_def] at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert
  obtain ⟨⟨_, hreps⟩, hhex⟩ := hcert
  have hspec : ∀ S : Finset (Fin 3),
      (∀ x : Fin 12, (reps.getD (vertexMask3 S) (0, [])).2.getD x.val 0 <
        (reps.getD (vertexMask3 S) (0, [])).1) ∧
      (∀ x y : Fin 12, (⟦x⟧ : D.CrossingCircle (cubeState S)) = ⟦y⟧ ↔
        (reps.getD (vertexMask3 S) (0, [])).2.getD x.val 0 =
        (reps.getD (vertexMask3 S) (0, [])).2.getD y.val 0) := fun S ↦
    checkRep3_spec D hh ho S _ _ (hreps (vertexMask3 S) (vertexMask3_lt S))
  have hm0 : vertexMask3 (∅ : Finset (Fin 3)) = 0 := by decide
  have hm1 : vertexMask3 ({0} : Finset (Fin 3)) = 1 := by decide
  have hm2 : vertexMask3 ({1} : Finset (Fin 3)) = 2 := by decide
  have hm3 : vertexMask3 ({0, 1} : Finset (Fin 3)) = 3 := by decide
  have hm4 : vertexMask3 ({2} : Finset (Fin 3)) = 4 := by decide
  have hm5 : vertexMask3 ({0, 2} : Finset (Fin 3)) = 5 := by decide
  have hm6 : vertexMask3 ({1, 2} : Finset (Fin 3)) = 6 := by decide
  have hm7 : vertexMask3 ({0, 1, 2} : Finset (Fin 3)) = 7 := by decide
  have hs0 := hm0 ▸ hspec ∅
  have hs1 := hm1 ▸ hspec {0}
  have hs2 := hm2 ▸ hspec {1}
  have hs3 := hm3 ▸ hspec {0, 1}
  have hs4 := hm4 ▸ hspec {2}
  have hs5 := hm5 ▸ hspec {0, 2}
  have hs6 := hm6 ▸ hspec {1, 2}
  have hs7 := hm7 ▸ hspec {0, 1, 2}
  apply pdThreeCube_of_cycle_id
  intro l7 l0 p
  set r0 := (reps.getD 0 (0, [])).2
  set r1 := (reps.getD 1 (0, [])).2
  set r2 := (reps.getD 2 (0, [])).2
  set r3 := (reps.getD 3 (0, [])).2
  set r4 := (reps.getD 4 (0, [])).2
  set r5 := (reps.getD 5 (0, [])).2
  set r6 := (reps.getD 6 (0, [])).2
  set r7 := (reps.getD 7 (0, [])).2
  have hm0_lt : labelMask r0 l0 < 1 <<< (reps.getD 0 (0, [])).1 := labelMask_lt hs0.1 l0
  have hm1_mem : labelMask r1 p.mid1 ∈ stepMasksR r0 r1 0 (labelMask r0 l0) :=
    ((stepMasksR_spec D hD hh (a := 0) (by decide) (by decide) (by decide)
      hs0.1 hs0.2 hs1.1 hs1.2 l0 p.mid1).1 p.step1).2
  have hm12_mem : labelMask r3 p.mid2 ∈ stepMasksR r1 r3 1 (labelMask r1 p.mid1) :=
    ((stepMasksR_spec D hD hh (a := 1) (by decide) (by decide) (by decide)
      hs1.1 hs1.2 hs3.1 hs3.2 p.mid1 p.mid2).1 p.step2).2
  have hm7_mem : labelMask r7 l7 ∈ stepMasksR r3 r7 2 (labelMask r3 p.mid2) :=
    ((stepMasksR_spec D hD hh (a := 2) (by decide) (by decide) (by decide)
      hs3.1 hs3.2 hs7.1 hs7.2 p.mid2 l7).1 p.step3).2
  have hrun := checkHexR_apply hhex hm0_lt hm1_mem hm12_mem hm7_mem
  dsimp only at hrun
  cases ha1 : applyFaceR r0 r1 r2 r3 0 1 (labelMask r0 l0) (labelMask r1 p.mid1)
      (labelMask r3 p.mid2) with
  | none => rw [ha1] at hrun; exact Bool.noConfusion hrun
  | some m2 =>
    rw [ha1] at hrun; dsimp only at hrun
    let p1 := threePathStepBot D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
      (by decide) (by decide : (∅ : Finset (Fin 3)) ⋖ {1}) (by decide) (by decide) l7 l0 p
    have he1 : labelMask r2 p1.mid1 = m2 :=
      applyFaceR_spec D hD hh ho (a := 0) (b := 1) _ _ _ _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        hs0.1 hs0.2 hs1.1 hs1.2 hs2.1 hs2.2 hs3.1 hs3.2 p.mid2 l0 ⟨p.mid1, p.step1, p.step2⟩ ha1
    rw [← he1] at hrun
    cases ha2 : applyFaceR r2 r3 r6 r7 0 2 (labelMask r2 p1.mid1) (labelMask r3 p.mid2)
        (labelMask r7 l7) with
    | none => rw [ha2] at hrun; exact Bool.noConfusion hrun
    | some m23 =>
      rw [ha2] at hrun; dsimp only at hrun
      let p2 := threePathStepTop D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
        (by decide) (by decide) (by decide : ({1} : Finset (Fin 3)) ⋖ {1, 2}) (by decide) l7 l0 p1
      have he2 : labelMask r6 p2.mid2 = m23 :=
        applyFaceR_spec D hD hh ho (a := 0) (b := 2) _ _ _ _ (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          hs2.1 hs2.2 hs3.1 hs3.2 hs6.1 hs6.2 hs7.1 hs7.2 l7 p1.mid1
          ⟨p1.mid2, p1.step2, p1.step3⟩ ha2
      rw [← he2] at hrun
      cases ha3 : applyFaceR r0 r2 r4 r6 1 2 (labelMask r0 l0) (labelMask r2 p1.mid1)
          (labelMask r6 p2.mid2) with
      | none => rw [ha3] at hrun; exact Bool.noConfusion hrun
      | some m4 =>
        rw [ha3] at hrun; dsimp only at hrun
        let p3 := threePathStepBot D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {1})
          (by decide) (by decide : (∅ : Finset (Fin 3)) ⋖ {2}) (by decide) (by decide) l7 l0 p2
        have he3 : labelMask r4 p3.mid1 = m4 :=
          applyFaceR_spec D hD hh ho (a := 1) (b := 2) _ _ _ _ (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
            hs0.1 hs0.2 hs2.1 hs2.2 hs4.1 hs4.2 hs6.1 hs6.2 p2.mid2 l0
            ⟨p2.mid1, p2.step1, p2.step2⟩ ha3
        rw [← he3] at hrun
        cases ha4 : applyFaceR r4 r6 r5 r7 1 0 (labelMask r4 p3.mid1) (labelMask r6 p2.mid2)
            (labelMask r7 l7) with
        | none => rw [ha4] at hrun; exact Bool.noConfusion hrun
        | some m13 =>
          rw [ha4] at hrun; dsimp only at hrun
          let p4 := threePathStepTop D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
            (by decide) (by decide) (by decide : ({2} : Finset (Fin 3)) ⋖ {0, 2}) (by decide)
            l7 l0 p3
          have he4 : labelMask r5 p4.mid2 = m13 :=
            applyFaceR_spec D hD hh ho (a := 1) (b := 0) _ _ _ _ (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              hs4.1 hs4.2 hs6.1 hs6.2 hs5.1 hs5.2 hs7.1 hs7.2 l7 p3.mid1
              ⟨p3.mid2, p3.step2, p3.step3⟩ ha4
          rw [← he4] at hrun
          cases ha5 : applyFaceR r0 r4 r1 r5 2 0 (labelMask r0 l0) (labelMask r4 p3.mid1)
              (labelMask r5 p4.mid2) with
          | none => rw [ha5] at hrun; exact Bool.noConfusion hrun
          | some m1' =>
            rw [ha5] at hrun; dsimp only at hrun
            let p5 := threePathStepBot D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {2})
              (by decide) (by decide : (∅ : Finset (Fin 3)) ⋖ {0}) (by decide) (by decide)
              l7 l0 p4
            have he5 : labelMask r1 p5.mid1 = m1' :=
              applyFaceR_spec D hD hh ho (a := 2) (b := 0) _ _ _ _ (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                hs0.1 hs0.2 hs4.1 hs4.2 hs1.1 hs1.2 hs5.1 hs5.2 p4.mid2 l0
                ⟨p4.mid1, p4.step1, p4.step2⟩ ha5
            rw [← he5] at hrun
            cases ha6 : applyFaceR r1 r5 r3 r7 2 1 (labelMask r1 p5.mid1) (labelMask r5 p4.mid2)
                (labelMask r7 l7) with
            | none => rw [ha6] at hrun; exact Bool.noConfusion hrun
            | some m12' =>
              rw [ha6] at hrun; dsimp only at hrun
              let p6 := threePathStepTop D hD (by decide : (∅ : Finset (Fin 3)) ⋖ {0})
                (by decide) (by decide) (by decide : ({0} : Finset (Fin 3)) ⋖ {0, 1}) (by decide)
                l7 l0 p5
              have he6 : labelMask r3 p6.mid2 = m12' :=
                applyFaceR_spec D hD hh ho (a := 2) (b := 1) _ _ _ _ (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  hs1.1 hs1.2 hs5.1 hs5.2 hs3.1 hs3.2 hs7.1 hs7.2 l7 p5.mid1
                  ⟨p5.mid2, p5.step2, p5.step3⟩ ha6
              simp only [Bool.and_eq_true, beq_iff_eq] at hrun
              have hm1_eq : labelMask r1 p6.mid1 = labelMask r1 p.mid1 := hrun.1
              have hm12_eq : labelMask r3 p6.mid2 = labelMask r3 p.mid2 :=
                he6.trans hrun.2
              have hinr1 : ∀ j, p6.mid1 (.inr j) = p.mid1 (.inr j) := fun j ↦
                (isKhovanovEdgeStep_inr D hD _ p6.step1 j).trans
                  (isKhovanovEdgeStep_inr D hD _ p.step1 j).symm
              have hinr2 : ∀ j, p6.mid2 (.inr j) = p.mid2 (.inr j) := fun j ↦
                ((isKhovanovEdgeStep_inr D hD _ p6.step2 j).trans (hinr1 j)).trans
                  (isKhovanovEdgeStep_inr D hD _ p.step2 j).symm
              apply PDCodeThreePath.ext
              · exact (labelMask_eq_iff hs1.2 hinr1).mp hm1_eq
              · exact (labelMask_eq_iff hs3.2 hinr2).mp hm12_eq


end PaperLib.KhovanovHomotopy
