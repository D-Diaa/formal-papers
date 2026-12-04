/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Homology.SpectralConvergence.FiltrationFiveTerm

import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Homological First-Quadrant Spectral Sequences and Five-Term Exactness

Convergence theory, finite-step stabilization, edge morphisms, and the low-degree five-term exact
sequence for first-quadrant homological spectral sequences `HomSpectralSeq C 2` (`d_r` of bidegree
`(-r, r - 1)`) in an arbitrary abelian category `C`, proved under standard Lean axioms on top of
`Algebra.SpectralConvergence.HomSpectralSeq`.

## Main definitions & results

* `IsFirstQuadrantHom`, `HomStabilizes`, `IsFirstQuadrantHom.homStabilizes`,
  `HomStabilizes.stabilizationPage`, `homEInfty`, `firstQuadrantHomPageXIsoEInfty`.
* `homGradedPiece`, `homGradedPieceπ`, `HomConvergesToFiltered`,
  `HomConvergesToFiltered.isZero_of_neg`.
* `homBasePageStep`, `homFiberPageStep`, `homEdgeBase`, `homEdgeFiber`,
  `isIso_homEdgeBase_zero`, `isIso_homEdgeFiber_zero`, `epi_homEdgeBase_one`,
  `exact_d_two_homFiberPageStep`, `exact_homBasePageStep_d_two`, `homLowDegree_fiveTerm_exact`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, Cambridge University Press, 2000,
  `doi:10.1017/cbo9780511626289`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956.

## Tags

homological spectral sequence, first-quadrant spectral sequence, five-term exact sequence
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject Algebra.SpectralConvergence

namespace PaperLib.Algebra.SpectralConvergence

universe u v

section HomSpectralHelpers

variable {C : Type*} [Category* C] [Abelian C]

private lemma exact_of_eq_hom {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃}
    {w : f ≫ g = 0} {w' : f' ≫ g' = 0} (hf : f = f') (hg : g = g')
    (h : (ShortComplex.mk f g w).Exact) : (ShortComplex.mk f' g' w').Exact := by
  subst hf; subst hg; exact h

private lemma exact_of_epi_precomp_hom {X₁ X₁' X₂ X₃ : C} (e : X₁' ⟶ X₁) [Epi e]
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (e ≫ f) g (by rw [Category.assoc, w, comp_zero])).Exact :=
  let φ : ShortComplex.mk (e ≫ f) g (by rw [Category.assoc, w, comp_zero]) ⟶
      ShortComplex.mk f g w := { τ₁ := e, τ₂ := 𝟙 X₂, τ₃ := 𝟙 X₃ }
  have : Epi φ.τ₁ := inferInstanceAs (Epi e)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 X₂))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 X₃))
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h

private lemma exact_of_comp_mono_hom {X₁ X₂ X₃ X₃' : C} (m : X₃ ⟶ X₃') [Mono m]
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f (g ≫ m) (by rw [← Category.assoc, w, zero_comp])).Exact :=
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f (g ≫ m) (by rw [reassoc_of% w, zero_comp]) :=
    { τ₁ := 𝟙 X₁, τ₂ := 𝟙 X₂, τ₃ := m }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 X₁))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 X₂))
  have : Mono φ.τ₃ := inferInstanceAs (Mono m)
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h

private noncomputable def isoOfEqTopHom {X : C} {P : Subobject X} (hP : P = ⊤) : (P : C) ≅ X :=
  have : IsIso P.arrow := (Subobject.isIso_arrow_iff_eq_top P).mpr hP
  asIso P.arrow

private lemma isZero_of_eq_bot_hom {X : C} {P : Subobject X} (hP : P = ⊥) : IsZero (P : C) :=
  hP ▸ IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero

omit [Abelian C] in
private lemma arrow_comp_isoOfEqTopHom_inv {X : C} {P Q : Subobject X} (hPQ : P ≤ Q)
    (hQ : Q = ⊤) : P.arrow ≫ (isoOfEqTopHom hQ).inv = Subobject.ofLE P Q hPQ := by
  rw [← cancel_mono Q.arrow, Category.assoc, Subobject.ofLE_arrow]; simp [isoOfEqTopHom]

private noncomputable def homologyIsoOfZeroDHom {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (h1 : K.d i j = 0) (h2 : K.d j k = 0) : K.homology j ≅ K.X j :=
  (K.isoHomologyπ i j hi h1).symm ≪≫ K.iCyclesIso j k hk h2

end HomSpectralHelpers

section HomConvergence

variable {C : Type*} [Category* C] [Abelian C]

/-- A homological spectral sequence `E` starting on page `2` (`d_r` of bidegree `(-r, r - 1)`)
is **first-quadrant** if `(E.page 2 le_rfl).X (p, q)` vanishes whenever `p < 0` or `q < 0`. -/
def IsFirstQuadrantHom (E : HomSpectralSeq C 2) : Prop :=
  ∀ p q : ℤ, p < 0 ∨ q < 0 → Limits.IsZero ((E.page 2 le_rfl).X (p, q))

lemma IsFirstQuadrantHom.isZero_page_X {E : HomSpectralSeq C 2} (hE : IsFirstQuadrantHom E)
    {r : ℤ} (hr : 2 ≤ r) {p q : ℤ} (hpq : p < 0 ∨ q < 0) :
    Limits.IsZero ((E.page r hr).X (p, q)) :=
  E.isZero_page_X_of_le le_rfl (hE p q hpq) r hr

/-- A homological spectral sequence `E` **stabilizes** if at every bidegree `pq : ℤ × ℤ` there
exists a threshold page `R ≥ 2` on which every neighbor joined to `pq` by a differential of any
later page `s ≥ R` vanishes. -/
def HomStabilizes (E : HomSpectralSeq C 2) : Prop :=
  ∀ pq : ℤ × ℤ, ∃ (R : ℤ) (hR : 2 ≤ R), ∀ s : ℤ, R ≤ s → ∀ pq' : ℤ × ℤ,
    ((ComplexShape.up' (⟨-s, s - 1⟩ : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' (⟨-s, s - 1⟩ : ℤ × ℤ)).Rel pq' pq) →
    Limits.IsZero ((E.page R hR).X pq')

lemma IsFirstQuadrantHom.isZero_neighbor_of_bound {E : HomSpectralSeq C 2}
    (hE : IsFirstQuadrantHom E) (pq : ℤ × ℤ) (s : ℤ)
    (hs : max 2 (max (pq.1 + 1) (pq.2 + 2)) ≤ s) (pq' : ℤ × ℤ)
    (hrel : (ComplexShape.up' (⟨-s, s - 1⟩ : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' (⟨-s, s - 1⟩ : ℤ × ℤ)).Rel pq' pq) :
    Limits.IsZero ((E.page (max 2 (max (pq.1 + 1) (pq.2 + 2))) (le_max_left _ _)).X pq') := by
  refine hE.isZero_page_X (le_max_left _ _) ?_
  rcases hrel with hrel | hrel
  · have h1 : pq.1 + (-s) = pq'.1 := congrArg Prod.fst hrel
    exact Or.inl (by lia)
  · have h2 : pq'.2 + (s - 1) = pq.2 := congrArg Prod.snd hrel
    exact Or.inr (by lia)

/-- Every first-quadrant homological spectral sequence stabilizes at every bidegree `pq`, with
explicit stabilization threshold `R = max 2 (max (pq.1 + 1) (pq.2 + 2))`. -/
theorem IsFirstQuadrantHom.homStabilizes {E : HomSpectralSeq C 2}
    (hE : IsFirstQuadrantHom E) : HomStabilizes E :=
  fun pq ↦ ⟨max 2 (max (pq.1 + 1) (pq.2 + 2)), le_max_left _ _, hE.isZero_neighbor_of_bound pq⟩

/-- A chosen stabilization page `R ≥ 2` at bidegree `pq`. -/
noncomputable def HomStabilizes.stabilizationPage {E : HomSpectralSeq C 2}
    (h : HomStabilizes E) (pq : ℤ × ℤ) : ℤ := (h pq).choose

lemma HomStabilizes.le_stabilizationPage {E : HomSpectralSeq C 2}
    (h : HomStabilizes E) (pq : ℤ × ℤ) : 2 ≤ h.stabilizationPage pq :=
  (h pq).choose_spec.choose

lemma HomStabilizes.isZero_neighbor {E : HomSpectralSeq C 2}
    (h : HomStabilizes E) (pq : ℤ × ℤ) (s : ℤ) (hs : h.stabilizationPage pq ≤ s)
    (pq' : ℤ × ℤ)
    (hrel : (ComplexShape.up' (⟨-s, s - 1⟩ : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' (⟨-s, s - 1⟩ : ℤ × ℤ)).Rel pq' pq) :
    Limits.IsZero ((E.page (h.stabilizationPage pq) (h.le_stabilizationPage pq)).X pq') :=
  (h pq).choose_spec.choose_spec s hs pq' hrel

/-- Stabilization isomorphism from page `r ≥ h.stabilizationPage pq` to the stabilization page. -/
noncomputable def HomStabilizes.pageXIsoOfLE {E : HomSpectralSeq C 2}
    (h : HomStabilizes E) (pq : ℤ × ℤ) (r : ℤ) (hr : h.stabilizationPage pq ≤ r) :
    (E.page r ((h.le_stabilizationPage pq).trans hr)).X pq ≅
      (E.page (h.stabilizationPage pq) (h.le_stabilizationPage pq)).X pq :=
  E.pageXIsoOfLEOfIsZero (h.le_stabilizationPage pq) (h.isZero_neighbor pq) r hr

/-- Limit object `E^∞_{p,q}` of a stabilizing homological spectral sequence. -/
noncomputable def homEInfty {E : HomSpectralSeq C 2} (h : HomStabilizes E) (p q : ℤ) : C :=
  (E.page (h.stabilizationPage (p, q)) (h.le_stabilizationPage (p, q))).X (p, q)

/-- Identification of `(E.page r hr).X (p, q)` with `homEInfty h p q` for `r ≥ R`. -/
noncomputable def homEInftyIsoOfLE {E : HomSpectralSeq C 2}
    (h : HomStabilizes E) (p q r : ℤ) (hr : h.stabilizationPage (p, q) ≤ r) :
    (E.page r ((h.le_stabilizationPage (p, q)).trans hr)).X (p, q) ≅ homEInfty h p q :=
  h.pageXIsoOfLE (p, q) r hr

/-- Identification `homEInfty h₁ p q ≅ homEInfty h₂ p q` between two stabilization proofs. -/
noncomputable def homEInftyIsoOfStabilizes {E : HomSpectralSeq C 2}
    (h₁ h₂ : HomStabilizes E) (p q : ℤ) : homEInfty h₁ p q ≅ homEInfty h₂ p q :=
  let R := max (h₁.stabilizationPage (p, q)) (h₂.stabilizationPage (p, q))
  (homEInftyIsoOfLE h₁ p q R (le_max_left _ _)).symm ≪≫
    homEInftyIsoOfLE h₂ p q R (le_max_right _ _)

/-- Explicit stabilization isomorphism `(E.page r _).X (p, q) ≅ E^∞_{p,q}` for first-quadrant
homological spectral sequences once `r ≥ max 2 (max (p + 1) (q + 2))`. -/
noncomputable def firstQuadrantHomPageXIsoEInfty {E : HomSpectralSeq C 2}
    (hE : IsFirstQuadrantHom E) (p q r : ℤ) (hr : max 2 (max (p + 1) (q + 2)) ≤ r) :
    (E.page r ((le_max_left _ _).trans hr)).X (p, q) ≅
      homEInfty hE.homStabilizes p q :=
  let R₁ := hE.homStabilizes.stabilizationPage (p, q)
  let R := max r R₁
  E.pageXIsoOfLEOfIsZero (le_max_left _ _) (hE.isZero_neighbor_of_bound (p, q)) r hr ≪≫
    (E.pageXIsoOfLEOfIsZero (le_max_left _ _) (hE.isZero_neighbor_of_bound (p, q)) R
      (hr.trans (le_max_left r R₁))).symm ≪≫
    homEInftyIsoOfLE hE.homStabilizes p q R (le_max_right r R₁)

/-- Associated graded piece `gr_p H_n = F_p H_n / F_{p-1} H_n` of an increasing filtration
`F : ℤ → ∀ n : ℤ, Subobject (H n)`. -/
noncomputable def homGradedPiece {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Monotone (F · n)) (p n : ℤ) : C :=
  Limits.cokernel (Subobject.ofLE (F (p - 1) n) (F p n) (hF n (by lia)))

/-- Canonical projection `F_p H_n ⟶ gr_p H_n`. -/
noncomputable def homGradedPieceπ {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Monotone (F · n)) (p n : ℤ) : (F p n : C) ⟶ homGradedPiece F hF p n :=
  cokernel.π (Subobject.ofLE (F (p - 1) n) (F p n) (hF n (by lia)))

instance epi_homGradedPieceπ {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Monotone (F · n)) (p n : ℤ) : Epi (homGradedPieceπ F hF p n) :=
  inferInstanceAs (Epi (cokernel.π _))

@[reassoc (attr := simp)]
lemma ofLE_comp_homGradedPieceπ {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Monotone (F · n)) (p n : ℤ) :
    Subobject.ofLE (F (p - 1) n) (F p n) (hF n (by lia)) ≫ homGradedPieceπ F hF p n = 0 :=
  cokernel.condition _

/-- Convergence `E^r_{p,q} ⇒ H_{p+q}` of a homological spectral sequence `E` to a graded
object `H : ℤ → C` equipped with a bounded increasing filtration `F p n : Subobject (H n)`. -/
structure HomConvergesToFiltered (E : HomSpectralSeq C 2)
    (H : ℤ → C) (F : ℤ → ∀ n : ℤ, Subobject (H n)) where
  /-- The spectral sequence stabilizes at every bidegree. -/
  stabilizes : HomStabilizes E
  /-- The filtration on each `H n` is increasing (`p ≤ p' → F p n ≤ F p' n`). -/
  monotone : ∀ n : ℤ, Monotone (F · n)
  /-- In each degree `n`, the filtration is exhaustive (`F b n = ⊤`) and Hausdorff (`F a n = ⊥`). -/
  bounded : ∀ n : ℤ, ∃ a b : ℤ, F a n = ⊥ ∧ F b n = ⊤
  /-- Identification of the `p`-th graded piece of `H_{p+q}` with `E^∞_{p,q}`. -/
  gradedIso (p q : ℤ) : homGradedPiece F monotone p (p + q) ≅ homEInfty stabilizes p q

/-- When `F_{p-1} H_n = ⊥`, `homGradedPieceπ` identifies `gr_p H_n` with `F_p H_n`. -/
noncomputable def homGradedPieceIsoOfEqBot {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Monotone (F · n)) (p n : ℤ) (hbot : F (p - 1) n = ⊥) :
    homGradedPiece F hF p n ≅ (F p n : C) :=
  have : IsIso (homGradedPieceπ F hF p n) :=
    cokernel.π_of_zero ((isZero_of_eq_bot_hom hbot).eq_of_src _ _)
  (asIso (homGradedPieceπ F hF p n)).symm

@[reassoc (attr := simp)]
lemma homGradedPieceIsoOfEqBot_π_hom {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Monotone (F · n)) (p n : ℤ) (hbot : F (p - 1) n = ⊥) :
    homGradedPieceπ F hF p n ≫ (homGradedPieceIsoOfEqBot F hF p n hbot).hom = 𝟙 (F p n : C) := by
  have : IsIso (homGradedPieceπ F hF p n) :=
    cokernel.π_of_zero ((isZero_of_eq_bot_hom hbot).eq_of_src _ _)
  dsimp [homGradedPieceIsoOfEqBot]
  exact IsIso.hom_inv_id (homGradedPieceπ F hF p n)

private lemma hom_filtration_eq_of_isZero_eInfty {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (p n : ℤ) (hz : IsZero (homEInfty hconv.stabilizes p (n - p))) : F (p - 1) n = F p n := by
  have hgr : IsZero (homGradedPiece F hconv.monotone p n) := by
    have e := hconv.gradedIso p (n - p)
    rw [show p + (n - p) = n by lia] at e
    exact IsZero.of_iso hz e
  have : Epi (Subobject.ofLE (F (p - 1) n) (F p n) (hconv.monotone n (by lia))) :=
    Preadditive.epi_of_isZero_cokernel _ hgr
  have : IsIso (Subobject.ofLE (F (p - 1) n) (F p n) (hconv.monotone n (by lia))) :=
    isIso_of_mono_of_epi _
  exact le_antisymm (hconv.monotone n (by lia))
    (Subobject.le_of_comm (inv (Subobject.ofLE (F (p - 1) n) (F p n) (hconv.monotone n (by lia))))
      (by simp))

lemma HomConvergesToFiltered.filtration_eq_bot_of_isZero_le {E : HomSpectralSeq C 2}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (n p : ℤ) (hz : ∀ p' : ℤ, p' ≤ p → IsZero (homEInfty hconv.stabilizes p' (n - p'))) :
    F p n = ⊥ := by
  obtain ⟨a, _, ha, _⟩ := hconv.bounded n
  by_cases hap : p ≤ a
  · exact le_antisymm (hap |> hconv.monotone n |>.trans_eq ha) bot_le
  · refine (Int.leInduction (motive := fun q _ ↦ q ≤ p → F q n = ⊥)
      (fun _ ↦ ha) (fun q _ ih hq ↦ ?_) p (by lia)) le_rfl
    have hstep := hom_filtration_eq_of_isZero_eInfty hconv (q + 1) n (hz (q + 1) (by lia))
    rw [show q + 1 - 1 = q by lia] at hstep
    exact hstep.symm.trans (ih (by lia))

lemma HomConvergesToFiltered.filtration_eq_top_of_isZero_gt {E : HomSpectralSeq C 2}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (n p : ℤ) (hz : ∀ p' : ℤ, p < p' → IsZero (homEInfty hconv.stabilizes p' (n - p'))) :
    F p n = ⊤ := by
  obtain ⟨_, b, _, hb⟩ := hconv.bounded n
  by_cases hpb : b ≤ p
  · exact le_antisymm le_top (hb.symm.trans_le (hconv.monotone n hpb))
  · refine (Int.leInductionDown (motive := fun k _ ↦ p ≤ k → F k n = ⊤) (fun _ ↦ hb)
      (fun k _ ih hk ↦ ?_) p (by lia)) le_rfl
    exact (hom_filtration_eq_of_isZero_eInfty hconv k n (hz k (by lia))).trans (ih (by lia))

lemma HomConvergesToFiltered.filtration_neg_one_eq_bot {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) (n : ℤ) : F (-1) n = ⊥ :=
  hconv.filtration_eq_bot_of_isZero_le n (-1) fun p' hp' ↦
    E.isZero_page_X_of_le le_rfl (hFQ p' (n - p') (Or.inl (by lia))) _
      (hconv.stabilizes.le_stabilizationPage _)

lemma HomConvergesToFiltered.filtration_top_eq_top {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) (n : ℤ) : F n n = ⊤ :=
  hconv.filtration_eq_top_of_isZero_gt n n fun p' hp' ↦
    E.isZero_page_X_of_le le_rfl (hFQ p' (n - p') (Or.inr (by lia))) _
      (hconv.stabilizes.le_stabilizationPage _)

/-- **Negative-degree vanishing from first-quadrant convergence**: if `E` is first-quadrant and
converges to `H`, then `H n` is a zero object for every `n < 0`. -/
theorem HomConvergesToFiltered.isZero_of_neg {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) {n : ℤ} (hn : n < 0) : Limits.IsZero (H n) := by
  have hbot : F (-1) n = ⊥ := hconv.filtration_neg_one_eq_bot hFQ n
  have htop : F (-1) n = ⊤ := hconv.filtration_eq_top_of_isZero_gt n (-1) fun p' hp' ↦
    E.isZero_page_X_of_le le_rfl (hFQ p' (n - p') (Or.inr (by lia))) _
      (hconv.stabilizes.le_stabilizationPage _)
  exact IsZero.of_iso (isZero_of_eq_bot_hom hbot) (isoOfEqTopHom htop).symm

/-- In a converging first-quadrant homological spectral sequence,
`(E.page r _).X (p, q) ≅ E^∞_{p, q}` once `r ≥ max 2 (max (p + 1) (q + 2))`. -/
noncomputable def HomConvergesToFiltered.pageXIsoEInftyOfFirstQuadrant {E : HomSpectralSeq C 2}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) (p q r : ℤ) (hr : max 2 (max (p + 1) (q + 2)) ≤ r) :
    (E.page r ((le_max_left _ _).trans hr)).X (p, q) ≅ homEInfty hconv.stabilizes p q :=
  firstQuadrantHomPageXIsoEInfty hFQ p q r hr ≪≫
    homEInftyIsoOfStabilizes hFQ.homStabilizes hconv.stabilizes p q

private lemma arrow_comp_isoOfEqTopHom_inv_homGradedPieceπ {H : ℤ → C}
    (F : ℤ → ∀ n : ℤ, Subobject (H n)) (hF : ∀ n : ℤ, Monotone (F · n)) {p n : ℤ}
    (htop : F p n = ⊤) :
    (F (p - 1) n).arrow ≫ (isoOfEqTopHom htop).inv ≫ homGradedPieceπ F hF p n = 0 := by
  rw [← Category.assoc, arrow_comp_isoOfEqTopHom_inv (hF n (by lia)) htop,
    ofLE_comp_homGradedPieceπ]

private lemma exact_hom_subobject_quot_of_eq_top {H : ℤ → C}
    (F : ℤ → ∀ n : ℤ, Subobject (H n)) (hF : ∀ n : ℤ, Monotone (F · n)) {p n : ℤ}
    (htop : F p n = ⊤) :
    (ShortComplex.mk (F (p - 1) n).arrow
      ((isoOfEqTopHom htop).inv ≫ homGradedPieceπ F hF p n)
      (arrow_comp_isoOfEqTopHom_inv_homGradedPieceπ F hF htop)).Exact := by
  let e : ShortComplex.mk (F (p - 1) n).arrow
        ((isoOfEqTopHom htop).inv ≫ homGradedPieceπ F hF p n)
        (arrow_comp_isoOfEqTopHom_inv_homGradedPieceπ F hF htop) ≅
      ShortComplex.mk (Subobject.ofLE (F (p - 1) n) (F p n) (hF n (by lia)))
        (homGradedPieceπ F hF p n) (ofLE_comp_homGradedPieceπ F hF p n) :=
    ShortComplex.isoMk (Iso.refl _) (isoOfEqTopHom htop).symm (Iso.refl _)
      (by simpa using (arrow_comp_isoOfEqTopHom_inv (hF n (by lia)) htop).symm)
      (by simp)
  exact (ShortComplex.exact_iff_of_iso e).mpr (ShortComplex.exact_cokernel _)

end HomConvergence

section HomEdgeAndFiveTerm

variable {C : Type*} [Category* C] [Abelian C]

lemma IsFirstQuadrantHom.page_d_to_base_eq_zero {E : HomSpectralSeq C 2}
    (hFQ : IsFirstQuadrantHom E) (p r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    (E.page r hr).d pq (p, 0) = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq (p, 0)
  · have h2 : pq.2 + (r - 1) = 0 := congrArg Prod.snd hrel
    exact E.page_d_eq_zero_of_le le_rfl (Or.inl (hFQ pq.1 pq.2 (Or.inr (by lia)))) r hr
  · exact (E.page r hr).shape pq (p, 0) hrel

lemma IsFirstQuadrantHom.page_d_from_fiber_eq_zero {E : HomSpectralSeq C 2}
    (hFQ : IsFirstQuadrantHom E) (q r : ℤ) (hr : 2 ≤ r) (pq' : ℤ × ℤ) :
    (E.page r hr).d (0, q) pq' = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel (0, q) pq'
  · have h1 : (0 : ℤ) + (-r) = pq'.1 := congrArg Prod.fst hrel
    exact E.page_d_eq_zero_of_le le_rfl (Or.inr (hFQ pq'.1 pq'.2 (Or.inl (by lia)))) r hr
  · exact (E.page r hr).shape (0, q) pq' hrel

/-- One-step inclusion map `E^{r+1}_{p, 0} ⟶ E^r_{p, 0}` on the horizontal axis (`r ≥ 2`). -/
noncomputable def homBasePageStep {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (p r : ℤ) (hr : 2 ≤ r) : (E.page (r + 1) (by lia)).X (p, 0) ⟶ (E.page r hr).X (p, 0) :=
  (E.iso r (r + 1) (p, 0) rfl hr).inv ≫
    ((E.page r hr).isoHomologyπ (p + r, 1 - r) (p, 0)
      ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev_eq' (Prod.ext (by dsimp; lia) (by dsimp; lia)))
      (hFQ.page_d_to_base_eq_zero p r hr _)).inv ≫ (E.page r hr).iCycles (p, 0)

instance mono_homBasePageStep {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (p r : ℤ) (hr : 2 ≤ r) : Mono (homBasePageStep hFQ p r hr) := by
  dsimp [homBasePageStep]; infer_instance

/-- One-step quotient map `E^r_{0, q} ⟶ E^{r+1}_{0, q}` on the vertical axis (`r ≥ 2`). -/
noncomputable def homFiberPageStep {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (q r : ℤ) (hr : 2 ≤ r) : (E.page r hr).X (0, q) ⟶ (E.page (r + 1) (by lia)).X (0, q) :=
  (E.page r hr).pOpcycles (0, q) ≫
    ((E.page r hr).isoHomologyι (0, q) ((0, q) + (-r, r - 1))
      ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next_eq' rfl)
      (hFQ.page_d_from_fiber_eq_zero q r hr _)).inv ≫
    (E.iso r (r + 1) (0, q) rfl hr).hom

instance epi_homFiberPageStep {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (q r : ℤ) (hr : 2 ≤ r) : Epi (homFiberPageStep hFQ q r hr) := by
  dsimp [homFiberPageStep]; infer_instance

private lemma isIso_homBasePageStep_of_gt {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (p r : ℤ) (hr : 2 ≤ r) (hpr : p < r) : IsIso (homBasePageStep hFQ p r hr) := by
  have hd : (E.page r hr).d (p, 0) ((p, 0) + (-r, r - 1)) = 0 := by
    rw [show ((p, 0) + (-r, r - 1) : ℤ × ℤ) = (p - r, r - 1) from
      Prod.ext (by dsimp; lia) (by dsimp; lia)]
    exact E.page_d_eq_zero_of_le le_rfl (Or.inr (hFQ (p - r) (r - 1) (Or.inl (by lia)))) r hr
  have : IsIso ((E.page r hr).iCycles (p, 0)) :=
    (E.page r hr).isIso_iCycles (p, 0) ((p, 0) + (-r, r - 1))
      ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next_eq' rfl) hd
  dsimp [homBasePageStep]; infer_instance

/-- Iterated inclusion map `E^{2+k}_{p, 0} ⟶ E^2_{p, 0}` on the horizontal axis. -/
noncomputable def homBasePageStepIter {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (p : ℤ) : (k : ℕ) → (E.page (2 + k) (by lia)).X (p, 0) ⟶ (E.page 2 le_rfl).X (p, 0)
  | 0 => (E.pageXIsoOfEq (p, 0) (2 + (0 : ℕ)) 2 (by lia)).hom
  | k + 1 => (E.pageXIsoOfEq (p, 0) (2 + ((k + 1 : ℕ) : ℤ)) (2 + k + 1) (by push_cast; lia)).hom ≫
      homBasePageStep hFQ p (2 + k) (by lia) ≫ homBasePageStepIter hFQ p k

instance mono_homBasePageStepIter {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (p : ℤ) : ∀ k : ℕ, Mono (homBasePageStepIter hFQ p k)
  | 0 => by dsimp [homBasePageStepIter]; infer_instance
  | k + 1 => by
    have := mono_homBasePageStepIter hFQ p k
    dsimp [homBasePageStepIter]; infer_instance

/-- Iterated quotient map `E^2_{0, q} ⟶ E^{2+k}_{0, q}` on the vertical axis. -/
noncomputable def homFiberPageStepIter {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (q : ℤ) : (k : ℕ) → (E.page 2 le_rfl).X (0, q) ⟶ (E.page (2 + k) (by lia)).X (0, q)
  | 0 => (E.pageXIsoOfEq (0, q) 2 (2 + (0 : ℕ)) (by lia)).hom
  | k + 1 => homFiberPageStepIter hFQ q k ≫ homFiberPageStep hFQ q (2 + k) (by lia) ≫
      (E.pageXIsoOfEq (0, q) (2 + k + 1) (2 + ((k + 1 : ℕ) : ℤ)) (by push_cast; lia)).hom

instance epi_homFiberPageStepIter {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E)
    (q : ℤ) : ∀ k : ℕ, Epi (homFiberPageStepIter hFQ q k)
  | 0 => by dsimp [homFiberPageStepIter]; infer_instance
  | k + 1 => by
    have := epi_homFiberPageStepIter hFQ q k
    dsimp [homFiberPageStepIter]; infer_instance

/-- Horizontal edge morphism `H_n ⟶ E^2_{n, 0}` (`n : ℕ`) of a converging first-quadrant
homological spectral sequence. -/
noncomputable def homEdgeBase {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) (n : ℕ) : H n ⟶ (E.page 2 le_rfl).X (n, 0) :=
  (isoOfEqTopHom (hconv.filtration_top_eq_top hFQ n)).inv ≫
    homGradedPieceπ F hconv.monotone n n ≫
    eqToHom (by rw [add_zero]) ≫
    (hconv.gradedIso n 0).hom ≫
    (hconv.pageXIsoEInftyOfFirstQuadrant hFQ n 0 (2 + n) (by lia)).inv ≫
    homBasePageStepIter hFQ n n

/-- Vertical edge morphism `E^2_{0, n} ⟶ H_n` (`n : ℕ`) of a converging first-quadrant
homological spectral sequence. -/
noncomputable def homEdgeFiber {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) (n : ℕ) : (E.page 2 le_rfl).X (0, n) ⟶ H n :=
  homFiberPageStepIter hFQ n n ≫
    (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 0 n (2 + n) (by lia)).hom ≫
    (hconv.gradedIso 0 n).inv ≫
    eqToHom (by rw [zero_add]) ≫
    (homGradedPieceIsoOfEqBot F hconv.monotone 0 n (hconv.filtration_neg_one_eq_bot hFQ n)).hom ≫
    (F 0 n).arrow

/-- In degree `0`, `homEdgeBase hconv hFQ 0 : H 0 ⟶ E^2_{0, 0}` is an isomorphism. -/
instance isIso_homEdgeBase_zero {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) : IsIso (homEdgeBase hconv hFQ 0) := by
  dsimp [homEdgeBase, homBasePageStepIter]
  have : IsIso (homGradedPieceπ F hconv.monotone 0 0) :=
    cokernel.π_of_zero
      ((isZero_of_eq_bot_hom (hconv.filtration_neg_one_eq_bot hFQ 0)).eq_of_src _ _)
  infer_instance

/-- In degree `0`, `homEdgeFiber hconv hFQ 0 : E^2_{0, 0} ⟶ H 0` is an isomorphism. -/
instance isIso_homEdgeFiber_zero {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) : IsIso (homEdgeFiber hconv hFQ 0) := by
  dsimp [homEdgeFiber, homFiberPageStepIter]
  have : IsIso (F 0 0).arrow :=
    (Subobject.isIso_arrow_iff_eq_top (F 0 0)).mpr (hconv.filtration_top_eq_top hFQ 0)
  infer_instance

/-- In degree `1`, the horizontal edge map `H 1 ⟶ E^2_{1, 0}` is an epimorphism. -/
instance epi_homEdgeBase_one {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) : Epi (homEdgeBase hconv hFQ 1) := by
  have : IsIso (homBasePageStep hFQ 1 2 le_rfl) :=
    isIso_homBasePageStep_of_gt hFQ 1 2 le_rfl (by lia)
  dsimp [homEdgeBase, homBasePageStepIter]; infer_instance

@[reassoc (attr := simp)]
lemma d_two_comp_homFiberPageStep {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E) (q : ℤ) :
    (E.page 2 le_rfl).d (2, q - 1) (0, q) ≫ homFiberPageStep hFQ q 2 le_rfl = 0 := by
  dsimp [homFiberPageStep]
  rw [(E.page 2 le_rfl).d_pOpcycles_assoc, zero_comp]

@[reassoc (attr := simp)]
lemma homBasePageStep_comp_d_two {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E) (p : ℤ) :
    homBasePageStep hFQ p 2 le_rfl ≫ (E.page 2 le_rfl).d (p, 0) (p - 2, 1) = 0 := by
  dsimp [homBasePageStep]
  simp only [Category.assoc, (E.page 2 le_rfl).iCycles_d, comp_zero]

/-- Exactness of `E^2_{2, q - 1} ⟶[d_2] E^2_{0, q} ⟶ E^3_{0, q} ⟶ 0` at `E^2_{0, q}`. -/
theorem exact_d_two_homFiberPageStep {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E) (q : ℤ) :
    (ShortComplex.mk ((E.page 2 le_rfl).d (2, q - 1) (0, q)) (homFiberPageStep hFQ q 2 le_rfl)
      (d_two_comp_homFiberPageStep hFQ q)).Exact := by
  let e : (E.page 2 le_rfl).opcycles (0, q) ≅ (E.page 3 (by lia)).X (0, q) :=
    ((E.page 2 le_rfl).isoHomologyι (0, q) ((0, q) + (-2, 2 - 1))
      ((ComplexShape.up' (⟨-2, 2 - 1⟩ : ℤ × ℤ)).next_eq' rfl)
      (hFQ.page_d_from_fiber_eq_zero q 2 le_rfl _)).symm ≪≫ E.iso 2 3 (0, q) rfl le_rfl
  exact ShortComplex.exact_of_g_is_cokernel _ (IsColimit.ofIsoColimit
    ((E.page 2 le_rfl).opcyclesIsCokernel (2, q - 1) (0, q)
      ((ComplexShape.up' (⟨-2, 2 - 1⟩ : ℤ × ℤ)).prev_eq' (Prod.ext rfl (by dsimp; lia))))
    (Cofork.ext e (by simp [e, homFiberPageStep])))

/-- Exactness of `0 ⟶ E^3_{p, 0} ⟶ E^2_{p, 0} ⟶[d_2] E^2_{p - 2, 1}` at `E^2_{p, 0}`. -/
theorem exact_homBasePageStep_d_two {E : HomSpectralSeq C 2} (hFQ : IsFirstQuadrantHom E) (p : ℤ) :
    (ShortComplex.mk (homBasePageStep hFQ p 2 le_rfl) ((E.page 2 le_rfl).d (p, 0) (p - 2, 1))
      (homBasePageStep_comp_d_two hFQ p)).Exact := by
  let e : (E.page 3 (by lia)).X (p, 0) ≅ (E.page 2 le_rfl).cycles (p, 0) :=
    (E.iso 2 3 (p, 0) rfl le_rfl).symm ≪≫
      ((E.page 2 le_rfl).isoHomologyπ (p + 2, 1 - 2) (p, 0)
        ((ComplexShape.up' (⟨-2, 2 - 1⟩ : ℤ × ℤ)).prev_eq' (Prod.ext (by dsimp; lia) rfl))
        (hFQ.page_d_to_base_eq_zero p 2 le_rfl _)).symm
  exact ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit ((E.page 2 le_rfl).cyclesIsKernel
    (p, 0) (p - 2, 1) ((ComplexShape.up' (⟨-2, 2 - 1⟩ : ℤ × ℤ)).next_eq'
      (Prod.ext (by dsimp; lia) rfl))) (Fork.ext e.symm (by simp [e, homBasePageStep])))

/-- **Homological low-degree five-term exact sequence**:
`H_2 ⟶ E^2_{2, 0} ⟶[d_2] E^2_{0, 1} ⟶ H_1 ⟶ E^2_{1, 0} ⟶ 0`
proved directly from any first-quadrant homological spectral sequence `E` converging to `H`. -/
theorem homLowDegree_fiveTerm_exact {E : HomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : HomConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrantHom E) :
    (∃ w₁ : homEdgeBase hconv hFQ 2 ≫ (E.page 2 le_rfl).d (2, 0) (0, 1) = 0,
      (ShortComplex.mk (homEdgeBase hconv hFQ 2) ((E.page 2 le_rfl).d (2, 0) (0, 1)) w₁).Exact) ∧
    (∃ w₂ : (E.page 2 le_rfl).d (2, 0) (0, 1) ≫ homEdgeFiber hconv hFQ 1 = 0,
      (ShortComplex.mk ((E.page 2 le_rfl).d (2, 0) (0, 1))
        (homEdgeFiber hconv hFQ 1) w₂).Exact) ∧
    (∃ w₃ : homEdgeFiber hconv hFQ 1 ≫ homEdgeBase hconv hFQ 1 = 0,
      (ShortComplex.mk (homEdgeFiber hconv hFQ 1) (homEdgeBase hconv hFQ 1) w₃).Exact) ∧
    Epi (homEdgeBase hconv hFQ 1) := by
  have : IsIso (homBasePageStep hFQ 2 3 (by lia)) :=
    isIso_homBasePageStep_of_gt hFQ 2 3 (by lia) (by lia)
  let p2 : H 2 ⟶ (E.page 3 (by lia)).X (2, 0) :=
    (isoOfEqTopHom (hconv.filtration_top_eq_top hFQ 2)).inv ≫
      homGradedPieceπ F hconv.monotone 2 2 ≫
      eqToHom (by rw [add_zero]) ≫ (hconv.gradedIso 2 0).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 2 0 (2 + (2 : ℕ)) (by lia)).inv ≫
      (E.pageXIsoOfEq (2, 0) (2 + (2 : ℕ)) (3 + 1) (by lia)).hom ≫
      homBasePageStep hFQ 2 3 (by lia)
  have : Epi p2 := by dsimp [p2]; infer_instance
  have hbase2_eq : p2 ≫ homBasePageStep hFQ 2 2 le_rfl = homEdgeBase hconv hFQ 2 := by
    dsimp [homEdgeBase, homBasePageStepIter, p2]
    simp only [Category.assoc]
    change _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ homBasePageStep hFQ 2 3 _ ≫
      𝟙 _ ≫ homBasePageStep hFQ 2 2 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  have hw1 : homEdgeBase hconv hFQ 2 ≫ (E.page 2 le_rfl).d (2, 0) (0, 1) = 0 := by
    have h0 := homBasePageStep_comp_d_two hFQ 2
    change homBasePageStep hFQ 2 2 le_rfl ≫ (E.page 2 le_rfl).d (2, 0) (0, 1) = 0 at h0
    rw [← hbase2_eq, Category.assoc, h0, comp_zero]
  have hex1 :
      (ShortComplex.mk (homEdgeBase hconv hFQ 2) ((E.page 2 le_rfl).d (2, 0) (0, 1)) hw1).Exact :=
    exact_of_eq_hom hbase2_eq rfl (exact_of_epi_precomp_hom p2 (exact_homBasePageStep_d_two hFQ 2))
  let m1 : (E.page 3 (by lia)).X (0, 1) ⟶ H 1 :=
    (E.pageXIsoOfEq (0, 1) 3 (2 + (1 : ℕ)) (by lia)).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 0 1 (2 + (1 : ℕ)) (by lia)).hom ≫
      (hconv.gradedIso 0 1).inv ≫ eqToHom (by rw [zero_add]) ≫
      (homGradedPieceIsoOfEqBot F hconv.monotone 0 1
        (hconv.filtration_neg_one_eq_bot hFQ 1)).hom ≫
      (F 0 1).arrow
  have : Mono m1 := by dsimp [m1]; infer_instance
  have hfiber1_eq : homFiberPageStep hFQ 1 2 le_rfl ≫ m1 = homEdgeFiber hconv hFQ 1 := by
    dsimp [homEdgeFiber, homFiberPageStepIter, m1]
    simp only [Category.assoc]
    change _ = 𝟙 _ ≫ homFiberPageStep hFQ 1 2 _ ≫ _
    simp only [Category.id_comp]
  have hw2 : (E.page 2 le_rfl).d (2, 0) (0, 1) ≫ homEdgeFiber hconv hFQ 1 = 0 := by
    have h0 := d_two_comp_homFiberPageStep hFQ 1
    change (E.page 2 le_rfl).d (2, 0) (0, 1) ≫ homFiberPageStep hFQ 1 2 le_rfl = 0 at h0
    rw [← hfiber1_eq, ← Category.assoc, h0, zero_comp]
  have hex2 :
      (ShortComplex.mk ((E.page 2 le_rfl).d (2, 0) (0, 1)) (homEdgeFiber hconv hFQ 1) hw2).Exact :=
    exact_of_eq_hom rfl hfiber1_eq
      (exact_of_comp_mono_hom m1 (exact_d_two_homFiberPageStep hFQ 1))
  let e0 : (E.page 2 le_rfl).X (0, 1) ⟶ (F 0 1 : C) :=
    homFiberPageStepIter hFQ 1 1 ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 0 1 (2 + (1 : ℕ)) (by lia)).hom ≫
      (hconv.gradedIso 0 1).inv ≫ eqToHom (by rw [zero_add]) ≫
      (homGradedPieceIsoOfEqBot F hconv.monotone 0 1 (hconv.filtration_neg_one_eq_bot hFQ 1)).hom
  have : Epi e0 := by dsimp [e0]; infer_instance
  let m10 : homGradedPiece F hconv.monotone 1 1 ⟶ (E.page 2 le_rfl).X (1, 0) :=
    eqToHom (by rw [add_zero]) ≫ (hconv.gradedIso 1 0).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 1 0 (2 + (1 : ℕ)) (by lia)).inv ≫
      homBasePageStepIter hFQ 1 1
  have : Mono m10 := by dsimp [m10]; infer_instance
  have hfib_eq : e0 ≫ (F 0 1).arrow = homEdgeFiber hconv hFQ 1 := by
    dsimp [homEdgeFiber, e0]; simp only [Category.assoc]
  have hbase_eq :
      ((isoOfEqTopHom (hconv.filtration_top_eq_top hFQ 1)).inv ≫
          homGradedPieceπ F hconv.monotone 1 1) ≫ m10 =
        homEdgeBase hconv hFQ 1 := by
    dsimp [homEdgeBase, m10]; simp only [Category.assoc]
  have hw3 : homEdgeFiber hconv hFQ 1 ≫ homEdgeBase hconv hFQ 1 = 0 := by
    have h0 := arrow_comp_isoOfEqTopHom_inv_homGradedPieceπ F hconv.monotone
      (hconv.filtration_top_eq_top hFQ 1)
    rw [show (1 - 1 : ℤ) = 0 by norm_num] at h0
    rw [← hfib_eq, ← hbase_eq, Category.assoc, ← Category.assoc (F 0 1).arrow, h0, zero_comp,
      comp_zero]
  have hex3 :
      (ShortComplex.mk (homEdgeFiber hconv hFQ 1) (homEdgeBase hconv hFQ 1) hw3).Exact :=
    exact_of_eq_hom hfib_eq hbase_eq (exact_of_epi_precomp_hom e0 (exact_of_comp_mono_hom m10
      (exact_hom_subobject_quot_of_eq_top F hconv.monotone (hconv.filtration_top_eq_top hFQ 1))))
  exact ⟨⟨hw1, hex1⟩, ⟨hw2, hex2⟩, ⟨hw3, hex3⟩, epi_homEdgeBase_one hconv hFQ⟩

end HomEdgeAndFiveTerm

section GroundHomSpectralWitness

private noncomputable def constantZeroZeroHomSpectralSeq
    {C : Type*} [Category* C] [Abelian C] (X : C) : HomSpectralSeq C 2 where
  page _ _ :=
    { X := fun pq ↦ if pq = (0, 0) then X else 0, d := fun _ _ ↦ 0, shape := fun _ _ _ ↦ rfl }
  iso _ _ pq _ _ := (homologyIsoOfZeroDHom _ _ pq _ rfl rfl rfl rfl).trans (Iso.refl _)

/-- Non-degenerate ground witness for `IsFirstQuadrantHom` and `HomConvergesToFiltered` on
`AddCommGrpCat.{0}`. -/
example :
    ∃ (E : HomSpectralSeq (AddCommGrpCat.{0}) 2) (H : ℤ → AddCommGrpCat.{0})
      (F : ℤ → ∀ n : ℤ, Subobject (H n)) (hconv : HomConvergesToFiltered E H F),
      IsFirstQuadrantHom E ∧ Nonempty (homEInfty hconv.stabilizes 0 0 ≅ AddCommGrpCat.of ℤ) := by
  let X := AddCommGrpCat.of ℤ
  let E : HomSpectralSeq (AddCommGrpCat.{0}) 2 := constantZeroZeroHomSpectralSeq X
  let H : ℤ → AddCommGrpCat.{0} := fun n ↦ if n = 0 then X else 0
  let F : ℤ → ∀ n : ℤ, Subobject (H n) := fun p n ↦ if 0 ≤ p then ⊤ else ⊥
  have hFQ : IsFirstQuadrantHom E := fun p q hpq ↦ by
    have hne : (p, q) ≠ (0, 0) := fun h ↦ by
      rcases congrArg Prod.fst h, congrArg Prod.snd h with ⟨rfl, rfl⟩
      omega
    dsimp [E, constantZeroZeroHomSpectralSeq]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact Limits.isZero_zero (AddCommGrpCat.{0})
  have hmono : ∀ n : ℤ, Monotone (F · n) := fun n a b hab ↦ by
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [F, ha, hb]; omega
  have hbd : ∀ n : ℤ, ∃ a b : ℤ, F a n = ⊥ ∧ F b n = ⊤ :=
    fun n ↦ ⟨-1, 0, by simp [F], by simp [F]⟩
  let hstab := hFQ.homStabilizes
  have hgr : ∀ p q : ℤ, homGradedPiece F hmono p (p + q) ≅ homEInfty hstab p q := fun p q ↦ by
    by_cases hp0 : p = 0
    · subst hp0
      have hbot : F (-1) (0 + q) = ⊥ := by simp [F]
      have htop : F 0 (0 + q) = ⊤ := by simp [F]
      have hgr0 : homGradedPiece F hmono 0 (0 + q) ≅ H (0 + q) :=
        homGradedPieceIsoOfEqBot F hmono 0 (0 + q) hbot ≪≫ isoOfEqTopHom htop
      by_cases hq0 : q = 0
      · subst hq0
        have he1 : H 0 ≅ X := eqToIso (by simp [H])
        have he2 : homEInfty hstab 0 0 ≅ X :=
          (firstQuadrantHomPageXIsoEInfty hFQ 0 0 2 (by lia)).symm ≪≫
            eqToIso (by simp [E, constantZeroZeroHomSpectralSeq])
        exact hgr0 ≪≫ he1 ≪≫ he2.symm
      · have hzH : IsZero (H (0 + q)) := by
          dsimp [H]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
          exact Limits.isZero_zero (AddCommGrpCat.{0})
        have hzE : IsZero (homEInfty hstab 0 q) := by
          exact E.isZero_page_X_of_le le_rfl (by
            dsimp [E, constantZeroZeroHomSpectralSeq]
            split_ifs with h
            · exact False.elim (hq0 (congrArg Prod.snd h))
            · exact Limits.isZero_zero (AddCommGrpCat.{0})) _ (hstab.le_stabilizationPage (0, q))
        exact (IsZero.of_iso hzH hgr0).iso hzE
    · have hFeq : F (p - 1) (p + q) = F p (p + q) := by
        dsimp [F]
        by_cases hp : 0 ≤ p
        · have hp1 : 0 ≤ p - 1 := by omega
          simp only [hp1, hp, ↓reduceIte]
        · have hp1 : ¬ (0 ≤ p - 1) := by omega
          simp only [hp1, hp, ↓reduceIte]
      have hzGr : IsZero (homGradedPiece F hmono p (p + q)) := by
        dsimp [homGradedPiece]
        have : IsIso (Subobject.ofLE (F (p - 1) (p + q)) (F p (p + q)) (hmono _ (by lia))) := by
          change IsIso (Subobject.isoOfEq _ _ hFeq).hom
          infer_instance
        rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π _),
          ← cancel_epi (Subobject.ofLE (F (p - 1) (p + q)) (F p (p + q)) (hmono _ (by lia))),
          cokernel.condition_assoc, zero_comp, comp_zero, comp_zero]
      have hzE : IsZero (homEInfty hstab p q) := by
        have hne : (p, q) ≠ (0, 0) := fun h ↦ hp0 (congrArg Prod.fst h)
        exact E.isZero_page_X_of_le le_rfl (by
          dsimp [E, constantZeroZeroHomSpectralSeq]
          split_ifs with h
          · exact absurd h hne
          · exact Limits.isZero_zero (AddCommGrpCat.{0})) _ (hstab.le_stabilizationPage (p, q))
      exact hzGr.iso hzE
  let hconv : HomConvergesToFiltered E H F := ⟨hstab, hmono, hbd, hgr⟩
  exact ⟨E, H, F, hconv, hFQ, ⟨(firstQuadrantHomPageXIsoEInfty hFQ 0 0 2 (by lia)).symm ≪≫
    eqToIso (by simp [E, constantZeroZeroHomSpectralSeq, X])⟩⟩

end GroundHomSpectralWitness

end PaperLib.Algebra.SpectralConvergence
