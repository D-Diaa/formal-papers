module

public import PaperLib.Dynamics.Surface.NovikovSection.Basic
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Geometry.Manifold.Morse.Torus

import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
import TauCeti.Geometry.Manifold.Morse.Inequalities

/-!
# Morse Homology and Genus of Heegaard Level Surfaces on the Three-Torus

Morse-homological determination of path-connectedness, rational singular Betti numbers, and
homological surface genus for regular zero-level surfaces `zeroSurface f ⊆ 𝕋³ = ℝ³ / ℤ³` with
genus-`g` Heegaard critical-point counts:

1. **Heegaard critical-point counts and antiperiodic index duality**: `negCritCount`,
   `posCritCount`, `HasHeegaardNegCounts`, `HasHeegaardPosCounts`, translation equivariance of
   manifold critical points and Morse indices on `UnitAddTorus (Fin 3)`, antiperiodic index reversal
   `posCritCount f i = negCritCount f (3 - i)` (`i ≤ 3`), automatic transfer
   `HasHeegaardNegCounts g f → HasHeegaardPosCounts g f`, and automatic nonemptiness of
   `zeroSurface f` for continuous antiperiodic `f`.
2. **Connectedness, rational Betti numbers, and homological surface genus**: via Milnor cobordism
   Morse inequalities on `(W⁻, ∅)` and `(W⁻, M_f)`, collar/excision identification with
   `H_*(𝕋³, W⁺; ℚ)`, `dim_ℚ H₃(𝕋³; ℚ) = 1`, and the long exact sequence of `(W⁻, M_f, ∅)`, every
   regular nonempty zero-level set `zeroSurface f` with `HasHeegaardNegCounts g f` and
   `HasHeegaardPosCounts g f` (or merely `posCritCount f 0 = 0`) is path-connected with rational
   Betti numbers `(1, 2g, 1, 0)` and `TauCeti.surfaceGenus ↥(zeroSurface f) = g`, together with the
   sharp global Heegaard-genus lower bound `3 ≤ g` on `𝕋³`.
3. **Level-surface witnesses (under standard Lean axioms)**: the standard cosine-sum potential
   `unitTorusCos`
   (`∑ i, cos(2π xᵢ)`) is a smooth antiperiodic Morse function with regular value `0` and
   `HasHeegaardNegCounts 3 unitTorusCos`, yielding a path-connected surface of genus `3` achieving
   the minimum Heegaard genus of `𝕋³`; its shifted counterpart `shiftedUnitTorusCos`
   (`unitTorusCos + 2`) has `HasHeegaardNegCounts 0`, `posCritCount 0 = 0`, and
   `¬ HasHeegaardPosCounts 0`, realizing a path-connected genus-`0` level sphere while demonstrating
   sharpness of antiperiodicity in `hasHeegaardPosCounts_of_antiperiodic`.

## Main definitions

- `PaperLib.Dynamics.negCritCount`, `PaperLib.Dynamics.posCritCount`,
  `PaperLib.Dynamics.HasHeegaardNegCounts`, `PaperLib.Dynamics.HasHeegaardPosCounts`,
  `PaperLib.Dynamics.unitTorusCos`, `PaperLib.Dynamics.shiftedUnitTorusCos`

## Main results

- `PaperLib.Dynamics.posCritCount_eq_negCritCount_of_antiperiodic`,
  `PaperLib.Dynamics.hasHeegaardPosCounts_of_antiperiodic`,
  `PaperLib.Dynamics.nonempty_zeroSurface_of_antiperiodic`
- `PaperLib.Dynamics.pathConnectedSpace_zeroSurface_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.isPathConnected_zeroSurface_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.isConnected_zeroSurface_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.finite_singularHomology_zeroSurface_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.bettiNumber_zeroSurface_zero_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.bettiNumber_zeroSurface_one_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.bettiNumber_zeroSurface_two_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.bettiNumber_zeroSurface_three_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.surfaceGenus_zeroSurface_eq_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.heegaard_zeroSurface_homology_and_genus`,
  `PaperLib.Dynamics.three_le_of_hasHeegaardCounts`,
  `PaperLib.Dynamics.isPathConnected_zeroSurface_of_antiperiodic`,
  `PaperLib.Dynamics.surfaceGenus_zeroSurface_eq_of_antiperiodic`
- `PaperLib.Dynamics.isMorse_unitTorusCos`,
  `PaperLib.Dynamics.isRegularValue_unitTorusCos_zero`,
  `PaperLib.Dynamics.unitTorusCos_antiperiodic`,
  `PaperLib.Dynamics.hasHeegaardNegCounts_three_unitTorusCos`,
  `PaperLib.Dynamics.isPathConnected_zeroSurface_unitTorusCos`,
  `PaperLib.Dynamics.bettiNumber_zeroSurface_unitTorusCos_one`,
  `PaperLib.Dynamics.surfaceGenus_zeroSurface_unitTorusCos`
- `PaperLib.Dynamics.isMorse_shiftedUnitTorusCos`,
  `PaperLib.Dynamics.isRegularValue_shiftedUnitTorusCos_zero`,
  `PaperLib.Dynamics.hasHeegaardNegCounts_zero_shiftedUnitTorusCos`,
  `PaperLib.Dynamics.not_hasHeegaardPosCounts_zero_shiftedUnitTorusCos`,
  `PaperLib.Dynamics.isPathConnected_zeroSurface_shiftedUnitTorusCos`,
  `PaperLib.Dynamics.surfaceGenus_zeroSurface_shiftedUnitTorusCos`
-/

public section

namespace PaperLib.Dynamics

open CategoryTheory Limits Filter Set
open scoped ContDiff Manifold Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "𝕋³" => UnitAddTorus (Fin 3)
local notation "I₃" => ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)

/-! ### Section 1: Heegaard Critical-Point Counts on `𝕋³` and Antiperiodic Index Duality -/

section HeegaardCounts

/-- Cardinality of the set of manifold critical points `q ∈ Crit(f)` on `𝕋³` with `f q < 0` and
manifold Morse index `i`. -/
noncomputable def negCritCount (f : 𝕋³ → ℝ) (i : ℕ) : ℕ :=
  {q ∈ TauCeti.criticalPoints I₃ f | f q < 0 ∧ TauCeti.manifoldMorseIndex I₃ f q = i}.ncard

lemma negCritCount_def (f : 𝕋³ → ℝ) (i : ℕ) :
    negCritCount f i =
      {q ∈ TauCeti.criticalPoints I₃ f |
        f q < 0 ∧ TauCeti.manifoldMorseIndex I₃ f q = i}.ncard := by
  rfl

/-- Cardinality of the set of manifold critical points `q ∈ Crit(f)` on `𝕋³` with `0 < f q` and
manifold Morse index `i`. -/
noncomputable def posCritCount (f : 𝕋³ → ℝ) (i : ℕ) : ℕ :=
  {q ∈ TauCeti.criticalPoints I₃ f | 0 < f q ∧ TauCeti.manifoldMorseIndex I₃ f q = i}.ncard

lemma posCritCount_def (f : 𝕋³ → ℝ) (i : ℕ) :
    posCritCount f i =
      {q ∈ TauCeti.criticalPoints I₃ f |
        0 < f q ∧ TauCeti.manifoldMorseIndex I₃ f q = i}.ncard := by
  rfl

/-- Every manifold Morse index on `𝕋³` is at most `3`, so `negCritCount f i = 0` for `3 < i`. -/
theorem negCritCount_eq_zero_of_three_lt (f : 𝕋³ → ℝ) {i : ℕ} (hi : 3 < i) :
    negCritCount f i = 0 := by
  rw [negCritCount_def]
  have hemp :
      {q ∈ TauCeti.criticalPoints I₃ f | f q < 0 ∧ TauCeti.manifoldMorseIndex I₃ f q = i} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun q ⟨_, _, hidx⟩ ↦ ?_
    have hle : TauCeti.manifoldMorseIndex I₃ f q ≤ 3 := by
      simpa using (TauCeti.manifoldMorseIndex_le_finrank (I := I₃) (f := f) (x := q))
    omega
  rw [hemp, ncard_empty]

/-- Every manifold Morse index on `𝕋³` is at most `3`, so `posCritCount f i = 0` for `3 < i`. -/
theorem posCritCount_eq_zero_of_three_lt (f : 𝕋³ → ℝ) {i : ℕ} (hi : 3 < i) :
    posCritCount f i = 0 := by
  rw [posCritCount_def]
  have hemp :
      {q ∈ TauCeti.criticalPoints I₃ f | 0 < f q ∧ TauCeti.manifoldMorseIndex I₃ f q = i} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun q ⟨_, _, hidx⟩ ↦ ?_
    have hle : TauCeti.manifoldMorseIndex I₃ f q ≤ 3 := by
      simpa using (TauCeti.manifoldMorseIndex_le_finrank (I := I₃) (f := f) (x := q))
    omega
  rw [hemp, ncard_empty]

/-- Genus-`g` Heegaard critical-point counts below zero on `𝕋³`:
`(c₀⁻(f), c₁⁻(f), c₂⁻(f), c₃⁻(f)) = (1, g, 0, 0)`. -/
def HasHeegaardNegCounts (g : ℕ) (f : 𝕋³ → ℝ) : Prop :=
  negCritCount f 0 = 1 ∧ negCritCount f 1 = g ∧ negCritCount f 2 = 0 ∧ negCritCount f 3 = 0

lemma hasHeegaardNegCounts_def (g : ℕ) (f : 𝕋³ → ℝ) :
    HasHeegaardNegCounts g f =
      (negCritCount f 0 = 1 ∧ negCritCount f 1 = g ∧ negCritCount f 2 = 0 ∧
        negCritCount f 3 = 0) := by rfl

@[grind =] lemma hasHeegaardNegCounts_iff {g : ℕ} {f : 𝕋³ → ℝ} :
    HasHeegaardNegCounts g f ↔
      negCritCount f 0 = 1 ∧ negCritCount f 1 = g ∧ negCritCount f 2 = 0 ∧
        negCritCount f 3 = 0 := by rfl

/-- Genus-`g` Heegaard critical-point counts above zero on `𝕋³`:
`(c₀⁺(f), c₁⁺(f), c₂⁺(f), c₃⁺(f)) = (0, 0, g, 1)`. -/
def HasHeegaardPosCounts (g : ℕ) (f : 𝕋³ → ℝ) : Prop :=
  posCritCount f 0 = 0 ∧ posCritCount f 1 = 0 ∧ posCritCount f 2 = g ∧ posCritCount f 3 = 1

lemma hasHeegaardPosCounts_def (g : ℕ) (f : 𝕋³ → ℝ) :
    HasHeegaardPosCounts g f =
      (posCritCount f 0 = 0 ∧ posCritCount f 1 = 0 ∧ posCritCount f 2 = g ∧
        posCritCount f 3 = 1) := by rfl

@[grind =] lemma hasHeegaardPosCounts_iff {g : ℕ} {f : 𝕋³ → ℝ} :
    HasHeegaardPosCounts g f ↔
      posCritCount f 0 = 0 ∧ posCritCount f 1 = 0 ∧ posCritCount f 2 = g ∧
        posCritCount f 3 = 1 := by rfl

private lemma comp_extChartAt_symm_eventuallyEq_pi_coe (f : 𝕋³ → ℝ) (q : 𝕋³) :
    f ∘ (extChartAt I₃ q).symm =ᶠ[𝓝 (extChartAt I₃ q q)]
      fun y : Fin 3 → ℝ ↦ f (fun i ↦ (y i : AddCircle (1 : ℝ))) := by
  filter_upwards [extChartAt_target_mem_nhds (I := I₃) q] with y hy
  rw [TauCeti.extChartAt_pi] at hy ⊢
  have hsymm : (PartialEquiv.pi fun i : Fin 3 ↦ extChartAt 𝓘(ℝ) (q i)).symm y =
      fun i : Fin 3 ↦ (y i : AddCircle (1 : ℝ)) := by
    rw [PartialEquiv.pi_symm_apply]
    exact funext fun i ↦ AddCircle.extChartAt_symm_apply (q i) (hy i (mem_univ i))
  rw [Function.comp_apply, hsymm]

private lemma coe_add_sub_extChartAt (q v₀ : 𝕋³) (y : Fin 3 → ℝ) :
    (fun i : Fin 3 ↦ (y i : AddCircle (1 : ℝ))) + v₀ =
      fun i : Fin 3 ↦
        ((y + (extChartAt I₃ (q + v₀) (q + v₀) - extChartAt I₃ q q)) i : AddCircle (1 : ℝ)) := by
  ext i
  set y₀ : Fin 3 → ℝ := extChartAt I₃ q q
  set y₁ : Fin 3 → ℝ := extChartAt I₃ (q + v₀) (q + v₀)
  have hq : ((y₀ i : ℝ) : AddCircle (1 : ℝ)) = q i := by
    simp only [y₀, TauCeti.extChartAt_pi_apply, AddCircle.coe_extChartAt_self]
  have hqv : ((y₁ i : ℝ) : AddCircle (1 : ℝ)) = q i + v₀ i := by
    simp only [y₁, TauCeti.extChartAt_pi_apply, AddCircle.coe_extChartAt_self, Pi.add_apply]
  have hdiff : ((y₁ i - y₀ i : ℝ) : AddCircle (1 : ℝ)) = v₀ i := by
    rw [sub_eq_add_neg, AddCircle.coe_add, QuotientAddGroup.mk_neg, hqv, hq]
    abel
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [AddCircle.coe_add, hdiff]

private lemma hessianQuadraticForm_comp_add_right (G : (Fin 3 → ℝ) → ℝ) (y₀ w : Fin 3 → ℝ) :
    TauCeti.hessianQuadraticForm (fun y ↦ G (y + w)) y₀ =
      TauCeti.hessianQuadraticForm G (y₀ + w) := by
  ext v
  have h1 : fderiv ℝ (fun y ↦ G (y + w)) = fun y ↦ fderiv ℝ G (y + w) :=
    funext fun y ↦ by simpa using fderiv_comp_add_right (𝕜 := ℝ) w (f := G) (x := y)
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ G (y + w)) y₀ = fderiv ℝ (fderiv ℝ G) (y₀ + w) := by
    simpa using fderiv_comp_add_right (𝕜 := ℝ) w (f := fderiv ℝ G) (x := y₀)
  simp only [TauCeti.hessianQuadraticForm_apply, h1, h2]

private lemma comp_add_right_extChartAt_eventuallyEq (f : 𝕋³ → ℝ) (q v₀ : 𝕋³) :
    (f ∘ (· + v₀)) ∘ (extChartAt I₃ q).symm =ᶠ[𝓝 (extChartAt I₃ q q)]
      fun y : Fin 3 → ℝ ↦ f (fun i ↦
        ((y + (extChartAt I₃ (q + v₀) (q + v₀) - extChartAt I₃ q q)) i : AddCircle (1 : ℝ))) :=
  (comp_extChartAt_symm_eventuallyEq_pi_coe (f ∘ (· + v₀)) q).mono fun y hy ↦ by
    simpa only [Function.comp_apply, coe_add_sub_extChartAt q v₀ y] using hy

/-- Criticality of `f ∘ (· + v₀)` at `q` is equivalent to criticality of `f` at `q + v₀`. -/
theorem mem_criticalPoints_comp_add_right_iff (f : 𝕋³ → ℝ) (q v₀ : 𝕋³) :
    q ∈ TauCeti.criticalPoints I₃ (f ∘ (· + v₀)) ↔ q + v₀ ∈ TauCeti.criticalPoints I₃ f := by
  set G : (Fin 3 → ℝ) → ℝ := fun z ↦ f (fun i ↦ (z i : AddCircle (1 : ℝ)))
  rw [TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero,
    TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero,
    (comp_add_right_extChartAt_eventuallyEq f q v₀).fderiv_eq,
    (comp_extChartAt_symm_eventuallyEq_pi_coe f (q + v₀)).fderiv_eq]
  have htr := fderiv_comp_add_right (𝕜 := ℝ)
    (extChartAt I₃ (q + v₀) (q + v₀) - extChartAt I₃ q q) (f := G) (x := extChartAt I₃ q q)
  rw [show fderiv ℝ (fun y ↦ G (y + (extChartAt I₃ (q + v₀) (q + v₀) - extChartAt I₃ q q)))
    (extChartAt I₃ q q) = fderiv ℝ G (extChartAt I₃ (q + v₀) (q + v₀)) by
      simpa only [Function.comp_def, add_sub_cancel] using htr]

/-- The manifold Morse index of `f ∘ (· + v₀)` at `q` equals the manifold Morse index of `f` at
`q + v₀`. -/
theorem manifoldMorseIndex_comp_add_right (f : 𝕋³ → ℝ) (q v₀ : 𝕋³) :
    TauCeti.manifoldMorseIndex I₃ (f ∘ (· + v₀)) q = TauCeti.manifoldMorseIndex I₃ f (q + v₀) := by
  rw [TauCeti.manifoldMorseIndex_def, TauCeti.manifoldMorseIndex_def,
    TauCeti.morseIndex_congr_of_eventuallyEq (comp_add_right_extChartAt_eventuallyEq f q v₀),
    TauCeti.morseIndex_congr_of_eventuallyEq (comp_extChartAt_symm_eventuallyEq_pi_coe f (q + v₀)),
    TauCeti.morseIndex_def, TauCeti.morseIndex_def,
    hessianQuadraticForm_comp_add_right (fun z ↦ f (fun i ↦ (z i : AddCircle (1 : ℝ))))
      (extChartAt I₃ q q) (extChartAt I₃ (q + v₀) (q + v₀) - extChartAt I₃ q q),
    add_sub_cancel]

/-- Translation by an antiperiod `v₀` preserves `TauCeti.criticalPoints I₃ f`. -/
theorem mem_criticalPoints_add_iff_of_antiperiodic {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hanti : Function.Antiperiodic f v₀) (q : 𝕋³) :
    q + v₀ ∈ TauCeti.criticalPoints I₃ f ↔ q ∈ TauCeti.criticalPoints I₃ f := by
  have hcomp : f ∘ (· + v₀) = -f := funext fun x ↦ hanti x
  rw [← mem_criticalPoints_comp_add_right_iff, hcomp, TauCeti.criticalPoints_neg]

/-- At any critical point `q` of a Morse `v₀`-antiperiodic function `f : 𝕋³ → ℝ`, the Morse indices
at `q + v₀` and `q` sum to `3`. -/
theorem manifoldMorseIndex_add_add_eq_three_of_antiperiodic {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : TauCeti.IsMorse I₃ f) (hanti : Function.Antiperiodic f v₀) {q : 𝕋³}
    (hq : q ∈ TauCeti.criticalPoints I₃ f) :
    TauCeti.manifoldMorseIndex I₃ f (q + v₀) + TauCeti.manifoldMorseIndex I₃ f q = 3 := by
  have hcomp : f ∘ (· + v₀) = -f := funext fun x ↦ hanti x
  rw [← manifoldMorseIndex_comp_add_right, hcomp]
  simpa using (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hq).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank

/-- **Antiperiodic index duality on `𝕋³`**: for a Morse `v₀`-antiperiodic function `f : 𝕋³ → ℝ`
and `i ≤ 3`, `posCritCount f i = negCritCount f (3 - i)`. -/
theorem posCritCount_eq_negCritCount_of_antiperiodic {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : TauCeti.IsMorse I₃ f) (hanti : Function.Antiperiodic f v₀) {i : ℕ} (hi : i ≤ 3) :
    posCritCount f i = negCritCount f (3 - i) := by
  rw [posCritCount_def, negCritCount_def]
  have himg : (· + v₀) '' {q ∈ TauCeti.criticalPoints I₃ f |
        f q < 0 ∧ TauCeti.manifoldMorseIndex I₃ f q = 3 - i} =
      {p ∈ TauCeti.criticalPoints I₃ f |
        0 < f p ∧ TauCeti.manifoldMorseIndex I₃ f p = i} := by
    ext p
    simp only [mem_image, mem_sep_iff]
    refine ⟨fun ⟨q, ⟨hq, hfq, hidx⟩, hqp⟩ ↦ ?_, fun ⟨hp, hfp, _hidx⟩ ↦ ?_⟩
    · subst hqp
      have hsum := manifoldMorseIndex_add_add_eq_three_of_antiperiodic hf hanti hq
      exact ⟨(mem_criticalPoints_add_iff_of_antiperiodic hanti q).mpr hq,
        by rw [hanti q]; linarith, by omega⟩
    · refine ⟨p - v₀, ⟨?_, ?_, ?_⟩, sub_add_cancel p v₀⟩
      · exact (mem_criticalPoints_add_iff_of_antiperiodic hanti (p - v₀)).mp
          (by rwa [sub_add_cancel])
      · have hsub := hanti (p - v₀)
        rw [sub_add_cancel] at hsub
        linarith [hfp]
      · have hq : p - v₀ ∈ TauCeti.criticalPoints I₃ f :=
          (mem_criticalPoints_add_iff_of_antiperiodic hanti (p - v₀)).mp (by rwa [sub_add_cancel])
        have hsum := manifoldMorseIndex_add_add_eq_three_of_antiperiodic hf hanti hq
        rw [sub_add_cancel] at hsum
        omega
  rw [← himg, ncard_image_of_injective _ (add_left_injective v₀)]

/-- If `f : 𝕋³ → ℝ` is Morse and `v₀`-antiperiodic, genus-`g` Heegaard counts below zero
automatically imply genus-`g` Heegaard counts above zero. -/
theorem hasHeegaardPosCounts_of_antiperiodic {g : ℕ} {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : TauCeti.IsMorse I₃ f) (hanti : Function.Antiperiodic f v₀)
    (hneg : HasHeegaardNegCounts g f) : HasHeegaardPosCounts g f := by
  rcases hneg with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posCritCount_eq_negCritCount_of_antiperiodic hf hanti (by omega)]; exact h3
  · rw [posCritCount_eq_negCritCount_of_antiperiodic hf hanti (by omega)]; exact h2
  · rw [posCritCount_eq_negCritCount_of_antiperiodic hf hanti (by omega)]; exact h1
  · rw [posCritCount_eq_negCritCount_of_antiperiodic hf hanti (by omega)]; exact h0

/-- Every continuous `v₀`-antiperiodic function `f : 𝕋³ → ℝ` has a nonempty zero-level surface
`zeroSurface f` (by the intermediate value theorem along a lifted segment from `0` to `v₀`). -/
theorem nonempty_zeroSurface_of_antiperiodic {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : Continuous f) (hanti : Function.Antiperiodic f v₀) :
    (zeroSurface f).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := surjective_torusProj v₀
  set φ : ℝ → ℝ := fun t ↦ f (torusProj (t • x₀))
  have hφ : Continuous φ :=
    hf.comp (continuous_torusProj.comp (continuous_id.smul continuous_const))
  have hφ0 : φ 0 = f 0 := by simp [φ]
  have hφ1 : φ 1 = -f 0 := by
    change f (torusProj ((1 : ℝ) • x₀)) = -f 0
    rw [one_smul, hx₀, ← zero_add v₀, hanti 0]
  rcases le_or_gt (f 0) 0 with hf0 | hf0
  · have hmem : (0 : ℝ) ∈ Icc (φ 0) (φ 1) := ⟨by linarith, by linarith⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hφ.continuousOn hmem
    exact ⟨torusProj (t • x₀), ht⟩
  · have hmem : (0 : ℝ) ∈ Icc (φ 1) (φ 0) := ⟨by linarith, by linarith⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hφ.continuousOn hmem
    exact ⟨torusProj (t • x₀), ht⟩

end HeegaardCounts

/-! ### Section 2: Connectedness, Betti Numbers, and Homological Genus of Heegaard Level Surfaces -/

section HeegaardSurfaceHomology

private abbrev Vℚ : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private lemma finrank_Vℚ : Module.finrank ℚ Vℚ = 1 := Module.finrank_self ℚ

private lemma isZero_of_finrank_eq_zero (M : ModuleCat.{0} ℚ) [Module.Finite ℚ M]
    (h : Module.finrank ℚ M = 0) : IsZero M := by
  have : Subsingleton M := (Module.finrank_eq_zero_iff_of_free ℚ M).mp h
  exact ModuleCat.isZero_of_subsingleton M

private lemma exists_strict_bounds {f : 𝕋³ → ℝ} (hf : Continuous f) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ q : 𝕋³, a < f q ∧ f q < b) ∧
      TauCeti.IsRegularValue I₃ 𝓘(ℝ) f a ∧ TauCeti.IsRegularValue I₃ 𝓘(ℝ) f b := by
  obtain ⟨L, hL⟩ := (isCompact_range hf).bddBelow
  obtain ⟨U, hU⟩ := (isCompact_range hf).bddAbove
  set a := min L 0 - 1
  set b := max U 0 + 1
  have ha0 : a < 0 := by dsimp [a]; linarith [min_le_right L 0]
  have hb0 : 0 < b := by dsimp [b]; linarith [le_max_right U 0]
  have hbounds : ∀ q : 𝕋³, a < f q ∧ f q < b := fun q ↦ by
    have hLq : L ≤ f q := hL (mem_range_self q)
    have hUq : f q ≤ U := hU (mem_range_self q)
    exact ⟨by dsimp [a]; linarith [min_le_left L 0], by dsimp [b]; linarith [le_max_left U 0]⟩
  have hareg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f a :=
    TauCeti.isRegularValue_iff_notMem_image_criticalPoints.mpr fun ⟨q, _, hfq⟩ ↦
      (hbounds q).1.ne hfq.symm
  have hbreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f b :=
    TauCeti.isRegularValue_iff_notMem_image_criticalPoints.mpr fun ⟨q, _, hfq⟩ ↦
      (hbounds q).2.ne hfq
  exact ⟨a, b, ha0, hb0, hbounds, hareg, hbreg⟩

private lemma ncard_band_neg_eq_negCritCount {f : 𝕋³ → ℝ} {a : ℝ}
    (ha : ∀ q : 𝕋³, a < f q) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0) (i : ℕ) :
    {q ∈ TauCeti.criticalPoints I₃ f ∩ f ⁻¹' Ioc a 0 |
      TauCeti.manifoldMorseIndex I₃ f q = i}.ncard = negCritCount f i := by
  rw [negCritCount_def]
  congr 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioc]
  refine ⟨fun ⟨⟨hq, _, hq0⟩, hi⟩ ↦ ⟨hq, ?_, hi⟩, fun ⟨hq, hq0, hi⟩ ↦ ⟨⟨hq, ha q, hq0.le⟩, hi⟩⟩
  refine hq0.lt_of_ne fun h0 ↦ ?_
  exact TauCeti.isRegularValue_iff_notMem_image_criticalPoints.mp hreg ⟨q, hq, h0⟩

private lemma ncard_upperBand_neg_eq {f : 𝕋³ → ℝ} {a : ℝ} (ha : ∀ q : 𝕋³, a < f q) (i : ℕ) :
    {q ∈ TauCeti.criticalPoints I₃ f ∩ f ⁻¹' Ico a 0 |
      TauCeti.manifoldMorseIndex I₃ f q + i = Module.finrank ℝ (Fin 3 → ℝ)}.ncard =
      if i ≤ 3 then negCritCount f (3 - i) else 0 := by
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  rw [hfin]
  split_ifs with hi
  · rw [negCritCount_def]
    congr 1
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨⟨hq, _, hq0⟩, _hidx⟩ ↦ ⟨hq, hq0, by omega⟩,
      fun ⟨hq, hq0, _hidx⟩ ↦ ⟨⟨hq, (ha q).le, hq0⟩, by omega⟩⟩
  · have hemp : {q ∈ TauCeti.criticalPoints I₃ f ∩ f ⁻¹' Ico a 0 |
        TauCeti.manifoldMorseIndex I₃ f q + i = 3} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun q ⟨_, _hidx⟩ ↦ by omega
    rw [hemp, ncard_empty]

private lemma ncard_sublevel_neg_three_eq_posCritCount_zero {f : 𝕋³ → ℝ} {b : ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hb : ∀ q : 𝕋³, f q < b)
    (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0) :
    {q ∈ TauCeti.criticalPoints I₃ (-f) ∩ (-f) ⁻¹' Ioc (-b) (-(0 : ℝ)) |
      TauCeti.manifoldMorseIndex I₃ (-f) q = 3}.ncard = posCritCount f 0 := by
  rw [posCritCount_def]
  congr 1
  ext q
  simp only [TauCeti.criticalPoints_neg, mem_ofPred_eq, mem_inter_iff, mem_preimage, Pi.neg_apply,
    mem_Ioc, neg_lt_neg_iff, neg_zero, Left.neg_nonpos_iff]
  refine ⟨fun ⟨⟨hq, _, hq0⟩, _hidx⟩ ↦ ?_, fun ⟨hq, hq0, _hidx⟩ ↦ ?_⟩
  · have hne : f q ≠ 0 := fun h0 ↦
      TauCeti.isRegularValue_iff_notMem_image_criticalPoints.mp hreg ⟨q, hq, h0⟩
    have hsum : TauCeti.manifoldMorseIndex I₃ (-f) q + TauCeti.manifoldMorseIndex I₃ f q = 3 := by
      simpa using (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        hq).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    exact ⟨hq, hq0.lt_of_ne hne.symm, by omega⟩
  · have hsum : TauCeti.manifoldMorseIndex I₃ (-f) q + TauCeti.manifoldMorseIndex I₃ f q = 3 := by
      simpa using (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        hq).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    exact ⟨⟨hq, hb q, hq0.le⟩, by omega⟩

local notation "pairMod" P:arg n:arg => (TopPair.singularHomology P Vℚ n : ModuleCat ℚ)

private lemma reducedH0_finite_and_finrank (Y : TopCat.{0}) [Nonempty Y]
    [Module.Finite ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj Vℚ).obj
      Y)] :
    Module.Finite ℚ ((TauCeti.reducedSingularHomologyFunctor Vℚ 0).obj Y) ∧
      Module.finrank ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj Vℚ).obj Y) =
      Module.finrank ℚ ((TauCeti.reducedSingularHomologyFunctor Vℚ 0).obj Y) + 1 := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  let e := (TauCeti.singularHomology₀SplitIso Vℚ y₀ ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
  have hprod : Module.Finite ℚ ((TauCeti.reducedSingularHomologyFunctor Vℚ 0).obj Y × Vℚ) :=
    Module.Finite.equiv e
  have hred : Module.Finite ℚ ((TauCeti.reducedSingularHomologyFunctor Vℚ 0).obj Y) :=
    Module.Finite.of_surjective
      (LinearMap.fst ℚ ((TauCeti.reducedSingularHomologyFunctor Vℚ 0).obj Y) Vℚ)
      fun r ↦ ⟨(r, (0 : ℚ)), rfl⟩
  exact ⟨hred, by rw [e.finrank_eq, Module.finrank_prod, finrank_Vℚ]⟩

/-- Step 1 of the Heegaard homology computation: finiteness and rational dimensions of the lower
sublevel band pair `(W⁻, ∅) = TauCeti.bandPair f ha0`. -/
private lemma zeroSurface_bandPair_homology {g : ℕ} {f : 𝕋³ → ℝ} {a : ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (ha0 : a ≤ 0) (hfa : ∀ q : 𝕋³, a < f q) (hareg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f a) :
    (∀ n, Module.Finite ℚ (pairMod (TauCeti.bandPair f ha0) n)) ∧
      Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) 0) = 1 ∧
      Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) 1) = g ∧
      ∀ k, 2 ≤ k → Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) k) = 0 := by
  have hK_a0 : IsCompact (f ⁻¹' Icc a 0) :=
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  rcases hneg with ⟨hc0, hc1, hc2, hc3⟩
  have hfin_band : ∀ n, Module.Finite ℚ (pairMod (TauCeti.bandPair f ha0) n) :=
    fun n ↦ hf.finite_singularHomology_bandPair Vℚ ha0 hK_a0 hareg hreg n
  have hband_le : ∀ n, Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) n) ≤ negCritCount f n :=
    fun n ↦ by
      have h := hf.finrank_singularHomology_bandPair_le Vℚ ha0 hK_a0 hareg hreg n
      rwa [ncard_band_neg_eq_negCritCount hfa hreg n, finrank_Vℚ, mul_one] at h
  have hband_0 : Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) 0) = 1 := by
    have hle1 := (hband_le 0).trans_eq hc0
    have hemp_a : IsEmpty (TauCeti.bandPair f ha0).snd := ⟨fun x ↦ (hfa x.1).ne' x.2⟩
    let isoW0 := asIso ((TauCeti.bandPair f ha0).singularHomologyπ Vℚ 0)
    have hfb0 := hfin_band 0
    have hfinW0 : Module.Finite ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj Vℚ).obj
          (TopCat.of ↥(f ⁻¹' Icc a 0))) := Module.Finite.equiv isoW0.symm.toLinearEquiv
    rcases hne with ⟨q₀, hq₀⟩
    have hneW : Nonempty (TopCat.of ↥(f ⁻¹' Icc a 0)) := ⟨⟨q₀, (hfa q₀).le, hq₀.le⟩⟩
    have hge1 : Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) 0) =
        Module.finrank ℚ
          ((TauCeti.reducedSingularHomologyFunctor Vℚ 0).obj (TopCat.of ↥(f ⁻¹' Icc a 0))) + 1 :=
      isoW0.symm.toLinearEquiv.finrank_eq.trans
        (reducedH0_finite_and_finrank (TopCat.of ↥(f ⁻¹' Icc a 0))).2
    omega
  have hband_ge2 : ∀ k, 2 ≤ k → Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) k) = 0 :=
    fun k hk ↦ by
      have hle := hband_le k
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [hc2] at hle; omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
        · rw [hc3] at hle; omega
        · rw [negCritCount_eq_zero_of_three_lt f hk3] at hle; omega
  have hband_1 : Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) 1) = g := by
    have heul := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_bandPair_eq Vℚ ha0 hK_a0
      hareg hreg (n := 3) (by simp)
    rw [finrank_Vℚ] at heul
    simp only [ncard_band_neg_eq_negCritCount hfa hreg, Nat.cast_one, one_mul,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at heul
    rw [hband_0, hband_ge2 2 (by omega), hband_ge2 3 (by omega), hc0, hc1, hc2, hc3] at heul
    omega
  exact ⟨hfin_band, hband_0, hband_1, hband_ge2⟩

/-- Step 2 of the Heegaard homology computation: finiteness and rational dimensions of the upper
band pair `(W⁻, M_f) = TauCeti.upperBandPair f ha0`. -/
private lemma zeroSurface_upperBandPair_homology {g : ℕ} {f : 𝕋³ → ℝ} {a b : ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hneg : HasHeegaardNegCounts g f) (hpos0 : posCritCount f 0 = 0)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hfa : ∀ q : 𝕋³, a < f q) (hfb : ∀ q : 𝕋³, f q < b)
    (hareg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f a) (hbreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f b) :
    (∀ n, Module.Finite ℚ (pairMod (TauCeti.upperBandPair f ha0) n)) ∧
      Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 0) = 0 ∧
      Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 1) = 0 ∧
      Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 2) = g ∧
      Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 3) = 1 ∧
      ∀ k, 4 ≤ k → Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) k) = 0 := by
  have hf_cont : Continuous f := hf.contMDiff.continuous
  have hnb0 : -b ≤ -(0 : ℝ) := neg_le_neg hb0
  have hna : -(0 : ℝ) ≤ -a := neg_le_neg ha0
  have hK_a0 : IsCompact (f ⁻¹' Icc a 0) := (isClosed_Icc.preimage hf_cont).isCompact
  have hK_nb0 : IsCompact ((-f) ⁻¹' Icc (-b) (-(0 : ℝ))) :=
    (isClosed_Icc.preimage hf_cont.neg).isCompact
  have hK_0na : IsCompact ((-f) ⁻¹' Icc (-(0 : ℝ)) (-a)) :=
    (isClosed_Icc.preimage hf_cont.neg).isCompact
  have hreg_neg0 : TauCeti.IsRegularValue I₃ 𝓘(ℝ) (-f) (-(0 : ℝ)) :=
    TauCeti.isRegularValue_neg_iff.mpr (by rwa [neg_neg])
  have hreg_nb : TauCeti.IsRegularValue I₃ 𝓘(ℝ) (-f) (-b) :=
    TauCeti.isRegularValue_neg_iff.mpr (by rwa [neg_neg])
  have hreg_na : TauCeti.IsRegularValue I₃ 𝓘(ℝ) (-f) (-a) :=
    TauCeti.isRegularValue_neg_iff.mpr (by rwa [neg_neg])
  rcases hneg with ⟨hc0, hc1, hc2, hc3⟩
  have hfin_up : ∀ n, Module.Finite ℚ (pairMod (TauCeti.upperBandPair f ha0) n) :=
    fun n ↦ hf.finite_singularHomology_upperBandPair Vℚ ha0 hK_a0 hareg hreg n
  have hup_le : ∀ n, Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) n) ≤
      (if n ≤ 3 then negCritCount f (3 - n) else 0) := fun n ↦ by
    have h := hf.finrank_singularHomology_upperBandPair_le Vℚ ha0 hK_a0 hareg hreg n
    rwa [ncard_upperBand_neg_eq hfa n, finrank_Vℚ, mul_one] at h
  have hup_0 : Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 0) = 0 := by
    have h := hup_le 0; simp only [zero_le, ↓reduceIte, Nat.sub_zero, hc3] at h; omega
  have hup_1 : Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 1) = 0 := by
    have h := hup_le 1; simp only [Nat.one_le_ofNat, ↓reduceIte, hc2] at h; omega
  have hup_ge4 : ∀ k, 4 ≤ k → Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) k) = 0 :=
    fun k hk ↦ by have h := hup_le k; simp only [show ¬ k ≤ 3 by omega, ↓reduceIte] at h; omega
  have hup_3 : Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 3) = 1 := by
    have hle1 : Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 3) ≤ 1 := by
      have h := hup_le 3; simp only [le_rfl, ↓reduceIte, Nat.sub_self, hc0] at h; exact h
    let Tpos := TauCeti.TopTriple.ofInclusions (X := TopCat.of 𝕋³)
      (TauCeti.sublevel_mono (-f) hnb0) (TauCeti.sublevel_mono (-f) hna)
    have hfin_pos_in : Module.Finite ℚ (pairMod (TauCeti.TopTriple.innerPair.obj Tpos) 3) :=
      hf.neg.finite_singularHomology_sublevelPair Vℚ hnb0 hK_nb0 hreg_nb hreg_neg0 3
    have hfin_pos_out : Module.Finite ℚ (pairMod (TauCeti.TopTriple.outerPair.obj Tpos) 3) :=
      hf.neg.finite_singularHomology_sublevelPair Vℚ hna hK_0na hreg_neg0 hreg_na 3
    have hinner3 : Module.finrank ℚ (pairMod (TauCeti.sublevelPair (-f) hnb0) 3) = 0 := by
      have h := hf.neg.finrank_singularHomology_sublevelPair_le Vℚ hnb0 hK_nb0 hreg_nb hreg_neg0 3
      rw [ncard_sublevel_neg_three_eq_posCritCount_zero hf hfb hreg, hpos0, zero_mul] at h; omega
    have htot3 : Module.finrank ℚ (pairMod (TauCeti.sublevelPair (-f) (hnb0.trans hna)) 3) = 1 := by
      let isoT := TauCeti.singularHomologyIsoSublevelPair (hnb0.trans hna)
        (fun q ↦ neg_lt_neg (hfb q)) (fun q ↦ (neg_lt_neg (hfa q)).le) Vℚ 3
      rw [← isoT.toLinearEquiv.finrank_eq,
        ModuleCat.finrank_singularHomology_pi_addCircle Vℚ (fun _ : Fin 3 ↦ (1 : ℝ)) 3]
      simp
    have hsub_le :
        Module.finrank ℚ (pairMod (TauCeti.sublevelPair (-f) (hnb0.trans hna)) 3) ≤
          Module.finrank ℚ (pairMod (TauCeti.sublevelPair (-f) hnb0) 3) +
            Module.finrank ℚ (pairMod (TauCeti.sublevelPair (-f) hna) 3) :=
      Tpos.finrank_singularHomology_totalPair_le Vℚ 3
    rw [htot3, hinner3, zero_add] at hsub_le
    have hiso_inc := TauCeti.isIso_singularHomologyMap_bandPairInclusion hf.neg.contMDiff hna
      hK_0na hreg_neg0 Vℚ 3
    have heq_up : Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 3) =
        Module.finrank ℚ (pairMod (TauCeti.sublevelPair (-f) hna) 3) := by
      rw [← TauCeti.bandPair_neg f ha0]
      exact (@asIso _ _ _ _ _ hiso_inc).toLinearEquiv.finrank_eq
    omega
  have hup_2 : Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) 2) = g := by
    have heul := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_upperBandPair_eq Vℚ ha0 hK_a0
      hareg hreg (n := 3) (by simp)
    rw [finrank_Vℚ] at heul
    simp only [ncard_upperBand_neg_eq hfa, Nat.cast_one, one_mul,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at heul
    rw [hup_0, hup_1, hup_3] at heul
    simp only [zero_le, Nat.one_le_ofNat, show (2 : ℕ) ≤ 3 by decide, le_rfl, ↓reduceIte,
      Nat.sub_zero, Nat.sub_self, hc0, hc1, hc2, hc3] at heul
    omega
  exact ⟨hfin_up, hup_0, hup_1, hup_2, hup_3, hup_ge4⟩

/-- Core cobordism-and-triple computation under `HasHeegaardNegCounts g f` and
`posCritCount f 0 = 0`: every rational singular homology group of `zeroSurface f` is
finite-dimensional, with Betti numbers `(1, 2g, 1)` in degrees `(0, 1, 2)` and `0` in all degrees
`k ≥ 3`. -/
private theorem zeroSurface_homology_core {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos0 : posCritCount f 0 = 0) :
    (∀ n : ℕ, Module.Finite ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj Vℚ).obj
        (TopCat.of ↥(zeroSurface f)))) ∧
      TauCeti.bettiNumber ℚ ↥(zeroSurface f) 0 = 1 ∧
      TauCeti.bettiNumber ℚ ↥(zeroSurface f) 1 = 2 * g ∧
      TauCeti.bettiNumber ℚ ↥(zeroSurface f) 2 = 1 ∧
      (∀ k : ℕ, 3 ≤ k → TauCeti.bettiNumber ℚ ↥(zeroSurface f) k = 0) := by
  obtain ⟨a, b, ha0_lt, hb0_lt, hbounds, hareg, hbreg⟩ :=
    exists_strict_bounds hf.contMDiff.continuous
  have ha0 : a ≤ 0 := ha0_lt.le
  have hfa : ∀ q : 𝕋³, a < f q := fun q ↦ (hbounds q).1
  have hfb : ∀ q : 𝕋³, f q < b := fun q ↦ (hbounds q).2
  obtain ⟨hfin_band, hband_0, hband_1, hband_ge2⟩ :=
    zeroSurface_bandPair_homology hf hreg hne hneg ha0 hfa hareg
  obtain ⟨hfin_up, hup_0, hup_1, hup_2, hup_3, hup_ge4⟩ :=
    zeroSurface_upperBandPair_homology hf hreg hneg hpos0 ha0 hb0_lt.le hfa hfb hareg hbreg
  have hband_isZero_ge2 : ∀ k, 2 ≤ k → IsZero (pairMod (TauCeti.bandPair f ha0) k) :=
    fun k hk ↦ by have := hfin_band k; exact isZero_of_finrank_eq_zero _ (hband_ge2 k hk)
  have hup_isZero_0 : IsZero (pairMod (TauCeti.upperBandPair f ha0) 0) := by
    have := hfin_up 0; exact isZero_of_finrank_eq_zero _ hup_0
  have hup_isZero_1 : IsZero (pairMod (TauCeti.upperBandPair f ha0) 1) := by
    have := hfin_up 1; exact isZero_of_finrank_eq_zero _ hup_1
  have hup_isZero_4 : IsZero (pairMod (TauCeti.upperBandPair f ha0) 4) := by
    have := hfin_up 4; exact isZero_of_finrank_eq_zero _ (hup_ge4 4 le_rfl)
  -- Step 3: Long exact sequence of the triple `f ⁻¹' {a} ⊆ zeroSurface f ⊆ f ⁻¹' Icc a 0`.
  have hst : (f ⁻¹' ({a} : Set ℝ) : Set (TopCat.of 𝕋³)) ⊆ zeroSurface f :=
    fun q hq ↦ absurd hq (hfa q).ne'
  have htu : (zeroSurface f : Set (TopCat.of 𝕋³)) ⊆ f ⁻¹' Icc a 0 :=
    fun _ (hq : f _ = 0) ↦ ⟨ha0.trans_eq hq.symm, hq.le⟩
  let Tneg := TauCeti.TopTriple.ofInclusions (X := TopCat.of 𝕋³) hst htu
  have htot_r (k : ℕ) : Module.finrank ℚ (pairMod (TauCeti.TopTriple.totalPair.obj Tneg) k) =
      Module.finrank ℚ (pairMod (TauCeti.bandPair f ha0) k) := by rfl
  have hout_r (k : ℕ) : Module.finrank ℚ (pairMod (TauCeti.TopTriple.outerPair.obj Tneg) k) =
      Module.finrank ℚ (pairMod (TauCeti.upperBandPair f ha0) k) := by rfl
  have hemp_in : IsEmpty (TopPair.ofInclusion hst).snd := ⟨fun x ↦ (hfa x.1).ne' x.2⟩
  let isoM (n : ℕ) := asIso ((TopPair.ofInclusion hst).singularHomologyπ Vℚ n)
  have hfin_inner : ∀ n, Module.Finite ℚ (pairMod (TauCeti.TopTriple.innerPair.obj Tneg) n) :=
    fun n ↦ by
      have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (Tneg.singularHomology_exact_inner Vℚ (n + 1) n rfl)
      dsimp only at hexact
      have hfu : FiniteDimensional ℚ (pairMod (TauCeti.TopTriple.outerPair.obj Tneg) (n + 1)) :=
        hfin_up (n + 1)
      have hfb : FiniteDimensional ℚ (pairMod (TauCeti.TopTriple.totalPair.obj Tneg) n) :=
        hfin_band n
      exact TauCeti.finiteDimensional_of_exact hexact
  have hfin_M : ∀ n, Module.Finite ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj Vℚ).obj
        (TopCat.of ↥(zeroSurface f))) := fun n ↦ by
    have hfi : Module.Finite ℚ (pairMod (TopPair.ofInclusion hst) n) := hfin_inner n
    exact Module.Finite.equiv (isoM n).symm.toLinearEquiv
  have hbetti_eq : ∀ n, TauCeti.bettiNumber ℚ ↥(zeroSurface f) n =
      Module.finrank ℚ (pairMod (TauCeti.TopTriple.innerPair.obj Tneg) n) := fun n ↦ by
    rw [TauCeti.bettiNumber_def]; exact (isoM n).toLinearEquiv.finrank_eq
  have hiso0 : IsIso (TopPair.singularHomologyMap (TauCeti.TopTriple.innerToTotal.app Tneg) Vℚ 0) :=
    Tneg.isIso_singularHomologyMap_innerToTotal_of_isZero Vℚ 0 hup_isZero_0 hup_isZero_1
  have hb0_eq : TauCeti.bettiNumber ℚ ↥(zeroSurface f) 0 = 1 := by
    rw [hbetti_eq 0, (@asIso _ _ _ _ _ hiso0).toLinearEquiv.finrank_eq]; exact hband_0
  have hiso2 : IsIso (Tneg.singularHomologyδ Vℚ 3 2 rfl) :=
    Tneg.isIso_singularHomologyδ_of_isZero Vℚ 3 2 (hband_isZero_ge2 3 (by omega))
      (hband_isZero_ge2 2 (by omega)) rfl
  have hb2_eq : TauCeti.bettiNumber ℚ ↥(zeroSurface f) 2 = 1 := by
    rw [hbetti_eq 2, ← (@asIso _ _ _ _ _ hiso2).toLinearEquiv.finrank_eq]; exact hup_3
  have hb_ge3 : ∀ k, 3 ≤ k → TauCeti.bettiNumber ℚ ↥(zeroSurface f) k = 0 := fun k hk ↦ by
    have hisok : IsIso (Tneg.singularHomologyδ Vℚ (k + 1) k rfl) :=
      Tneg.isIso_singularHomologyδ_of_isZero Vℚ (k + 1) k (hband_isZero_ge2 (k + 1) (by omega))
        (hband_isZero_ge2 k (by omega)) rfl
    rw [hbetti_eq k, ← (@asIso _ _ _ _ _ hisok).toLinearEquiv.finrank_eq]
    exact hup_ge4 (k + 1) (by omega)
  have hb1_eq : TauCeti.bettiNumber ℚ ↥(zeroSurface f) 1 = 2 * g := by
    have heul := Tneg.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_eq Vℚ 3
      (fun i _ ↦ hfin_inner i) (fun i _ ↦ hfin_up i) hup_isZero_4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at heul
    rw [← hbetti_eq 0, ← hbetti_eq 1, ← hbetti_eq 2, ← hbetti_eq 3,
      htot_r 0, htot_r 1, htot_r 2, htot_r 3, hout_r 0, hout_r 1, hout_r 2, hout_r 3,
      hband_0, hband_1, hband_ge2 2 (by omega), hband_ge2 3 (by omega),
      hb0_eq, hb2_eq, hb_ge3 3 le_rfl, hup_0, hup_1, hup_2, hup_3] at heul
    omega
  exact ⟨hfin_M, hb0_eq, hb1_eq, hb2_eq, hb_ge3⟩

/-- If `f : 𝕋³ → ℝ` is Morse with regular value `0`, nonempty `zeroSurface f`,
`HasHeegaardNegCounts g f`, and `posCritCount f 0 = 0`, then `↥(zeroSurface f)` is a
path-connected space. -/
theorem pathConnectedSpace_zeroSurface_of_posCritCount_zero {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos0 : posCritCount f 0 = 0) :
    PathConnectedSpace ↥(zeroSurface f) := by
  obtain ⟨hfin, hb0, -, -, -⟩ := zeroSurface_homology_core hf hreg hne hneg hpos0
  have hf0 := hfin 0
  have hneS : Nonempty (TopCat.of ↥(zeroSurface f)) := hne.to_subtype
  obtain ⟨hred, heq⟩ := reducedH0_finite_and_finrank (TopCat.of ↥(zeroSurface f))
  rw [TauCeti.bettiNumber_def] at hb0
  have h1 : Module.finrank ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj Vℚ).obj
        (TopCat.of ↥(zeroSurface f))) = 1 := hb0
  exact TauCeti.pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero
    (isZero_of_finrank_eq_zero
      ((TauCeti.reducedSingularHomologyFunctor Vℚ 0).obj (TopCat.of ↥(zeroSurface f))) (by omega))

/-- If `f : 𝕋³ → ℝ` is Morse with regular value `0`, nonempty `zeroSurface f`,
`HasHeegaardNegCounts g f`, and `posCritCount f 0 = 0`, then `zeroSurface f` is path-connected. -/
theorem isPathConnected_zeroSurface_of_posCritCount_zero {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos0 : posCritCount f 0 = 0) :
    IsPathConnected (zeroSurface f) :=
  isPathConnected_iff_pathConnectedSpace.mpr
    (pathConnectedSpace_zeroSurface_of_posCritCount_zero hf hreg hne hneg hpos0)

/-- If `f : 𝕋³ → ℝ` is Morse with regular value `0`, nonempty `zeroSurface f`,
`HasHeegaardNegCounts g f`, and `posCritCount f 0 = 0`, then `TauCeti.surfaceGenus` of
`zeroSurface f` equals `g`. -/
theorem surfaceGenus_zeroSurface_eq_of_posCritCount_zero {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos0 : posCritCount f 0 = 0) :
    TauCeti.surfaceGenus ↥(zeroSurface f) = g := by
  obtain ⟨-, -, hb1, -, -⟩ := zeroSurface_homology_core hf hreg hne hneg hpos0
  rw [TauCeti.surfaceGenus_def, ← TauCeti.bettiNumber_def, hb1, Nat.mul_div_right g two_pos]

/-- Subspace path-connectedness of a Heegaard level surface `zeroSurface f ⊆ 𝕋³`. -/
theorem pathConnectedSpace_zeroSurface_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    PathConnectedSpace ↥(zeroSurface f) :=
  pathConnectedSpace_zeroSurface_of_posCritCount_zero hf hreg hne hneg hpos.1

/-- Path-connectedness of a Heegaard level surface `zeroSurface f ⊆ 𝕋³`. -/
theorem isPathConnected_zeroSurface_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    IsPathConnected (zeroSurface f) :=
  isPathConnected_zeroSurface_of_posCritCount_zero hf hreg hne hneg hpos.1

/-- Connectedness of a Heegaard level surface `zeroSurface f ⊆ 𝕋³`. -/
theorem isConnected_zeroSurface_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    IsConnected (zeroSurface f) :=
  (isPathConnected_zeroSurface_of_hasHeegaardCounts hf hreg hne hneg hpos).isConnected

/-- Finite-dimensionality of rational singular homology `H_n(zeroSurface f; ℚ)` in every degree `n`
for a Heegaard level surface on `𝕋³`. -/
theorem finite_singularHomology_zeroSurface_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) (n : ℕ) :
    Module.Finite ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥(zeroSurface f))) :=
  (zeroSurface_homology_core hf hreg hne hneg hpos.1).1 n

/-- Zeroth rational Betti number `dim_ℚ H₀(zeroSurface f; ℚ) = 1` of a Heegaard level surface. -/
theorem bettiNumber_zeroSurface_zero_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    TauCeti.bettiNumber ℚ ↥(zeroSurface f) 0 = 1 :=
  (zeroSurface_homology_core hf hreg hne hneg hpos.1).2.1

/-- First rational Betti number `dim_ℚ H₁(zeroSurface f; ℚ) = 2 * g` of a genus-`g` Heegaard level
surface on `𝕋³`. -/
theorem bettiNumber_zeroSurface_one_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    TauCeti.bettiNumber ℚ ↥(zeroSurface f) 1 = 2 * g :=
  (zeroSurface_homology_core hf hreg hne hneg hpos.1).2.2.1

/-- Second rational Betti number `dim_ℚ H₂(zeroSurface f; ℚ) = 1` of a Heegaard level surface. -/
theorem bettiNumber_zeroSurface_two_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    TauCeti.bettiNumber ℚ ↥(zeroSurface f) 2 = 1 :=
  (zeroSurface_homology_core hf hreg hne hneg hpos.1).2.2.2.1

/-- Vanishing of rational Betti numbers `dim_ℚ H_k(zeroSurface f; ℚ) = 0` in all degrees `k ≥ 3`
for a Heegaard level surface on `𝕋³`. -/
theorem bettiNumber_zeroSurface_eq_zero_of_three_le_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) {k : ℕ} (hk : 3 ≤ k) :
    TauCeti.bettiNumber ℚ ↥(zeroSurface f) k = 0 :=
  (zeroSurface_homology_core hf hreg hne hneg hpos.1).2.2.2.2 k hk

/-- Third rational Betti number `dim_ℚ H₃(zeroSurface f; ℚ) = 0` of a Heegaard level surface. -/
theorem bettiNumber_zeroSurface_three_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    TauCeti.bettiNumber ℚ ↥(zeroSurface f) 3 = 0 :=
  bettiNumber_zeroSurface_eq_zero_of_three_le_of_hasHeegaardCounts hf hreg hne hneg hpos le_rfl

/-- Homological surface genus `TauCeti.surfaceGenus ↥(zeroSurface f) = g` of a genus-`g` Heegaard
level surface on `𝕋³`. -/
theorem surfaceGenus_zeroSurface_eq_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    TauCeti.surfaceGenus ↥(zeroSurface f) = g :=
  surfaceGenus_zeroSurface_eq_of_posCritCount_zero hf hreg hne hneg hpos.1

/-- **Connectedness, Rational Betti Numbers, and Homological Surface Genus of Heegaard Level
Surfaces**: if `f : 𝕋³ → ℝ` is Morse with regular value `0`, nonempty `zeroSurface f`, and genus-`g`
Heegaard critical-point counts below and above zero, then `zeroSurface f` is path-connected and
connected, has rational Betti numbers `(1, 2g, 1, 0)`, and has homological surface genus `g`. -/
theorem heegaard_zeroSurface_homology_and_genus {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hne : (zeroSurface f).Nonempty) (hneg : HasHeegaardNegCounts g f)
    (hpos : HasHeegaardPosCounts g f) :
    (IsPathConnected (zeroSurface f) ∧ IsConnected (zeroSurface f)) ∧
      (TauCeti.bettiNumber ℚ ↥(zeroSurface f) 0 = 1 ∧
        TauCeti.bettiNumber ℚ ↥(zeroSurface f) 1 = 2 * g ∧
        TauCeti.bettiNumber ℚ ↥(zeroSurface f) 2 = 1 ∧
        TauCeti.bettiNumber ℚ ↥(zeroSurface f) 3 = 0) ∧
      TauCeti.surfaceGenus ↥(zeroSurface f) = g :=
  ⟨⟨isPathConnected_zeroSurface_of_hasHeegaardCounts hf hreg hne hneg hpos,
    isConnected_zeroSurface_of_hasHeegaardCounts hf hreg hne hneg hpos⟩,
   ⟨bettiNumber_zeroSurface_zero_of_hasHeegaardCounts hf hreg hne hneg hpos,
    bettiNumber_zeroSurface_one_of_hasHeegaardCounts hf hreg hne hneg hpos,
    bettiNumber_zeroSurface_two_of_hasHeegaardCounts hf hreg hne hneg hpos,
    bettiNumber_zeroSurface_three_of_hasHeegaardCounts hf hreg hne hneg hpos⟩,
   surfaceGenus_zeroSurface_eq_of_hasHeegaardCounts hf hreg hne hneg hpos⟩

/-- **Heegaard genus lower bound on `𝕋³`**: every Morse function `f : 𝕋³ → ℝ` with regular value `0`
and genus-`g` Heegaard counts both below and above zero satisfies `3 ≤ g` (since `c₁(f) = g` bounds
`dim_ℚ H₁(𝕋³; ℚ) = 3` from above). -/
theorem three_le_of_hasHeegaardCounts {g : ℕ} {f : 𝕋³ → ℝ}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hneg : HasHeegaardNegCounts g f) (hpos : HasHeegaardPosCounts g f) :
    3 ≤ g := by
  have hfin : (TauCeti.criticalPoints I₃ f).Finite := hf.finite_criticalPoints
  have hpart : {q ∈ TauCeti.criticalPoints I₃ f | TauCeti.manifoldMorseIndex I₃ f q = 1} =
      {q ∈ TauCeti.criticalPoints I₃ f | f q < 0 ∧ TauCeti.manifoldMorseIndex I₃ f q = 1} ∪
        {q ∈ TauCeti.criticalPoints I₃ f | 0 < f q ∧ TauCeti.manifoldMorseIndex I₃ f q = 1} := by
    ext q
    simp only [mem_sep_iff, mem_union]
    refine ⟨fun ⟨hq, h1⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hq, _, h1⟩ ↦ ⟨hq, h1⟩)
      (fun ⟨hq, _, h1⟩ ↦ ⟨hq, h1⟩)⟩
    have hne0 : f q ≠ 0 := fun h0 ↦
      TauCeti.isRegularValue_iff_notMem_image_criticalPoints.mp hreg ⟨q, hq, h0⟩
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact Or.inl ⟨hq, hlt, h1⟩
    · exact Or.inr ⟨hq, hgt, h1⟩
  have hdisj : Disjoint
      {q ∈ TauCeti.criticalPoints I₃ f | f q < 0 ∧ TauCeti.manifoldMorseIndex I₃ f q = 1}
      {q ∈ TauCeti.criticalPoints I₃ f | 0 < f q ∧ TauCeti.manifoldMorseIndex I₃ f q = 1} :=
    disjoint_left.mpr fun q ⟨_, hlt, _⟩ ⟨_, hgt, _⟩ ↦ hlt.not_gt hgt
  have hc1_tot : (TauCeti.criticalCount I₃ f 1).toNat = g := by
    rw [TauCeti.criticalCount_def, ← ncard_def, hpart,
      ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1),
      ← negCritCount_def, ← posCritCount_def, hneg.2.1, hpos.2.1, add_zero]
  have hmorse := hf.finrank_singularHomology_le Vℚ 1
  have htor := ModuleCat.finrank_singularHomology_pi_addCircle Vℚ (fun _ : Fin 3 ↦ (1 : ℝ)) 1
  rw [htor, hc1_tot, finrank_Vℚ] at hmorse
  simpa using hmorse

/-- Antiperiodic Heegaard path-connectedness corollary: nonemptiness of `zeroSurface f` and
`HasHeegaardPosCounts g f` hold automatically when `f` is `v₀`-antiperiodic. -/
theorem isPathConnected_zeroSurface_of_antiperiodic {g : ℕ} {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hanti : Function.Antiperiodic f v₀) (hneg : HasHeegaardNegCounts g f) :
    IsPathConnected (zeroSurface f) :=
  isPathConnected_zeroSurface_of_hasHeegaardCounts hf hreg
    (nonempty_zeroSurface_of_antiperiodic hf.contMDiff.continuous hanti) hneg
    (hasHeegaardPosCounts_of_antiperiodic hf hanti hneg)

/-- Antiperiodic Heegaard connectedness corollary. -/
theorem isConnected_zeroSurface_of_antiperiodic {g : ℕ} {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hanti : Function.Antiperiodic f v₀) (hneg : HasHeegaardNegCounts g f) :
    IsConnected (zeroSurface f) :=
  (isPathConnected_zeroSurface_of_antiperiodic hf hreg hanti hneg).isConnected

/-- Antiperiodic Heegaard first Betti number corollary:
`TauCeti.bettiNumber ℚ ↥(zeroSurface f) 1 = 2 * g`. -/
theorem bettiNumber_zeroSurface_one_of_antiperiodic {g : ℕ} {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hanti : Function.Antiperiodic f v₀) (hneg : HasHeegaardNegCounts g f) :
    TauCeti.bettiNumber ℚ ↥(zeroSurface f) 1 = 2 * g :=
  bettiNumber_zeroSurface_one_of_hasHeegaardCounts hf hreg
    (nonempty_zeroSurface_of_antiperiodic hf.contMDiff.continuous hanti) hneg
    (hasHeegaardPosCounts_of_antiperiodic hf hanti hneg)

/-- Antiperiodic Heegaard surface-genus corollary: if `f : 𝕋³ → ℝ` is Morse with regular value `0`,
`v₀`-antiperiodic, and satisfies `HasHeegaardNegCounts g f`, then
`TauCeti.surfaceGenus ↥(zeroSurface f) = g`. -/
theorem surfaceGenus_zeroSurface_eq_of_antiperiodic {g : ℕ} {f : 𝕋³ → ℝ} {v₀ : 𝕋³}
    (hf : TauCeti.IsMorse I₃ f) (hreg : TauCeti.IsRegularValue I₃ 𝓘(ℝ) f 0)
    (hanti : Function.Antiperiodic f v₀) (hneg : HasHeegaardNegCounts g f) :
    TauCeti.surfaceGenus ↥(zeroSurface f) = g :=
  surfaceGenus_zeroSurface_eq_of_hasHeegaardCounts hf hreg
    (nonempty_zeroSurface_of_antiperiodic hf.contMDiff.continuous hanti) hneg
    (hasHeegaardPosCounts_of_antiperiodic hf hanti hneg)

end HeegaardSurfaceHomology

/-! ### Section 3: Standard Lean axioms Level-Surface Witnesses (`unitTorusCos` Genus `3` and
  Shifted Sphere) -/

section CosineSumWitnesses

/-- The standard cosine-sum potential `f_P : 𝕋³ → ℝ` (`q ↦ ∑ i : Fin 3, cos(2π qᵢ)`), defined via
`TauCeti.torusCos` with unit periods `(1, 1, 1)` (the Schwarz P nodal surface potential). -/
noncomputable def unitTorusCos : 𝕋³ → ℝ :=
  TauCeti.torusCos (fun _ : Fin 3 ↦ (1 : ℝ))

lemma unitTorusCos_def : unitTorusCos = TauCeti.torusCos (fun _ : Fin 3 ↦ (1 : ℝ)) := by rfl

@[simp, grind =] theorem unitTorusCos_torusProj (x : E₃) :
    unitTorusCos (torusProj x) = ∑ i : Fin 3, Real.cos (2 * Real.pi * x i) := by
  have hp : torusProj x = fun i : Fin 3 ↦ (x i : AddCircle (1 : ℝ)) := by ext i; simp
  rw [unitTorusCos_def, hp]
  simpa only [div_one] using TauCeti.torusCos_coe (fun _ : Fin 3 ↦ (1 : ℝ)) (WithLp.ofLp x)

/-- `unitTorusCos` coincides with `descendToTorus` of `x ↦ ∑ i : Fin 3, cos(2π xᵢ)`. -/
theorem unitTorusCos_eq_descendToTorus :
    unitTorusCos = descendToTorus (fun x : E₃ ↦ ∑ i : Fin 3, Real.cos (2 * Real.pi * x i))
      (fun z x ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp only [PiLp.add_apply, intVec_apply]
        have hper : Real.cos (2 * Real.pi * x i + (z i : ℝ) * (2 * Real.pi)) =
            Real.cos (2 * Real.pi * x i) := Real.cos_add_int_mul_two_pi (2 * Real.pi * x i) (z i)
        simpa [mul_add, mul_comm] using hper) :=
  eq_descendToTorus_of_comp _ unitTorusCos_torusProj

/-- `unitTorusCos` is a smooth Morse function on `𝕋³`. -/
theorem isMorse_unitTorusCos : TauCeti.IsMorse I₃ unitTorusCos :=
  TauCeti.isMorse_torusCos (fun _ : Fin 3 ↦ (1 : ℝ))

/-- At every critical point `q` of `unitTorusCos`, its value equals `2 * j - 3` where
`j = manifoldMorseIndex I₃ unitTorusCos q ∈ {0, 1, 2, 3}` counts zero coordinates of `q`. -/
theorem unitTorusCos_eq_of_mem_criticalPoints {q : 𝕋³}
    (hq : q ∈ TauCeti.criticalPoints I₃ unitTorusCos) :
    unitTorusCos q = 2 * (TauCeti.manifoldMorseIndex I₃ unitTorusCos q : ℝ) - 3 := by
  classical
  have hcrit := (TauCeti.mem_criticalPoints_torusCos_iff (fun _ : Fin 3 ↦ (1 : ℝ))).mp hq
  have hidx := TauCeti.manifoldMorseIndex_torusCos (fun _ : Fin 3 ↦ (1 : ℝ)) hq
  rw [← unitTorusCos_def] at hidx
  set s : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 ↦ q i = 0)
  have hs_card : s.card = TauCeti.manifoldMorseIndex I₃ unitTorusCos q := by
    rw [hidx, ← ncard_coe_finset]
    congr 1; ext i; simp [s]
  have hterm : ∀ i : Fin 3,
      (AddCircle.toCircle (q i) : ℂ).re = if i ∈ s then 1 else -1 := fun i ↦ by
    by_cases hi : i ∈ s
    · have h0 : q i = 0 := (Finset.mem_filter.mp hi).2
      simp [hi, h0]
    · have hne0 : q i ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      have hhalf : q i = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := (hcrit i).resolve_left hne0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hhalf]
      have hpi : 2 * Real.pi / (1 : ℝ) * (1 / 2 : ℝ) = Real.pi := by ring
      rw [AddCircle.re_toCircle_coe, hpi, Real.cos_pi]
  have hsc_card : s.card + sᶜ.card = 3 := by simp
  conv_lhs => rw [unitTorusCos_def, TauCeti.torusCos_def]
  simp_rw [hterm]
  rw [← Finset.sum_add_sum_compl s]
  have hsum1 : ∑ i ∈ s, (if i ∈ s then (1 : ℝ) else -1) = (s.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum2 : ∑ i ∈ sᶜ, (if i ∈ s then (1 : ℝ) else -1) = -(sᶜ.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hi),
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hsum1, hsum2, hs_card]
  have hcompl : (sᶜ.card : ℝ) = 3 - (TauCeti.manifoldMorseIndex I₃ unitTorusCos q : ℝ) := by
    have hcast : ((s.card + sᶜ.card : ℕ) : ℝ) = 3 := by exact_mod_cast hsc_card
    push_cast [hs_card] at hcast
    linarith
  linarith

/-- `0` is a regular value of `unitTorusCos` (all `8` critical values `2j - 3 ∈ {-3, -1, 1, 3}` are
odd integers, hence nonzero). -/
theorem isRegularValue_unitTorusCos_zero : TauCeti.IsRegularValue I₃ 𝓘(ℝ) unitTorusCos 0 := by
  rw [TauCeti.isRegularValue_iff_notMem_image_criticalPoints]
  rintro ⟨q, hq, hfq⟩
  rw [unitTorusCos_eq_of_mem_criticalPoints hq] at hfq
  have hnat : (2 * TauCeti.manifoldMorseIndex I₃ unitTorusCos q : ℕ) = 3 := by
    exact_mod_cast (show (2 * (TauCeti.manifoldMorseIndex I₃ unitTorusCos q : ℝ)) = 3 by linarith)
  omega

/-- `unitTorusCos` is antiperiodic under the half-period diagonal shift
`torusProj (WithLp.toLp 2 fun _ ↦ 1 / 2)`. -/
theorem unitTorusCos_antiperiodic :
    Function.Antiperiodic unitTorusCos (torusProj (WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
  fun q ↦ by
    rw [unitTorusCos_def, TauCeti.torusCos_def, TauCeti.torusCos_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhalf : torusProj (WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 2 : ℝ)) i =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := torusProj_apply _ i
    rw [Pi.add_apply, hhalf, AddCircle.toCircle_add,
      show ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) / 2 : ℝ) from rfl,
      AddCircle.toCircle_half_period one_ne_zero]
    simp

/-- `unitTorusCos` has genus-`3` Heegaard critical-point counts below zero:
`(c₀⁻, c₁⁻, c₂⁻, c₃⁻) = (1, 3, 0, 0)`. -/
theorem hasHeegaardNegCounts_three_unitTorusCos : HasHeegaardNegCounts 3 unitTorusCos := by
  have hcount : ∀ i : ℕ, negCritCount unitTorusCos i =
      if i < 2 then (Nat.choose 3 i) else 0 := fun i ↦ by
    rw [negCritCount_def]
    split_ifs with hi
    · have hset : {q ∈ TauCeti.criticalPoints I₃ unitTorusCos |
          unitTorusCos q < 0 ∧ TauCeti.manifoldMorseIndex I₃ unitTorusCos q = i} =
          {q ∈ TauCeti.criticalPoints I₃ unitTorusCos |
            TauCeti.manifoldMorseIndex I₃ unitTorusCos q = i} := by
        ext q
        simp only [mem_sep_iff]
        refine ⟨fun ⟨hq, _, hidx⟩ ↦ ⟨hq, hidx⟩, fun ⟨hq, hidx⟩ ↦ ⟨hq, ?_, hidx⟩⟩
        rw [unitTorusCos_eq_of_mem_criticalPoints hq, hidx]
        have hi_le : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hi
        linarith
      rw [hset, ncard_def, ← TauCeti.criticalCount_def, unitTorusCos_def,
        TauCeti.criticalCount_torusCos]
      simp
    · have hemp : {q ∈ TauCeti.criticalPoints I₃ unitTorusCos |
          unitTorusCos q < 0 ∧ TauCeti.manifoldMorseIndex I₃ unitTorusCos q = i} = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun q ⟨hq, hlt, hidx⟩ ↦ ?_
        rw [unitTorusCos_eq_of_mem_criticalPoints hq, hidx] at hlt
        have hi_ge : (2 : ℝ) ≤ i := by exact_mod_cast (not_lt.mp hi)
        linarith
      rw [hemp, ncard_empty]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hcount] <;> decide

/-- `unitTorusCos` has genus-`3` Heegaard critical-point counts above zero:
`(c₀⁺, c₁⁺, c₂⁺, c₃⁺) = (0, 0, 3, 1)`. -/
theorem hasHeegaardPosCounts_three_unitTorusCos : HasHeegaardPosCounts 3 unitTorusCos :=
  hasHeegaardPosCounts_of_antiperiodic isMorse_unitTorusCos unitTorusCos_antiperiodic
    hasHeegaardNegCounts_three_unitTorusCos

/-- The zero-level surface `zeroSurface unitTorusCos` is nonempty. -/
theorem nonempty_zeroSurface_unitTorusCos : (zeroSurface unitTorusCos).Nonempty :=
  nonempty_zeroSurface_of_antiperiodic isMorse_unitTorusCos.contMDiff.continuous
    unitTorusCos_antiperiodic

/-- The Schwarz P cosine-sum surface `zeroSurface unitTorusCos ⊆ 𝕋³` is path-connected. -/
theorem isPathConnected_zeroSurface_unitTorusCos : IsPathConnected (zeroSurface unitTorusCos) :=
  isPathConnected_zeroSurface_of_antiperiodic isMorse_unitTorusCos isRegularValue_unitTorusCos_zero
    unitTorusCos_antiperiodic hasHeegaardNegCounts_three_unitTorusCos

/-- The Schwarz P cosine-sum surface `zeroSurface unitTorusCos ⊆ 𝕋³` is connected. -/
theorem isConnected_zeroSurface_unitTorusCos : IsConnected (zeroSurface unitTorusCos) :=
  isPathConnected_zeroSurface_unitTorusCos.isConnected

/-- The Schwarz P cosine-sum surface `zeroSurface unitTorusCos` has first rational Betti number
`dim_ℚ H₁(M_{f_P}; ℚ) = 6`. -/
theorem bettiNumber_zeroSurface_unitTorusCos_one :
    TauCeti.bettiNumber ℚ ↥(zeroSurface unitTorusCos) 1 = 6 :=
  bettiNumber_zeroSurface_one_of_antiperiodic isMorse_unitTorusCos isRegularValue_unitTorusCos_zero
    unitTorusCos_antiperiodic hasHeegaardNegCounts_three_unitTorusCos

/-- The Schwarz P cosine-sum surface `zeroSurface unitTorusCos` has homological surface genus `3`
(achieving the sharp minimum Heegaard genus `3` of `𝕋³`). -/
theorem surfaceGenus_zeroSurface_unitTorusCos :
    TauCeti.surfaceGenus ↥(zeroSurface unitTorusCos) = 3 :=
  surfaceGenus_zeroSurface_eq_of_antiperiodic isMorse_unitTorusCos isRegularValue_unitTorusCos_zero
    unitTorusCos_antiperiodic hasHeegaardNegCounts_three_unitTorusCos

/-! #### Second Witness (under standard Lean axioms): Shifted Cosine-Sum Level Sphere (`g = 0`) and
  Sharpness -/

private lemma fderiv_add_const_eq (G : (Fin 3 → ℝ) → ℝ) (c : ℝ) :
    fderiv ℝ (fun y ↦ G y + c) = fderiv ℝ G := by
  ext y v
  by_cases hG : DifferentiableAt ℝ G y
  · rw [(hG.hasFDerivAt.add_const c).fderiv]
  · have hGc : ¬ DifferentiableAt ℝ (fun z ↦ G z + c) y := fun h ↦
      hG (by simpa using h.sub_const c)
    rw [fderiv_zero_of_not_differentiableAt hGc, fderiv_zero_of_not_differentiableAt hG]

private lemma criticalPoints_add_const (f : 𝕋³ → ℝ) (c : ℝ) :
    TauCeti.criticalPoints I₃ (fun q ↦ f q + c) = TauCeti.criticalPoints I₃ f := by
  ext q
  rw [TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero,
    TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero,
    show (fun p ↦ f p + c) ∘ (extChartAt I₃ q).symm =
      fun y ↦ (f ∘ (extChartAt I₃ q).symm) y + c from rfl,
    fderiv_add_const_eq]

private lemma hessianQuadraticForm_add_const (f : 𝕋³ → ℝ) (c : ℝ) (q : 𝕋³) :
    TauCeti.hessianQuadraticForm ((fun p ↦ f p + c) ∘ (extChartAt I₃ q).symm)
        (extChartAt I₃ q q) =
      TauCeti.hessianQuadraticForm (f ∘ (extChartAt I₃ q).symm) (extChartAt I₃ q q) := by
  ext v
  simp only [TauCeti.hessianQuadraticForm_apply,
    show (fun p ↦ f p + c) ∘ (extChartAt I₃ q).symm =
      fun y ↦ (f ∘ (extChartAt I₃ q).symm) y + c from rfl,
    fderiv_add_const_eq]

private lemma manifoldMorseIndex_add_const (f : 𝕋³ → ℝ) (c : ℝ) (q : 𝕋³) :
    TauCeti.manifoldMorseIndex I₃ (fun p ↦ f p + c) q = TauCeti.manifoldMorseIndex I₃ f q := by
  rw [TauCeti.manifoldMorseIndex_def, TauCeti.manifoldMorseIndex_def, TauCeti.morseIndex_def,
    TauCeti.morseIndex_def, hessianQuadraticForm_add_const]

private lemma isMorse_add_const {f : 𝕋³ → ℝ} (hf : TauCeti.IsMorse I₃ f) (c : ℝ) :
    TauCeti.IsMorse I₃ (fun q ↦ f q + c) := by
  refine TauCeti.isMorse_iff.mpr ⟨hf.contMDiff.add contMDiff_const, fun q hcrit ↦ ?_⟩
  have hcrit' : fderiv ℝ (f ∘ (extChartAt I₃ q).symm) (extChartAt I₃ q q) = 0 := by
    rwa [show (fun p ↦ f p + c) ∘ (extChartAt I₃ q).symm =
      fun y ↦ (f ∘ (extChartAt I₃ q).symm) y + c from rfl, fderiv_add_const_eq] at hcrit
  have hnd := (TauCeti.isManifoldNondegenerateCriticalPoint_iff I₃).mp
    (hf.isManifoldNondegenerateCriticalPoint hcrit')
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff,
    TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
  exact ⟨hnd.contDiffAt.add contDiffAt_const, hcrit,
    (hessianQuadraticForm_add_const f c q).symm ▸ hnd.hessianQuadraticForm_nondegenerate⟩

/-- Shifted cosine-sum potential `q ↦ unitTorusCos q + 2` on `𝕋³`, isolating the unique index-`0`
global minimum (value `-1 < 0`) from the remaining `7` critical points (values `1, 3, 5 > 0`). -/
noncomputable def shiftedUnitTorusCos (q : 𝕋³) : ℝ :=
  unitTorusCos q + 2

lemma shiftedUnitTorusCos_def (q : 𝕋³) : shiftedUnitTorusCos q = unitTorusCos q + 2 := by rfl

/-- `shiftedUnitTorusCos` is a smooth Morse function on `𝕋³`. -/
theorem isMorse_shiftedUnitTorusCos : TauCeti.IsMorse I₃ shiftedUnitTorusCos :=
  isMorse_add_const isMorse_unitTorusCos 2

/-- `0` is a regular value of `shiftedUnitTorusCos` (its critical values are `-1, 1, 3, 5`). -/
theorem isRegularValue_shiftedUnitTorusCos_zero :
    TauCeti.IsRegularValue I₃ 𝓘(ℝ) shiftedUnitTorusCos 0 := by
  rw [TauCeti.isRegularValue_iff_notMem_image_criticalPoints, show shiftedUnitTorusCos =
    fun q ↦ unitTorusCos q + 2 from rfl, criticalPoints_add_const unitTorusCos 2]
  rintro ⟨q, hq, hfq⟩
  dsimp only at hfq
  rw [unitTorusCos_eq_of_mem_criticalPoints hq] at hfq
  have hnat : (2 * TauCeti.manifoldMorseIndex I₃ unitTorusCos q : ℕ) = 1 := by
    exact_mod_cast (show (2 * (TauCeti.manifoldMorseIndex I₃ unitTorusCos q : ℝ)) = 1 by linarith)
  omega

/-- The zero-level set `zeroSurface shiftedUnitTorusCos` is nonempty (`shiftedUnitTorusCos` takes
value `-1` at `(1/2, 1/2, 1/2)` and `5` at `0`). -/
theorem nonempty_zeroSurface_shiftedUnitTorusCos :
    (zeroSurface shiftedUnitTorusCos).Nonempty := by
  set x₁ : E₃ := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 2 : ℝ)
  set φ : ℝ → ℝ := fun t ↦ shiftedUnitTorusCos (torusProj (t • x₁))
  have hφ : Continuous φ := isMorse_shiftedUnitTorusCos.contMDiff.continuous.comp
    (continuous_torusProj.comp (continuous_id.smul continuous_const))
  have hφ0 : φ 0 = 5 := by
    simp [φ, shiftedUnitTorusCos_def, Fin.sum_univ_three]
    norm_num
  have hφ1 : φ 1 = -1 := by
    have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    simp only [φ, one_smul, shiftedUnitTorusCos_def, unitTorusCos_torusProj, x₁,
      WithLp.ofLp_toLp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, hcos]
    norm_num
  have hmem : (0 : ℝ) ∈ Icc (φ 1) (φ 0) := ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hφ.continuousOn hmem
  exact ⟨torusProj (t • x₁), ht⟩

/-- `shiftedUnitTorusCos` has genus-`0` Heegaard counts below zero:
`(c₀⁻, c₁⁻, c₂⁻, c₃⁻) = (1, 0, 0, 0)`. -/
theorem hasHeegaardNegCounts_zero_shiftedUnitTorusCos :
    HasHeegaardNegCounts 0 shiftedUnitTorusCos := by
  have hcount : ∀ i : ℕ, negCritCount shiftedUnitTorusCos i = if i = 0 then 1 else 0 := fun i ↦ by
    rw [negCritCount_def, show shiftedUnitTorusCos = fun q ↦ unitTorusCos q + 2 from rfl,
      criticalPoints_add_const unitTorusCos 2]
    simp_rw [manifoldMorseIndex_add_const unitTorusCos 2]
    split_ifs with hi
    · subst hi
      have hset : {q ∈ TauCeti.criticalPoints I₃ unitTorusCos |
          unitTorusCos q + 2 < 0 ∧ TauCeti.manifoldMorseIndex I₃ unitTorusCos q = 0} =
          {q ∈ TauCeti.criticalPoints I₃ unitTorusCos |
            TauCeti.manifoldMorseIndex I₃ unitTorusCos q = 0} := by
        ext q
        simp only [mem_sep_iff]
        refine ⟨fun ⟨hq, _, h0⟩ ↦ ⟨hq, h0⟩, fun ⟨hq, h0⟩ ↦ ⟨hq, ?_, h0⟩⟩
        rw [unitTorusCos_eq_of_mem_criticalPoints hq, h0]
        norm_num
      rw [hset, ncard_def, ← TauCeti.criticalCount_def, unitTorusCos_def,
        TauCeti.criticalCount_torusCos]
      simp
    · have hemp : {q ∈ TauCeti.criticalPoints I₃ unitTorusCos |
          unitTorusCos q + 2 < 0 ∧ TauCeti.manifoldMorseIndex I₃ unitTorusCos q = i} = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun q ⟨hq, hlt, hidx⟩ ↦ ?_
        rw [unitTorusCos_eq_of_mem_criticalPoints hq, hidx] at hlt
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi)
        linarith
      rw [hemp, ncard_empty]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hcount] <;> decide

/-- `shiftedUnitTorusCos` has no index-`0` critical points above zero (`posCritCount _ 0 = 0`). -/
theorem posCritCount_shiftedUnitTorusCos_zero : posCritCount shiftedUnitTorusCos 0 = 0 := by
  rw [posCritCount_def, show shiftedUnitTorusCos = fun q ↦ unitTorusCos q + 2 from rfl,
    criticalPoints_add_const unitTorusCos 2]
  simp_rw [manifoldMorseIndex_add_const unitTorusCos 2]
  have hemp : {q ∈ TauCeti.criticalPoints I₃ unitTorusCos |
      0 < unitTorusCos q + 2 ∧ TauCeti.manifoldMorseIndex I₃ unitTorusCos q = 0} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun q ⟨hq, hgt, h0⟩ ↦ ?_
    rw [unitTorusCos_eq_of_mem_criticalPoints hq, h0] at hgt
    norm_num at hgt
  rw [hemp, ncard_empty]

/-- **Sharpness of antiperiodicity in `hasHeegaardPosCounts_of_antiperiodic`**:
`shiftedUnitTorusCos` satisfies `HasHeegaardNegCounts 0` yet fails `HasHeegaardPosCounts 0` (indeed
`3 ≤ g` obstructs any Morse function on `𝕋³` from satisfying both for `g = 0`). -/
theorem not_hasHeegaardPosCounts_zero_shiftedUnitTorusCos :
    ¬ HasHeegaardPosCounts 0 shiftedUnitTorusCos := fun hpos ↦ by
  have h3 := three_le_of_hasHeegaardCounts isMorse_shiftedUnitTorusCos
    isRegularValue_shiftedUnitTorusCos_zero hasHeegaardNegCounts_zero_shiftedUnitTorusCos hpos
  omega

/-- The shifted level sphere `zeroSurface shiftedUnitTorusCos ⊆ 𝕋³` is path-connected. -/
theorem isPathConnected_zeroSurface_shiftedUnitTorusCos :
    IsPathConnected (zeroSurface shiftedUnitTorusCos) :=
  isPathConnected_zeroSurface_of_posCritCount_zero isMorse_shiftedUnitTorusCos
    isRegularValue_shiftedUnitTorusCos_zero nonempty_zeroSurface_shiftedUnitTorusCos
    hasHeegaardNegCounts_zero_shiftedUnitTorusCos posCritCount_shiftedUnitTorusCos_zero

/-- The shifted level sphere `zeroSurface shiftedUnitTorusCos` has first rational Betti number
`0`. -/
theorem bettiNumber_zeroSurface_shiftedUnitTorusCos_one :
    TauCeti.bettiNumber ℚ ↥(zeroSurface shiftedUnitTorusCos) 1 = 0 :=
  (zeroSurface_homology_core isMorse_shiftedUnitTorusCos isRegularValue_shiftedUnitTorusCos_zero
    nonempty_zeroSurface_shiftedUnitTorusCos hasHeegaardNegCounts_zero_shiftedUnitTorusCos
    posCritCount_shiftedUnitTorusCos_zero).2.2.1

/-- The shifted level sphere `zeroSurface shiftedUnitTorusCos` has homological surface genus `0`. -/
theorem surfaceGenus_zeroSurface_shiftedUnitTorusCos :
    TauCeti.surfaceGenus ↥(zeroSurface shiftedUnitTorusCos) = 0 :=
  surfaceGenus_zeroSurface_eq_of_posCritCount_zero isMorse_shiftedUnitTorusCos
    isRegularValue_shiftedUnitTorusCos_zero nonempty_zeroSurface_shiftedUnitTorusCos
    hasHeegaardNegCounts_zero_shiftedUnitTorusCos posCritCount_shiftedUnitTorusCos_zero

end CosineSumWitnesses

end PaperLib.Dynamics
