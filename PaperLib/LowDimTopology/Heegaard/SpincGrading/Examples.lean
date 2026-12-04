module

public import PaperLib.LowDimTopology.Heegaard.SpincGrading.Parity

/-!
# Genus-One `Spin^c` and Maslov Parity Evaluations

This module evaluates the combinatorial `Spin^c` quotient, `Spin^c` hat homology ranks, `ZMod 2`
Maslov parity grading, and combinatorial Hopf Euler characteristic on the canonical genus-one
Heegaard diagrams: lens spaces `lensSpace p q r`, `circleTimesSphere r` (`S¹ × S²`), and the
singly pointed genus-one trefoil diagram `trefoil`. All results are proved under standard Lean
axioms.

## Main definitions

- `PaperLib.HeegaardRegionSystem.Examples.lensSpaceSpincEquiv`: explicit bijection
  `(lensSpace p q r).SpincQuotient ≃ ZMod p` sending `[x_a] ↦ a`.

## Main results

- `PaperLib.HeegaardRegionSystem.Examples.lensSpaceSpincEquiv_mk`,
  `PaperLib.HeegaardRegionSystem.Examples.lensSpaceSpincEquiv_symm_apply`,
  `PaperLib.HeegaardRegionSystem.Examples.card_spincQuotient_lensSpace`,
  `PaperLib.HeegaardRegionSystem.Examples.sameSpinc_lensSpace_iff`,
  `PaperLib.HeegaardRegionSystem.Examples.finrank_spincHatHomology_lensSpace`: `Spin^c` bijection
  with `ZMod p`, cardinality `p`, and unit `ZMod 2`-dimension per `Spin^c` summand on
  `lensSpace p q r`.
- `PaperLib.HeegaardRegionSystem.Examples.circleTimesSphereGenerator_injective`,
  `PaperLib.HeegaardRegionSystem.Examples.sameSpinc_circleTimesSphere`,
  `PaperLib.HeegaardRegionSystem.Examples.card_spincQuotient_circleTimesSphere`,
  `PaperLib.HeegaardRegionSystem.Examples.card_spincQuotient_circleTimesSphere_zero`,
  `PaperLib.HeegaardRegionSystem.Examples.maslovParity_circleTimesSphere_zero_zero_one`,
  `PaperLib.HeegaardRegionSystem.Examples.finrank_spincHatHomologyEven_circleTimesSphere_zero`,
  `PaperLib.HeegaardRegionSystem.Examples.finrank_spincHatHomologyOdd_circleTimesSphere_zero`,
  `PaperLib.HeegaardRegionSystem.Examples.eulerChar_circleTimesSphere_zero`: generator
  injectivity, unique `Spin^c` class, opposite `ZMod 2` Maslov parities, unit even and odd
  homology dimensions, and vanishing combinatorial Euler characteristic on `circleTimesSphere 0`.
- `PaperLib.HeegaardRegionSystem.Examples.card_spincQuotient_trefoil`,
  `PaperLib.HeegaardRegionSystem.Examples.maslovParity_trefoil_unit_anchor_two`,
  `PaperLib.HeegaardRegionSystem.Examples.finrank_spincParityChainPiece_trefoil_unit_anchor_two`,
  `PaperLib.HeegaardRegionSystem.Examples.spincEulerChar_trefoil_unit_anchor_two`: unique `Spin^c`
  class, explicit `ZMod 2` Maslov parities, parity chain dimensions, and combinatorial Euler
  characteristic `-1` on `trefoil`.

## References

- P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), arXiv:math/0101206, §§2.4, 3, 4.1--4.2.
- P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  58--116, arXiv:math/0209056.
- H. Goda, H. Matsuda, and T. Morifuji, *Knot Floer homology of (1,1)-knots*, Geom. Dedicata
  **112** (2005), 197--214.
-/

public section

namespace PaperLib.HeegaardRegionSystem.Examples

open TauCeti.HeegaardRegionSystem

/-! ### Genus-one evaluations: lens spaces, `S¹ × S²`, and singly pointed trefoil -/

section GenusOneSpincExamples

private theorem finrank_of_add_finrank_eq {R A H : Type*}
    [DivisionRing R] [AddCommGroup A] [Module R A] [AddCommGroup H] [Module R H]
    {K : Submodule R A} {Q : Submodule R K}
    (h_eq : Module.finrank R H + Module.finrank R Q = Module.finrank R K)
    (hK : K = ⊤) (hQ : Q = ⊥) :
    Module.finrank R H = Module.finrank R A := by
  have h1 : Module.finrank R Q = 0 := by rw [hQ, finrank_bot]
  have h2 : Module.finrank R K = Module.finrank R A := by rw [hK, finrank_top]
  omega

/-- Explicit bijection `(lensSpace p q r).SpincQuotient ≃ ZMod p` sending `[x_a] ↦ a`. -/
noncomputable def lensSpaceSpincEquiv (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    (lensSpace p q r).SpincQuotient ≃ ZMod p :=
  ((lensSpace p q r).spincEquivCurveHomologyOfSurjective (lensSpaceGenerator p q r 0)
    (epsilon_lensSpace_bijective _).2).trans
    (lensSpaceCurveHomologyEquiv p q r).toEquiv

/-- Evaluation of `lensSpaceSpincEquiv p q r` on the `Spin^c` class of `lensSpaceGenerator p q r a`
yields `a`. -/
@[simp]
theorem lensSpaceSpincEquiv_mk (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r a : ZMod p) :
    lensSpaceSpincEquiv p q r ((lensSpace p q r).spincMk (lensSpaceGenerator p q r a)) = a := by
  simp [lensSpaceSpincEquiv, lensSpaceCurveHomologyEquiv_epsilon]

/-- Inverse evaluation of `lensSpaceSpincEquiv p q r` at `a : ZMod p` yields the `Spin^c` class of
`lensSpaceGenerator p q r a`. -/
@[simp]
theorem lensSpaceSpincEquiv_symm_apply (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r a : ZMod p) :
    (lensSpaceSpincEquiv p q r).symm a =
      (lensSpace p q r).spincMk (lensSpaceGenerator p q r a) :=
  (lensSpaceSpincEquiv p q r).symm_apply_eq.mpr (lensSpaceSpincEquiv_mk p q r a).symm

/-- `lensSpace p q r` has `p` inhabited combinatorial `Spin^c` structures. -/
@[simp]
theorem card_spincQuotient_lensSpace (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    Fintype.card (lensSpace p q r).SpincQuotient = p := by
  rw [Fintype.card_congr (lensSpaceSpincEquiv p q r), ZMod.card]

/-- Two generators of `lensSpace p q r` lie in the same combinatorial `Spin^c` class iff their
indices in `ZMod p` coincide. -/
theorem sameSpinc_lensSpace_iff (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r a b : ZMod p) :
    (lensSpace p q r).SameSpinc (lensSpaceGenerator p q r a) (lensSpaceGenerator p q r b) ↔
      a = b := by
  rw [← spincMk_eq_iff, ← (lensSpaceSpincEquiv p q r).injective.eq_iff,
    lensSpaceSpincEquiv_mk, lensSpaceSpincEquiv_mk]

/-- Each combinatorial `Spin^c` summand of `lensSpace p q r` has `ZMod 2`-dimension `1`. -/
theorem finrank_spincHatHomology_lensSpace (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p)
    (s : (lensSpace p q r).SpincQuotient) :
    Module.finrank (ZMod 2) ((lensSpace p q r).spincHatHomology 1 s) = 1 := by
  classical
  -- Step 1: Identify `spincHatHomology` with `spincChainPiece` since `spincHatDifferential = 0`.
  obtain ⟨x₀, rfl⟩ := (lensSpace p q r).spincMk_surjective s
  have hd0 : (lensSpace p q r).spincHatDifferential 1 ((lensSpace p q r).spincMk x₀) = 0 := by
    ext c y
    simp [hatDifferential_lensSpace]
  let instCG1 :
      AddCommGroup ↥((lensSpace p q r).spincChainPiece ((lensSpace p q r).spincMk x₀)) :=
    Submodule.addCommGroup _
  let instCG2 :
      AddCommGroup ↥((lensSpace p q r).spincHatCycles 1 ((lensSpace p q r).spincMk x₀)) :=
    Submodule.addCommGroup _
  have hhom : Module.finrank (ZMod 2)
        ((lensSpace p q r).spincHatHomology 1 ((lensSpace p q r).spincMk x₀)) =
      Module.finrank (ZMod 2)
        ((lensSpace p q r).spincChainPiece ((lensSpace p q r).spincMk x₀)) :=
    finrank_of_add_finrank_eq
      (Submodule.finrank_quotient_add_finrank
        ((lensSpace p q r).spincHatBoundariesInCycles 1 ((lensSpace p q r).spincMk x₀)))
      (eq_top_iff.mpr fun c _ ↦ LinearMap.congr_fun hd0 c)
      (eq_bot_iff.mpr fun _ ⟨c, hc⟩ ↦
        Subtype.ext ((LinearMap.congr_fun hd0 c).symm.trans hc).symm)
  -- Step 2: The support `{x | spincMk x = spincMk x₀}` is the singleton `{x₀}`.
  let S : Set (lensSpace p q r).Generator :=
    {x | (lensSpace p q r).spincMk x = (lensSpace p q r).spincMk x₀}
  let e : (lensSpace p q r).spincChainPiece ((lensSpace p q r).spincMk x₀) ≃ₗ[ZMod 2]
      (S →₀ ZMod 2) := Finsupp.supportedEquivFinsupp (M := ZMod 2) (R := ZMod 2) S
  have hS : ∀ x, x ∈ S ↔ x = x₀ := fun x ↦ by
    simp only [S, Set.mem_ofPred_eq, spincMk_eq_iff, sameSpinc_iff_exists_isDomainBetween,
      exists_isDomainBetween_lensSpace_iff]
  have hcard : Fintype.card S = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨⟨x₀, (hS x₀).mpr rfl⟩, fun y ↦ Subtype.ext ((hS y.1).mp y.2)⟩
  rw [hhom, e.finrank_eq, Module.finrank_finsupp_self, hcard]

/-- Distinct intersection indices yield distinct generators of `circleTimesSphere r`. -/
theorem circleTimesSphereGenerator_injective (r : Fin 3) :
    Function.Injective (circleTimesSphereGenerator r) := fun _ _ h ↦ by
  simpa using congrArg (fun g ↦ (circleTimesSphere r).point g 0) h

/-- Every pair of generators of `circleTimesSphere r` lies in the same combinatorial `Spin^c`
class. -/
theorem sameSpinc_circleTimesSphere (r : Fin 3) (x y : (circleTimesSphere r).Generator) :
    (circleTimesSphere r).SameSpinc x y := by
  rw [← circleTimesSphereGenerator_snd_zero r x, ← circleTimesSphereGenerator_snd_zero r y]
  have h01 : (circleTimesSphere r).SameSpinc
      (circleTimesSphereGenerator r 0) (circleTimesSphereGenerator r 1) :=
    sameSpinc_iff_exists_isDomainBetween.mpr
      ⟨Pi.single 1 1, isDomainBetween_circleTimesSphere_single_one r⟩
  generalize (x.2 0 : Fin 2) = a
  generalize (y.2 0 : Fin 2) = b
  fin_cases a <;> fin_cases b
  · exact SameSpinc.refl _
  · exact h01
  · exact h01.symm
  · exact SameSpinc.refl _

/-- On `circleTimesSphere r`, both generators lie in a single combinatorial `Spin^c` class. -/
@[simp]
theorem card_spincQuotient_circleTimesSphere (r : Fin 3) :
    Fintype.card (circleTimesSphere r).SpincQuotient = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨(circleTimesSphere r).spincMk (circleTimesSphereGenerator r 0), fun s ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (circleTimesSphere r).spincMk_surjective s
  exact (spincMk_eq_iff.mpr (sameSpinc_circleTimesSphere r _ y)).symm

/-- On `circleTimesSphere 0`, both generators lie in a single combinatorial `Spin^c` class. -/
theorem card_spincQuotient_circleTimesSphere_zero :
    Fintype.card (circleTimesSphere 0).SpincQuotient = 1 :=
  card_spincQuotient_circleTimesSphere 0

/-- On `circleTimesSphere 0` (`χ = ![0, 1, 1]`), `gr₂(p₀, p₁) = 1`. -/
theorem maslovParity_circleTimesSphere_zero_zero_one :
    HeegaardRegionSystem.maslovParity (circleTimesSphere 0) ![0, 1, 1]
      (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 1) = 1 := by
  rw [HeegaardRegionSystem.maslovParity_def, relativeGrading_circleTimesSphere_zero]
  decide

private theorem filter_maslovParity_circleTimesSphere_zero (p : ZMod 2) :
    (by classical exact (Finset.univ.filter fun x ↦
      (circleTimesSphere 0).SameSpinc (circleTimesSphereGenerator 0 0) x ∧
        HeegaardRegionSystem.maslovParity (circleTimesSphere 0) ![0, 1, 1]
          x (circleTimesSphereGenerator 0 0) = p)) =
      {circleTimesSphereGenerator 0 (if p = 0 then 0 else 1)} := by
  classical
  have hp0 : HeegaardRegionSystem.maslovParity (circleTimesSphere 0) ![0, 1, 1]
      (circleTimesSphereGenerator 0 0) (circleTimesSphereGenerator 0 0) = 0 :=
    HeegaardRegionSystem.maslovParity_self (circleTimesSphere 0) () (by decide)
      (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)
  have hp1 : HeegaardRegionSystem.maslovParity (circleTimesSphere 0) ![0, 1, 1]
      (circleTimesSphereGenerator 0 1) (circleTimesSphereGenerator 0 0) = 1 := by
    rw [HeegaardRegionSystem.maslovParity_comm (circleTimesSphere 0) () (by decide)
      (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)]
    exact maslovParity_circleTimesSphere_zero_zero_one
  have hne01 : circleTimesSphereGenerator 0 0 ≠ circleTimesSphereGenerator 0 1 :=
    (circleTimesSphereGenerator_injective 0).ne (by decide)
  rcases (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) p with rfl | rfl
  · ext x
    rw [← circleTimesSphereGenerator_snd_zero 0 x]
    generalize (x.2 0 : Fin 2) = a
    fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, ↓reduceIte]
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨SameSpinc.refl _, hp0⟩⟩
    · exact ⟨fun h ↦ absurd h.2 (by rw [hp1]; decide), fun h ↦ absurd h.symm hne01⟩
  · ext x
    rw [← circleTimesSphereGenerator_snd_zero 0 x]
    generalize (x.2 0 : Fin 2) = a
    fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, one_ne_zero, ↓reduceIte]
    · exact ⟨fun h ↦ absurd h.2 (by rw [hp0]; decide), fun h ↦ absurd h hne01⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨sameSpinc_circleTimesSphere 0 _ _, hp1⟩⟩

private theorem spincHatDifferentialEven_circleTimesSphere_zero :
    HeegaardRegionSystem.spincHatDifferentialEven (circleTimesSphere 0)
      (χ := ![0, 1, 1]) () (by decide) (x₀ := circleTimesSphereGenerator 0 0)
      (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le) = 0 := by
  ext c y
  simp [hatDifferential_circleTimesSphere_zero]

private theorem spincHatDifferentialOdd_circleTimesSphere_zero :
    HeegaardRegionSystem.spincHatDifferentialOdd (circleTimesSphere 0)
      (χ := ![0, 1, 1]) () (by decide) (x₀ := circleTimesSphereGenerator 0 0)
      (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le) = 0 := by
  ext c y
  simp [hatDifferential_circleTimesSphere_zero]

/-- On `circleTimesSphere 0` (`χ = ![0, 1, 1]`), the even-parity hat Floer homology has
`ZMod 2`-dimension `1`. -/
theorem finrank_spincHatHomologyEven_circleTimesSphere_zero :
    Module.finrank (ZMod 2)
      (HeegaardRegionSystem.spincHatHomologyEven (circleTimesSphere 0) (χ := ![0, 1, 1]) ()
        (by decide) (x₀ := circleTimesSphereGenerator 0 0)
        (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) = 1 := by
  classical
  let instCG1 : AddCommGroup ↥(HeegaardRegionSystem.spincParityChainPiece
      (circleTimesSphere 0) ![0, 1, 1] (circleTimesSphereGenerator 0 0) 0) :=
    Submodule.addCommGroup _
  let instCG2 : AddCommGroup ↥(HeegaardRegionSystem.spincHatCyclesEven (circleTimesSphere 0)
      (χ := ![0, 1, 1]) () (by decide) (x₀ := circleTimesSphereGenerator 0 0)
      (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) :=
    Submodule.addCommGroup _
  let Q := HeegaardRegionSystem.spincHatBoundariesInCyclesEven (circleTimesSphere 0)
    (χ := ![0, 1, 1]) () (by decide) (x₀ := circleTimesSphereGenerator 0 0)
    (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)
  have hhom : Module.finrank (ZMod 2)
        (HeegaardRegionSystem.spincHatHomologyEven (circleTimesSphere 0) (χ := ![0, 1, 1]) ()
          (by decide) (x₀ := circleTimesSphereGenerator 0 0)
          (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) =
      Module.finrank (ZMod 2)
        (HeegaardRegionSystem.spincParityChainPiece (circleTimesSphere 0) ![0, 1, 1]
          (circleTimesSphereGenerator 0 0) 0) :=
    finrank_of_add_finrank_eq
      (Submodule.finrank_quotient_add_finrank Q)
      (eq_top_iff.mpr fun c _ ↦
        LinearMap.congr_fun spincHatDifferentialEven_circleTimesSphere_zero c)
      (eq_bot_iff.mpr fun _ ⟨c, hc⟩ ↦ Subtype.ext
        ((LinearMap.congr_fun spincHatDifferentialOdd_circleTimesSphere_zero c).symm.trans hc).symm)
  rw [hhom, HeegaardRegionSystem.finrank_spincParityChainPiece]
  convert (congrArg Finset.card (filter_maslovParity_circleTimesSphere_zero 0)).trans
    (Finset.card_singleton _)

/-- On `circleTimesSphere 0` (`χ = ![0, 1, 1]`), the odd-parity hat Floer homology has
`ZMod 2`-dimension `1`. -/
theorem finrank_spincHatHomologyOdd_circleTimesSphere_zero :
    Module.finrank (ZMod 2)
      (HeegaardRegionSystem.spincHatHomologyOdd (circleTimesSphere 0) (χ := ![0, 1, 1]) ()
        (by decide) (x₀ := circleTimesSphereGenerator 0 0)
        (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) = 1 := by
  classical
  let instCG1 : AddCommGroup ↥(HeegaardRegionSystem.spincParityChainPiece
      (circleTimesSphere 0) ![0, 1, 1] (circleTimesSphereGenerator 0 0) 1) :=
    Submodule.addCommGroup _
  let instCG2 : AddCommGroup ↥(HeegaardRegionSystem.spincHatCyclesOdd (circleTimesSphere 0)
      (χ := ![0, 1, 1]) () (by decide) (x₀ := circleTimesSphereGenerator 0 0)
      (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) :=
    Submodule.addCommGroup _
  let Q := HeegaardRegionSystem.spincHatBoundariesInCyclesOdd (circleTimesSphere 0)
    (χ := ![0, 1, 1]) () (by decide) (x₀ := circleTimesSphereGenerator 0 0)
    (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)
  have hhom : Module.finrank (ZMod 2)
        (HeegaardRegionSystem.spincHatHomologyOdd (circleTimesSphere 0) (χ := ![0, 1, 1]) ()
          (by decide) (x₀ := circleTimesSphereGenerator 0 0)
          (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) =
      Module.finrank (ZMod 2)
        (HeegaardRegionSystem.spincParityChainPiece (circleTimesSphere 0) ![0, 1, 1]
          (circleTimesSphereGenerator 0 0) 1) :=
    finrank_of_add_finrank_eq
      (Submodule.finrank_quotient_add_finrank Q)
      (eq_top_iff.mpr fun c _ ↦
        LinearMap.congr_fun spincHatDifferentialOdd_circleTimesSphere_zero c)
      (eq_bot_iff.mpr fun _ ⟨c, hc⟩ ↦ Subtype.ext
        ((LinearMap.congr_fun
          spincHatDifferentialEven_circleTimesSphere_zero c).symm.trans hc).symm)
  rw [hhom, HeegaardRegionSystem.finrank_spincParityChainPiece]
  convert (congrArg Finset.card (filter_maslovParity_circleTimesSphere_zero 1)).trans
    (Finset.card_singleton _)

/-- On `circleTimesSphere 0` (`χ = ![0, 1, 1]`), the two generators have opposite `ZMod 2` Maslov
parity, so the combinatorial Euler characteristic vanishes (`1 - 1 = 0`) while `dim HF̂ = 2`. -/
theorem eulerChar_circleTimesSphere_zero :
    (Module.finrank (ZMod 2)
      (HeegaardRegionSystem.spincHatHomologyEven (circleTimesSphere 0) (χ := ![0, 1, 1]) ()
        (by decide) (x₀ := circleTimesSphereGenerator 0 0)
        (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) : ℤ) -
    Module.finrank (ZMod 2)
      (HeegaardRegionSystem.spincHatHomologyOdd (circleTimesSphere 0) (χ := ![0, 1, 1]) ()
        (by decide) (x₀ := circleTimesSphereGenerator 0 0)
        (by rw [periodicMaslovIndices_circleTimesSphere_zero]; exact bot_le)) = 0 := by
  classical
  -- Step 1: Apply the Hopf trace identity using `spincHatDifferential = 0`.
  have hd : (circleTimesSphere 0).spincHatDifferential ![0, 1, 1]
      ((circleTimesSphere 0).spincMk (circleTimesSphereGenerator 0 0)) ∘ₗ
      (circleTimesSphere 0).spincHatDifferential ![0, 1, 1]
        ((circleTimesSphere 0).spincMk (circleTimesSphereGenerator 0 0)) = 0 := by
    ext c y
    simp [hatDifferential_circleTimesSphere_zero]
  rw [HeegaardRegionSystem.eulerChar_spincHatHomology (circleTimesSphere 0) () (by decide) _ hd]
  -- Step 2: Both parity generator sets are singletons `{p₀}` and `{p₁}`.
  rw [filter_maslovParity_circleTimesSphere_zero 0, filter_maslovParity_circleTimesSphere_zero 1]
  simp

/-- On `trefoil b`, all three generators lie in a single combinatorial `Spin^c` class. -/
@[simp]
theorem card_spincQuotient_trefoil {B : Type*} (b : B → Fin 3) :
    Fintype.card (trefoil b).SpincQuotient = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨(trefoil b).spincMk (trefoilGenerator b 2), fun s ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (trefoil b).spincMk_surjective s
  exact spincMk_eq_iff.mpr (sameSpinc_iff_exists_isDomainBetween.mpr
    (exists_isDomainBetween_trefoil b y (trefoilGenerator b 2)))

/-- On singly pointed `trefoil (fun _ : Unit ↦ 1)` with `χ = 1`, anchored at `x₂`, `x₀` and `x₁`
both have `ZMod 2` Maslov parity `1` while `x₂` has parity `0`. -/
theorem maslovParity_trefoil_unit_anchor_two (a : Fin 3) :
    HeegaardRegionSystem.maslovParity (trefoil (fun _ : Unit ↦ 1)) 1
      (trefoilGenerator _ a) (trefoilGenerator _ 2) = if a = 2 then 0 else 1 := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [HeegaardRegionSystem.maslovParity_def, relativeGrading_trefoil_zero_two]; decide
  · rw [HeegaardRegionSystem.maslovParity_def, relativeGrading_trefoil_one_two]; decide
  · simpa using HeegaardRegionSystem.maslovParity_self (trefoil (fun _ : Unit ↦ 1)) () (by decide)
      (by rw [periodicMaslovIndices_def, periodicDomains_trefoil]; simp)

/-- On singly pointed `trefoil (fun _ : Unit ↦ 1)` with `χ = 1` anchored at `x₂`, the even and odd
parity chain summands have `ZMod 2`-dimensions `1` and `2` respectively. -/
theorem finrank_spincParityChainPiece_trefoil_unit_anchor_two (p : ZMod 2) :
    Module.finrank (ZMod 2)
      (HeegaardRegionSystem.spincParityChainPiece (trefoil (fun _ : Unit ↦ 1)) 1
        (trefoilGenerator _ 2) p) = if p = 0 then 1 else 2 := by
  classical
  rw [HeegaardRegionSystem.finrank_spincParityChainPiece]
  have htref : Function.Injective (trefoilGenerator (fun _ : Unit ↦ 1)) := fun _ _ h ↦ by
    simpa using congrArg (fun g ↦ (trefoil _).point g 0) h
  have hsame : ∀ x : (trefoil (fun _ : Unit ↦ 1)).Generator,
      (trefoil (fun _ : Unit ↦ 1)).SameSpinc (trefoilGenerator _ 2) x := fun x ↦
    (sameSpinc_iff_exists_isDomainBetween.mpr (exists_isDomainBetween_trefoil _ x _)).symm
  rcases (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) p with rfl | rfl
  · have hfilt : (Finset.univ.filter fun x ↦
        (trefoil (fun _ : Unit ↦ 1)).SameSpinc (trefoilGenerator _ 2) x ∧
          HeegaardRegionSystem.maslovParity (trefoil (fun _ : Unit ↦ 1)) 1
            x (trefoilGenerator _ 2) = 0) = {trefoilGenerator _ 2} := by
      ext x
      rw [← trefoilGenerator_snd_zero x]
      generalize (x.2 0 : Fin 3) = a
      simp only [Finset.mem_filter, Finset.mem_univ, hsame, true_and,
        maslovParity_trefoil_unit_anchor_two, Finset.mem_singleton, htref.eq_iff]
      fin_cases a <;> decide
    rw [hfilt, Finset.card_singleton]; rfl
  · have hfilt : (Finset.univ.filter fun x ↦
        (trefoil (fun _ : Unit ↦ 1)).SameSpinc (trefoilGenerator _ 2) x ∧
          HeegaardRegionSystem.maslovParity (trefoil (fun _ : Unit ↦ 1)) 1
            x (trefoilGenerator _ 2) = 1) =
        {trefoilGenerator _ 0, trefoilGenerator _ 1} := by
      ext x
      rw [← trefoilGenerator_snd_zero x]
      generalize (x.2 0 : Fin 3) = a
      simp only [Finset.mem_filter, Finset.mem_univ, hsame, true_and,
        maslovParity_trefoil_unit_anchor_two, Finset.mem_insert, Finset.mem_singleton, htref.eq_iff]
      fin_cases a <;> decide
    rw [hfilt, Finset.card_pair (htref.ne (by decide))]; rfl

/-- On singly pointed `trefoil (fun _ : Unit ↦ 1)` with `χ = 1` anchored at `x₂`, the
combinatorial Hopf Euler characteristic `#even - #odd` equals `1 - 2 = -1`. -/
theorem spincEulerChar_trefoil_unit_anchor_two :
    (Module.finrank (ZMod 2)
      (HeegaardRegionSystem.spincParityChainPiece (trefoil (fun _ : Unit ↦ 1)) 1
        (trefoilGenerator _ 2) 0) : ℤ) -
    Module.finrank (ZMod 2)
      (HeegaardRegionSystem.spincParityChainPiece (trefoil (fun _ : Unit ↦ 1)) 1
        (trefoilGenerator _ 2) 1) = -1 := by
  rw [finrank_spincParityChainPiece_trefoil_unit_anchor_two 0,
    finrank_spincParityChainPiece_trefoil_unit_anchor_two 1]
  decide

private theorem sameSpinc_circleTimesSphere_zero_witness :
    Nontrivial (circleTimesSphere 0).Generator ∧
      circleTimesSphereGenerator 0 0 ≠ circleTimesSphereGenerator 0 1 ∧
      (circleTimesSphere 0).SameSpinc (circleTimesSphereGenerator 0 0)
        (circleTimesSphereGenerator 0 1) := by
  have hne : circleTimesSphereGenerator 0 0 ≠ circleTimesSphereGenerator 0 1 :=
    (circleTimesSphereGenerator_injective 0).ne (by decide)
  exact ⟨⟨circleTimesSphereGenerator 0 0, circleTimesSphereGenerator 0 1, hne⟩, hne,
    sameSpinc_circleTimesSphere 0 _ _⟩

private theorem not_sameSpinc_lensSpace_two_witness :
    Nontrivial (lensSpace 2 1 0).Generator ∧
      Nontrivial (lensSpace 2 1 0).SpincQuotient ∧
      ¬ (lensSpace 2 1 0).SameSpinc (lensSpaceGenerator 2 1 0 0) (lensSpaceGenerator 2 1 0 1) := by
  have hns : ¬ (lensSpace 2 1 0).SameSpinc (lensSpaceGenerator 2 1 0 0)
      (lensSpaceGenerator 2 1 0 1) := by
    rw [sameSpinc_lensSpace_iff]; decide
  have hgen : lensSpaceGenerator 2 1 0 0 ≠ lensSpaceGenerator 2 1 0 1 := fun h ↦
    hns (h ▸ SameSpinc.refl _)
  have hspinc : (lensSpace 2 1 0).spincMk (lensSpaceGenerator 2 1 0 0) ≠
      (lensSpace 2 1 0).spincMk (lensSpaceGenerator 2 1 0 1) :=
    fun h ↦ hns (spincMk_eq_iff.mp h)
  exact ⟨⟨_, _, hgen⟩, ⟨_, _, hspinc⟩, hns⟩

end GenusOneSpincExamples

end PaperLib.HeegaardRegionSystem.Examples
end
