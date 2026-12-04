module

public import PaperLib.Geometry.WaveFront.PlanarRecognition
public import PaperLib.Geometry.WaveFront.CuspidalRecognition

import PaperLib.Geometry.WaveFront.PlanarCuspSwallowtail
import PaperLib.Geometry.WaveFront.PlanarLipsBeaks
import PaperLib.Geometry.WaveFront.SwallowtailRecognition

/-!
# Whitney–Rieger–Saji and KRSUY Singularity Recognition (`WaveFront.SingularityRecognition`)

Unconditional standard Lean axioms proofs of the $C^\infty$ singularity recognition theorems for
higher-order planar corank-$1$ map germs (cusp, swallowtail, lips, beaks) and swallowtail wave
fronts in $\mathbb{R}^3$, together with two-sided differential characterizations (planar, spherical
Gauss-map, and wave-front) and pairwise mutual-exclusivity results:

1. **Higher-order planar and wave-front recognition (under standard Lean axioms)**:
   - `WaveFront.whitney_rieger_saji_planar_recognition`: sufficiency of the Whitney–Rieger–Saji
     differential criteria for planar cusp, swallowtail, lips, and beaks singularities on any
     $C^\infty$ map germ $g : (\mathbb{R}^2, p) \to (\mathbb{R}^2, g(p))$ (Whitney 1955; Rieger
     1987; Saji 2010), assembled from `WaveFront.isPlanarCuspAt_of_criterion`,
     `WaveFront.isPlanarSwallowtailAt_of_criterion`, `WaveFront.isPlanarLipsAt_of_criterion`,
     and `WaveFront.isPlanarBeaksAt_of_criterion`. Note that the fold case
     (`isPlanarFoldAt_iff_satisfiesPlanarFoldCriterionAt`) and all five necessity directions are
     proved in `PaperLib.Geometry.WaveFront.PlanarRecognition`.
   - `WaveFront.krsuy_swallowtail_front_recognition`: sufficiency of the
     Kokubu–Rossman–Saji–Umehara–Yamada / Saji–Umehara–Yamada criterion
     ($d\lambda(p) \neq 0$, $\eta\lambda(p) = 0$, $\eta\eta\lambda(p) \neq 0$) for local
     $C^\infty$ $\mathcal{A}$-equivalence of a wave front to `swallowtailFrontModel` (KRSUY 2005;
     SUY 2009), proved unconditionally from `WaveFront.isSwallowtailFrontAt_of_secondKind`. Note
     that the cuspidal-edge case (`IsFrontOn.isCuspidalEdgeAt_iff`) is proved in
     `PaperLib.Geometry.WaveFront.CuspidalRecognition`, and necessity for both front models is
     proved in `PaperLib.Geometry.WaveFront.FrontNullFields`.
2. **Two-sided recognition characterizations (under standard Lean axioms)**:
   - `WaveFront.isPlanarCuspAt_iff_satisfiesPlanarCuspCriterionAt`..
     `WaveFront.isPlanarBeaksAt_iff_satisfiesPlanarBeaksCriterionAt`,
   - `WaveFront.isPlanarCuspAt_iff_of_identifier_null`..
     `WaveFront.isPlanarBeaksAt_iff_of_identifier_null`,
   - `WaveFront.isGaussCuspAt_iff_of_identifier_null`..
     `WaveFront.isGaussBeaksAt_iff_of_identifier_null`,
   - `WaveFront.IsFrontOn.isSwallowtailFrontAt_iff`.
3. **Mutual-exclusivity and separation theorems (under standard Lean axioms)**:
   - `WaveFront.IsPlanarFoldAt.not_isPlanarCuspAt`,
     `WaveFront.IsPlanarCuspAt.not_isPlanarSwallowtailAt`,
     `WaveFront.IsPlanarLipsAt.not_isPlanarBeaksAt`,
   - `WaveFront.IsFrontalOn.not_isCuspidalEdgeAt_and_isSwallowtailFrontAt`.

## Main declarations

* `WaveFront.whitney_rieger_saji_planar_recognition`,
  `WaveFront.krsuy_swallowtail_front_recognition`.
* `WaveFront.isGaussCuspAt_iff_of_identifier_null`,
  `WaveFront.isGaussSwallowtailAt_iff_of_identifier_null`,
  `WaveFront.isGaussLipsAt_iff_of_identifier`,
  `WaveFront.isGaussBeaksAt_iff_of_identifier_null`.
* `WaveFront.IsFrontOn.isSwallowtailFrontAt_iff`.
* `WaveFront.IsPlanarFoldAt.not_isPlanarCuspAt`,
  `WaveFront.IsPlanarCuspAt.not_isPlanarSwallowtailAt`,
  `WaveFront.IsPlanarLipsAt.not_isPlanarBeaksAt`,
  `WaveFront.IsFrontalOn.not_isCuspidalEdgeAt_and_isSwallowtailFrontAt`.
-/

public section

open Filter Set Topology WithLp
open scoped ContDiff RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Mutual exclusivity of singularity types (under standard Lean axioms) -/

/-- **Mutual exclusivity of planar fold and cusp (under standard Lean axioms)**: no map germ
`g : ℝ² → ℝ²` is simultaneously a fold and a cusp at `p`. -/
theorem IsPlanarFoldAt.not_isPlanarCuspAt {g : ℝ² → ℝ²} {p : ℝ²} (hf : IsPlanarFoldAt g p) :
    ¬ IsPlanarCuspAt g p := by
  intro hc
  have hgc : ContDiffAt ℝ ∞ g p := hf.contDiffAt_left contDiff_planarFoldModel.contDiffAt
  obtain ⟨Λ, η, hcor, hΛ, hη, hdir_ne⟩ := hf.satisfiesPlanarFoldCriterionAt
  have hcusp := hc.satisfiesPlanarCuspCriterionAt
  have hdΛ : fderiv ℝ Λ p ≠ 0 := by
    obtain ⟨Λ', _, _, hΛ', _, hdΛ', _⟩ := hcusp
    intro h0
    exact hdΛ' ((hΛ'.fderiv_eq_zero_iff (hΛ'.eq_zero_iff.mpr hcor.1)).mpr
      ((hΛ.fderiv_eq_zero_iff (hΛ.eq_zero_iff.mpr hcor.1)).mp h0))
  exact hdir_ne ((satisfiesPlanarCuspCriterionAt_iff_of_identifier_null hgc hcor hΛ hdΛ hη).mp
    hcusp).1

/-- **Mutual exclusivity of planar cusp and swallowtail (under standard Lean axioms)**: no map
germ `g : ℝ² → ℝ²` is simultaneously a cusp and a swallowtail at `p`. -/
theorem IsPlanarCuspAt.not_isPlanarSwallowtailAt {g : ℝ² → ℝ²} {p : ℝ²}
    (hc : IsPlanarCuspAt g p) : ¬ IsPlanarSwallowtailAt g p := by
  intro hsw
  have hgc : ContDiffAt ℝ ∞ g p := hc.contDiffAt_left contDiff_planarCuspModel.contDiffAt
  obtain ⟨Λ, η, hcor, hΛ, hη, hdΛ, _, h2_ne⟩ := hc.satisfiesPlanarCuspCriterionAt
  exact h2_ne ((satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null hgc hcor hΛ hdΛ hη).mp
    hsw.satisfiesPlanarSwallowtailCriterionAt).2.1

/-- **Mutual exclusivity of planar lips and beaks (under standard Lean axioms)**: no map germ
`g : ℝ² → ℝ²` is simultaneously a lips and a beaks singularity at `p`. -/
theorem IsPlanarLipsAt.not_isPlanarBeaksAt {g : ℝ² → ℝ²} {p : ℝ²}
    (hl : IsPlanarLipsAt g p) : ¬ IsPlanarBeaksAt g p := by
  intro hb
  obtain ⟨Λ, hcor, hΛ, _, hpos⟩ := hl.satisfiesPlanarLipsCriterionAt
  obtain ⟨_, η, _, hΛ', hη', _⟩ := hb.satisfiesPlanarBeaksCriterionAt
  obtain ⟨μ, _, _, heq⟩ := hΛ.exists_mul_eventuallyEq hΛ'
  have hη_on : IsPlanarNullFieldAt g Λ η p := ⟨hη'.1, hη'.2.1, by
    filter_upwards [heq, hη'.2.2] with q hq hnull h0
    exact hnull (by simp [hq, h0])⟩
  have hneg := ((satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null hcor hΛ hη_on).mp
    hb.satisfiesPlanarBeaksCriterionAt).2.1
  exact lt_asymm hpos hneg

/-- **Mutual exclusivity of cuspidal edge and swallowtail front (under standard Lean axioms)**: for
any smooth frontal `(f, ν)` on `U` and `p ∈ U`, `f` cannot be simultaneously a cuspidal edge and
a swallowtail front at `p`. -/
theorem IsFrontalOn.not_isCuspidalEdgeAt_and_isSwallowtailFrontAt {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U) :
    ¬ (IsCuspidalEdgeAt f p ∧ IsSwallowtailFrontAt f p) := by
  rintro ⟨hce, hsw⟩
  have h1 := hf.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt hp hce
  have h2 := (hf.isSecondKindNonDegenerateAt_of_isSwallowtailFrontAt hp hsw).1
  obtain ⟨_, η, hη, hne⟩ := h1
  exact hne (h2.2 η hη)

/-! ### 2. Unconditional singularity recognition theorems (under standard Lean axioms) -/

/-- **Whitney–Rieger–Saji Planar Singularity Recognition Theorem (under standard Lean axioms)**
(Whitney 1955, *Ann. of Math.* 62, 374–410, Theorem 15A; Rieger 1987, *J. London Math. Soc.* (2)
36, 351–369, Theorem 3.1; Saji 2010, *Hiroshima Math. J.* 40, 229–239, Fact 2.2 & Theorem 3.1).

For every smooth map germ `g : ℝ² → ℝ²` at `p : ℝ²` (`ContDiffAt ℝ ∞ g p`), the intrinsic
Whitney–Rieger–Saji differential criteria on the Jacobian identifier and extended null vector
field are sufficient for local $C^\infty$ $\mathcal{A}$-equivalence to the canonical normal forms:
1. `SatisfiesPlanarCuspCriterionAt g p → IsPlanarCuspAt g p` (`(u, v^3 + u v)`),
2. `SatisfiesPlanarSwallowtailCriterionAt g p → IsPlanarSwallowtailAt g p` (`(u, v^4 + u v)`),
3. `SatisfiesPlanarLipsCriterionAt g p → IsPlanarLipsAt g p` (`(u, v^3 + u^2 v)`),
4. `SatisfiesPlanarBeaksCriterionAt g p → IsPlanarBeaksAt g p` (`(u, v^3 - u^2 v)`). -/
theorem whitney_rieger_saji_planar_recognition {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) :
    (SatisfiesPlanarCuspCriterionAt g p → IsPlanarCuspAt g p) ∧
    (SatisfiesPlanarSwallowtailCriterionAt g p → IsPlanarSwallowtailAt g p) ∧
    (SatisfiesPlanarLipsCriterionAt g p → IsPlanarLipsAt g p) ∧
    (SatisfiesPlanarBeaksCriterionAt g p → IsPlanarBeaksAt g p) :=
  ⟨isPlanarCuspAt_of_criterion hg, isPlanarSwallowtailAt_of_criterion hg,
    isPlanarLipsAt_of_criterion hg, isPlanarBeaksAt_of_criterion hg⟩

/-- **Kokubu–Rossman–Saji–Umehara–Yamada / Saji–Umehara–Yamada Swallowtail Wave-Front Recognition
Theorem (under standard Lean axioms)** (Kokubu–Rossman–Saji–Umehara–Yamada 2005,
*Pacific J. Math.* 221, 303–351, Corollary 2.5; Saji–Umehara–Yamada 2009, *Ann. of Math.* 169,
491–529, Theorem 1.3).

Let `(f, ν)` be a smooth wave front on `U ⊆ ℝ²` (`IsFrontOn f ν U`, i.e., `(f, ν) : U → ℝ³ × S²`
is a smooth Legendrian immersion) and `p ∈ U`. If `p` is a non-degenerate singular point of the
second kind (`dλ(p) ≠ 0`, `ηλ(p) = 0`) and `ηηλ(p) ≠ 0` for an extended null vector field `η` at
`p`, then `f` at `p` is locally $C^\infty$ $\mathcal{A}$-equivalent to the standard swallowtail
wave front `(u, v) ↦ (u, 3v^4 + u v^2, 4v^3 + 2u v)` at `0`. -/
theorem krsuy_swallowtail_front_recognition {f ν : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hf : IsFrontOn f ν U) (hp : p ∈ U) (h2 : IsSecondKindNonDegenerateAt f ν p)
    (hη2 : ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p ∧
      iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0) :
    IsSwallowtailFrontAt f p :=
  isSwallowtailFrontAt_of_secondKind hf hp h2 hη2

/-! ### 3. Two-sided recognition characterizations (under standard Lean axioms) -/

/-- **Two-sided Whitney cusp recognition** for smooth planar map germs `g : ℝ² → ℝ²` (under
standard Lean axioms). -/
theorem isPlanarCuspAt_iff_satisfiesPlanarCuspCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) :
    IsPlanarCuspAt g p ↔ SatisfiesPlanarCuspCriterionAt g p :=
  ⟨IsPlanarCuspAt.satisfiesPlanarCuspCriterionAt,
    (whitney_rieger_saji_planar_recognition hg).1⟩

/-- **Two-sided Rieger–Saji swallowtail recognition** for smooth planar map germs `g : ℝ² → ℝ²`
(under standard Lean axioms). -/
theorem isPlanarSwallowtailAt_iff_satisfiesPlanarSwallowtailCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) :
    IsPlanarSwallowtailAt g p ↔ SatisfiesPlanarSwallowtailCriterionAt g p :=
  ⟨IsPlanarSwallowtailAt.satisfiesPlanarSwallowtailCriterionAt,
    (whitney_rieger_saji_planar_recognition hg).2.1⟩

/-- **Two-sided Rieger–Saji lips recognition** for smooth planar map germs `g : ℝ² → ℝ²` (under
standard Lean axioms). -/
theorem isPlanarLipsAt_iff_satisfiesPlanarLipsCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) :
    IsPlanarLipsAt g p ↔ SatisfiesPlanarLipsCriterionAt g p :=
  ⟨IsPlanarLipsAt.satisfiesPlanarLipsCriterionAt,
    (whitney_rieger_saji_planar_recognition hg).2.2.1⟩

/-- **Two-sided Rieger–Saji beaks recognition** for smooth planar map germs `g : ℝ² → ℝ²` (under
standard Lean axioms). -/
theorem isPlanarBeaksAt_iff_satisfiesPlanarBeaksCriterionAt {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) :
    IsPlanarBeaksAt g p ↔ SatisfiesPlanarBeaksCriterionAt g p :=
  ⟨IsPlanarBeaksAt.satisfiesPlanarBeaksCriterionAt,
    (whitney_rieger_saji_planar_recognition hg).2.2.2⟩

/-- **Planar cusp characterization** with arbitrary regular identifier `Λ` and null field `η`
(under standard Lean axioms). -/
theorem isPlanarCuspAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt g Λ η p) :
    IsPlanarCuspAt g p ↔ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 :=
  (isPlanarCuspAt_iff_satisfiesPlanarCuspCriterionAt hg).trans
    (satisfiesPlanarCuspCriterionAt_iff_of_identifier_null hg hcor hΛ hdΛ hη)

/-- **Planar swallowtail characterization** with arbitrary regular identifier `Λ` and null field
`η` (under standard Lean axioms). -/
theorem isPlanarSwallowtailAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²}
    {p : ℝ²} (hg : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt g Λ η p) :
    IsPlanarSwallowtailAt g p ↔
      dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p = 0 ∧ iterDirDeriv η 3 Λ p ≠ 0 :=
  (isPlanarSwallowtailAt_iff_satisfiesPlanarSwallowtailCriterionAt hg).trans
    (satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null hg hcor hΛ hdΛ hη)

/-- **Planar lips characterization** with arbitrary identifier `Λ` (under standard Lean axioms). -/
theorem isPlanarLipsAt_iff_of_identifier {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) :
    IsPlanarLipsAt g p ↔ fderiv ℝ Λ p = 0 ∧ 0 < (planarHessian Λ p).det :=
  (isPlanarLipsAt_iff_satisfiesPlanarLipsCriterionAt hg).trans
    (satisfiesPlanarLipsCriterionAt_iff_of_identifier hcor hΛ)

/-- **Planar beaks characterization** with arbitrary identifier `Λ` and null field `η` (under
standard Lean axioms). -/
theorem isPlanarBeaksAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) (hη : IsPlanarNullFieldAt g Λ η p) :
    IsPlanarBeaksAt g p ↔
      fderiv ℝ Λ p = 0 ∧ (planarHessian Λ p).det < 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 :=
  (isPlanarBeaksAt_iff_satisfiesPlanarBeaksCriterionAt hg).trans
    (satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null hcor hΛ hη)

/-- **Spherical Gauss-map cusp characterization** for any smooth unit normal map `ν : U → S²`
with corank-1 Gauss map at `p`, regular identifier `Λ`, and null field `η` (under standard Lean
axioms). -/
theorem isGaussCuspAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²}
    {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    IsGaussCuspAt ν p ↔ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 :=
  isPlanarCuspAt_iff_of_identifier_null
    (ContDiffAt.gaussChart (hνc.contDiffAt (hopen.mem_nhds hp)))
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hdΛ hη

/-- **Spherical Gauss-map swallowtail characterization** for any smooth unit normal map
`ν : U → S²` with corank-1 Gauss map at `p`, regular identifier `Λ`, and null field `η` (under
standard Lean axioms). -/
theorem isGaussSwallowtailAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²}
    {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    IsGaussSwallowtailAt ν p ↔
      dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p = 0 ∧ iterDirDeriv η 3 Λ p ≠ 0 :=
  isPlanarSwallowtailAt_iff_of_identifier_null
    (ContDiffAt.gaussChart (hνc.contDiffAt (hopen.mem_nhds hp)))
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hdΛ hη

/-- **Spherical Gauss-map lips characterization** for any smooth unit normal map `ν : U → S²`
with corank-1 Gauss map at `p` and identifier `Λ` (under standard Lean axioms). -/
theorem isGaussLipsAt_iff_of_identifier {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p) :
    IsGaussLipsAt ν p ↔ fderiv ℝ Λ p = 0 ∧ 0 < (planarHessian Λ p).det :=
  isPlanarLipsAt_iff_of_identifier
    (ContDiffAt.gaussChart (hνc.contDiffAt (hopen.mem_nhds hp)))
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ

/-- **Spherical Gauss-map beaks characterization** for any smooth unit normal map `ν : U → S²`
with corank-1 Gauss map at `p`, identifier `Λ`, and null field `η` (under standard Lean axioms). -/
theorem isGaussBeaksAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²}
    {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    IsGaussBeaksAt ν p ↔
      fderiv ℝ Λ p = 0 ∧ (planarHessian Λ p).det < 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 :=
  isPlanarBeaksAt_iff_of_identifier_null
    (ContDiffAt.gaussChart (hνc.contDiffAt (hopen.mem_nhds hp)))
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hη

/-- **Two-sided KRSUY / SUY swallowtail wave-front recognition (under standard Lean axioms)**: for
any smooth wave front `(f, ν)` on `U` and `p ∈ U`, `IsSwallowtailFrontAt f p` holds iff `p` is a
second-kind non-degenerate singular point (`dλ(p) ≠ 0`, `ηλ(p) = 0`) and `ηηλ(p) ≠ 0` for an
extended null vector field `η` at `p`. -/
theorem IsFrontOn.isSwallowtailFrontAt_iff {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontOn f ν U) {p : ℝ²} (hp : p ∈ U) :
    IsSwallowtailFrontAt f p ↔
      IsSecondKindNonDegenerateAt f ν p ∧
        ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p ∧
          iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0 :=
  ⟨hf.isFrontalOn.isSecondKindNonDegenerateAt_of_isSwallowtailFrontAt hp,
    fun ⟨h2, hη2⟩ ↦ krsuy_swallowtail_front_recognition hf hp h2 hη2⟩

end

end WaveFront
