/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ComplexStrongDual
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.InfinitePlaceZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.StrongDualZeta
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Asymptotics.TVS

/-!
# Strong-Dual Meromorphy and Uniqueness of Archimedean Local Zeta Functions

This module realizes the archimedean local zeta function $Z_v(\cdot, c)$ at an arbitrary
archimedean place $v : \mathrm{InfinitePlace}\ K$ as a meromorphic function on $\Omega(K_v^\times)$
valued in the strong dual $\mathcal{S}(K_v, \mathbb{C})'_\beta$ (and tempered distributions
$\mathcal{S}'(K_v, \mathbb{C})$):

1. **Strong-dual and tempered-distribution functionals**: for every $c \in \Omega(K_v^\times)$,
   $f \mapsto Z_v(f, c)$ defines a continuous linear functional `localZetaInfinitePlaceCLM v c` in
   `StrongDual ℂ 𝓢(v.Completion, ℂ)` and a tempered distribution `localZetaInfinitePlaceDist v c`
   in `𝓢'(v.Completion, ℂ)`.
2. **Global strong-dual holomorphy away from poles**: on every connected component
   $\Omega(K_v^\times)(\omega)$, the map
   $s \mapsto Z_v(\cdot, \omega \lvert \cdot \rvert_v^s) \in \mathcal{S}(K_v, \mathbb{C})'_\beta$
   is complex differentiable in the strong dual topology away from the simple poles of $\rho_v$
   (and in particular on the positive half-plane $\mathrm{Re}(s) > 0$).
3. **Strong-dual simple-pole residue functionals and convergence**: at every archimedean pole
   ($c_{0, 2k}$, $c_{1, 2k}$ at real places; $c_{r, m}$ at complex places), the residue functional
   is a nonzero element of $\mathcal{S}(K_v, \mathbb{C})'_\beta$, and
   $(s - s_0) \cdot Z_v(\cdot, c(s)) \to \mathrm{Res}_{s = s_0} Z_v(\cdot, c(s))$ in the strong
   dual topology as $s \to s_0$ ($s \neq s_0$).
4. **Global strong-dual functional equation and uniqueness of analytic continuation**: both scalar
   and $\mathcal{S}(K_v, \mathbb{C})'_\beta$-valued analytic continuations from
   $\Omega(K_v^\times)_{>0}$ are unique on every connected component $\Omega(K_v^\times)(\omega)$.

## Main definitions

* `NumberField.IdelicZeta.localZetaInfinitePlaceCLM`, `localZetaInfinitePlaceDist`: strong-dual
  and tempered-distribution realizations of $Z_v(\cdot, c)$ for all $c \in \Omega(K_v^\times)$.
* `NumberField.IdelicZeta.localZetaInfinitePlaceRealEvenResidueCLM`,
  `localZetaInfinitePlaceRealOddResidueCLM`, `localZetaInfinitePlaceComplexResidueCLM`:
  strong-dual residue functionals at every archimedean pole (with corresponding `*Dist` versions).

## Main results

* `NumberField.IdelicZeta.localZetaInfinitePlaceCLM_functional_equation`: strong-dual local
  functional equation $Z_v(\cdot, c) = \rho_v(c) \cdot (Z_v(\cdot, \hat{c}) \circ \mathcal{F}_v)$.
* `NumberField.IdelicZeta.differentiableAt_localZetaInfinitePlaceCLM_component_of_not_pole`,
  `differentiableAt_localZetaInfinitePlaceCLM_component_of_re_pos`: strong-dual holomorphy on
  every connected component away from poles and on $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.tendsto_sub_smul_localZetaInfinitePlaceCLM_realEven`,
  `tendsto_sub_smul_localZetaInfinitePlaceCLM_realOdd`,
  `tendsto_sub_smul_localZetaInfinitePlaceCLM_complex`: strong-dual simple-pole residue limits.
* `NumberField.IdelicZeta.localZetaInfinitePlaceRealEvenResidueCLM_ne_zero`,
  `localZetaInfinitePlaceRealOddResidueCLM_ne_zero`,
  `localZetaInfinitePlaceComplexResidueCLM_ne_zero`: nonvanishing of every archimedean residue
  functional.
* `NumberField.IdelicZeta.localZetaInfinitePlace_unique_continuation`,
  `localZetaInfinitePlaceCLM_unique_continuation`: scalar and strong-dual uniqueness of analytic
  continuation from $\Omega(K_v^\times)_{>0}$ on every connected component.
-/

public section
noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace Topology TauCeti.Contour
open scoped SchwartzMap

namespace NumberField.IdelicZeta

/-! ### Strong-Dual Precomposition Helper -/

/-- Helper: precomposition by a fixed continuous linear map `L : 𝓢(E', ℂ) →L[ℂ] 𝓢(E, ℂ)`
preserves `DifferentiableAt ℂ` in the strong dual topology. -/
private lemma differentiableAt_precomp_strongDual
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : 𝓢(E', ℂ) →L[ℂ] 𝓢(E, ℂ))
    {Φ : ℂ → StrongDual ℂ 𝓢(E, ℂ)} {s₀ : ℂ}
    (hΦ : DifferentiableAt ℂ Φ s₀) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (Φ z).comp L) s₀ := by
  let T : StrongDual ℂ 𝓢(E, ℂ) →L[ℂ] StrongDual ℂ 𝓢(E', ℂ) :=
    ContinuousLinearMap.precomp ℂ L
  obtain ⟨f', hf'⟩ := hΦ
  rw [hasFDerivAt_iff_isLittleOTVS] at hf'
  refine ⟨T.comp f', hasFDerivAt_iff_isLittleOTVS.mpr ?_⟩
  refine (T.isBigOTVS_comp.trans_isLittleOTVS hf').congr_left fun z ↦ ?_
  simp only [Function.comp_apply, map_sub, ContinuousLinearMap.comp_apply, T,
    ContinuousLinearMap.precomp_apply]

/-! ### Strong-Dual and Tempered-Distribution Realization of `Z_v(·, c)` -/

/-- For every archimedean place `v` and every `c ∈ Ω(v.Completionˣ)`, the functional
`f ↦ Z_v(f, c)` realized as a continuous linear functional in
`StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
def localZetaInfinitePlaceCLM {K : Type*} [Field K] (v : InfinitePlace K)
    (c : QuasiCharacter v.Completionˣ) : StrongDual ℂ 𝓢(v.Completion, ℂ) := by
  classical
  exact if hv : v.IsReal then
    let p := (existsUnique_realPlaceQuasiChar hv c).choose
    (localZetaRealCLM p.1 p.2).comp (schwartzEquivReal hv).toContinuousLinearMap
  else
    let hvc := not_isReal_iff_isComplex.mp hv
    let p := (existsUnique_complexPlaceQuasiChar hvc c).choose
    (localZetaComplexCLM p.1 p.2).comp (schwartzEquivComplex hvc).toContinuousLinearMap

/-- At a real place `v`, `localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv ε s)` factors via
`schwartzEquivReal hv`. -/
@[simp]
theorem localZetaInfinitePlaceCLM_realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) (s : ℂ) :
    localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv ε s) =
      (localZetaRealCLM ε s).comp (schwartzEquivReal hv).toContinuousLinearMap := by
  classical
  simp only [localZetaInfinitePlaceCLM, hv, ↓reduceDIte]
  have huniq := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv ε s)).choose_spec.2
    (ε, s) rfl
  rw [← huniq]

/-- At a complex place `v`, `localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hv r s)` factors
via `schwartzEquivComplex hv`. -/
@[simp]
theorem localZetaInfinitePlaceCLM_complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hv r s) =
      (localZetaComplexCLM r s).comp (schwartzEquivComplex hv).toContinuousLinearMap := by
  classical
  have hnr : ¬ v.IsReal := not_isReal_iff_isComplex.mpr hv
  simp only [localZetaInfinitePlaceCLM, hnr, ↓reduceDIte]
  have huniq := (existsUnique_complexPlaceQuasiChar hv (complexPlaceQuasiChar hv r s)).choose_spec.2
    (r, s) rfl
  rw [← huniq]

/-- Evaluating `localZetaInfinitePlaceCLM v c` at `f` gives `localZetaInfinitePlace v f c`. -/
@[simp]
theorem localZetaInfinitePlaceCLM_apply {K : Type*} [Field K] (v : InfinitePlace K)
    (c : QuasiCharacter v.Completionˣ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceCLM v c f = localZetaInfinitePlace v f c := by
  by_cases hv : v.IsReal
  · obtain ⟨⟨ε, s⟩, rfl, _⟩ := existsUnique_realPlaceQuasiChar hv c
    rw [localZetaInfinitePlaceCLM_realPlaceQuasiChar, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, localZetaRealCLM_apply,
      localZetaInfinitePlace_realPlaceQuasiChar]
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨⟨r, s⟩, rfl, _⟩ := existsUnique_complexPlaceQuasiChar hvc c
    rw [localZetaInfinitePlaceCLM_complexPlaceQuasiChar, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, localZetaComplexCLM_apply,
      localZetaInfinitePlace_complexPlaceQuasiChar]

/-- The tempered distribution `Z_v(·, c) ∈ 𝓢'(v.Completion, ℂ)` for every archimedean place `v`
and every `c ∈ Ω(v.Completionˣ)`. -/
def localZetaInfinitePlaceDist {K : Type*} [Field K] (v : InfinitePlace K)
    (c : QuasiCharacter v.Completionˣ) : 𝓢'(v.Completion, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaInfinitePlaceCLM v c)

/-- Evaluating `localZetaInfinitePlaceDist v c` at `f` gives `localZetaInfinitePlace v f c`. -/
@[simp]
theorem localZetaInfinitePlaceDist_apply {K : Type*} [Field K] (v : InfinitePlace K)
    (c : QuasiCharacter v.Completionˣ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceDist v c f = localZetaInfinitePlace v f c :=
  localZetaInfinitePlaceCLM_apply v c f

/-- **Strong-dual local functional equation**: away from poles and dual-poles of `ρ_v`,
`Z_v(·, c) = ρ_v(c) • (Z_v(·, ĉ) ∘L 𝓕_v)` in `StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
theorem localZetaInfinitePlaceCLM_functional_equation {K : Type*} [Field K] (v : InfinitePlace K)
    {c : QuasiCharacter v.Completionˣ} (hc : ¬ IsArchimedeanPoleChar v c)
    (hc' : ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).dualQuasiChar c)) :
    localZetaInfinitePlaceCLM v c =
      rhoInfinitePlace v c •
        ((localZetaInfinitePlaceCLM v
          ((realModulatedGroupInfinitePlace v).dualQuasiChar c)).comp
          (infinitePlaceFourier v)) := by
  ext f
  rw [localZetaInfinitePlaceCLM_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, localZetaInfinitePlaceCLM_apply, smul_eq_mul]
  exact localZetaInfinitePlace_functional_equation v f hc hc'

/-! ### Strong-Dual Holomorphy Away from Poles -/

/-- **Strong-dual holomorphy at a real place**: on `Ω(F_vˣ)(ε)`,
`s ↦ localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv ε s)` is complex differentiable in
`StrongDual ℂ 𝓢(v.Completion, ℂ)` away from its simple poles. -/
theorem differentiableAt_localZetaInfinitePlaceCLM_real {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) {s : ℂ}
    (h0 : ε = 0 → ∀ k : ℕ, s ≠ -((2 * k : ℕ) : ℂ))
    (h1 : ε = 1 → ∀ k : ℕ, s ≠ -((2 * k + 1 : ℕ) : ℂ)) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv ε z)) s := by
  have hfun : (fun z : ℂ ↦ localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv ε z)) =
      fun z : ℂ ↦ (localZetaRealCLM ε z).comp (schwartzEquivReal hv).toContinuousLinearMap :=
    funext fun z ↦ localZetaInfinitePlaceCLM_realPlaceQuasiChar hv ε z
  rw [hfun]
  exact differentiableAt_precomp_strongDual (schwartzEquivReal hv).toContinuousLinearMap
    (differentiableAt_localZetaRealCLM_of_not_pole ε h0 h1)

/-- **Strong-dual holomorphy at a complex place**: on `Ω(F_vˣ)(χ_r)`,
`s ↦ localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hv r s)` is complex differentiable in
`StrongDual ℂ 𝓢(v.Completion, ℂ)` away from `{-|r|/2 - m : m ∈ ℕ}`. -/
theorem differentiableAt_localZetaInfinitePlaceCLM_complex {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (r : ℤ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hv r z)) s := by
  have hfun : (fun z : ℂ ↦ localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hv r z)) =
      fun z : ℂ ↦ (localZetaComplexCLM r z).comp (schwartzEquivComplex hv).toContinuousLinearMap :=
    funext fun z ↦ localZetaInfinitePlaceCLM_complexPlaceQuasiChar hv r z
  rw [hfun]
  exact differentiableAt_precomp_strongDual (schwartzEquivComplex hv).toContinuousLinearMap
    (differentiableAt_localZetaComplexCLM_of_ne_pole r hs)

/-- **Global strong-dual holomorphy on every connected component `Ω(F_vˣ)(ω)`**: for every
archimedean place `v` and every unitary character `ω ∈ (F_vˣ)^1^`,
`s ↦ localZetaInfinitePlaceCLM v (componentChar ω s)` is complex differentiable in
`StrongDual ℂ 𝓢(v.Completion, ℂ)` at every non-pole `s`. -/
theorem differentiableAt_localZetaInfinitePlaceCLM_component_of_not_pole {K : Type*} [Field K]
    (v : InfinitePlace K)
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) {s : ℂ}
    (hs : ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).componentChar ω s)) :
    DifferentiableAt ℂ (fun z : ℂ ↦
      localZetaInfinitePlaceCLM v ((realModulatedGroupInfinitePlace v).componentChar ω z)) s := by
  by_cases hv : v.IsReal
  · obtain ⟨ε, hε, _⟩ := existsUnique_realPlaceQuasiChar_componentChar hv ω
    have hfun : (fun z : ℂ ↦
        localZetaInfinitePlaceCLM v ((realModulatedGroupInfinitePlace v).componentChar ω z)) =
        fun z : ℂ ↦ localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv ε z) :=
      funext fun z ↦ by rw [hε z]
    rw [hfun]
    rw [hε s] at hs
    refine differentiableAt_localZetaInfinitePlaceCLM_real hv ε ?_ ?_
    · rintro rfl k hk
      exact hs ((isArchimedeanPoleChar_realEven_iff hv s).mpr ⟨k, hk⟩)
    · rintro rfl k hk
      exact hs ((isArchimedeanPoleChar_realOdd_iff hv s).mpr ⟨k, hk⟩)
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨r, hr, _⟩ := existsUnique_complexPlaceQuasiChar_componentChar hvc ω
    have hfun : (fun z : ℂ ↦
        localZetaInfinitePlaceCLM v ((realModulatedGroupInfinitePlace v).componentChar ω z)) =
        fun z : ℂ ↦ localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hvc r z) :=
      funext fun z ↦ by rw [hr z]
    rw [hfun]
    rw [hr s] at hs
    exact differentiableAt_localZetaInfinitePlaceCLM_complex hvc r fun m hm ↦
      hs ((isArchimedeanPoleChar_complex_iff hvc r s).mpr ⟨m, hm⟩)

/-- **Strong-dual holomorphy on `Ω(F_vˣ)_{>0}`**: for every archimedean place `v` and every
connected component `ω`, `s ↦ localZetaInfinitePlaceCLM v (componentChar ω s)` is complex
differentiable in `StrongDual ℂ 𝓢(v.Completion, ℂ)` on `0 < s.re`. -/
theorem differentiableAt_localZetaInfinitePlaceCLM_component_of_re_pos {K : Type*} [Field K]
    (v : InfinitePlace K)
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) {s : ℂ}
    (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦
      localZetaInfinitePlaceCLM v ((realModulatedGroupInfinitePlace v).componentChar ω z)) s :=
  differentiableAt_localZetaInfinitePlaceCLM_component_of_not_pole v ω
    (not_isArchimedeanPoleChar_of_isPositiveHalfPlane v
      (((realModulatedGroupInfinitePlace v).isPositiveHalfPlane_componentChar_iff ω s).mpr hs))

/-! ### Strong-Dual Residue Functionals and Simple-Pole Convergence -/

/-- Strong-dual residue functional `f ↦ Res_{s = -2k} Z_v(f, realPlaceQuasiChar hv 0 s)` in
`StrongDual ℂ 𝓢(v.Completion, ℂ)` at a real place `v`. -/
def localZetaInfinitePlaceRealEvenResidueCLM {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) : StrongDual ℂ 𝓢(v.Completion, ℂ) :=
  (localZetaRealZeroResidueCLM k).comp (schwartzEquivReal hv).toContinuousLinearMap

/-- Evaluating `localZetaInfinitePlaceRealEvenResidueCLM hv k` at `f` gives
`Res_{s = -2k} Z_v(f, realPlaceQuasiChar hv 0 s)`. -/
@[simp]
theorem localZetaInfinitePlaceRealEvenResidueCLM_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceRealEvenResidueCLM hv k f =
      residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z))
        (-((2 * k : ℕ) : ℂ)) := by
  have hfun : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z)) =
      localZetaReal (schwartzEquivReal hv f) 0 :=
    funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 0 z
  rw [hfun, localZetaInfinitePlaceRealEvenResidueCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, localZetaRealZeroResidueCLM_apply]

/-- Tempered distribution `f ↦ Res_{s = -2k} Z_v(f, realPlaceQuasiChar hv 0 s)` in
`𝓢'(v.Completion, ℂ)` at a real place `v`. -/
def localZetaInfinitePlaceRealEvenResidueDist {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) : 𝓢'(v.Completion, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    (localZetaInfinitePlaceRealEvenResidueCLM hv k)

/-- Evaluating `localZetaInfinitePlaceRealEvenResidueDist hv k` at `f`. -/
@[simp]
theorem localZetaInfinitePlaceRealEvenResidueDist_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceRealEvenResidueDist hv k f =
      residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 0 z))
        (-((2 * k : ℕ) : ℂ)) :=
  localZetaInfinitePlaceRealEvenResidueCLM_apply hv k f

/-- Every even real residue functional is nonzero in `StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
theorem localZetaInfinitePlaceRealEvenResidueCLM_ne_zero {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    localZetaInfinitePlaceRealEvenResidueCLM hv k ≠ 0 := by
  intro hzero
  have hval := congrArg (fun T : StrongDual ℂ 𝓢(v.Completion, ℂ) ↦
    T (infinitePlaceRealPoleWitness hv (2 * k))) hzero
  rw [localZetaInfinitePlaceRealEvenResidueCLM_apply,
    residue_localZetaInfinitePlace_realEven_poleWitness] at hval
  norm_num at hval

/-- Strong-dual residue functional `f ↦ Res_{s = -(2k + 1)} Z_v(f, realPlaceQuasiChar hv 1 s)` in
`StrongDual ℂ 𝓢(v.Completion, ℂ)` at a real place `v`. -/
def localZetaInfinitePlaceRealOddResidueCLM {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) : StrongDual ℂ 𝓢(v.Completion, ℂ) :=
  (localZetaRealOneResidueCLM k).comp (schwartzEquivReal hv).toContinuousLinearMap

/-- Evaluating `localZetaInfinitePlaceRealOddResidueCLM hv k` at `f` gives
`Res_{s = -(2k + 1)} Z_v(f, realPlaceQuasiChar hv 1 s)`. -/
@[simp]
theorem localZetaInfinitePlaceRealOddResidueCLM_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceRealOddResidueCLM hv k f =
      residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z))
        (-((2 * k + 1 : ℕ) : ℂ)) := by
  have hfun : (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z)) =
      localZetaReal (schwartzEquivReal hv f) 1 :=
    funext fun z ↦ localZetaInfinitePlace_realPlaceQuasiChar hv f 1 z
  rw [hfun, localZetaInfinitePlaceRealOddResidueCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, localZetaRealOneResidueCLM_apply]

/-- Tempered distribution `f ↦ Res_{s = -(2k + 1)} Z_v(f, realPlaceQuasiChar hv 1 s)` in
`𝓢'(v.Completion, ℂ)` at a real place `v`. -/
def localZetaInfinitePlaceRealOddResidueDist {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) : 𝓢'(v.Completion, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    (localZetaInfinitePlaceRealOddResidueCLM hv k)

/-- Evaluating `localZetaInfinitePlaceRealOddResidueDist hv k` at `f`. -/
@[simp]
theorem localZetaInfinitePlaceRealOddResidueDist_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceRealOddResidueDist hv k f =
      residue (fun z ↦ localZetaInfinitePlace v f (realPlaceQuasiChar hv 1 z))
        (-((2 * k + 1 : ℕ) : ℂ)) :=
  localZetaInfinitePlaceRealOddResidueCLM_apply hv k f

/-- Every odd real residue functional is nonzero in `StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
theorem localZetaInfinitePlaceRealOddResidueCLM_ne_zero {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    localZetaInfinitePlaceRealOddResidueCLM hv k ≠ 0 := by
  intro hzero
  have hval := congrArg (fun T : StrongDual ℂ 𝓢(v.Completion, ℂ) ↦
    T (infinitePlaceRealPoleWitness hv (2 * k + 1))) hzero
  rw [localZetaInfinitePlaceRealOddResidueCLM_apply,
    residue_localZetaInfinitePlace_realOdd_poleWitness] at hval
  norm_num at hval

/-- Strong-dual residue functional `f ↦ Res_{s = -|r|/2 - m} Z_v(f, complexPlaceQuasiChar hv r s)`
in `StrongDual ℂ 𝓢(v.Completion, ℂ)` at a complex place `v`. -/
def localZetaInfinitePlaceComplexResidueCLM {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (m : ℕ) : StrongDual ℂ 𝓢(v.Completion, ℂ) :=
  (localZetaComplexResidueCLM r m).comp (schwartzEquivComplex hv).toContinuousLinearMap

/-- Evaluating `localZetaInfinitePlaceComplexResidueCLM hv r m` at `f` gives
`Res_{s = -|r|/2 - m} Z_v(f, complexPlaceQuasiChar hv r s)`. -/
@[simp]
theorem localZetaInfinitePlaceComplexResidueCLM_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (m : ℕ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceComplexResidueCLM hv r m f =
      residue (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z))
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) := by
  have hfun : (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z)) =
      localZetaComplex (schwartzEquivComplex hv f) r :=
    funext fun z ↦ localZetaInfinitePlace_complexPlaceQuasiChar hv f r z
  rw [hfun, localZetaInfinitePlaceComplexResidueCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, localZetaComplexResidueCLM_apply]

/-- Tempered distribution `f ↦ Res_{s = -|r|/2 - m} Z_v(f, complexPlaceQuasiChar hv r s)` in
`𝓢'(v.Completion, ℂ)` at a complex place `v`. -/
def localZetaInfinitePlaceComplexResidueDist {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (m : ℕ) : 𝓢'(v.Completion, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    (localZetaInfinitePlaceComplexResidueCLM hv r m)

/-- Evaluating `localZetaInfinitePlaceComplexResidueDist hv r m` at `f`. -/
@[simp]
theorem localZetaInfinitePlaceComplexResidueDist_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (m : ℕ) (f : 𝓢(v.Completion, ℂ)) :
    localZetaInfinitePlaceComplexResidueDist hv r m f =
      residue (fun z ↦ localZetaInfinitePlace v f (complexPlaceQuasiChar hv r z))
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) :=
  localZetaInfinitePlaceComplexResidueCLM_apply hv r m f

/-- Every complex residue functional is nonzero in `StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
theorem localZetaInfinitePlaceComplexResidueCLM_ne_zero {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (r : ℤ) (m : ℕ) :
    localZetaInfinitePlaceComplexResidueCLM hv r m ≠ 0 := by
  intro hzero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rcases le_total 0 r with hr | hr
  · have hval := congrArg (fun T : StrongDual ℂ 𝓢(v.Completion, ℂ) ↦
      T (infinitePlaceComplexPoleWitness hv m (m + r.natAbs))) hzero
    rw [localZetaInfinitePlaceComplexResidueCLM_apply,
      residue_localZetaInfinitePlace_complex_poleWitness_of_nonneg hv hr m] at hval
    exact h2pi hval
  · have hval := congrArg (fun T : StrongDual ℂ 𝓢(v.Completion, ℂ) ↦
      T (infinitePlaceComplexPoleWitness hv (m + r.natAbs) m)) hzero
    rw [localZetaInfinitePlaceComplexResidueCLM_apply,
      residue_localZetaInfinitePlace_complex_poleWitness_of_nonpos hv hr m] at hval
    exact h2pi hval

/-- **Strong-dual simple-pole residue limit (real place, even poles)**:
`(s + 2k) • localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv 0 s) →
localZetaInfinitePlaceRealEvenResidueCLM hv k` in `StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
theorem tendsto_sub_smul_localZetaInfinitePlaceCLM_realEven {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    Tendsto
      (fun s : ℂ ↦
        (s - -((2 * k : ℕ) : ℂ)) • localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv 0 s))
      (𝓝[≠] (-((2 * k : ℕ) : ℂ)))
      (𝓝 (localZetaInfinitePlaceRealEvenResidueCLM hv k)) := by
  let T : StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] StrongDual ℂ 𝓢(v.Completion, ℂ) :=
    ContinuousLinearMap.precomp ℂ (schwartzEquivReal hv).toContinuousLinearMap
  have hlim := (T.continuous.tendsto _).comp (tendsto_sub_smul_localZetaRealCLM_zero k)
  refine hlim.congr fun s ↦ ?_
  simp only [Function.comp_apply, map_smul, T, ContinuousLinearMap.precomp_apply,
    localZetaInfinitePlaceCLM_realPlaceQuasiChar]

/-- **Strong-dual simple-pole residue limit (real place, odd poles)**:
`(s + 2k + 1) • localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv 1 s) →
localZetaInfinitePlaceRealOddResidueCLM hv k` in `StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
theorem tendsto_sub_smul_localZetaInfinitePlaceCLM_realOdd {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (k : ℕ) :
    Tendsto
      (fun s : ℂ ↦
        (s - -((2 * k + 1 : ℕ) : ℂ)) • localZetaInfinitePlaceCLM v (realPlaceQuasiChar hv 1 s))
      (𝓝[≠] (-((2 * k + 1 : ℕ) : ℂ)))
      (𝓝 (localZetaInfinitePlaceRealOddResidueCLM hv k)) := by
  let T : StrongDual ℂ 𝓢(ℝ, ℂ) →L[ℂ] StrongDual ℂ 𝓢(v.Completion, ℂ) :=
    ContinuousLinearMap.precomp ℂ (schwartzEquivReal hv).toContinuousLinearMap
  have hlim := (T.continuous.tendsto _).comp (tendsto_sub_smul_localZetaRealCLM_one k)
  refine hlim.congr fun s ↦ ?_
  simp only [Function.comp_apply, map_smul, T, ContinuousLinearMap.precomp_apply,
    localZetaInfinitePlaceCLM_realPlaceQuasiChar]

/-- **Strong-dual simple-pole residue limit (complex place)**:
`(s + |r|/2 + m) • localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hv r s) →
localZetaInfinitePlaceComplexResidueCLM hv r m` in `StrongDual ℂ 𝓢(v.Completion, ℂ)`. -/
theorem tendsto_sub_smul_localZetaInfinitePlaceCLM_complex {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (r : ℤ) (m : ℕ) :
    Tendsto
      (fun s : ℂ ↦
        (s - (-(r.natAbs : ℂ) / 2 - (m : ℂ))) •
          localZetaInfinitePlaceCLM v (complexPlaceQuasiChar hv r s))
      (𝓝[≠] (-(r.natAbs : ℂ) / 2 - (m : ℂ)))
      (𝓝 (localZetaInfinitePlaceComplexResidueCLM hv r m)) := by
  let T : StrongDual ℂ 𝓢(ℂ, ℂ) →L[ℂ] StrongDual ℂ 𝓢(v.Completion, ℂ) :=
    ContinuousLinearMap.precomp ℂ (schwartzEquivComplex hv).toContinuousLinearMap
  have hlim := (T.continuous.tendsto _).comp (tendsto_sub_smul_localZetaComplexCLM r m)
  refine hlim.congr fun s ↦ ?_
  simp only [Function.comp_apply, map_smul, T, ContinuousLinearMap.precomp_apply,
    localZetaInfinitePlaceCLM_complexPlaceQuasiChar]

/-! ### Uniqueness of Scalar and Strong-Dual Analytic Continuation -/

/-- **Uniqueness of scalar analytic continuation on every connected component `Ω(F_vˣ)(ω)`**:
any function `g : ℂ → ℂ` analytic away from the archimedean pole quasi-characters on component `ω`
and agreeing with `Z_v^{int}(f, ω |·|_v ^ s)` on `0 < s.re` equals `Z_v(f, ω |·|_v ^ s)` at every
non-pole `s`. -/
theorem localZetaInfinitePlace_unique_continuation {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ))
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup) {g : ℂ → ℂ}
    (hg_an : ∀ s : ℂ,
      ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).componentChar ω s) →
      AnalyticAt ℂ g s)
    (hg_eq : ∀ s : ℂ, 0 < s.re →
      g s = localZetaInfinitePlaceInt v f ((realModulatedGroupInfinitePlace v).componentChar ω s))
    {s : ℂ}
    (hs : ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).componentChar ω s)) :
    g s = localZetaInfinitePlace v f ((realModulatedGroupInfinitePlace v).componentChar ω s) := by
  by_cases hv : v.IsReal
  · obtain ⟨ε, hε, _⟩ := existsUnique_realPlaceQuasiChar_componentChar hv ω
    rw [hε s, localZetaInfinitePlace_realPlaceQuasiChar]
    refine localZetaReal_unique_continuation (schwartzEquivReal hv f) ε
      (fun z h0 h1 ↦ hg_an z (by
        rw [hε z]
        have hε2 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
        rcases hε2 ε with rfl | rfl
        · rw [isArchimedeanPoleChar_realEven_iff hv z]; rintro ⟨k, hk⟩; exact h0 rfl k hk
        · rw [isArchimedeanPoleChar_realOdd_iff hv z]; rintro ⟨k, hk⟩; exact h1 rfl k hk))
      (fun z hz ↦ by
        rw [hg_eq z hz, hε z, localZetaInfinitePlaceInt_realPlaceQuasiChar])
      (by
        rintro rfl k hk
        exact hs (by rw [hε s, isArchimedeanPoleChar_realEven_iff hv s]; exact ⟨k, hk⟩))
      (by
        rintro rfl k hk
        exact hs (by rw [hε s, isArchimedeanPoleChar_realOdd_iff hv s]; exact ⟨k, hk⟩))
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    obtain ⟨r, hr, _⟩ := existsUnique_complexPlaceQuasiChar_componentChar hvc ω
    rw [hr s, localZetaInfinitePlace_complexPlaceQuasiChar]
    refine localZetaComplex_unique_continuation (schwartzEquivComplex hvc f) r
      (fun z hne ↦ hg_an z (by
        rw [hr z, isArchimedeanPoleChar_complex_iff hvc r z]
        rintro ⟨m, hm⟩
        exact hne m hm))
      (fun z hz ↦ by
        rw [hg_eq z hz, hr z, localZetaInfinitePlaceInt_complexPlaceQuasiChar])
      (fun m hm ↦ hs (by rw [hr s, isArchimedeanPoleChar_complex_iff hvc r s]; exact ⟨m, hm⟩))

/-- **Uniqueness of strong-dual analytic continuation on every connected component `Ω(F_vˣ)(ω)`**:
any `StrongDual ℂ 𝓢(v.Completion, ℂ)`-valued family `Φ` whose scalar evaluations `z ↦ Φ z f` are
analytic away from the archimedean poles on component `ω` and agree with
`Z_v^{int}(f, ω |·|_v ^ s)` on `0 < s.re` equals `localZetaInfinitePlaceCLM v (componentChar ω s)`
at every non-pole `s`. -/
theorem localZetaInfinitePlaceCLM_unique_continuation {K : Type*} [Field K] (v : InfinitePlace K)
    (ω : QuasiCharacter (realModulatedGroupInfinitePlace v).normOneSubgroup)
    {Φ : ℂ → StrongDual ℂ 𝓢(v.Completion, ℂ)}
    (hΦ_an : ∀ f : 𝓢(v.Completion, ℂ), ∀ s : ℂ,
      ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).componentChar ω s) →
      AnalyticAt ℂ (fun z ↦ Φ z f) s)
    (hΦ_eq : ∀ f : 𝓢(v.Completion, ℂ), ∀ s : ℂ, 0 < s.re →
      Φ s f = localZetaInfinitePlaceInt v f ((realModulatedGroupInfinitePlace v).componentChar ω s))
    {s : ℂ}
    (hs : ¬ IsArchimedeanPoleChar v ((realModulatedGroupInfinitePlace v).componentChar ω s)) :
    Φ s = localZetaInfinitePlaceCLM v ((realModulatedGroupInfinitePlace v).componentChar ω s) := by
  ext f
  rw [localZetaInfinitePlaceCLM_apply]
  exact localZetaInfinitePlace_unique_continuation v f ω (hΦ_an f) (hΦ_eq f) hs

end NumberField.IdelicZeta
