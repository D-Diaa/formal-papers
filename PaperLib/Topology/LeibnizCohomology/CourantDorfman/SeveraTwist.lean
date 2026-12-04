module

public import PaperLib.Topology.LeibnizCohomology.CourantDorfman.Dirac
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

/-!
# Ševera `3`-Cocycle Twists, `B`-Field Gauge Classification, and Smooth Lie Algebroid Realizations

This module characterizes trilinear twists of the Courant–Dorfman bracket via Loday–Pirashvili
`3`-cocycles, proves Ševera's degree-`3` Chevalley–Eilenberg cohomology classification of `B`-field
gauge equivalences, and instantiates the Dorfman construction on smooth real Lie algebroids:

1. **Leibniz `3`-cocycle twists and Ševera `B`-field gauge classification**:
   for any trilinear Leibniz `3`-cochain `η`, we define `DorfmanAlgebra.twistedBracket η`, prove
   that it satisfies the left Leibniz identity on all triples if and only if
   `(LeibnizBimodule.ofLieModule R G A).coboundary 3 η = 0`, equip cocycle twists
   `DorfmanAlgebra.TwistedDorfmanAlgebra η` with `LeftLeibnizRing` and `LeftLeibnizAlgebra R`,
   prove the exact intertwining criterion `η₁ - η₂ = δ² B`, bundle
   `DorfmanAlgebra.bFieldShearLeibnizEquiv`, and establish Ševera's degree-`3` Chevalley–Eilenberg
   cohomology classification of `B`-field gauge equivalence classes
   (`DorfmanAlgebra.exists_bFieldShear_twistedBracket_iff_mkChevalleyCohomology_eq`).
2. **Smooth Lie algebroid and tangent Dorfman realizations**:
   for any smooth real Lie algebroid `A` (`TauCeti.LieAlgebroid`) over a Hausdorff
   finite-dimensional manifold `M` with smooth underlying vector bundle, we define
   `LieAlgebroid.DorfmanSectionAlgebra` with its canonical `LeftLeibnizAlgebra ℝ` structure and
   surjective anchor `LieAlgebroid.dorfmanAnchorHom`, and prove that the tangent Dorfman algebra
   over `ℝ` has a nonzero diagonal bracket (`LieAlgebroid.exists_tangent_dorfman_lie_self_ne_zero`).

## Main declarations

- `DorfmanAlgebra.twistedBracket`, `DorfmanAlgebra.twistedBracket_leibniz_iff`,
  `DorfmanAlgebra.TwistedDorfmanAlgebra`, `DorfmanAlgebra.bFieldShear_twistedBracket_iff`,
  `DorfmanAlgebra.bFieldShearLeibnizEquiv`,
  `DorfmanAlgebra.exists_bFieldShear_twistedBracket_iff_mkChevalleyCohomology_eq`: `3`-cocycle
  twists and Ševera `B`-field gauge classification.
- `LieAlgebroid.DorfmanSectionAlgebra`, `LieAlgebroid.dorfmanAnchorHom`,
  `LieAlgebroid.dorfmanAnchorHom_surjective`,
  `LieAlgebroid.exists_tangent_dorfman_lie_self_ne_zero`: smooth Lie algebroid and tangent Dorfman
  algebras.

## Source correspondence

- `def:severa_twist_bracket`: `DorfmanAlgebra.twistedBracket`,
  `DorfmanAlgebra.TwistedDorfmanAlgebra`.
- `thm:severa_twist_classification`: `DorfmanAlgebra.twistedBracket_leibniz_iff`,
  `DorfmanAlgebra.TwistedDorfmanAlgebra`, `DorfmanAlgebra.bFieldShear_twistedBracket_iff`,
  `DorfmanAlgebra.bFieldShearLeibnizEquiv`,
  `DorfmanAlgebra.exists_bFieldShear_twistedBracket_iff_mkChevalleyCohomology_eq`.
- `cor:severa_twist_lie_algebroid`: `LieAlgebroid.DorfmanSectionAlgebra`,
  `LieAlgebroid.dorfmanAnchorHom`, `LieAlgebroid.dorfmanAnchorHom_surjective`,
  `LieAlgebroid.exists_tangent_dorfman_lie_self_ne_zero`.
-/

@[expose] public section

universe u v w

namespace DorfmanAlgebra

section SeveraTwists

variable {R : Type u} {G : Type v} {A : Type w} [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup A] [Module R A] [LieRingModule G A] [LieModule R G A]

/-- The `η`-twisted Courant–Dorfman bracket on `DorfmanAlgebra R G A` associated to a trilinear
Leibniz `3`-cochain `η : MultilinearMap R (fun _ : Fin 3 ↦ G) A`:
`⁅(X, α), (Y, β)⁆_η = (⁅X, Y⁆, 𝓛_X β - ι_Y(dα) + η(X, Y, -))`. -/
def twistedBracket (η : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A) :
    DorfmanAlgebra R G A →ₗ[R] DorfmanAlgebra R G A →ₗ[R] DorfmanAlgebra R G A :=
  LinearMap.mk₂ R
    (fun u v ↦ mk ⁅u.fst, v.fst⁆
      (formLieDeriv u.fst v.snd - interiorExtDerivOne v.fst u.snd +
        threeCochainInterior η u.fst v.fst))
    (fun u₁ u₂ v ↦
      ext (add_lie u₁.fst u₂.fst v.fst) <| by
        ext Z
        have hupd : (![u₁.fst + u₂.fst, v.fst, Z] : Fin 3 → G) =
            Function.update ![u₁.fst, v.fst, Z] 0 (u₁.fst + u₂.fst) := by
          ext i; fin_cases i <;> rfl
        have hu1 : Function.update (![u₁.fst, v.fst, Z] : Fin 3 → G) 0 u₁.fst =
            ![u₁.fst, v.fst, Z] := by ext i; fin_cases i <;> rfl
        have hu2 : Function.update (![u₁.fst, v.fst, Z] : Fin 3 → G) 0 u₂.fst =
            ![u₂.fst, v.fst, Z] := by ext i; fin_cases i <;> rfl
        simp only [snd_mk, snd_add, fst_add, map_add, LinearMap.add_apply, LinearMap.sub_apply,
          threeCochainInterior_apply, hupd, η.map_update_add, hu1, hu2]
        abel)
    (fun r u v ↦
      ext (smul_lie r u.fst v.fst) <| by
        ext Z
        have hupd : (![r • u.fst, v.fst, Z] : Fin 3 → G) =
            Function.update ![u.fst, v.fst, Z] 0 (r • u.fst) := by
          ext i; fin_cases i <;> rfl
        have hu : Function.update (![u.fst, v.fst, Z] : Fin 3 → G) 0 u.fst =
            ![u.fst, v.fst, Z] := by ext i; fin_cases i <;> rfl
        simp only [snd_mk, snd_smul, fst_smul, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, threeCochainInterior_apply, hupd, η.map_update_smul, hu,
          RingHom.id_apply, smul_add, smul_sub])
    (fun u v₁ v₂ ↦
      ext (lie_add u.fst v₁.fst v₂.fst) <| by
        ext Z
        have hupd : (![u.fst, v₁.fst + v₂.fst, Z] : Fin 3 → G) =
            Function.update ![u.fst, v₁.fst, Z] 1 (v₁.fst + v₂.fst) := by
          ext i; fin_cases i <;> rfl
        have hu1 : Function.update (![u.fst, v₁.fst, Z] : Fin 3 → G) 1 v₁.fst =
            ![u.fst, v₁.fst, Z] := by ext i; fin_cases i <;> rfl
        have hu2 : Function.update (![u.fst, v₁.fst, Z] : Fin 3 → G) 1 v₂.fst =
            ![u.fst, v₂.fst, Z] := by ext i; fin_cases i <;> rfl
        simp only [snd_mk, snd_add, fst_add, map_add, LinearMap.add_apply, LinearMap.sub_apply,
          threeCochainInterior_apply, hupd, η.map_update_add, hu1, hu2]
        abel)
    (fun r u v ↦
      ext (lie_smul r u.fst v.fst) <| by
        ext Z
        have hupd : (![u.fst, r • v.fst, Z] : Fin 3 → G) =
            Function.update ![u.fst, v.fst, Z] 1 (r • v.fst) := by
          ext i; fin_cases i <;> rfl
        have hu : Function.update (![u.fst, v.fst, Z] : Fin 3 → G) 1 v.fst =
            ![u.fst, v.fst, Z] := by ext i; fin_cases i <;> rfl
        simp only [snd_mk, snd_smul, fst_smul, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, threeCochainInterior_apply, hupd, η.map_update_smul, hu,
          RingHom.id_apply, smul_add, smul_sub])

/-- Definitional formula for `DorfmanAlgebra.twistedBracket`. -/
theorem twistedBracket_def (η : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (u v : DorfmanAlgebra R G A) :
    twistedBracket η u v = ⁅u, v⁆ + mk 0 (threeCochainInterior η u.fst v.fst) :=
  ext (by simp [twistedBracket]) (by simp [twistedBracket])

@[simp, grind =]
theorem fst_twistedBracket (η : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (u v : DorfmanAlgebra R G A) :
    (twistedBracket η u v).fst = ⁅u.fst, v.fst⁆ := rfl

@[simp, grind =]
theorem snd_twistedBracket (η : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (u v : DorfmanAlgebra R G A) :
    (twistedBracket η u v).snd =
      formLieDeriv u.fst v.snd - interiorExtDerivOne v.fst u.snd +
        threeCochainInterior η u.fst v.fst := rfl

@[simp]
theorem twistedBracket_zero (u v : DorfmanAlgebra R G A) :
    twistedBracket 0 u v = ⁅u, v⁆ := by
  rw [twistedBracket_def]
  have h0 :
      threeCochainInterior (0 : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
        u.fst v.fst = 0 := by
    ext Z; rfl
  rw [h0, mk_zero_zero, add_zero]

private lemma snd_twistedBracket_leibniz_defect
    (η : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (u v w : DorfmanAlgebra R G A) (W : G) :
    (twistedBracket η u (twistedBracket η v w) -
      (twistedBracket η (twistedBracket η u v) w +
        twistedBracket η v (twistedBracket η u w))).snd W =
      (LeibnizBimodule.ofLieModule R G A).coboundary 3 η ![u.fst, v.fst, w.fst, W] := by
  have hleib0 : ⁅u, ⁅v, w⁆⁆.snd W = ⁅⁅u, v⁆, w⁆.snd W + ⁅v, ⁅u, w⁆⁆.snd W := by
    have hl := DFunLike.congr_fun (congrArg snd (leibniz_lie u v w)) W
    simpa only [snd_add, LinearMap.add_apply] using hl
  have h1 :
      (twistedBracket η u (twistedBracket η v w)).snd W =
        ⁅u, ⁅v, w⁆⁆.snd W +
          formLieDeriv u.fst (threeCochainInterior η v.fst w.fst) W +
          threeCochainInterior η u.fst ⁅v.fst, w.fst⁆ W := by
    simp only [twistedBracket_def, snd_add, fst_mk, snd_mk, snd_lie, fst_lie, map_add, map_zero,
      threeCochainInterior_zero_right, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.zero_apply]
    abel
  have h2 :
      (twistedBracket η (twistedBracket η u v) w).snd W =
        ⁅⁅u, v⁆, w⁆.snd W -
          interiorExtDerivOne w.fst (threeCochainInterior η u.fst v.fst) W +
          threeCochainInterior η ⁅u.fst, v.fst⁆ w.fst W := by
    simp only [twistedBracket_def, snd_add, fst_mk, snd_mk, snd_lie, fst_lie, map_add, map_zero,
      threeCochainInterior_zero_left, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.zero_apply]
    abel
  have h3 :
      (twistedBracket η v (twistedBracket η u w)).snd W =
        ⁅v, ⁅u, w⁆⁆.snd W +
          formLieDeriv v.fst (threeCochainInterior η u.fst w.fst) W +
          threeCochainInterior η v.fst ⁅u.fst, w.fst⁆ W := by
    simp only [twistedBracket_def, snd_add, fst_mk, snd_mk, snd_lie, fst_lie, map_add, map_zero,
      threeCochainInterior_zero_right, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.zero_apply]
    abel
  rw [snd_sub, snd_add, LinearMap.sub_apply, LinearMap.add_apply, h1, h2, h3, hleib0]
  rw [(LeibnizBimodule.ofLieModule R G A).coboundary_three_apply]
  have hi0 : (![u.fst, v.fst, w.fst, W] : Fin 4 → G) 0 = u.fst := rfl
  have hi1 : (![u.fst, v.fst, w.fst, W] : Fin 4 → G) 1 = v.fst := rfl
  have hi2 : (![u.fst, v.fst, w.fst, W] : Fin 4 → G) 2 = w.fst := rfl
  have hi3 : (![u.fst, v.fst, w.fst, W] : Fin 4 → G) 3 = W := rfl
  rw [hi0, hi1, hi2, hi3]
  simp only [LeibnizBimodule.ofLieModule_lact_apply, LeibnizBimodule.ofLieModule_ract_apply,
    formLieDeriv_apply, interiorExtDerivOne_apply, threeCochainInterior_apply]
  abel

/-- Leibniz `3`-cocycle twist theorem: for an arbitrary trilinear cochain
`η : MultilinearMap R (fun _ : Fin 3 ↦ G) A`, the `η`-twisted Dorfman bracket satisfies the left
Leibniz identity on all triples in `DorfmanAlgebra R G A` if and only if `η` is a Loday–Pirashvili
`3`-cocycle (`(LeibnizBimodule.ofLieModule R G A).coboundary 3 η = 0`). -/
theorem twistedBracket_leibniz_iff (η : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A) :
    (∀ u v w : DorfmanAlgebra R G A,
      twistedBracket η u (twistedBracket η v w) =
        twistedBracket η (twistedBracket η u v) w +
          twistedBracket η v (twistedBracket η u w)) ↔
      (LeibnizBimodule.ofLieModule R G A).coboundary 3 η = 0 := by
  constructor
  · intro hleib
    ext x
    have hzero :
        (twistedBracket η (mk (x 0) 0)
            (twistedBracket η (mk (x 1) 0) (mk (x 2) 0)) -
          (twistedBracket η (twistedBracket η (mk (x 0) 0) (mk (x 1) 0)) (mk (x 2) 0) +
            twistedBracket η (mk (x 1) 0)
              (twistedBracket η (mk (x 0) 0) (mk (x 2) 0)))).snd (x 3) = 0 := by
      rw [hleib, sub_self, snd_zero, LinearMap.zero_apply]
    rw [snd_twistedBracket_leibniz_defect] at hzero
    have hx : (![x 0, x 1, x 2, x 3] : Fin 4 → G) = x := by
      ext i; fin_cases i <;> rfl
    simp only [fst_mk] at hzero
    rwa [hx] at hzero
  · intro hcoc u v w
    refine ext (leibniz_lie u.fst v.fst w.fst) ?_
    ext W
    apply sub_eq_zero.mp
    change (twistedBracket η u (twistedBracket η v w) -
      (twistedBracket η (twistedBracket η u v) w +
        twistedBracket η v (twistedBracket η u w))).snd W = 0
    rw [snd_twistedBracket_leibniz_defect, hcoc, zero_apply]

/-- Type carrier for the Courant–Dorfman algebra twisted by a Leibniz `3`-cocycle
`η : (LeibnizBimodule.ofLieModule R G A).cocycles 3`, carrying canonical `LeftLeibnizRing` and
`LeftLeibnizAlgebra R` instances. -/
def TwistedDorfmanAlgebra
    (_η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) : Type (max v w) :=
  DorfmanAlgebra R G A

namespace TwistedDorfmanAlgebra

/-- Wraps an element of `DorfmanAlgebra R G A` into `TwistedDorfmanAlgebra η`. -/
def ofDorfman {η : (LeibnizBimodule.ofLieModule R G A).cocycles 3}
    (u : DorfmanAlgebra R G A) : TwistedDorfmanAlgebra η := u

/-- Underlying element of `DorfmanAlgebra R G A` of an element of `TwistedDorfmanAlgebra η`. -/
def toDorfman {η : (LeibnizBimodule.ofLieModule R G A).cocycles 3}
    (u : TwistedDorfmanAlgebra η) : DorfmanAlgebra R G A := u

@[simp, grind =]
theorem toDorfman_ofDorfman {η : (LeibnizBimodule.ofLieModule R G A).cocycles 3}
    (u : DorfmanAlgebra R G A) : toDorfman (ofDorfman (η := η) u) = u := rfl

@[simp, grind =]
theorem ofDorfman_toDorfman {η : (LeibnizBimodule.ofLieModule R G A).cocycles 3}
    (u : TwistedDorfmanAlgebra η) : ofDorfman (toDorfman u) = u := rfl

/-- Extensionality for `TwistedDorfmanAlgebra η` via `toDorfman`. -/
@[ext]
theorem ext {η : (LeibnizBimodule.ofLieModule R G A).cocycles 3}
    {u v : TwistedDorfmanAlgebra η} (h : toDorfman u = toDorfman v) : u = v := h

/-- Zero element of `TwistedDorfmanAlgebra η`. -/
instance instZero (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) :
    Zero (TwistedDorfmanAlgebra η) :=
  inferInstanceAs (Zero (DorfmanAlgebra R G A))

/-- `TwistedDorfmanAlgebra η` is inhabited by `0`. -/
instance instInhabited (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) :
    Inhabited (TwistedDorfmanAlgebra η) := ⟨0⟩

/-- Additive commutative group structure on `TwistedDorfmanAlgebra η`. -/
instance instAddCommGroup (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) :
    AddCommGroup (TwistedDorfmanAlgebra η) :=
  inferInstanceAs (AddCommGroup (DorfmanAlgebra R G A))

/-- `R`-module structure on `TwistedDorfmanAlgebra η`. -/
instance instModule (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) :
    Module R (TwistedDorfmanAlgebra η) :=
  inferInstanceAs (Module R (DorfmanAlgebra R G A))

/-- `TwistedDorfmanAlgebra η` is nontrivial whenever the anchor module `G` is nontrivial. -/
instance instNontrivial (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) [Nontrivial G] :
    Nontrivial (TwistedDorfmanAlgebra η) :=
  inferInstanceAs (Nontrivial (DorfmanAlgebra R G A))

/-- `η`-twisted Dorfman bracket on `TwistedDorfmanAlgebra η`. -/
instance instBracket (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) :
    Bracket (TwistedDorfmanAlgebra η) (TwistedDorfmanAlgebra η) where
  bracket u v := ofDorfman (twistedBracket η.1 (toDorfman u) (toDorfman v))

@[simp, grind =]
theorem toDorfman_lie (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3)
    (u v : TwistedDorfmanAlgebra η) :
    toDorfman ⁅u, v⁆ = twistedBracket η.1 (toDorfman u) (toDorfman v) := rfl

/-- `LeftLeibnizRing` instance on `TwistedDorfmanAlgebra η` for every Leibniz `3`-cocycle `η`. -/
instance instLeftLeibnizRing (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) :
    LeftLeibnizRing (TwistedDorfmanAlgebra η) where
  add_lie u v w := LinearMap.map_add₂ (twistedBracket η.1) u v w
  lie_add u v w := map_add (twistedBracket η.1 u) v w
  leibniz_lie := (twistedBracket_leibniz_iff η.1).mpr
    (((LeibnizBimodule.ofLieModule R G A).mem_cocycles_iff η.1).mp η.2)

/-- `LeftLeibnizAlgebra R` instance on `TwistedDorfmanAlgebra η` for every Leibniz `3`-cocycle
`η`. -/
instance instLeftLeibnizAlgebra (η : (LeibnizBimodule.ofLieModule R G A).cocycles 3) :
    LeftLeibnizAlgebra R (TwistedDorfmanAlgebra η) where
  smul_lie r u v := LinearMap.map_smul₂ (twistedBracket η.1) r u v
  lie_smul r u v := map_smul (twistedBracket η.1 u) r v

end TwistedDorfmanAlgebra

/-- Ševera `B`-field intertwining criterion: for arbitrary trilinear `3`-cochains `η₁, η₂` and an
alternating `2`-cochain `B`, `bFieldShear B` intertwines `twistedBracket η₁` with
`twistedBracket η₂` on all pairs in `DorfmanAlgebra R G A` if and only if
`η₁ - η₂ = δ² B` in `CL³(G; A)`. -/
theorem bFieldShear_twistedBracket_iff
    (η₁ η₂ : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (B : AlternatingMap R G A (Fin 2)) :
    (∀ u v : DorfmanAlgebra R G A,
      bFieldShear B (twistedBracket η₁ u v) =
        twistedBracket η₂ (bFieldShear B u) (bFieldShear B v)) ↔
      η₁ - η₂ = (LeibnizBimodule.ofLieModule R G A).coboundary 2 B.toMultilinearMap := by
  have hdiff : ∀ (u v : DorfmanAlgebra R G A) (Z : G),
      (bFieldShear B (twistedBracket η₁ u v) -
        twistedBracket η₂ (bFieldShear B u) (bFieldShear B v)).snd Z =
        (η₁ - η₂ - (LeibnizBimodule.ofLieModule R G A).coboundary 2 B.toMultilinearMap)
          ![u.fst, v.fst, Z] := by
    intro u v Z
    have hcurv :
        formLieDeriv u.fst (twoFormInterior B v.fst) Z -
          interiorExtDerivOne v.fst (twoFormInterior B u.fst) Z =
          twoFormInterior B ⁅u.fst, v.fst⁆ Z +
            ((LeibnizBimodule.ofLieModule R G A).coboundary 2 B.toMultilinearMap)
              ![u.fst, v.fst, Z] := by
      have hc := DFunLike.congr_fun
        (formLieDeriv_twoFormInterior_sub_interiorExtDerivOne B u.fst v.fst) Z
      simpa only [LinearMap.sub_apply, LinearMap.add_apply, threeCochainInterior_apply,
        LieModule.toMultilinearMap_chevalleyCoboundary] using hc
    have hlhs :
        (bFieldShear B (twistedBracket η₁ u v) -
          twistedBracket η₂ (bFieldShear B u) (bFieldShear B v)).snd Z =
          η₁ ![u.fst, v.fst, Z] - η₂ ![u.fst, v.fst, Z] + twoFormInterior B ⁅u.fst, v.fst⁆ Z -
            (formLieDeriv u.fst (twoFormInterior B v.fst) Z -
              interiorExtDerivOne v.fst (twoFormInterior B u.fst) Z) := by
      simp only [snd_sub, snd_bFieldShear, fst_bFieldShear, snd_twistedBracket, fst_twistedBracket,
        map_add, LinearMap.sub_apply, LinearMap.add_apply, threeCochainInterior_apply]
      abel
    rw [hlhs, hcurv, sub_apply, sub_apply]
    abel
  constructor
  · intro hint
    ext x
    apply sub_eq_zero.mp
    have hx : (![x 0, x 1, x 2] : Fin 3 → G) = x := by ext i; fin_cases i <;> rfl
    rw [← hx, ← sub_apply]
    have h0 := hdiff (mk (x 0) 0) (mk (x 1) 0) (x 2)
    rw [hint, sub_self, snd_zero, LinearMap.zero_apply] at h0
    exact h0.symm
  · intro hcob u v
    refine ext rfl ?_
    ext Z
    apply sub_eq_zero.mp
    change (bFieldShear B (twistedBracket η₁ u v) -
      twistedBracket η₂ (bFieldShear B u) (bFieldShear B v)).snd Z = 0
    rw [hdiff, hcob, sub_self, zero_apply]

/-- Bundled left Leibniz `R`-algebra equivalence `TwistedDorfmanAlgebra η₁ ≃
TwistedDorfmanAlgebra η₂` induced by `bFieldShear B` whenever `η₁ - η₂ = δ² B`. -/
def bFieldShearLeibnizEquiv
    (η₁ η₂ : (LeibnizBimodule.ofLieModule R G A).cocycles 3)
    (B : AlternatingMap R G A (Fin 2))
    (hB : η₁.1 - η₂.1 = (LeibnizBimodule.ofLieModule R G A).coboundary 2 B.toMultilinearMap) :
    LeibnizEquiv R (TwistedDorfmanAlgebra η₁) (TwistedDorfmanAlgebra η₂) where
  toLinearEquiv := bFieldShear B
  map_lie' := (bFieldShear_twistedBracket_iff η₁.1 η₂.1 B).mpr hB

@[simp]
theorem toDorfman_bFieldShearLeibnizEquiv
    (η₁ η₂ : (LeibnizBimodule.ofLieModule R G A).cocycles 3)
    (B : AlternatingMap R G A (Fin 2))
    (hB : η₁.1 - η₂.1 = (LeibnizBimodule.ofLieModule R G A).coboundary 2 B.toMultilinearMap)
    (u : TwistedDorfmanAlgebra η₁) :
    TwistedDorfmanAlgebra.toDorfman (bFieldShearLeibnizEquiv η₁ η₂ B hB u) =
      bFieldShear B (TwistedDorfmanAlgebra.toDorfman u) := rfl

/-- Ševera cohomology classification theorem: for any two Chevalley–Eilenberg `3`-cocycles
`η₁, η₂ : LieModule.chevalleyCocycles R G A 3`, there exists an alternating `2`-cochain `B` whose
`B`-field shear `bFieldShear B` intertwines `twistedBracket η₁` with `twistedBracket η₂` if and
only if `η₁` and `η₂` represent the same cohomology class in
`LieModule.chevalleyCohomology R G A 3`. -/
theorem exists_bFieldShear_twistedBracket_iff_mkChevalleyCohomology_eq
    (η₁ η₂ : LieModule.chevalleyCocycles R G A 3) :
    (∃ B : AlternatingMap R G A (Fin 2),
      ∀ u v : DorfmanAlgebra R G A,
        bFieldShear B (twistedBracket η₁.1.toMultilinearMap u v) =
          twistedBracket η₂.1.toMultilinearMap (bFieldShear B u) (bFieldShear B v)) ↔
      LieModule.mkChevalleyCohomology R G A 3 η₁ =
        LieModule.mkChevalleyCohomology R G A 3 η₂ := by
  simp only [bFieldShear_twistedBracket_iff, LieModule.mkChevalleyCohomology_eq_iff,
    LieModule.mem_chevalleyCoboundaries_succ_iff]
  refine exists_congr fun B ↦ ?_
  rw [← AlternatingMap.coe_multilinearMap_injective.eq_iff,
    LieModule.toMultilinearMap_chevalleyCoboundary, Submodule.coe_sub,
    AlternatingMap.toMultilinearMap_sub]
  exact eq_comm

end SeveraTwists

end DorfmanAlgebra

/-! ### Smooth Lie Algebroid and Tangent Dorfman Algebras -/

namespace LieAlgebroid

open Bundle Manifold
open scoped ContDiff

section SmoothSectionDorfman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- The smooth Courant–Dorfman section algebra `𝒟_ℝ(Γ(A), C^∞(M))` attached to a smooth real Lie
algebroid `A` over a Hausdorff finite-dimensional manifold `M`, carrying automatic `AddCommGroup`,
`Module ℝ`, `Bracket`, `LeftLeibnizRing`, and `LeftLeibnizAlgebra ℝ` instances via anchor
differentiation of smooth functions. -/
abbrev DorfmanSectionAlgebra (A : TauCeti.LieAlgebroid I F V) : Type _ :=
  DorfmanAlgebra ℝ A.Sections C^∞⟮I, M; ℝ⟯

/-- Surjective left Leibniz `ℝ`-algebra anchor projection from `DorfmanSectionAlgebra A` onto the
Lie algebra `A.Sections` of smooth sections of `A`. -/
noncomputable def dorfmanAnchorHom (A : TauCeti.LieAlgebroid I F V) :
    LeibnizHom ℝ (DorfmanSectionAlgebra A) A.Sections :=
  DorfmanAlgebra.anchorHom

/-- Definitional characterization of `LieAlgebroid.dorfmanAnchorHom`. -/
theorem dorfmanAnchorHom_def (A : TauCeti.LieAlgebroid I F V) :
    dorfmanAnchorHom A = DorfmanAlgebra.anchorHom := rfl

@[simp, grind =]
theorem dorfmanAnchorHom_apply (A : TauCeti.LieAlgebroid I F V) (u : DorfmanSectionAlgebra A) :
    dorfmanAnchorHom A u = u.fst := rfl

/-- The section-level Dorfman anchor homomorphism `dorfmanAnchorHom A` is surjective. -/
theorem dorfmanAnchorHom_surjective (A : TauCeti.LieAlgebroid I F V) :
    Function.Surjective (dorfmanAnchorHom A) :=
  DorfmanAlgebra.anchorHom_surjective

end SmoothSectionDorfman

section TangentRealLineWitness

/-- On the real line `M = ℝ`, the Courant–Dorfman algebra of the tangent Lie algebroid
`TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ` admits a pair `u = (∂_t, X ↦ t · X(t))` whose diagonal
Dorfman bracket `⁅u, u⁆` is nonzero, witnessing that smooth tangent Dorfman algebras are genuine
non-Lie left Leibniz `ℝ`-algebras. -/
theorem exists_tangent_dorfman_lie_self_ne_zero :
    ∃ u : DorfmanSectionAlgebra (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ), ⁅u, u⁆ ≠ 0 := by
  let T := TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ
  let unitSec : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ :=
    ⟨fun x : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1 : ℝ),
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩
  let unitVec : T.Sections := T.sectionsEquiv.symm unitSec
  let idSmooth : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ContMDiffMap.id
  let α : T.Sections →ₗ[ℝ] C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ :=
    { toFun := fun X ↦ idSmooth * ⁅X, idSmooth⁆
      map_add' := fun X Y ↦ by rw [add_lie, mul_add]
      map_smul' := fun c X ↦ by rw [smul_lie, mul_smul_comm]; rfl }
  have hderiv : ⁅unitVec, idSmooth⁆ = ContMDiffMap.const (1 : ℝ) := by
    ext t
    rw [TauCeti.LieAlgebroid.Sections.lie_apply, TauCeti.LieAlgebroid.tangent_anchor_apply]
    have hsec : T.sectionsEquiv unitVec = unitSec := T.sectionsEquiv.apply_symm_apply unitSec
    have hu : T.sectionsEquiv unitVec t =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ) :=
      congrArg (fun s ↦ s t) hsec
    have hid : (⇑idSmooth : ℝ → ℝ) = id := rfl
    rw [hu, hid, mvfderiv_eq_fderiv]
    simp [ContMDiffMap.const]
  have hα : α unitVec = idSmooth := by
    ext t
    change idSmooth t * ⁅unitVec, idSmooth⁆ t = idSmooth t
    rw [hderiv]
    simp [ContMDiffMap.const]
  refine ⟨DorfmanAlgebra.mk unitVec α, fun hzero ↦ one_ne_zero (α := ℝ) ?_⟩
  have hsnd : (⁅DorfmanAlgebra.mk unitVec α, DorfmanAlgebra.mk unitVec α⁆.snd unitVec) (0 : ℝ) =
      0 := by
    rw [hzero, DorfmanAlgebra.snd_zero, LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  rw [DorfmanAlgebra.lie_self_eq, DorfmanAlgebra.snd_mk, DorfmanAlgebra.fst_mk,
    DorfmanAlgebra.snd_mk, hα, DorfmanAlgebra.extDerivZero_apply, hderiv] at hsnd
  exact hsnd

end TangentRealLineWitness

end LieAlgebroid
