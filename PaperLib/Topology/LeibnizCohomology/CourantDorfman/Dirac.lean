module

public import PaperLib.Topology.LeibnizCohomology.ChevalleyComparison.LowDegree
public import PaperLib.Topology.LeibnizCohomology.CourantDorfman.Defs
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Courant–Dorfman Bracket, Left Leibniz Structure, Dirac Subalgebras, and `2`-Form Graphs

This module equips `DorfmanAlgebra R G A` with its differential operators and Courant–Dorfman
bracket, establishes the unconditional left Leibniz algebra structure and Dirac subalgebra theory,
characterizes closed presymplectic `2`-form graphs, and constructs a non-Lie polynomial derivation
witness:

1. **Differential operators and Dorfman bracket**:
   `DorfmanAlgebra.extDerivZero`, `DorfmanAlgebra.formLieDeriv`,
   `DorfmanAlgebra.interiorExtDerivOne`, and the Courant–Dorfman `Bracket` instance.
2. **Left Leibniz algebra structure, anchor projection, and Courant defect**:
   `DorfmanAlgebra.instLeftLeibnizRing`, `DorfmanAlgebra.instLeftLeibnizAlgebra`,
   `DorfmanAlgebra.anchorHom`, `DorfmanAlgebra.lie_self_eq`, `DorfmanAlgebra.lie_add_swap_eq`, and
   `DorfmanAlgebra.extDerivZero_lie`.
3. **Dirac subalgebras and presymplectic `2`-form graphs**:
   `DorfmanAlgebra.IsDorfmanInvolutive`, induced `LieRing` and `LieAlgebra R` instances on
   `DorfmanAlgebra.DiracSubalgebra`, curvature formula `DorfmanAlgebra.twoFormGraph_lie_eq`, and
   the closure characterization `DorfmanAlgebra.isDorfmanInvolutive_twoFormGraph_iff`.
4. **Non-Lie polynomial derivation witness**:
   `DorfmanAlgebra.polynomialWitness`, `DorfmanAlgebra.exists_lie_self_ne_zero_polynomial`,
   `DorfmanAlgebra.leibnizKernel_ne_bot_polynomial`, and
   `DorfmanAlgebra.exists_stronglyIsotropic_and_dorfmanInvolutive_separation`.

## Main declarations

- `DorfmanAlgebra.extDerivZero`, `DorfmanAlgebra.formLieDeriv`,
  `DorfmanAlgebra.interiorExtDerivOne`, `DorfmanAlgebra.instBracket`: differential operators and
  Dorfman bracket.
- `DorfmanAlgebra.instLeftLeibnizRing`, `DorfmanAlgebra.instLeftLeibnizAlgebra`,
  `DorfmanAlgebra.anchorHom`, `DorfmanAlgebra.lie_self_eq`, `DorfmanAlgebra.lie_add_swap_eq`,
  `DorfmanAlgebra.extDerivZero_lie`: left Leibniz algebra structure and Courant defect formulas.
- `DorfmanAlgebra.IsDorfmanInvolutive`, `DorfmanAlgebra.DiracSubalgebra.toLieRing`,
  `DorfmanAlgebra.DiracSubalgebra.toLieAlgebra`, `DorfmanAlgebra.twoFormGraph_lie_eq`,
  `DorfmanAlgebra.isDorfmanInvolutive_twoFormGraph_iff`: Dirac subalgebras and presymplectic graphs.
- `DorfmanAlgebra.polynomialWitness`, `DorfmanAlgebra.exists_lie_self_ne_zero_polynomial`,
  `DorfmanAlgebra.leibnizKernel_ne_bot_polynomial`: non-Lie polynomial derivation witness.

## Source correspondence

- `def:lc_dorfman_algebra`: `DorfmanAlgebra.extDerivZero`, `DorfmanAlgebra.formLieDeriv`,
  `DorfmanAlgebra.interiorExtDerivOne`, `DorfmanAlgebra.interiorExtDerivOne_eq_sub`,
  `DorfmanAlgebra.instBracket`, `DorfmanAlgebra.snd_lie_eq_formLieDeriv_sub_add_extDerivZero`,
  `DorfmanAlgebra.IsDorfmanInvolutive`.
- `thm:lc_dorfman_leibniz_and_dirac`: `DorfmanAlgebra.instLeftLeibnizRing`,
  `DorfmanAlgebra.instLeftLeibnizAlgebra`, `DorfmanAlgebra.anchorHom`,
  `DorfmanAlgebra.anchorHom_surjective`, `DorfmanAlgebra.lie_self_eq`,
  `DorfmanAlgebra.lie_add_swap_eq`, `DorfmanAlgebra.extDerivZero_lie`,
  `DorfmanAlgebra.exists_lie_self_ne_zero_polynomial`,
  `DorfmanAlgebra.leibnizKernel_ne_bot_polynomial`,
  `DorfmanAlgebra.DiracSubalgebra.toLieRing`, `DorfmanAlgebra.DiracSubalgebra.toLieAlgebra`,
  `DorfmanAlgebra.twoFormGraph_lie_eq`, `DorfmanAlgebra.isDorfmanInvolutive_twoFormGraph_iff`.
-/

@[expose] public section

universe u v w

namespace DorfmanAlgebra

section OperatorsAndBracket

variable {R : Type u} {G : Type v} {A : Type w} [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup A] [Module R A] [LieRingModule G A] [LieModule R G A]

/-- Degree-`0` exterior differential `d : A →ₗ[R] (G →ₗ[R] A)` given by `(df)(Y) = ⁅Y, f⁆`. -/
def extDerivZero : A →ₗ[R] (G →ₗ[R] A) :=
  LinearMap.mk₂ R (fun f Y ↦ ⁅Y, f⁆)
    (fun f₁ f₂ Y ↦ lie_add Y f₁ f₂)
    (fun r f Y ↦ lie_smul r Y f)
    (fun f Y₁ Y₂ ↦ add_lie Y₁ Y₂ f)
    (fun r f Y ↦ smul_lie r Y f)

/-- Definitional formula for `DorfmanAlgebra.extDerivZero`. -/
@[simp, grind =]
theorem extDerivZero_apply (f : A) (Y : G) : extDerivZero (R := R) f Y = ⁅Y, f⁆ := rfl

/-- Coadjoint Lie derivative `𝓛_X : (G →ₗ[R] A) →ₗ[R] (G →ₗ[R] A)` acting on `1`-forms by
`(𝓛_X β)(Z) = ⁅X, β Z⁆ - β ⁅X, Z⁆`. -/
def formLieDeriv : G →ₗ[R] (G →ₗ[R] A) →ₗ[R] (G →ₗ[R] A) where
  toFun X :=
    LinearMap.mk₂ R (fun β Z ↦ ⁅X, β Z⁆ - β ⁅X, Z⁆)
      (fun β₁ β₂ Z ↦ by simp only [LinearMap.add_apply, lie_add]; abel)
      (fun r β Z ↦ by simp only [LinearMap.smul_apply, lie_smul, smul_sub])
      (fun β Z₁ Z₂ ↦ by simp only [map_add, lie_add]; abel)
      (fun r β Z ↦ by simp only [map_smul, lie_smul, smul_sub])
  map_add' X₁ X₂ := by
    ext β Z
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, add_lie, map_add]
    abel
  map_smul' r X := by
    ext β Z
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply, smul_lie, map_smul,
      smul_sub]

/-- Definitional formula for `DorfmanAlgebra.formLieDeriv`. -/
@[simp, grind =]
theorem formLieDeriv_apply (X : G) (β : G →ₗ[R] A) (Z : G) :
    formLieDeriv X β Z = ⁅X, β Z⁆ - β ⁅X, Z⁆ := rfl

/-- Contracted `1`-form exterior derivative `ι_Y(dα) : (G →ₗ[R] A) →ₗ[R] (G →ₗ[R] A)` defined by
`(ι_Y(dα))(Z) = ⁅Y, α Z⁆ - ⁅Z, α Y⁆ - α ⁅Y, Z⁆`. -/
def interiorExtDerivOne : G →ₗ[R] (G →ₗ[R] A) →ₗ[R] (G →ₗ[R] A) where
  toFun Y :=
    LinearMap.mk₂ R (fun α Z ↦ ⁅Y, α Z⁆ - ⁅Z, α Y⁆ - α ⁅Y, Z⁆)
      (fun α₁ α₂ Z ↦ by simp only [LinearMap.add_apply, lie_add]; abel)
      (fun r α Z ↦ by simp only [LinearMap.smul_apply, lie_smul, smul_sub])
      (fun α Z₁ Z₂ ↦ by simp only [map_add, lie_add, add_lie]; abel)
      (fun r α Z ↦ by simp only [map_smul, lie_smul, smul_lie, smul_sub])
  map_add' Y₁ Y₂ := by
    ext α Z
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, add_lie, lie_add, map_add]
    abel
  map_smul' r Y := by
    ext α Z
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply, smul_lie, map_smul,
      lie_smul, smul_sub]

/-- Definitional formula for `DorfmanAlgebra.interiorExtDerivOne`. -/
@[simp, grind =]
theorem interiorExtDerivOne_apply (Y : G) (α : G →ₗ[R] A) (Z : G) :
    interiorExtDerivOne Y α Z = ⁅Y, α Z⁆ - ⁅Z, α Y⁆ - α ⁅Y, Z⁆ := rfl

/-- Cartan identity on `1`-forms: `ι_Y(dα) = 𝓛_Y α - d(α Y)`. -/
theorem interiorExtDerivOne_eq_sub (Y : G) (α : G →ₗ[R] A) :
    interiorExtDerivOne Y α = formLieDeriv Y α - extDerivZero (α Y) := by
  ext Z
  simp only [interiorExtDerivOne_apply, LinearMap.sub_apply, formLieDeriv_apply,
    extDerivZero_apply]
  abel

/-- Square-zero consequence `ι_Y(d(df)) = 0` for every `f : A` and `Y : G`. -/
@[simp]
theorem interiorExtDerivOne_extDerivZero (Y : G) (f : A) :
    interiorExtDerivOne Y (extDerivZero (R := R) f) = 0 := by
  ext Z
  simp only [interiorExtDerivOne_apply, extDerivZero_apply, LinearMap.zero_apply,
    leibniz_lie Y Z f]
  abel

/-- Equivariance of the degree-`0` exterior differential: `𝓛_X (df) = d⁅X, f⁆`. -/
@[simp]
theorem formLieDeriv_extDerivZero (X : G) (f : A) :
    formLieDeriv X (extDerivZero (R := R) f) = extDerivZero (R := R) ⁅X, f⁆ := by
  ext Z
  simp only [formLieDeriv_apply, extDerivZero_apply, leibniz_lie X Z f]
  abel

/-- Commutator identity for the coadjoint Lie derivative on `1`-forms:
`𝓛_X (𝓛_Y β) - 𝓛_Y (𝓛_X β) = 𝓛_⁅X, Y⁆ β`. -/
theorem formLieDeriv_commutator (X Y : G) (β : G →ₗ[R] A) :
    formLieDeriv X (formLieDeriv Y β) - formLieDeriv Y (formLieDeriv X β) =
      formLieDeriv ⁅X, Y⁆ β := by
  ext Z
  simp only [LinearMap.sub_apply, formLieDeriv_apply, lie_sub, leibniz_lie X Y (β Z),
    leibniz_lie X Y Z, map_add]
  abel

/-- The `R`-bilinear Courant–Dorfman bracket on `DorfmanAlgebra R G A`:
`⁅(X, α), (Y, β)⁆ = (⁅X, Y⁆, 𝓛_X β - ι_Y(dα))`. -/
instance instBracket : Bracket (DorfmanAlgebra R G A) (DorfmanAlgebra R G A) where
  bracket u v := mk ⁅u.fst, v.fst⁆ (formLieDeriv u.fst v.snd - interiorExtDerivOne v.fst u.snd)

/-- Definitional formula for the Courant–Dorfman bracket on `DorfmanAlgebra R G A`. -/
theorem bracket_def (u v : DorfmanAlgebra R G A) :
    ⁅u, v⁆ = mk ⁅u.fst, v.fst⁆ (formLieDeriv u.fst v.snd - interiorExtDerivOne v.fst u.snd) := rfl

@[simp, grind =]
theorem fst_lie (u v : DorfmanAlgebra R G A) : ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ := rfl

@[simp, grind =]
theorem snd_lie (u v : DorfmanAlgebra R G A) :
    ⁅u, v⁆.snd = formLieDeriv u.fst v.snd - interiorExtDerivOne v.fst u.snd := rfl

/-- Cartan expansion of the second coordinate of the Dorfman bracket:
`⁅u, v⁆.snd = 𝓛_{u.fst} v.snd - 𝓛_{v.fst} u.snd + d(u.snd v.fst)`. -/
theorem snd_lie_eq_formLieDeriv_sub_add_extDerivZero (u v : DorfmanAlgebra R G A) :
    ⁅u, v⁆.snd =
      formLieDeriv u.fst v.snd - formLieDeriv v.fst u.snd +
        extDerivZero (R := R) (G := G) (u.snd v.fst) := by
  rw [snd_lie, interiorExtDerivOne_eq_sub]
  abel

/-! ### Left Leibniz Structure, Courant Defect, Dirac Submodules, and `2`-Form Graphs -/

/-- Exact `1`-forms `(0, df)` annihilate `DorfmanAlgebra R G A` from the left. -/
@[simp]
theorem extDerivZero_lie (f : A) (u : DorfmanAlgebra R G A) :
    ⁅mk (0 : G) (extDerivZero (R := R) f), u⁆ = 0 := by
  refine ext ?_ ?_
  · simp
  · simp

/-- Unconditional `LeftLeibnizRing` instance on `DorfmanAlgebra R G A`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (DorfmanAlgebra R G A) where
  add_lie u v w :=
    ext (add_lie u.fst v.fst w.fst) <| by
      simp only [snd_lie, fst_add, snd_add, map_add, LinearMap.add_apply]
      abel
  lie_add u v w :=
    ext (lie_add u.fst v.fst w.fst) <| by
      simp only [snd_lie, fst_add, snd_add, map_add, LinearMap.add_apply]
      abel
  leibniz_lie u v w :=
    ext (leibniz_lie u.fst v.fst w.fst) <| by
      simp only [snd_lie_eq_formLieDeriv_sub_add_extDerivZero, fst_lie, snd_add,
        map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, formLieDeriv_extDerivZero]
      have hγ : formLieDeriv u.fst (formLieDeriv v.fst w.snd) =
          formLieDeriv ⁅u.fst, v.fst⁆ w.snd + formLieDeriv v.fst (formLieDeriv u.fst w.snd) :=
        sub_eq_iff_eq_add.mp (formLieDeriv_commutator u.fst v.fst w.snd)
      have hβ : formLieDeriv u.fst (formLieDeriv w.fst v.snd) =
          formLieDeriv ⁅u.fst, w.fst⁆ v.snd + formLieDeriv w.fst (formLieDeriv u.fst v.snd) :=
        sub_eq_iff_eq_add.mp (formLieDeriv_commutator u.fst w.fst v.snd)
      have hα : formLieDeriv ⁅v.fst, w.fst⁆ u.snd =
          formLieDeriv v.fst (formLieDeriv w.fst u.snd) -
            formLieDeriv w.fst (formLieDeriv v.fst u.snd) :=
        (formLieDeriv_commutator v.fst w.fst u.snd).symm
      have hexact :
          extDerivZero (R := R) (G := G) (u.snd ⁅v.fst, w.fst⁆) +
              extDerivZero (R := R) (G := G) ⁅u.fst, v.snd w.fst⁆ =
            extDerivZero (R := R) (G := G) (formLieDeriv u.fst v.snd w.fst) -
              extDerivZero (R := R) (G := G) (formLieDeriv v.fst u.snd w.fst) +
              extDerivZero (R := R) (G := G) (v.snd ⁅u.fst, w.fst⁆) +
              extDerivZero (R := R) (G := G) ⁅v.fst, u.snd w.fst⁆ := by
        simp only [← map_add, ← map_sub]
        refine congrArg (extDerivZero (R := R) (G := G)) ?_
        simp only [formLieDeriv_apply]
        abel
      rw [hγ, hβ, hα]
      calc
        formLieDeriv ⁅u.fst, v.fst⁆ w.snd + formLieDeriv v.fst (formLieDeriv u.fst w.snd) -
            (formLieDeriv ⁅u.fst, w.fst⁆ v.snd + formLieDeriv w.fst (formLieDeriv u.fst v.snd)) +
            extDerivZero (R := R) (G := G) ⁅u.fst, v.snd w.fst⁆ -
            (formLieDeriv v.fst (formLieDeriv w.fst u.snd) -
              formLieDeriv w.fst (formLieDeriv v.fst u.snd)) +
            extDerivZero (R := R) (G := G) (u.snd ⁅v.fst, w.fst⁆) =
          (formLieDeriv ⁅u.fst, v.fst⁆ w.snd + formLieDeriv v.fst (formLieDeriv u.fst w.snd) -
              (formLieDeriv ⁅u.fst, w.fst⁆ v.snd +
                formLieDeriv w.fst (formLieDeriv u.fst v.snd)) -
              (formLieDeriv v.fst (formLieDeriv w.fst u.snd) -
                formLieDeriv w.fst (formLieDeriv v.fst u.snd))) +
            (extDerivZero (R := R) (G := G) (u.snd ⁅v.fst, w.fst⁆) +
              extDerivZero (R := R) (G := G) ⁅u.fst, v.snd w.fst⁆) := by abel
        _ = formLieDeriv ⁅u.fst, v.fst⁆ w.snd -
              (formLieDeriv w.fst (formLieDeriv u.fst v.snd) -
                formLieDeriv w.fst (formLieDeriv v.fst u.snd) +
                extDerivZero (R := R) (G := G) ⁅w.fst, u.snd v.fst⁆) +
              (extDerivZero (R := R) (G := G) (formLieDeriv u.fst v.snd w.fst) -
                extDerivZero (R := R) (G := G) (formLieDeriv v.fst u.snd w.fst) +
                extDerivZero (R := R) (G := G)
                  (extDerivZero (R := R) (G := G) (u.snd v.fst) w.fst)) +
              (formLieDeriv v.fst (formLieDeriv u.fst w.snd) -
                formLieDeriv v.fst (formLieDeriv w.fst u.snd) +
                extDerivZero (R := R) (G := G) ⁅v.fst, u.snd w.fst⁆ -
                formLieDeriv ⁅u.fst, w.fst⁆ v.snd +
                extDerivZero (R := R) (G := G) (v.snd ⁅u.fst, w.fst⁆)) := by
            rw [hexact, extDerivZero_apply]
            abel

/-- Unconditional `LeftLeibnizAlgebra R` instance on `DorfmanAlgebra R G A`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (DorfmanAlgebra R G A) where
  smul_lie r u v :=
    ext (smul_lie r u.fst v.fst) <| by
      simp only [snd_lie, fst_smul, snd_smul, map_smul, LinearMap.smul_apply, smul_sub]
  lie_smul r u v :=
    ext (lie_smul r u.fst v.fst) <| by
      simp only [snd_lie, fst_smul, snd_smul, map_smul, LinearMap.smul_apply, smul_sub]

/-- First-coordinate projection `pr₁ : DorfmanAlgebra R G A → G` bundled as a homomorphism of left
Leibniz `R`-algebras. -/
def anchorHom : LeibnizHom R (DorfmanAlgebra R G A) G where
  toLinearMap := fstLinearMap
  map_lie' _ _ := rfl

/-- Definitional characterization of `DorfmanAlgebra.anchorHom`. -/
theorem anchorHom_def :
    (anchorHom : LeibnizHom R (DorfmanAlgebra R G A) G).toLinearMap = fstLinearMap := rfl

@[simp, grind =]
theorem anchorHom_apply (u : DorfmanAlgebra R G A) :
    (anchorHom : LeibnizHom R (DorfmanAlgebra R G A) G) u = u.fst := rfl

/-- The anchor homomorphism `anchorHom : DorfmanAlgebra R G A → G` is surjective. -/
theorem anchorHom_surjective :
    Function.Surjective (anchorHom : LeibnizHom R (DorfmanAlgebra R G A) G) :=
  fun X ↦ ⟨mk X 0, rfl⟩

/-- Diagonal Courant–Dorfman bracket formula: `⁅u, u⁆ = (0, d(u.snd u.fst))`. -/
theorem lie_self_eq (u : DorfmanAlgebra R G A) :
    ⁅u, u⁆ = mk 0 (extDerivZero (u.snd u.fst)) :=
  ext (lie_self u.fst) <| by
    rw [snd_lie_eq_formLieDeriv_sub_add_extDerivZero, sub_self, zero_add, snd_mk]

/-- Symmetrized Courant–Dorfman bracket formula: `⁅u, v⁆ + ⁅v, u⁆ = (0, d⟨u, v⟩)`. -/
theorem lie_add_swap_eq (u v : DorfmanAlgebra R G A) :
    ⁅u, v⁆ + ⁅v, u⁆ = mk 0 (extDerivZero (pairing u v)) := by
  refine ext ?_ ?_
  · simp only [fst_add, fst_lie, fst_mk]
    rw [← lie_skew v.fst u.fst, add_neg_cancel]
  · simp only [snd_add, snd_lie_eq_formLieDeriv_sub_add_extDerivZero, snd_mk, pairing_apply,
      map_add]
    abel

/-- On a strongly isotropic submodule `D`, every element has vanishing diagonal Dorfman bracket
`⁅u, u⁆ = 0`. -/
theorem lie_self_eq_zero_of_isStronglyIsotropic {D : Submodule R (DorfmanAlgebra R G A)}
    (hD : IsStronglyIsotropic D) {u : DorfmanAlgebra R G A} (hu : u ∈ D) :
    ⁅u, u⁆ = 0 := by
  rw [lie_self_eq, hD u hu, map_zero, mk_zero_zero]

/-- An `R`-submodule `D` of `DorfmanAlgebra R G A` is Dorfman-involutive if it is closed under the
Dorfman bracket `⁅·, ·⁆`. -/
def IsDorfmanInvolutive (D : Submodule R (DorfmanAlgebra R G A)) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ ∈ D

/-- Definitional characterization of `DorfmanAlgebra.IsDorfmanInvolutive`. -/
@[simp, grind =]
theorem isDorfmanInvolutive_iff (D : Submodule R (DorfmanAlgebra R G A)) :
    IsDorfmanInvolutive D ↔ ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ ∈ D := Iff.rfl

namespace DiracSubalgebra

/-- Restricted Dorfman bracket on a Dorfman-involutive submodule `D`. -/
@[instance_reducible]
def toBracket {D : Submodule R (DorfmanAlgebra R G A)} (hinv : IsDorfmanInvolutive D) :
    Bracket (DiracSubalgebra D) (DiracSubalgebra D) where
  bracket x y := ⟨⁅(x : DorfmanAlgebra R G A), (y : DorfmanAlgebra R G A)⁆, hinv x.1 x.2 y.1 y.2⟩

/-- Every strongly isotropic Dorfman-involutive submodule `D` inherits a `LieRing` structure from
the Dorfman bracket. -/
@[instance_reducible]
def toLieRing {D : Submodule R (DorfmanAlgebra R G A)}
    (hiso : IsStronglyIsotropic D) (hinv : IsDorfmanInvolutive D) :
    LieRing (DiracSubalgebra D) :=
  let _ : Bracket (DiracSubalgebra D) (DiracSubalgebra D) := toBracket hinv
  { add_lie := fun x y z ↦ Subtype.ext (LeftLeibnizRing.add_lie x.1 y.1 z.1)
    lie_add := fun x y z ↦ Subtype.ext (LeftLeibnizRing.lie_add x.1 y.1 z.1)
    lie_self := fun x ↦ Subtype.ext (lie_self_eq_zero_of_isStronglyIsotropic hiso x.2)
    leibniz_lie := fun x y z ↦ Subtype.ext (leibniz_lie x.1 y.1 z.1) }

/-- Every strongly isotropic Dorfman-involutive submodule `D` inherits a `LieAlgebra R` structure
from the Dorfman bracket. -/
@[instance_reducible]
def toLieAlgebra {D : Submodule R (DorfmanAlgebra R G A)}
    (hiso : IsStronglyIsotropic D) (hinv : IsDorfmanInvolutive D) :
    let _ : LieRing (DiracSubalgebra D) := toLieRing hiso hinv
    LieAlgebra R (DiracSubalgebra D) :=
  let _ : LieRing (DiracSubalgebra D) := toLieRing hiso hinv
  { lie_smul := fun r x y ↦ ext (LeftLeibnizAlgebra.lie_smul r x.1 y.1) }

end DiracSubalgebra

/-- Second-coordinate curvature identity for an alternating `2`-cochain `ω`:
`𝓛_X(ι_Y ω) - ι_Y(d(ι_X ω)) = ι_⁅X, Y⁆ ω + ι_Y(ι_X(δ²_CE ω))`. -/
theorem formLieDeriv_twoFormInterior_sub_interiorExtDerivOne
    (ω : AlternatingMap R G A (Fin 2)) (X Y : G) :
    formLieDeriv X (twoFormInterior ω Y) - interiorExtDerivOne Y (twoFormInterior ω X) =
      twoFormInterior ω ⁅X, Y⁆ +
        threeCochainInterior (LieModule.chevalleyCoboundary R G A 2 ω).toMultilinearMap X Y := by
  ext Z
  simp only [LinearMap.sub_apply, LinearMap.add_apply, formLieDeriv_apply,
    interiorExtDerivOne_apply, twoFormInterior_apply, threeCochainInterior_apply,
    AlternatingMap.coe_multilinearMap]
  rw [LieModule.chevalleyCoboundary_two_apply]
  have h0 : (![X, Y, Z] : Fin 3 → G) 0 = X := rfl
  have h1 : (![X, Y, Z] : Fin 3 → G) 1 = Y := rfl
  have h2 : (![X, Y, Z] : Fin 3 → G) 2 = Z := rfl
  rw [h0, h1, h2]
  abel

/-- Exact Dorfman bracket curvature identity on the `2`-form graph `Γ_ω`:
`⁅(X, ι_X ω), (Y, ι_Y ω)⁆ = (⁅X, Y⁆, ι_⁅X, Y⁆ ω + ι_Y(ι_X(δ²_CE ω)))`. -/
theorem twoFormGraph_lie_eq (ω : AlternatingMap R G A (Fin 2)) (X Y : G) :
    ⁅graphEmbedding ω X, graphEmbedding ω Y⁆ =
      mk ⁅X, Y⁆ (twoFormInterior ω ⁅X, Y⁆ +
        threeCochainInterior (LieModule.chevalleyCoboundary R G A 2 ω).toMultilinearMap X Y) :=
  ext rfl (formLieDeriv_twoFormInterior_sub_interiorExtDerivOne ω X Y)

/-- Presymplectic graph theorem: the `2`-form graph `twoFormGraph ω` is Dorfman-involutive if and
only if `ω` is Chevalley–Eilenberg closed (`LieModule.chevalleyCoboundary R G A 2 ω = 0`). -/
theorem isDorfmanInvolutive_twoFormGraph_iff (ω : AlternatingMap R G A (Fin 2)) :
    IsDorfmanInvolutive (twoFormGraph ω) ↔ LieModule.chevalleyCoboundary R G A 2 ω = 0 := by
  rw [isDorfmanInvolutive_iff]
  constructor
  · intro hinv
    ext v
    have hmem := hinv (graphEmbedding ω (v 0)) ⟨v 0, rfl⟩ (graphEmbedding ω (v 1)) ⟨v 1, rfl⟩
    rw [twoFormGraph_lie_eq, mem_twoFormGraph_iff, fst_mk, snd_mk] at hmem
    have hzero :
        threeCochainInterior (LieModule.chevalleyCoboundary R G A 2 ω).toMultilinearMap
          (v 0) (v 1) = 0 :=
      add_left_cancel (hmem.trans (add_zero _).symm)
    have hv : (![v 0, v 1, v 2] : Fin 3 → G) = v := by
      ext i; fin_cases i <;> rfl
    have heval := DFunLike.congr_fun hzero (v 2)
    rw [threeCochainInterior_apply, AlternatingMap.coe_multilinearMap, hv, LinearMap.zero_apply]
      at heval
    exact heval
  · intro hclosed u hu w hw
    rcases hu with ⟨X, rfl⟩
    rcases hw with ⟨Y, rfl⟩
    rw [twoFormGraph_lie_eq, hclosed, AlternatingMap.toMultilinearMap_zero]
    have h0 : threeCochainInterior
        (0 : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A) X Y = 0 := by
      ext Z; rfl
    rw [h0, add_zero]
    exact ⟨⁅X, Y⁆, rfl⟩

end OperatorsAndBracket

section PolynomialNonLieWitness

variable (R : Type u) [CommRing R]

/-- Canonical element `u = (∂_T, D ↦ T · D(T))` in the univariate polynomial derivation Dorfman
algebra `DorfmanAlgebra R (Derivation R (Polynomial R) (Polynomial R)) (Polynomial R)`. -/
noncomputable def polynomialWitness :
    DorfmanAlgebra R (Derivation R (Polynomial R) (Polynomial R)) (Polynomial R) :=
  mk Polynomial.derivative'
    { toFun := fun D ↦ Polynomial.X * D Polynomial.X
      map_add' := fun D₁ D₂ ↦ by simp [mul_add]
      map_smul' := fun r D ↦ by simp }

/-- Explicit evaluation of `⁅polynomialWitness R, polynomialWitness R⁆.snd` at formal
differentiation `Polynomial.derivative'`, yielding `1 : Polynomial R`. -/
theorem snd_lie_self_polynomialWitness_derivative :
    ⁅polynomialWitness R, polynomialWitness R⁆.snd Polynomial.derivative' = 1 := by
  rw [lie_self_eq, snd_mk, extDerivZero_apply]
  simp [polynomialWitness]

/-- Over any nontrivial commutative ring `R`, the Dorfman algebra of `Derivation R R[X] R[X]`
acting on `R[X]` has an element `u` with `⁅u, u⁆ ≠ 0`. -/
theorem exists_lie_self_ne_zero_polynomial [Nontrivial R] :
    ∃ u : DorfmanAlgebra R (Derivation R (Polynomial R) (Polynomial R)) (Polynomial R),
      ⁅u, u⁆ ≠ 0 := by
  refine ⟨polynomialWitness R, fun h ↦ one_ne_zero (α := Polynomial R) ?_⟩
  have h1 := DFunLike.congr_fun (congrArg snd h) Polynomial.derivative'
  rw [snd_lie_self_polynomialWitness_derivative, snd_zero, LinearMap.zero_apply] at h1
  exact h1

/-- Over any nontrivial commutative ring `R`, the Leibniz kernel of the polynomial derivation
Dorfman algebra is nontrivial, so it is not a Lie algebra. -/
theorem leibnizKernel_ne_bot_polynomial [Nontrivial R] :
    LeftLeibnizAlgebra.leibnizKernel R
      (DorfmanAlgebra R (Derivation R (Polynomial R) (Polynomial R)) (Polynomial R)) ≠ ⊥ := by
  rw [ne_eq, LeftLeibnizAlgebra.leibnizKernel_eq_bot_iff, not_forall]
  exact exists_lie_self_ne_zero_polynomial R

/-- Over any nontrivial commutative ring `R`, the polynomial derivation Dorfman algebra admits both
strongly isotropic and non-strongly-isotropic submodules, as well as both Dorfman-involutive and
non-Dorfman-involutive submodules (including a strongly isotropic Dorfman-involutive Dirac
submodule `twoFormGraph 0` and the non-isotropic whole module `⊤`). -/
theorem exists_stronglyIsotropic_and_dorfmanInvolutive_separation [Nontrivial R] :
    (∃ D : Submodule R
        (DorfmanAlgebra R (Derivation R (Polynomial R) (Polynomial R)) (Polynomial R)),
      IsStronglyIsotropic D ∧ IsDorfmanInvolutive D) ∧
    (∃ D : Submodule R
        (DorfmanAlgebra R (Derivation R (Polynomial R) (Polynomial R)) (Polynomial R)),
      ¬ IsStronglyIsotropic D) ∧
    (∃ D : Submodule R
        (DorfmanAlgebra R (Derivation R (Polynomial R) (Polynomial R)) (Polynomial R)),
      ¬ IsDorfmanInvolutive D) := by
  refine ⟨⟨twoFormGraph 0, isStronglyIsotropic_twoFormGraph 0,
      (isDorfmanInvolutive_twoFormGraph_iff 0).mpr (map_zero _)⟩,
    ⟨⊤, fun hiso ↦ ?_⟩,
    ⟨Submodule.span R {polynomialWitness R}, fun hinv ↦ ?_⟩⟩
  · have hu := hiso (polynomialWitness R) Submodule.mem_top
    simp only [polynomialWitness, fst_mk, snd_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hu
    exact Polynomial.X_ne_zero hu
  · have hmem : ⁅polynomialWitness R, polynomialWitness R⁆ ∈
        Submodule.span R {polynomialWitness R} :=
      hinv (polynomialWitness R) (Submodule.subset_span rfl)
        (polynomialWitness R) (Submodule.subset_span rfl)
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨p, hp⟩
    have hfst : (p • polynomialWitness R).fst Polynomial.X =
        ⁅polynomialWitness R, polynomialWitness R⁆.fst Polynomial.X :=
      congrArg (fun d : Derivation R (Polynomial R) (Polynomial R) ↦ d Polynomial.X)
        (congrArg fst hp)
    rw [lie_self_eq, fst_mk, fst_smul, polynomialWitness, fst_mk, smul_apply, zero_apply,
      Polynomial.derivative'_apply, Polynomial.derivative_X] at hfst
    have hp0 : p = 0 := by
      have hc := congrArg (fun q : Polynomial R ↦ q.coeff 0) hfst
      simpa using hc
    have hsnd : (p • polynomialWitness R).snd Polynomial.derivative' =
        ⁅polynomialWitness R, polynomialWitness R⁆.snd Polynomial.derivative' :=
      DFunLike.congr_fun (congrArg snd hp) Polynomial.derivative'
    rw [snd_lie_self_polynomialWitness_derivative, snd_smul, LinearMap.smul_apply, hp0, zero_smul]
      at hsnd
    exact zero_ne_one hsnd

end PolynomialNonLieWitness

end DorfmanAlgebra
