module

public import PaperLib.Topology.LeibnizCohomology.ChevalleyComparison.LowDegree

import Mathlib.LinearAlgebra.Determinant

/-!
# Cuvier–Loday–Pirashvili Cartan `3`-Cocycle Transgression and `so₃(R)` Non-Injectivity

This module proves Cuvier–Loday–Pirashvili transgression of Cartan `3`-cocycles and exhibits
explicit non-injectivity of the degree-`3` comparison homomorphism `κ^3` on the cross-product Lie
algebra `so₃(R)` over any nontrivial commutative ring `R`:

1. **Cartan `3`-cocycle transgression**:
   for any symmetric `ad`-invariant bilinear form `β` on `G`
   (`LieAlgebra.IsAdInvariantSymBilinear`),
   the Leibniz coboundary of `β` equals the alternating Cartan `3`-form
   `LieAlgebra.cartanThreeForm β hβ`, whose Chevalley–Eilenberg class `LieAlgebra.cartanClass β hβ`
   lies in `ker κ^3`.
2. **Three-dimensional cross-product Lie algebra `CrossProduct3 R` and non-injectivity of `κ^3`**:
   on `LieAlgebra.CrossProduct3 R` with standard dot product `LieAlgebra.CrossProduct3.dotProduct`,
   `δ^2_{\mathrm{CE}} = 0` and, over any nontrivial `R`, the Cartan class is nonzero in
   `H^3_{\mathrm{CE}}` while mapping to `0` in `HL^3`, so `κ^3` is not injective.

## Main declarations

- `LieAlgebra.IsAdInvariantSymBilinear`, `LieAlgebra.cochainOfBilinear`,
  `LieAlgebra.coboundary_two_cochainOfBilinear_apply`, `LieAlgebra.cartanThreeForm`,
  `LieAlgebra.cartanClass`, `LieAlgebra.chevalleyToLeibnizCohomology_three_cartanClass_eq_zero`:
  Cartan `3`-cocycle transgression.
- `LieAlgebra.CrossProduct3`, `LieAlgebra.CrossProduct3.dotProduct`,
  `LieAlgebra.CrossProduct3.chevalleyCoboundary_two_eq_zero`,
  `LieAlgebra.CrossProduct3.cartanDotClass_ne_zero`,
  `LieAlgebra.CrossProduct3.not_injective_chevalleyToLeibnizCohomology_three`,
  `LieAlgebra.CrossProduct3.not_injective_chevalleyToLeibnizCohomology_three_trivialMod`:
  cross-product Lie algebra and degree-`3` non-injectivity witness.
-/

@[expose] public section

universe u v

namespace LieAlgebra

section CartanTransgression

variable {R : Type u} {G : Type v} [CommRing R] [LieRing G] [LieAlgebra R G]

/-- A bilinear form `β : G →ₗ[R] G →ₗ[R] R` on a Lie `R`-algebra `G` is symmetric and
`ad`-invariant if `β x y = β y x` and `β ⁅u, x⁆ y + β x ⁅u, y⁆ = 0` for all `u, x, y : G`. -/
def IsAdInvariantSymBilinear (β : G →ₗ[R] G →ₗ[R] R) : Prop :=
  (∀ x y : G, β x y = β y x) ∧ ∀ u x y : G, β ⁅u, x⁆ y + β x ⁅u, y⁆ = 0

/-- Definitional characterization of `LieAlgebra.IsAdInvariantSymBilinear`. -/
theorem isAdInvariantSymBilinear_iff (β : G →ₗ[R] G →ₗ[R] R) :
    IsAdInvariantSymBilinear β ↔
      (∀ x y : G, β x y = β y x) ∧ ∀ u x y : G, β ⁅u, x⁆ y + β x ⁅u, y⁆ = 0 := Iff.rfl

/-- Degree-`2` multilinear Leibniz cochain attached to a bilinear form `β : G →ₗ[R] G →ₗ[R] R`. -/
def cochainOfBilinear (β : G →ₗ[R] G →ₗ[R] R) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ G) R :=
  (LeibnizBimodule.cochainTwoEquiv R G R).symm β

/-- Definitional characterization of `LieAlgebra.cochainOfBilinear`. -/
theorem cochainOfBilinear_def (β : G →ₗ[R] G →ₗ[R] R) :
    cochainOfBilinear β = (LeibnizBimodule.cochainTwoEquiv R G R).symm β := rfl

@[simp, grind =]
theorem cochainOfBilinear_apply (β : G →ₗ[R] G →ₗ[R] R) (v : Fin 2 → G) :
    cochainOfBilinear β v = β (v 0) (v 1) := rfl

/-- Cuvier–Loday–Pirashvili transgression identity: for any symmetric `ad`-invariant bilinear form
`β` on `G`, `(δ^2 β)(v_0, v_1, v_2) = β ⁅v_0, v_1⁆ v_2` with trivial scalar coefficients. -/
theorem coboundary_two_cochainOfBilinear_apply {β : G →ₗ[R] G →ₗ[R] R}
    (hβ : IsAdInvariantSymBilinear β) (v : Fin 3 → G) :
    (LeibnizBimodule.trivial R G R).coboundary 2 (cochainOfBilinear β) v =
      β ⁅v 0, v 1⁆ (v 2) := by
  rw [(LeibnizBimodule.trivial R G R).coboundary_two_apply]
  simp only [LeibnizBimodule.trivial_lact, LeibnizBimodule.trivial_ract, LinearMap.zero_apply,
    cochainOfBilinear_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : β (v 0) ⁅v 1, v 2⁆ = β ⁅v 0, v 1⁆ (v 2) := by
    have had1 := eq_neg_of_add_eq_zero_right (hβ.2 (v 1) (v 0) (v 2))
    rw [← lie_skew (v 1) (v 0), map_neg, LinearMap.neg_apply, neg_neg] at had1; exact had1
  have h2 : β (v 1) ⁅v 0, v 2⁆ = -β ⁅v 0, v 1⁆ (v 2) :=
    eq_neg_of_add_eq_zero_right (hβ.2 (v 0) (v 1) (v 2))
  rw [h1, h2]; abel

/-- The alternating **Cartan `3`-form** `Φ_β(v_0, v_1, v_2) = β ⁅v_0, v_1⁆ v_2` attached to a
symmetric `ad`-invariant bilinear form `β : G →ₗ[R] G →ₗ[R] R`. -/
def cartanThreeForm (β : G →ₗ[R] G →ₗ[R] R) (hβ : IsAdInvariantSymBilinear β) :
    AlternatingMap R G R (Fin 3) :=
  { (LeibnizBimodule.trivial R G R).coboundary 2 (cochainOfBilinear β) with
    map_eq_zero_of_eq' := fun v a b hv hab ↦ by
      change (LeibnizBimodule.trivial R G R).coboundary 2 (cochainOfBilinear β) v = 0
      rw [coboundary_two_cochainOfBilinear_apply hβ]
      have h01 : v 0 = v 1 → β ⁅v 0, v 1⁆ (v 2) = 0 := fun h ↦ by
        rw [h, lie_self, map_zero, LinearMap.zero_apply]
      have h02 : v 0 = v 2 → β ⁅v 0, v 1⁆ (v 2) = 0 := fun h ↦ by
        rw [← h, eq_neg_of_add_eq_zero_left (hβ.2 (v 0) (v 1) (v 0)), lie_self, map_zero, neg_zero]
      have h12 : v 1 = v 2 → β ⁅v 0, v 1⁆ (v 2) = 0 := fun h ↦ by
        rw [← h, ← lie_skew (v 0) (v 1), map_neg, LinearMap.neg_apply,
          eq_neg_of_add_eq_zero_left (hβ.2 (v 1) (v 0) (v 1)), lie_self, map_zero, neg_zero,
          neg_zero]
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · exact h01 hv
      · exact h02 hv
      · exact h01 hv.symm
      · exact False.elim (hab rfl)
      · exact h12 hv
      · exact h02 hv.symm
      · exact h12 hv.symm
      · exact False.elim (hab rfl) }

/-- Underlying multilinear characterization of `LieAlgebra.cartanThreeForm`. -/
@[simp]
theorem toMultilinearMap_cartanThreeForm (β : G →ₗ[R] G →ₗ[R] R)
    (hβ : IsAdInvariantSymBilinear β) :
    (cartanThreeForm β hβ).toMultilinearMap =
      (LeibnizBimodule.trivial R G R).coboundary 2 (cochainOfBilinear β) := rfl

@[simp, grind =]
theorem cartanThreeForm_apply (β : G →ₗ[R] G →ₗ[R] R) (hβ : IsAdInvariantSymBilinear β)
    (v : Fin 3 → G) : cartanThreeForm β hβ v = β ⁅v 0, v 1⁆ (v 2) :=
  coboundary_two_cochainOfBilinear_apply hβ v

/-- Every Cartan `3`-form `cartanThreeForm β hβ` is a degree-`3` Chevalley–Eilenberg cocycle. -/
theorem cartanThreeForm_mem_chevalleyCocycles (β : G →ₗ[R] G →ₗ[R] R)
    (hβ : IsAdInvariantSymBilinear β) :
    cartanThreeForm β hβ ∈
      (LeibnizBimodule.trivial R G R).chevalleyCocycles LeibnizBimodule.isSymmetric_trivial 3 := by
  rw [(LeibnizBimodule.trivial R G R).mem_chevalleyCocycles_iff_toMultilinearMap,
    toMultilinearMap_cartanThreeForm, LeibnizBimodule.mem_cocycles_iff]
  exact (LeibnizBimodule.trivial R G R).coboundary_coboundary_apply 2 (cochainOfBilinear β)

/-- Chevalley–Eilenberg cohomology class `[Φ_β]_{\mathrm{CE}} ∈ H^3_{\mathrm{CE}}(G; R)`. -/
def cartanClass (β : G →ₗ[R] G →ₗ[R] R) (hβ : IsAdInvariantSymBilinear β) :
    (LeibnizBimodule.trivial R G R).chevalleyCohomology LeibnizBimodule.isSymmetric_trivial 3 :=
  (LeibnizBimodule.trivial R G R).mkChevalleyCohomology LeibnizBimodule.isSymmetric_trivial 3
    ⟨cartanThreeForm β hβ, cartanThreeForm_mem_chevalleyCocycles β hβ⟩

/-- Definitional characterization of `LieAlgebra.cartanClass`. -/
theorem cartanClass_def (β : G →ₗ[R] G →ₗ[R] R) (hβ : IsAdInvariantSymBilinear β) :
    cartanClass β hβ =
      (LeibnizBimodule.trivial R G R).mkChevalleyCohomology LeibnizBimodule.isSymmetric_trivial 3
        ⟨cartanThreeForm β hβ, cartanThreeForm_mem_chevalleyCocycles β hβ⟩ := rfl

/-- Cuvier–Loday–Pirashvili transgression theorem: `cartanClass β hβ` lies in `ker κ^3`. -/
@[simp]
theorem chevalleyToLeibnizCohomology_three_cartanClass_eq_zero
    (β : G →ₗ[R] G →ₗ[R] R) (hβ : IsAdInvariantSymBilinear β) :
    (LeibnizBimodule.trivial R G R).chevalleyToLeibnizCohomology
      LeibnizBimodule.isSymmetric_trivial 3 (cartanClass β hβ) = 0 := by
  rw [cartanClass_def, LeibnizBimodule.chevalleyToLeibnizCohomology_mkChevalleyCohomology,
    LeibnizBimodule.mkCohomology_eq_zero_iff]
  exact ((LeibnizBimodule.trivial R G R).mem_coboundaries_succ_iff 2 _).mpr
    ⟨cochainOfBilinear β, rfl⟩

end CartanTransgression

/-! ### Three-Dimensional Cross-Product Lie Algebra `CrossProduct3 R` -/

/-- The three-dimensional cross-product Lie `R`-algebra `so₃(R)` on `Fin 3 → R`. -/
def CrossProduct3 (R : Type u) : Type u := Fin 3 → R

namespace CrossProduct3

section Coordinates

variable {R : Type u}

/-- Wraps a coordinate vector `Fin 3 → R` as an element of `CrossProduct3 R`. -/
def ofVec (u : Fin 3 → R) : CrossProduct3 R := u

/-- Extracts the coordinate vector `Fin 3 → R` of an element of `CrossProduct3 R`. -/
def toVec (u : CrossProduct3 R) : Fin 3 → R := u

@[simp] theorem toVec_ofVec (u : Fin 3 → R) : toVec (ofVec u) = u := rfl

@[simp] theorem ofVec_toVec (u : CrossProduct3 R) : ofVec (toVec u) = u := rfl

/-- Coordinatewise extensionality for `CrossProduct3 R`. -/
@[ext]
theorem ext {u v : CrossProduct3 R} (h : ∀ i : Fin 3, toVec u i = toVec v i) : u = v := funext h

end Coordinates

section AlgebraAndWitness

variable {R : Type u} [CommRing R]

/-- Additive commutative group structure on `CrossProduct3 R`. -/
instance instAddCommGroup : AddCommGroup (CrossProduct3 R) :=
  inferInstanceAs (AddCommGroup (Fin 3 → R))

/-- `R`-module structure on `CrossProduct3 R`. -/
instance instModule : Module R (CrossProduct3 R) := inferInstanceAs (Module R (Fin 3 → R))

@[simp] theorem toVec_zero : toVec (0 : CrossProduct3 R) = 0 := rfl

@[simp] theorem toVec_add (u v : CrossProduct3 R) : toVec (u + v) = toVec u + toVec v := rfl

@[simp] theorem toVec_sub (u v : CrossProduct3 R) : toVec (u - v) = toVec u - toVec v := rfl

@[simp] theorem toVec_neg (u : CrossProduct3 R) : toVec (-u) = -toVec u := rfl

@[simp] theorem toVec_smul (r : R) (u : CrossProduct3 R) : toVec (r • u) = r • toVec u := rfl

/-- Cross-product Lie bracket
`[(u_0, u_1, u_2), (v_0, v_1, v_2)] = ![u_1 v_2 - u_2 v_1, u_2 v_0 - u_0 v_2, u_0 v_1 - u_1 v_0]`
on `CrossProduct3 R`. -/
instance instBracket : Bracket (CrossProduct3 R) (CrossProduct3 R) where
  bracket u v := ofVec ![toVec u 1 * toVec v 2 - toVec u 2 * toVec v 1,
    toVec u 2 * toVec v 0 - toVec u 0 * toVec v 2,
    toVec u 0 * toVec v 1 - toVec u 1 * toVec v 0]

/-- Definitional formula for the cross-product bracket on `CrossProduct3 R`. -/
theorem bracket_def (u v : CrossProduct3 R) :
    ⁅u, v⁆ = ofVec ![toVec u 1 * toVec v 2 - toVec u 2 * toVec v 1,
      toVec u 2 * toVec v 0 - toVec u 0 * toVec v 2,
      toVec u 0 * toVec v 1 - toVec u 1 * toVec v 0] := rfl

@[simp, grind =]
theorem toVec_lie (u v : CrossProduct3 R) :
    toVec ⁅u, v⁆ = ![toVec u 1 * toVec v 2 - toVec u 2 * toVec v 1,
      toVec u 2 * toVec v 0 - toVec u 0 * toVec v 2,
      toVec u 0 * toVec v 1 - toVec u 1 * toVec v 0] := rfl

/-- `LieRing` instance on `CrossProduct3 R`. -/
instance instLieRing : LieRing (CrossProduct3 R) where
  add_lie u v w := by
    ext i; fin_cases i <;> (simp only [toVec_lie, toVec_add, Pi.add_apply]; dsimp; ring)
  lie_add u v w := by
    ext i; fin_cases i <;> (simp only [toVec_lie, toVec_add, Pi.add_apply]; dsimp; ring)
  lie_self u := by
    ext i; fin_cases i <;> (simp only [toVec_lie, toVec_zero, Pi.zero_apply]; dsimp; ring)
  leibniz_lie u v w := by
    ext i; fin_cases i <;> (simp only [toVec_lie, toVec_add, Pi.add_apply]; dsimp; ring)

/-- `LieAlgebra R` instance on `CrossProduct3 R`. -/
instance instLieAlgebra : LieAlgebra R (CrossProduct3 R) where
  lie_smul r u v := by
    ext i; fin_cases i <;>
      (simp only [toVec_lie, toVec_smul, Pi.smul_apply, smul_eq_mul]; dsimp; ring)

variable (R) in
/-- Standard symmetric `R`-bilinear dot product on `CrossProduct3 R`. -/
def dotProduct : CrossProduct3 R →ₗ[R] CrossProduct3 R →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v ↦ toVec u 0 * toVec v 0 + toVec u 1 * toVec v 1 + toVec u 2 * toVec v 2)
    (fun _ _ _ ↦ by simp only [toVec_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [toVec_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [toVec_add, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [toVec_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional formula for `CrossProduct3.dotProduct`. -/
@[simp, grind =]
theorem dotProduct_apply (u v : CrossProduct3 R) :
    dotProduct R u v = toVec u 0 * toVec v 0 + toVec u 1 * toVec v 1 + toVec u 2 * toVec v 2 := rfl

variable (R) in
/-- The standard dot product on `CrossProduct3 R` is symmetric and `ad`-invariant. -/
theorem isAdInvariantSymBilinear_dotProduct : IsAdInvariantSymBilinear (dotProduct R) := by
  refine ⟨fun u v ↦ ?_, fun u x y ↦ ?_⟩
  · simp only [dotProduct_apply]; ring
  · simp only [dotProduct_apply, toVec_lie]; dsimp; ring

/-- Standard coordinate `R`-basis `(e_0, e_1, e_2)` of `CrossProduct3 R`. -/
noncomputable def stdBasis : Module.Basis (Fin 3) R (CrossProduct3 R) := Pi.basisFun R (Fin 3)

@[simp]
theorem toVec_stdBasis (i : Fin 3) : toVec (stdBasis (R := R) i) = Pi.single i 1 :=
  Pi.basisFun_apply R (Fin 3) i

private lemma lie_stdBasis_zero_one :
    ⁅stdBasis (R := R) 0, stdBasis (R := R) 1⁆ = stdBasis (R := R) 2 := by
  ext i; fin_cases i <;> simp [toVec_lie, toVec_stdBasis]

private lemma lie_stdBasis_one_two :
    ⁅stdBasis (R := R) 1, stdBasis (R := R) 2⁆ = stdBasis (R := R) 0 := by
  ext i; fin_cases i <;> simp [toVec_lie, toVec_stdBasis]

private lemma lie_stdBasis_zero_two :
    ⁅stdBasis (R := R) 0, stdBasis (R := R) 2⁆ = -stdBasis (R := R) 1 := by
  ext i; fin_cases i <;> simp [toVec_lie, toVec_neg, toVec_stdBasis]

variable (R) in
/-- Unimodularity of `CrossProduct3 R`: `δ^2_{\mathrm{CE}} = 0` with trivial scalar coefficients. -/
@[simp]
theorem chevalleyCoboundary_two_eq_zero :
    (LeibnizBimodule.trivial R (CrossProduct3 R) R).chevalleyCoboundary
      LeibnizBimodule.isSymmetric_trivial 2 = 0 := by
  ext ω : 1; rw [LinearMap.zero_apply]
  refine (AlternatingMap.map_basis_eq_zero_iff (stdBasis (R := R)) _).mp ?_
  rw [(LeibnizBimodule.trivial R (CrossProduct3 R) R).chevalleyCoboundary_two_apply]
  simp only [LeibnizBimodule.trivial_lact, LinearMap.zero_apply, lie_stdBasis_zero_one,
    lie_stdBasis_one_two, lie_stdBasis_zero_two]
  have hdiag : ∀ u : CrossProduct3 R, ω ![u, u] = 0 := fun u ↦
    ω.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one
  have h1neg1 : ω ![stdBasis (R := R) 1, -stdBasis (R := R) 1] = 0 := by
    have hupd : (![stdBasis (R := R) 1, -stdBasis (R := R) 1] : Fin 2 → CrossProduct3 R) =
        Function.update ![stdBasis (R := R) 1, stdBasis (R := R) 1] 1 (-stdBasis (R := R) 1) := by
      ext k; fin_cases k <;> rfl
    have hupd' : Function.update (![stdBasis (R := R) 1, stdBasis (R := R) 1]) 1
        (stdBasis (R := R) 1) = ![stdBasis (R := R) 1, stdBasis (R := R) 1] := by
      ext k; fin_cases k <;> rfl
    rw [hupd, ω.map_update_neg, hupd', hdiag, neg_zero]
  rw [hdiag, hdiag, h1neg1]; abel

variable (R) in
/-- Consequently, `B^3_{\mathrm{CE}}(CrossProduct3 R; R) = ⊥`. -/
theorem chevalleyCoboundaries_three_eq_bot :
    (LeibnizBimodule.trivial R (CrossProduct3 R) R).chevalleyCoboundaries
      LeibnizBimodule.isSymmetric_trivial 3 = ⊥ := by
  rw [LeibnizBimodule.chevalleyCoboundaries_succ, chevalleyCoboundary_two_eq_zero,
    LinearMap.range_zero]

variable (R) in
/-- The Cartan `3`-form `Φ_{dot}` on `CrossProduct3 R` induced by `dotProduct R`. -/
def cartanDotForm : AlternatingMap R (CrossProduct3 R) R (Fin 3) :=
  cartanThreeForm (dotProduct R) (isAdInvariantSymBilinear_dotProduct R)

@[simp]
theorem cartanDotForm_stdBasis : cartanDotForm R (fun i ↦ stdBasis (R := R) i) = 1 := by
  rw [cartanDotForm, cartanThreeForm_apply, lie_stdBasis_zero_one, dotProduct_apply]
  simp [toVec_stdBasis]

variable (R) in
/-- Chevalley–Eilenberg cohomology class `[Φ_{dot}]_{\mathrm{CE}} ∈ H^3_{\mathrm{CE}}` on
`CrossProduct3 R`. -/
def cartanDotClass :
    (LeibnizBimodule.trivial R (CrossProduct3 R) R).chevalleyCohomology
      LeibnizBimodule.isSymmetric_trivial 3 :=
  cartanClass (dotProduct R) (isAdInvariantSymBilinear_dotProduct R)

/-- Over any nontrivial commutative ring `R`, `cartanDotClass R ≠ 0` in
`H^3_{\mathrm{CE}}(CrossProduct3 R; R)`. -/
theorem cartanDotClass_ne_zero [Nontrivial R] : cartanDotClass R ≠ 0 := by
  rw [cartanDotClass, cartanClass_def, ne_eq, LeibnizBimodule.mkChevalleyCohomology_eq_zero_iff,
    chevalleyCoboundaries_three_eq_bot, Submodule.mem_bot]
  intro h0
  have h0' : cartanDotForm R = 0 := h0
  have h1 := DFunLike.congr_fun h0' (fun i ↦ stdBasis (R := R) i)
  rw [cartanDotForm_stdBasis, zero_apply] at h1
  exact one_ne_zero h1

/-- `cartanDotClass R` maps to `0` under `κ^3`. -/
@[simp]
theorem chevalleyToLeibnizCohomology_three_cartanDotClass_eq_zero :
    (LeibnizBimodule.trivial R (CrossProduct3 R) R).chevalleyToLeibnizCohomology
      LeibnizBimodule.isSymmetric_trivial 3 (cartanDotClass R) = 0 :=
  chevalleyToLeibnizCohomology_three_cartanClass_eq_zero
    (dotProduct R) (isAdInvariantSymBilinear_dotProduct R)

/-- Over any nontrivial commutative ring `R`, `κ^3 : H^3_{\mathrm{CE}}(so₃(R); R) →ₗ[R]
HL^3(so₃(R); R)` on `CrossProduct3 R` with trivial coefficients is not injective. -/
theorem not_injective_chevalleyToLeibnizCohomology_three [Nontrivial R] :
    ¬ Function.Injective
      ((LeibnizBimodule.trivial R (CrossProduct3 R) R).chevalleyToLeibnizCohomology
        LeibnizBimodule.isSymmetric_trivial 3) := by
  intro hinj; apply cartanDotClass_ne_zero (R := R); apply hinj
  rw [chevalleyToLeibnizCohomology_three_cartanDotClass_eq_zero, map_zero]

/-- `LieModule`-indexed form of degree-`3` non-injectivity for any trivial Lie module structure on
`R` over `CrossProduct3 R`. -/
theorem not_injective_lieModule_chevalleyToLeibnizCohomology_three [Nontrivial R]
    [LieRingModule (CrossProduct3 R) R] [LieModule R (CrossProduct3 R) R]
    [LieModule.IsTrivial (CrossProduct3 R) R] :
    ¬ Function.Injective (LieModule.chevalleyToLeibnizCohomology R (CrossProduct3 R) R 3) := by
  rw [LieModule.chevalleyToLeibnizCohomology_def]
  have hB : LeibnizBimodule.ofLieModule R (CrossProduct3 R) R =
      LeibnizBimodule.trivial R (CrossProduct3 R) R :=
    LeibnizBimodule.ofLieModule_eq_trivial R (CrossProduct3 R) R
  have hinj_congr :
      ∀ (B : LeibnizBimodule R (CrossProduct3 R) R) (hsym : B.IsSymmetric),
        Function.Injective (B.chevalleyToLeibnizCohomology hsym 3) →
        B = LeibnizBimodule.trivial R (CrossProduct3 R) R →
        Function.Injective
          ((LeibnizBimodule.trivial R (CrossProduct3 R) R).chevalleyToLeibnizCohomology
            LeibnizBimodule.isSymmetric_trivial 3) := by rintro B hsym hinj rfl; exact hinj
  exact fun hinj ↦ not_injective_chevalleyToLeibnizCohomology_three (hinj_congr _ _ hinj hB)

/-- Unconditional `LieModule`-indexed degree-`3` non-injectivity on `CrossProduct3 R` via the
canonical trivial Lie module wrapper `LieModule.TrivialMod (CrossProduct3 R) R`. -/
theorem not_injective_chevalleyToLeibnizCohomology_three_trivialMod [Nontrivial R] :
    ¬ Function.Injective
      (LieModule.chevalleyToLeibnizCohomology R (CrossProduct3 R)
        (LieModule.TrivialMod (CrossProduct3 R) R) 3) :=
  @not_injective_lieModule_chevalleyToLeibnizCohomology_three R _ _
    (LieModule.TrivialMod.instLieRingModule (G := CrossProduct3 R) (M := R))
    (LieModule.TrivialMod.instLieModule (R := R) (G := CrossProduct3 R) (M := R))
    (LieModule.TrivialMod.instIsTrivial (G := CrossProduct3 R) (M := R))

end AlgebraAndWitness

end CrossProduct3

end LieAlgebra
