module

public import PaperLib.AlgebraicGeometry.Cohomology.WittLift

/-!
# Local Deligne–Illusie Frobenius Splittings and Homotopies

This file constructs, for any local Frobenius lift `FW : FrobLift κ p BW B` over `W₂(κ)`:

* The `FrobTwist κ p B`-linear splitting
  `frobLiftOneForm FW : Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] ⋀[B]^1 Ω[B⁄κ]`,
  landing in `deRhamCocycle κ B 1` and lifting `invCartierOne κ p B` on cohomology.
* For any pair of lifts `(FW₁, FW₂)`, the canonical homotopy
  `frobLiftHomotopy FW₁ FW₂ : Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] ⋀[B]^0 Ω[B⁄κ]`,
  satisfying `d(h(FW₁, FW₂)) = φ(FW₂) - φ(FW₁)`, the `1`-cocycle identity
  `h(FW₁, FW₂) + h(FW₂, FW₃) = h(FW₁, FW₃)`, `h(FW, FW) = 0`, and naturality under
  `W2 κ p`-algebra homomorphisms.

## Main declarations

* `frobLiftOneFormDer`, `frobLiftOneForm`, `frobLiftOneForm_D_val`, `frobLiftOneForm_D_eq`,
  `frobLiftOneForm_mem_cocycle`, `deRhamCohomologyMk_frobLiftOneForm`,
  `frobLiftOneForm_naturality`.
* `frobLiftHomotopyDer`, `frobLiftHomotopy`, `frobLiftHomotopy_D_val`,
  `deRhamGradedDiff_frobLiftHomotopy`, `frobLiftHomotopy_add`, `frobLiftHomotopy_self`,
  `frobLiftHomotopy_naturality`.
-/

@[expose] public section

open scoped TensorProduct
open KaehlerDifferential

namespace AlgebraicGeometry.Cohomology.DeligneSplittings

open AlgebraicGeometry.Cohomology.CartierMap
open AlgebraicGeometry.Cohomology.WittLift

universe u

/-! ### 4. Local splitting `φ(FW)` and homotopy `h(FW₁, FW₂)` -/

section LocalSplitting

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

omit [Fact p.Prime] [PerfectRing κ p] in
/-- Over a field `κ` of characteristic `p`, the Kähler differential `D κ B (b ^ p)` vanishes for
every element `b` of a `κ`-algebra `B`. -/
lemma D_pow_prime_zero {B : Type u} [CommRing B] [Algebra κ B] (b : B) :
    D κ B (b ^ p) = 0 := by
  have hp : (p : B) = 0 := by
    rw [← map_natCast (algebraMap κ B), CharP.cast_eq_zero, map_zero]
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, hp, zero_smul]

/-- Every scalar `b : B`, embedded into `ExteriorAlgebra B Ω[B⁄κ]` via `algebraMap`, lies in the
`0`-th exterior power `⋀[B]^0 Ω[B⁄κ]`. -/
lemma algebraMap_mem_exteriorPower_zero {B : Type u} [CommRing B] [Algebra κ B] (b : B) :
    algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) b ∈ ⋀[B]^0 Ω[B⁄κ] := by
  rw [ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.algebraMap_mem _

/-- The Kähler differential `D (W2 κ p) BW (FW.toAlgHom ⟨x⟩)` of a Frobenius-lift value lies in
the kernel of reduction modulo `p` (`kaehlerRed κ p hpush`). -/
lemma frobLift_D_mem_ker {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) (x : BW) :
    D (W2 κ p) BW (FW.toAlgHom ⟨x⟩) ∈ LinearMap.ker (kaehlerRed κ p hpush) := by
  rw [LinearMap.mem_ker, kaehlerRed_D, FW.mod_p]
  exact D_pow_prime_zero κ p (algebraMap BW B x)

/-- A local Frobenius lift `FW : FrobLift κ p BW B` commutes with scalar multiplication by
`(p : W2 κ p)`. -/
lemma frobLift_p_smul {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra BW B] (FW : FrobLift κ p BW B) (x : BW) :
    FW.toAlgHom ⟨(p : W2 κ p) • x⟩ = (p : W2 κ p) • FW.toAlgHom ⟨x⟩ := by
  have h1 : (⟨(p : W2 κ p) • x⟩ : W2FrobTwist κ p BW) =
      (p : W2 κ p) • (⟨x⟩ : W2FrobTwist κ p BW) :=
    W2FrobTwist.ext (by
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap (W2 κ p) BW (p : W2 κ p) * x =
        algebraMap (W2 κ p) BW ((w2FrobEquiv κ p).symm (p : W2 κ p)) * x
      rw [w2FrobEquiv_symm_p])
  rw [h1, map_smul]

/-- The `κ`-derivation `FrobTwist κ p B → ⋀[B]^1 Ω[B⁄κ]` given by
`⟨π xW⟩ ↦ ι_1 ((1/p) d(FW ⟨xW⟩))`. -/
noncomputable def frobLiftOneFormDer {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) :
    Derivation κ (FrobTwist κ p B) ↥(⋀[B]^1 Ω[B⁄κ]) := by
  have hsurj := algebraMap_surjective_of_isPushout κ p hpush
  let mk1 : Ω[B⁄κ] → ↥(⋀[B]^1 Ω[B⁄κ]) :=
    fun ω ↦ ⟨ExteriorAlgebra.ι B ω, TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one ω⟩
  let raw : BW → Ω[B⁄κ] := fun x ↦
    divPΩ κ p hpush ⟨D (W2 κ p) BW (FW.toAlgHom ⟨x⟩), frobLift_D_mem_ker κ p hpush FW x⟩
  have hraw_eq :
      ∀ x₁ x₂ : BW, algebraMap BW B x₁ = algebraMap BW B x₂ → raw x₁ = raw x₂ := by
    intro x₁ x₂ hEq
    have hker : x₁ - x₂ ∈ LinearMap.ker (Algebra.linearMap BW B) := by
      rw [LinearMap.mem_ker]
      change algebraMap BW B (x₁ - x₂) = 0
      rw [map_sub, hEq, sub_self]
    obtain ⟨y, hy⟩ := hsurj (divPB κ p hpush ⟨x₁ - x₂, hker⟩)
    have hdiff : x₁ - x₂ = (p : W2 κ p) • y := by
      have h1 := congrArg Subtype.val ((divPB κ p hpush).symm_apply_apply ⟨x₁ - x₂, hker⟩)
      rw [← hy, divPB_symm_apply] at h1
      exact h1.symm
    apply sub_eq_zero.mp
    dsimp only [raw]
    rw [← map_sub]
    have hD : D (W2 κ p) BW (FW.toAlgHom ⟨x₁⟩) - D (W2 κ p) BW (FW.toAlgHom ⟨x₂⟩) =
        (p : W2 κ p) • D (W2 κ p) BW (FW.toAlgHom ⟨y⟩) := by
      rw [← map_sub, ← map_sub]
      change D (W2 κ p) BW (FW.toAlgHom ⟨x₁ - x₂⟩) = _
      rw [hdiff, frobLift_p_smul, (D (W2 κ p) BW).map_smul]
    have hmem : (p : W2 κ p) • D (W2 κ p) BW (FW.toAlgHom ⟨y⟩) ∈
        LinearMap.ker (kaehlerRed κ p hpush) :=
      hD ▸ sub_mem (frobLift_D_mem_ker κ p hpush FW x₁)
        (frobLift_D_mem_ker κ p hpush FW x₂)
    have hsub :
        (⟨D (W2 κ p) BW (FW.toAlgHom ⟨x₁⟩), frobLift_D_mem_ker κ p hpush FW x₁⟩ -
          ⟨D (W2 κ p) BW (FW.toAlgHom ⟨x₂⟩), frobLift_D_mem_ker κ p hpush FW x₂⟩ :
            LinearMap.ker (kaehlerRed κ p hpush)) =
        ⟨(p : W2 κ p) • D (W2 κ p) BW (FW.toAlgHom ⟨y⟩), hmem⟩ := Subtype.ext hD
    rw [hsub, divPΩ_apply_p_smul, kaehlerRed_D, FW.mod_p]
    exact D_pow_prime_zero κ p (algebraMap BW B y)
  let eval : FrobTwist κ p B → Ω[B⁄κ] := fun b' ↦ raw (Classical.choose (hsurj b'.val))
  have heval : ∀ x : BW, eval ⟨algebraMap BW B x⟩ = raw x := fun x ↦
    hraw_eq _ x (Classical.choose_spec (hsurj (algebraMap BW B x)))
  exact
    { toFun := fun b' ↦ mk1 (eval b')
      map_add' := fun a' b' ↦ by
        obtain ⟨x, hx⟩ := hsurj a'.val
        obtain ⟨y, hy⟩ := hsurj b'.val
        have ha : a' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
        have hb : b' = ⟨algebraMap BW B y⟩ := FrobTwist.ext hy.symm
        subst ha hb
        have hab : (⟨algebraMap BW B x⟩ + ⟨algebraMap BW B y⟩ : FrobTwist κ p B) =
            ⟨algebraMap BW B (x + y)⟩ := FrobTwist.ext (map_add _ _ _).symm
        rw [hab, heval, heval, heval]
        apply Subtype.ext
        change ExteriorAlgebra.ι B (raw (x + y)) =
          ExteriorAlgebra.ι B (raw x) + ExteriorAlgebra.ι B (raw y)
        rw [← map_add]
        congr 1
        dsimp only [raw]
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change D (W2 κ p) BW (FW.toAlgHom (⟨x⟩ + ⟨y⟩)) =
          D (W2 κ p) BW (FW.toAlgHom ⟨x⟩) + D (W2 κ p) BW (FW.toAlgHom ⟨y⟩)
        rw [map_add, map_add]
      map_smul' := fun c a' ↦ by
        let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
        let _ : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
        have _ : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have _ : IsScalarTower (W2 κ p) BW B := hpush.choose
        obtain ⟨x, hx⟩ := hsurj a'.val
        obtain ⟨w, hw⟩ := w2ToRing_surjective p (R := κ) c
        have ha : a' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
        subst ha
        have hca : c • (⟨algebraMap BW B x⟩ : FrobTwist κ p B) =
            ⟨algebraMap BW B (((w2FrobEquiv κ p).symm w) • x)⟩ := FrobTwist.ext (by
          rw [FrobTwist.val_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply (W2 κ p) BW B,
            IsScalarTower.algebraMap_apply (W2 κ p) κ B]
          change algebraMap κ B ((frobeniusEquiv κ p).symm c) * algebraMap BW B x =
            algebraMap κ B (w2ToRing p κ ((w2FrobEquiv κ p).symm w)) * algebraMap BW B x
          rw [w2ToRing_w2FrobEquiv_symm, hw])
        rw [hca, heval, heval]
        apply Subtype.ext
        change ExteriorAlgebra.ι B (raw (((w2FrobEquiv κ p).symm w) • x)) =
          c • ExteriorAlgebra.ι B (raw x)
        rw [← algebraMap_smul B c, ← map_smul, algebraMap_smul]
        congr 1
        dsimp only [raw]
        have hsmul : FW.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩ =
            w • FW.toAlgHom ⟨x⟩ := by
          have h1 : (⟨((w2FrobEquiv κ p).symm w) • x⟩ : W2FrobTwist κ p BW) =
              w • (⟨x⟩ : W2FrobTwist κ p BW) :=
            W2FrobTwist.ext (by
              rw [Algebra.smul_def, Algebra.smul_def]
              rfl)
          rw [h1, map_smul]
        have hD : D (W2 κ p) BW (FW.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩) =
            w • D (W2 κ p) BW (FW.toAlgHom ⟨x⟩) := by
          rw [hsmul, (D (W2 κ p) BW).map_smul]
        have hsub : (⟨D (W2 κ p) BW (FW.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩),
              frobLift_D_mem_ker κ p hpush FW _⟩ : LinearMap.ker (kaehlerRed κ p hpush)) =
            (algebraMap (W2 κ p) BW w) •
              ⟨D (W2 κ p) BW (FW.toAlgHom ⟨x⟩), frobLift_D_mem_ker κ p hpush FW x⟩ :=
          Subtype.ext (by
            change D (W2 κ p) BW (FW.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩) =
              (algebraMap (W2 κ p) BW w) • D (W2 κ p) BW (FW.toAlgHom ⟨x⟩)
            rw [algebraMap_smul, hD])
        rw [hsub, map_smul, ← algebraMap_smul B (algebraMap (W2 κ p) BW w),
          ← IsScalarTower.algebraMap_apply (W2 κ p) BW B,
          IsScalarTower.algebraMap_apply (W2 κ p) κ B]
        change (algebraMap κ B (w2ToRing p κ w)) • raw x = c • raw x
        rw [hw, algebraMap_smul]
      map_one_eq_zero' := by
        have h1 : (1 : FrobTwist κ p B) = ⟨algebraMap BW B 1⟩ := FrobTwist.ext (map_one _).symm
        change mk1 (eval 1) = 0
        rw [h1, heval]
        apply Subtype.ext
        change ExteriorAlgebra.ι B (raw 1) = 0
        have hraw1 : raw 1 = 0 := by
          dsimp only [raw]
          have h0 :
              (⟨D (W2 κ p) BW (FW.toAlgHom ⟨1⟩), frobLift_D_mem_ker κ p hpush FW 1⟩ :
                LinearMap.ker (kaehlerRed κ p hpush)) = 0 :=
            Subtype.ext (by
              change D (W2 κ p) BW (FW.toAlgHom 1) = 0
              rw [map_one, Derivation.map_one_eq_zero])
          rw [h0, map_zero]
        rw [hraw1, map_zero]
      leibniz' := fun a' b' ↦ by
        change mk1 (eval (a' * b')) = a' • mk1 (eval b') + b' • mk1 (eval a')
        obtain ⟨x, hx⟩ := hsurj a'.val
        obtain ⟨y, hy⟩ := hsurj b'.val
        have ha : a' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
        have hb : b' = ⟨algebraMap BW B y⟩ := FrobTwist.ext hy.symm
        subst ha hb
        have hmul : (⟨algebraMap BW B x⟩ * ⟨algebraMap BW B y⟩ : FrobTwist κ p B) =
            ⟨algebraMap BW B (x * y)⟩ := FrobTwist.ext (map_mul _ _ _).symm
        rw [hmul, heval, heval, heval]
        apply Subtype.ext
        change ExteriorAlgebra.ι B (raw (x * y)) =
          (algebraMap BW B x) ^ p • ExteriorAlgebra.ι B (raw y) +
            (algebraMap BW B y) ^ p • ExteriorAlgebra.ι B (raw x)
        rw [← (ExteriorAlgebra.ι B).map_smul, ← (ExteriorAlgebra.ι B).map_smul,
          ← (ExteriorAlgebra.ι B).map_add]
        congr 1
        dsimp only [raw]
        have hD : D (W2 κ p) BW (FW.toAlgHom ⟨x * y⟩) =
            FW.toAlgHom ⟨x⟩ • D (W2 κ p) BW (FW.toAlgHom ⟨y⟩) +
              FW.toAlgHom ⟨y⟩ • D (W2 κ p) BW (FW.toAlgHom ⟨x⟩) := by
          change D (W2 κ p) BW (FW.toAlgHom (⟨x⟩ * ⟨y⟩)) = _
          rw [map_mul, Derivation.leibniz]
        have hsub :
            (⟨D (W2 κ p) BW (FW.toAlgHom ⟨x * y⟩),
              frobLift_D_mem_ker κ p hpush FW (x * y)⟩ :
                LinearMap.ker (kaehlerRed κ p hpush)) =
            FW.toAlgHom ⟨x⟩ •
              ⟨D (W2 κ p) BW (FW.toAlgHom ⟨y⟩), frobLift_D_mem_ker κ p hpush FW y⟩ +
            FW.toAlgHom ⟨y⟩ •
              ⟨D (W2 κ p) BW (FW.toAlgHom ⟨x⟩), frobLift_D_mem_ker κ p hpush FW x⟩ :=
          Subtype.ext hD
        rw [hsub, map_add, map_smul, map_smul,
          ← algebraMap_smul B (FW.toAlgHom ⟨x⟩), ← algebraMap_smul B (FW.toAlgHom ⟨y⟩),
          FW.mod_p, FW.mod_p] }

/-- The `FrobTwist κ p B`-linear map
`φ(FW) : Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] ⋀[B]^1 Ω[B⁄κ]` induced by `FW`. -/
noncomputable def frobLiftOneForm {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) :
    Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] ↥(⋀[B]^1 Ω[B⁄κ]) :=
  (frobLiftOneFormDer κ p hpush FW).liftKaehlerDifferential

/-- Underlying exterior-algebra value of `frobLiftOneForm κ p hpush FW` on a generator
`D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩`, obtained by dividing `D (W2 κ p) BW (FW.toAlgHom ⟨x⟩)`
by `p` via `divPΩ`. -/
lemma frobLiftOneForm_D_val {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) (x : BW) :
    (frobLiftOneForm κ p hpush FW (D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩)).1 =
      ExteriorAlgebra.ι B
        (divPΩ κ p hpush
          ⟨D (W2 κ p) BW (FW.toAlgHom ⟨x⟩), frobLift_D_mem_ker κ p hpush FW x⟩) := by
  rw [frobLiftOneForm, Derivation.liftKaehlerDifferential_comp_D]
  dsimp only [frobLiftOneFormDer]
  change ExteriorAlgebra.ι B (divPΩ κ p hpush ⟨D (W2 κ p) BW
    (FW.toAlgHom ⟨Classical.choose (algebraMap_surjective_of_isPushout κ p hpush
      (algebraMap BW B x))⟩), _⟩) = _
  congr 1
  have hsurj := algebraMap_surjective_of_isPushout κ p hpush
  let x₁ := Classical.choose (hsurj (algebraMap BW B x))
  have hx₁ : algebraMap BW B x₁ = algebraMap BW B x :=
    Classical.choose_spec (hsurj (algebraMap BW B x))
  have hker : x₁ - x ∈ LinearMap.ker (Algebra.linearMap BW B) := by
    rw [LinearMap.mem_ker]
    change algebraMap BW B (x₁ - x) = 0
    rw [map_sub, hx₁, sub_self]
  obtain ⟨y, hy⟩ := hsurj (divPB κ p hpush ⟨x₁ - x, hker⟩)
  have hdiff : x₁ - x = (p : W2 κ p) • y := by
    have h1 := congrArg Subtype.val ((divPB κ p hpush).symm_apply_apply ⟨x₁ - x, hker⟩)
    rw [← hy, divPB_symm_apply] at h1
    exact h1.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hD : D (W2 κ p) BW (FW.toAlgHom ⟨x₁⟩) - D (W2 κ p) BW (FW.toAlgHom ⟨x⟩) =
      (p : W2 κ p) • D (W2 κ p) BW (FW.toAlgHom ⟨y⟩) := by
    rw [← map_sub, ← map_sub]
    change D (W2 κ p) BW (FW.toAlgHom ⟨x₁ - x⟩) = _
    rw [hdiff, frobLift_p_smul, (D (W2 κ p) BW).map_smul]
  have hmem : (p : W2 κ p) • D (W2 κ p) BW (FW.toAlgHom ⟨y⟩) ∈
      LinearMap.ker (kaehlerRed κ p hpush) :=
    hD ▸ sub_mem (frobLift_D_mem_ker κ p hpush FW x₁)
      (frobLift_D_mem_ker κ p hpush FW x)
  have hsub :
      (⟨D (W2 κ p) BW (FW.toAlgHom ⟨x₁⟩), frobLift_D_mem_ker κ p hpush FW x₁⟩ -
        ⟨D (W2 κ p) BW (FW.toAlgHom ⟨x⟩), frobLift_D_mem_ker κ p hpush FW x⟩ :
          LinearMap.ker (kaehlerRed κ p hpush)) =
      ⟨(p : W2 κ p) • D (W2 κ p) BW (FW.toAlgHom ⟨y⟩), hmem⟩ := Subtype.ext hD
  rw [hsub, divPΩ_apply_p_smul, kaehlerRed_D, FW.mod_p]
  exact D_pow_prime_zero κ p (algebraMap BW B y)

/-- Explicit formula on generators: `φ(FW)(d⟨π x⟩) = (π x)^(p-1) d(π x) + d(g)` where
`g = (1/p)(FW ⟨x⟩ - x^p)`. -/
lemma frobLiftOneForm_D_eq {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) (x : BW) :
    ∃ g : B,
      (frobLiftOneForm κ p hpush FW (D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩)).1 =
        ExteriorAlgebra.ι B ((algebraMap BW B x) ^ (p - 1) • D κ B (algebraMap BW B x) +
          D κ B g) := by
  have hker : FW.toAlgHom ⟨x⟩ - x ^ p ∈ LinearMap.ker (Algebra.linearMap BW B) := by
    rw [LinearMap.mem_ker]
    change algebraMap BW B (FW.toAlgHom ⟨x⟩ - x ^ p) = 0
    rw [map_sub, map_pow, FW.mod_p, sub_self]
  let g : B := divPB κ p hpush ⟨FW.toAlgHom ⟨x⟩ - x ^ p, hker⟩
  obtain ⟨gW, hgW⟩ := algebraMap_surjective_of_isPushout κ p hpush g
  have hEq : FW.toAlgHom ⟨x⟩ = x ^ p + (p : W2 κ p) • gW := by
    have h1 := congrArg Subtype.val
      ((divPB κ p hpush).symm_apply_apply ⟨FW.toAlgHom ⟨x⟩ - x ^ p, hker⟩)
    change ((divPB κ p hpush).symm g).1 = FW.toAlgHom ⟨x⟩ - x ^ p at h1
    rw [← hgW, divPB_symm_apply] at h1
    exact eq_add_of_sub_eq' h1.symm
  refine ⟨g, ?_⟩
  rw [frobLiftOneForm_D_val]
  congr 1
  have hD : D (W2 κ p) BW (FW.toAlgHom ⟨x⟩) =
      (p : W2 κ p) • (x ^ (p - 1) • D (W2 κ p) BW x + D (W2 κ p) BW gW) := by
    rw [hEq, map_add, Derivation.leibniz_pow, (D (W2 κ p) BW).map_smul, smul_add]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul (W2 κ p)]
  have hmem : (p : W2 κ p) • (x ^ (p - 1) • D (W2 κ p) BW x + D (W2 κ p) BW gW) ∈
      LinearMap.ker (kaehlerRed κ p hpush) := hD ▸ frobLift_D_mem_ker κ p hpush FW x
  have hsub : (⟨D (W2 κ p) BW (FW.toAlgHom ⟨x⟩), frobLift_D_mem_ker κ p hpush FW x⟩ :
        LinearMap.ker (kaehlerRed κ p hpush)) =
      ⟨(p : W2 κ p) • (x ^ (p - 1) • D (W2 κ p) BW x + D (W2 κ p) BW gW), hmem⟩ :=
    Subtype.ext hD
  rw [hsub, divPΩ_apply_p_smul, map_add, map_smul, kaehlerRed_D, kaehlerRed_D, hgW]
  rw [← algebraMap_smul B (x ^ (p - 1)), map_pow]

/-- Every value of `frobLiftOneForm FW` is a de Rham `1`-cocycle. -/
theorem frobLiftOneForm_mem_cocycle {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) (ω : Ω[FrobTwist κ p B⁄κ]) :
    frobLiftOneForm κ p hpush FW ω ∈ deRhamCocycle κ B 1 := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p B) ω
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  | single b' a' =>
    rw [Finsupp.linearCombination_single, map_smul]
    have hD : frobLiftOneForm κ p hpush FW (D κ (FrobTwist κ p B) b') ∈
        deRhamCocycle κ B 1 := by
      obtain ⟨x, hx⟩ := algebraMap_surjective_of_isPushout κ p hpush b'.val
      have hb' : b' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
      subst hb'
      obtain ⟨g, hg⟩ := frobLiftOneForm_D_eq κ p hpush FW x
      rw [mem_deRhamCocycle_iff, hg, map_add, map_add]
      have h1 : deRhamDiff κ B
          (ExteriorAlgebra.ι B
            ((algebraMap BW B x) ^ (p - 1) • D κ B (algebraMap BW B x))) = 0 :=
        (mem_deRhamCocycle_iff).mp (invCartierOneCocycle κ p (algebraMap BW B x)).2
      have h2 : deRhamDiff κ B (ExteriorAlgebra.ι B (D κ B g)) = 0 := by
        rw [← deRhamDiff_algebraMap (R := κ) (S := B) g]
        exact deRhamDiff_deRhamDiff _
      rw [h1, h2, add_zero]
    rw [mem_deRhamCocycle_iff] at hD ⊢
    exact (deRhamDiff_smul_pow_prime κ p a'.val _).trans (by rw [hD, smul_zero])

/-- `frobLiftOneForm FW` induces the inverse Cartier map `invCartierOne κ p B` on `H¹_dR`. -/
theorem deRhamCohomologyMk_frobLiftOneForm {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) (ω : Ω[FrobTwist κ p B⁄κ]) :
    deRhamCohomologyMk κ B 1
        ⟨frobLiftOneForm κ p hpush FW ω, frobLiftOneForm_mem_cocycle κ p hpush FW ω⟩ =
      invCartierOne κ p B ω := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p B) ω
  induction f using Finsupp.induction_linear with
  | zero =>
    have h0 :
        (⟨frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination _ (D κ (FrobTwist κ p B)) 0),
          frobLiftOneForm_mem_cocycle κ p hpush FW _⟩ : ↥(deRhamCocycle κ B 1)) = 0 :=
      Subtype.ext (by
        change frobLiftOneForm κ p hpush FW
          (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B)) 0) = 0
        rw [map_zero, map_zero])
    rw [h0, map_zero, map_zero, map_zero]
  | add f₁ f₂ h₁ h₂ =>
    have hadd :
        (⟨frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B)) (f₁ + f₂)),
          frobLiftOneForm_mem_cocycle κ p hpush FW _⟩ : ↥(deRhamCocycle κ B 1)) =
        ⟨frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B)) f₁),
          frobLiftOneForm_mem_cocycle κ p hpush FW _⟩ +
        ⟨frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B)) f₂),
          frobLiftOneForm_mem_cocycle κ p hpush FW _⟩ :=
      Subtype.ext (by
        change frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B)) (f₁ + f₂)) =
          frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B)) f₁) +
          frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B)) f₂)
        rw [map_add, map_add])
    rw [hadd, map_add, h₁, h₂, map_add, map_add]
  | single b' a' =>
    have hsm :
        (⟨frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B))
              (Finsupp.single b' a')),
          frobLiftOneForm_mem_cocycle κ p hpush FW _⟩ : ↥(deRhamCocycle κ B 1)) =
        a' • ⟨frobLiftOneForm κ p hpush FW (D κ (FrobTwist κ p B) b'),
          frobLiftOneForm_mem_cocycle κ p hpush FW _⟩ :=
      Subtype.ext (by
        change frobLiftOneForm κ p hpush FW
            (Finsupp.linearCombination (FrobTwist κ p B) (D κ (FrobTwist κ p B))
              (Finsupp.single b' a')) =
          a' • frobLiftOneForm κ p hpush FW (D κ (FrobTwist κ p B) b')
        rw [Finsupp.linearCombination_single, map_smul])
    rw [hsm, ← frobTwist_smul_deRhamCohomologyMk, Finsupp.linearCombination_single, map_smul]
    congr 1
    rw [invCartierOne_D]
    obtain ⟨x, hx⟩ := algebraMap_surjective_of_isPushout κ p hpush b'.val
    have hb' : b' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
    subst hb'
    obtain ⟨g, hg⟩ := frobLiftOneForm_D_eq κ p hpush FW x
    apply sub_eq_zero.mp
    rw [← map_sub, deRhamCohomologyMk_eq_zero_iff]
    refine ⟨⟨algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) g,
      algebraMap_mem_exteriorPower_zero κ g⟩, ?_⟩
    apply Subtype.ext
    change deRhamDiff κ B (algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) g) =
      (frobLiftOneForm κ p hpush FW (D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩)).1 -
        (invCartierOneCocycle κ p (algebraMap BW B x)).1.1
    rw [deRhamDiff_algebraMap, hg, invCartierOneCocycle_coe, map_add, add_sub_cancel_left]

/-- The `κ`-derivation `FrobTwist κ p B → ⋀[B]^0 Ω[B⁄κ]` measuring the difference of two
Frobenius lifts: `⟨π xW⟩ ↦ ι_0 ((1/p)(FW₂ ⟨xW⟩ - FW₁ ⟨xW⟩))`. -/
noncomputable def frobLiftHomotopyDer {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW₁ FW₂ : FrobLift κ p BW B) :
    Derivation κ (FrobTwist κ p B) ↥(⋀[B]^0 Ω[B⁄κ]) := by
  have hsurj := algebraMap_surjective_of_isPushout κ p hpush
  let mk0 : B → ↥(⋀[B]^0 Ω[B⁄κ]) :=
    fun b ↦ ⟨algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) b,
      algebraMap_mem_exteriorPower_zero κ b⟩
  have hker_diff : ∀ x : BW,
      FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩ ∈
        LinearMap.ker (Algebra.linearMap BW B) := fun x ↦ by
    rw [LinearMap.mem_ker]
    change algebraMap BW B (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩) = 0
    rw [map_sub, FW₂.mod_p, FW₁.mod_p, sub_self]
  let raw : BW → B := fun x ↦
    divPB κ p hpush ⟨FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hker_diff x⟩
  have hraw_eq :
      ∀ x₁ x₂ : BW, algebraMap BW B x₁ = algebraMap BW B x₂ → raw x₁ = raw x₂ := by
    intro x₁ x₂ hEq
    have hker : x₁ - x₂ ∈ LinearMap.ker (Algebra.linearMap BW B) := by
      rw [LinearMap.mem_ker]
      change algebraMap BW B (x₁ - x₂) = 0
      rw [map_sub, hEq, sub_self]
    obtain ⟨y, hy⟩ := hsurj (divPB κ p hpush ⟨x₁ - x₂, hker⟩)
    have hdiff : x₁ - x₂ = (p : W2 κ p) • y := by
      have h1 := congrArg Subtype.val ((divPB κ p hpush).symm_apply_apply ⟨x₁ - x₂, hker⟩)
      rw [← hy, divPB_symm_apply] at h1
      exact h1.symm
    apply sub_eq_zero.mp
    dsimp only [raw]
    rw [← map_sub]
    have hE :
        (FW₂.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x₁⟩) -
          (FW₂.toAlgHom ⟨x₂⟩ - FW₁.toAlgHom ⟨x₂⟩) =
        (p : W2 κ p) • (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩) := by
      have h2 : FW₂.toAlgHom ⟨x₁⟩ - FW₂.toAlgHom ⟨x₂⟩ =
          (p : W2 κ p) • FW₂.toAlgHom ⟨y⟩ := by
        rw [← map_sub]
        change FW₂.toAlgHom ⟨x₁ - x₂⟩ = _
        rw [hdiff, frobLift_p_smul]
      have h1 : FW₁.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x₂⟩ =
          (p : W2 κ p) • FW₁.toAlgHom ⟨y⟩ := by
        rw [← map_sub]
        change FW₁.toAlgHom ⟨x₁ - x₂⟩ = _
        rw [hdiff, frobLift_p_smul]
      rw [smul_sub, ← h2, ← h1]
      ring
    have hmem : (p : W2 κ p) • (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩) ∈
        LinearMap.ker (Algebra.linearMap BW B) :=
      hE ▸ sub_mem (hker_diff x₁) (hker_diff x₂)
    have hsub : (⟨FW₂.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x₁⟩, hker_diff x₁⟩ -
        ⟨FW₂.toAlgHom ⟨x₂⟩ - FW₁.toAlgHom ⟨x₂⟩, hker_diff x₂⟩ :
          LinearMap.ker (Algebra.linearMap BW B)) =
        ⟨(p : W2 κ p) • (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩), hmem⟩ :=
      Subtype.ext hE
    rw [hsub, divPB_apply_p_mul, map_sub, FW₂.mod_p, FW₁.mod_p, sub_self]
  let eval : FrobTwist κ p B → B := fun b' ↦ raw (Classical.choose (hsurj b'.val))
  have heval : ∀ x : BW, eval ⟨algebraMap BW B x⟩ = raw x := fun x ↦
    hraw_eq _ x (Classical.choose_spec (hsurj (algebraMap BW B x)))
  exact
    { toFun := fun b' ↦ mk0 (eval b')
      map_add' := fun a' b' ↦ by
        obtain ⟨x, hx⟩ := hsurj a'.val
        obtain ⟨y, hy⟩ := hsurj b'.val
        have ha : a' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
        have hb : b' = ⟨algebraMap BW B y⟩ := FrobTwist.ext hy.symm
        subst ha hb
        have hab : (⟨algebraMap BW B x⟩ + ⟨algebraMap BW B y⟩ : FrobTwist κ p B) =
            ⟨algebraMap BW B (x + y)⟩ := FrobTwist.ext (map_add _ _ _).symm
        rw [hab, heval, heval, heval]
        apply Subtype.ext
        change algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw (x + y)) =
          algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw x) +
            algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw y)
        rw [← map_add]
        congr 1
        dsimp only [raw]
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change FW₂.toAlgHom (⟨x⟩ + ⟨y⟩) - FW₁.toAlgHom (⟨x⟩ + ⟨y⟩) =
          (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩) + (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩)
        rw [map_add, map_add]
        ring
      map_smul' := fun c a' ↦ by
        let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
        let _ : Algebra (W2 κ p) B := ((algebraMap κ B).comp (w2ToRing p κ)).toAlgebra
        have _ : IsScalarTower (W2 κ p) κ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have _ : IsScalarTower (W2 κ p) BW B := hpush.choose
        obtain ⟨x, hx⟩ := hsurj a'.val
        obtain ⟨w, hw⟩ := w2ToRing_surjective p (R := κ) c
        have ha : a' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
        subst ha
        have hca : c • (⟨algebraMap BW B x⟩ : FrobTwist κ p B) =
            ⟨algebraMap BW B (((w2FrobEquiv κ p).symm w) • x)⟩ := FrobTwist.ext (by
          rw [FrobTwist.val_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply (W2 κ p) BW B,
            IsScalarTower.algebraMap_apply (W2 κ p) κ B]
          change algebraMap κ B ((frobeniusEquiv κ p).symm c) * algebraMap BW B x =
            algebraMap κ B (w2ToRing p κ ((w2FrobEquiv κ p).symm w)) * algebraMap BW B x
          rw [w2ToRing_w2FrobEquiv_symm, hw])
        rw [hca, heval, heval]
        apply Subtype.ext
        change algebraMap B (ExteriorAlgebra B Ω[B⁄κ])
            (raw (((w2FrobEquiv κ p).symm w) • x)) =
          c • algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw x)
        have hsmulB : ∀ (b r : B),
            b • algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) r =
              algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (b * r) := fun b r ↦ by
          rw [Algebra.smul_def, map_mul]
        rw [← algebraMap_smul B c, hsmulB, ← Algebra.smul_def]
        congr 1
        dsimp only [raw]
        have hsmul₁ : FW₁.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩ =
            w • FW₁.toAlgHom ⟨x⟩ := by
          have h1 : (⟨((w2FrobEquiv κ p).symm w) • x⟩ : W2FrobTwist κ p BW) =
              w • (⟨x⟩ : W2FrobTwist κ p BW) :=
            W2FrobTwist.ext (by rw [Algebra.smul_def, Algebra.smul_def]; rfl)
          rw [h1, map_smul]
        have hsmul₂ : FW₂.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩ =
            w • FW₂.toAlgHom ⟨x⟩ := by
          have h1 : (⟨((w2FrobEquiv κ p).symm w) • x⟩ : W2FrobTwist κ p BW) =
              w • (⟨x⟩ : W2FrobTwist κ p BW) :=
            W2FrobTwist.ext (by rw [Algebra.smul_def, Algebra.smul_def]; rfl)
          rw [h1, map_smul]
        have hsub : (⟨FW₂.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩ -
              FW₁.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩, hker_diff _⟩ :
              LinearMap.ker (Algebra.linearMap BW B)) =
            (algebraMap (W2 κ p) BW w) •
              ⟨FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hker_diff x⟩ :=
          Subtype.ext (by
            change FW₂.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩ -
                FW₁.toAlgHom ⟨((w2FrobEquiv κ p).symm w) • x⟩ =
              (algebraMap (W2 κ p) BW w) • (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩)
            rw [algebraMap_smul, hsmul₁, hsmul₂, smul_sub])
        rw [hsub, map_smul, ← algebraMap_smul B (algebraMap (W2 κ p) BW w),
          ← IsScalarTower.algebraMap_apply (W2 κ p) BW B,
          IsScalarTower.algebraMap_apply (W2 κ p) κ B]
        change algebraMap κ B (w2ToRing p κ w) • raw x = c • raw x
        rw [hw, algebraMap_smul]
      map_one_eq_zero' := by
        have h1 : (1 : FrobTwist κ p B) = ⟨algebraMap BW B 1⟩ := FrobTwist.ext (map_one _).symm
        change mk0 (eval 1) = 0
        rw [h1, heval]
        apply Subtype.ext
        change algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw 1) = 0
        have hraw1 : raw 1 = 0 := by
          dsimp only [raw]
          have h0 : (⟨FW₂.toAlgHom ⟨1⟩ - FW₁.toAlgHom ⟨1⟩, hker_diff 1⟩ :
              LinearMap.ker (Algebra.linearMap BW B)) = 0 :=
            Subtype.ext (by
              change FW₂.toAlgHom 1 - FW₁.toAlgHom 1 = 0
              rw [map_one, map_one, sub_self])
          rw [h0, map_zero]
        rw [hraw1, map_zero]
      leibniz' := fun a' b' ↦ by
        change mk0 (eval (a' * b')) = a' • mk0 (eval b') + b' • mk0 (eval a')
        obtain ⟨x, hx⟩ := hsurj a'.val
        obtain ⟨y, hy⟩ := hsurj b'.val
        have ha : a' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
        have hb : b' = ⟨algebraMap BW B y⟩ := FrobTwist.ext hy.symm
        subst ha hb
        have hmul : (⟨algebraMap BW B x⟩ * ⟨algebraMap BW B y⟩ : FrobTwist κ p B) =
            ⟨algebraMap BW B (x * y)⟩ := FrobTwist.ext (map_mul _ _ _).symm
        rw [hmul, heval, heval, heval]
        apply Subtype.ext
        change algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw (x * y)) =
          (algebraMap BW B x) ^ p • algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw y) +
            (algebraMap BW B y) ^ p • algebraMap B (ExteriorAlgebra B Ω[B⁄κ]) (raw x)
        rw [Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, ← map_add]
        congr 1
        dsimp only [raw]
        have hE : FW₂.toAlgHom ⟨x * y⟩ - FW₁.toAlgHom ⟨x * y⟩ =
            FW₂.toAlgHom ⟨x⟩ * (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩) +
              FW₁.toAlgHom ⟨y⟩ * (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩) := by
          change FW₂.toAlgHom (⟨x⟩ * ⟨y⟩) - FW₁.toAlgHom (⟨x⟩ * ⟨y⟩) = _
          rw [map_mul, map_mul]
          ring
        have hsub :
            (⟨FW₂.toAlgHom ⟨x * y⟩ - FW₁.toAlgHom ⟨x * y⟩, hker_diff (x * y)⟩ :
              LinearMap.ker (Algebra.linearMap BW B)) =
            FW₂.toAlgHom ⟨x⟩ •
              ⟨FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩, hker_diff y⟩ +
            FW₁.toAlgHom ⟨y⟩ •
              ⟨FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hker_diff x⟩ :=
          Subtype.ext hE
        rw [hsub, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
          FW₂.mod_p, FW₁.mod_p] }

/-- The canonical `FrobTwist κ p B`-linear homotopy
`h(FW₁, FW₂) : Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] ⋀[B]^0 Ω[B⁄κ]`. -/
noncomputable def frobLiftHomotopy {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW₁ FW₂ : FrobLift κ p BW B) :
    Ω[FrobTwist κ p B⁄κ] →ₗ[FrobTwist κ p B] ↥(⋀[B]^0 Ω[B⁄κ]) :=
  (frobLiftHomotopyDer κ p hpush FW₁ FW₂).liftKaehlerDifferential

/-- Underlying exterior-algebra value of `frobLiftHomotopy κ p hpush FW₁ FW₂` on a generator
`D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩`, obtained by dividing
`FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩` by `p` via `divPB`. -/
lemma frobLiftHomotopy_D_val {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW₁ FW₂ : FrobLift κ p BW B) (x : BW)
    (hx : FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩ ∈
      LinearMap.ker (Algebra.linearMap BW B)) :
    (frobLiftHomotopy κ p hpush FW₁ FW₂ (D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩)).1 =
      algebraMap B (ExteriorAlgebra B Ω[B⁄κ])
        (divPB κ p hpush ⟨FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hx⟩) := by
  rw [frobLiftHomotopy, Derivation.liftKaehlerDifferential_comp_D]
  dsimp only [frobLiftHomotopyDer]
  change algebraMap B (ExteriorAlgebra B Ω[B⁄κ])
    (divPB κ p hpush ⟨FW₂.toAlgHom ⟨Classical.choose
      (algebraMap_surjective_of_isPushout κ p hpush (algebraMap BW B x))⟩ -
      FW₁.toAlgHom ⟨Classical.choose
        (algebraMap_surjective_of_isPushout κ p hpush (algebraMap BW B x))⟩, _⟩) = _
  congr 1
  have hsurj := algebraMap_surjective_of_isPushout κ p hpush
  let x₁ := Classical.choose (hsurj (algebraMap BW B x))
  have hx₁ : algebraMap BW B x₁ = algebraMap BW B x :=
    Classical.choose_spec (hsurj (algebraMap BW B x))
  have hker : x₁ - x ∈ LinearMap.ker (Algebra.linearMap BW B) := by
    rw [LinearMap.mem_ker]
    change algebraMap BW B (x₁ - x) = 0
    rw [map_sub, hx₁, sub_self]
  obtain ⟨y, hy⟩ := hsurj (divPB κ p hpush ⟨x₁ - x, hker⟩)
  have hdiff : x₁ - x = (p : W2 κ p) • y := by
    have h1 := congrArg Subtype.val ((divPB κ p hpush).symm_apply_apply ⟨x₁ - x, hker⟩)
    rw [← hy, divPB_symm_apply] at h1
    exact h1.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hE :
      (FW₂.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x₁⟩) -
        (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩) =
      (p : W2 κ p) • (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩) := by
    have h2 : FW₂.toAlgHom ⟨x₁⟩ - FW₂.toAlgHom ⟨x⟩ =
        (p : W2 κ p) • FW₂.toAlgHom ⟨y⟩ := by
      rw [← map_sub]
      change FW₂.toAlgHom ⟨x₁ - x⟩ = _
      rw [hdiff, frobLift_p_smul]
    have h1 : FW₁.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x⟩ =
        (p : W2 κ p) • FW₁.toAlgHom ⟨y⟩ := by
      rw [← map_sub]
      change FW₁.toAlgHom ⟨x₁ - x⟩ = _
      rw [hdiff, frobLift_p_smul]
    rw [smul_sub, ← h2, ← h1]
    ring
  have hker₁ : FW₂.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x₁⟩ ∈
      LinearMap.ker (Algebra.linearMap BW B) := by
    rw [LinearMap.mem_ker]
    change algebraMap BW B (FW₂.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x₁⟩) = 0
    rw [map_sub, FW₂.mod_p, FW₁.mod_p, sub_self]
  have hmem : (p : W2 κ p) • (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩) ∈
      LinearMap.ker (Algebra.linearMap BW B) := hE ▸ sub_mem hker₁ hx
  have hsub : (⟨FW₂.toAlgHom ⟨x₁⟩ - FW₁.toAlgHom ⟨x₁⟩, hker₁⟩ -
      ⟨FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hx⟩ : LinearMap.ker (Algebra.linearMap BW B)) =
      ⟨(p : W2 κ p) • (FW₂.toAlgHom ⟨y⟩ - FW₁.toAlgHom ⟨y⟩), hmem⟩ := Subtype.ext hE
  rw [hsub, divPB_apply_p_mul, map_sub, FW₂.mod_p, FW₁.mod_p, sub_self]

/-- **Homotopy identity**: `d(h(FW₁, FW₂)(ω)) = φ(FW₂)(ω) - φ(FW₁)(ω)`. -/
theorem deRhamGradedDiff_frobLiftHomotopy {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW₁ FW₂ : FrobLift κ p BW B) (ω : Ω[FrobTwist κ p B⁄κ]) :
    deRhamGradedDiff κ B 0 (frobLiftHomotopy κ p hpush FW₁ FW₂ ω) =
      frobLiftOneForm κ p hpush FW₂ ω - frobLiftOneForm κ p hpush FW₁ ω := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p B) ω
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero, sub_self]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, h₁, h₂]
    abel
  | single b' a' =>
    rw [Finsupp.linearCombination_single, map_smul, deRhamGradedDiff_frobTwist_smul,
      map_smul, map_smul, ← smul_sub]
    congr 1
    obtain ⟨x, hx⟩ := algebraMap_surjective_of_isPushout κ p hpush b'.val
    have hb' : b' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
    subst hb'
    have hker : FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩ ∈
        LinearMap.ker (Algebra.linearMap BW B) := by
      rw [LinearMap.mem_ker]
      change algebraMap BW B (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩) = 0
      rw [map_sub, FW₂.mod_p, FW₁.mod_p, sub_self]
    apply Subtype.ext
    change deRhamDiff κ B (frobLiftHomotopy κ p hpush FW₁ FW₂
        (D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩)).1 =
      (frobLiftOneForm κ p hpush FW₂ (D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩)).1 -
        (frobLiftOneForm κ p hpush FW₁ (D κ (FrobTwist κ p B) ⟨algebraMap BW B x⟩)).1
    rw [frobLiftHomotopy_D_val κ p hpush FW₁ FW₂ x hker, deRhamDiff_algebraMap,
      frobLiftOneForm_D_val, frobLiftOneForm_D_val, ← map_sub]
    congr 1
    have hDmem : D (W2 κ p) BW (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩) ∈
        LinearMap.ker (kaehlerRed κ p hpush) := by
      rw [map_sub]
      exact sub_mem (frobLift_D_mem_ker κ p hpush FW₂ x) (frobLift_D_mem_ker κ p hpush FW₁ x)
    rw [← divPΩ_D κ p hpush ⟨FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hker⟩ hDmem, ← map_sub]
    congr 1
    apply Subtype.ext
    exact map_sub (D (W2 κ p) BW) _ _

/-- **1-cocycle identity**: `h(FW₁, FW₂) + h(FW₂, FW₃) = h(FW₁, FW₃)`. -/
theorem frobLiftHomotopy_add {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW₁ FW₂ FW₃ : FrobLift κ p BW B) (ω : Ω[FrobTwist κ p B⁄κ]) :
    frobLiftHomotopy κ p hpush FW₁ FW₂ ω + frobLiftHomotopy κ p hpush FW₂ FW₃ ω =
      frobLiftHomotopy κ p hpush FW₁ FW₃ ω := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p B) ω
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, add_zero]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, ← h₁, ← h₂]
    abel
  | single b' a' =>
    rw [Finsupp.linearCombination_single, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    obtain ⟨x, hx⟩ := algebraMap_surjective_of_isPushout κ p hpush b'.val
    have hb' : b' = ⟨algebraMap BW B x⟩ := FrobTwist.ext hx.symm
    subst hb'
    have h12 : FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩ ∈
        LinearMap.ker (Algebra.linearMap BW B) := by
      rw [LinearMap.mem_ker]; change algebraMap BW B _ = 0
      rw [map_sub, FW₂.mod_p, FW₁.mod_p, sub_self]
    have h23 : FW₃.toAlgHom ⟨x⟩ - FW₂.toAlgHom ⟨x⟩ ∈
        LinearMap.ker (Algebra.linearMap BW B) := by
      rw [LinearMap.mem_ker]; change algebraMap BW B _ = 0
      rw [map_sub, FW₃.mod_p, FW₂.mod_p, sub_self]
    have h13 : FW₃.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩ ∈
        LinearMap.ker (Algebra.linearMap BW B) := by
      rw [LinearMap.mem_ker]; change algebraMap BW B _ = 0
      rw [map_sub, FW₃.mod_p, FW₁.mod_p, sub_self]
    apply Subtype.ext
    rw [Submodule.coe_add, frobLiftHomotopy_D_val κ p hpush FW₁ FW₂ x h12,
      frobLiftHomotopy_D_val κ p hpush FW₂ FW₃ x h23,
      frobLiftHomotopy_D_val κ p hpush FW₁ FW₃ x h13, ← map_add, ← map_add]
    congr 1; congr 1
    apply Subtype.ext
    change (FW₂.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩) + (FW₃.toAlgHom ⟨x⟩ - FW₂.toAlgHom ⟨x⟩) =
      FW₃.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩
    ring

/-- The canonical homotopy between a local Frobenius lift `FW` and itself vanishes. -/
@[simp]
lemma frobLiftHomotopy_self {BW B : Type u} [CommRing BW] [CommRing B]
    [Algebra (W2 κ p) BW] [Algebra κ B] [Algebra BW B] [Algebra.Smooth (W2 κ p) BW]
    (hpush : IsW2Lift κ p BW B)
    (FW : FrobLift κ p BW B) (ω : Ω[FrobTwist κ p B⁄κ]) :
    frobLiftHomotopy κ p hpush FW FW ω = 0 := by
  have h := frobLiftHomotopy_add κ p hpush FW FW FW ω
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- Naturality of `frobLiftOneForm` under compatible `W2 κ p`-algebra maps. -/
theorem frobLiftOneForm_naturality
    {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂] [CommRing B₁]
    [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₁] [Algebra.Smooth (W2 κ p) BW₂]
    (hpush₁ : IsW2Lift κ p BW₁ B₁) (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x))
    (FW₁ : FrobLift κ p BW₁ B₁) (FW₂ : FrobLift κ p BW₂ B₂)
    (hF : ∀ x : W2FrobTwist κ p BW₁,
      FW₂.toAlgHom (W2FrobTwist.map ρ x) = ρ (FW₁.toAlgHom x))
    (ω : Ω[FrobTwist κ p B₁⁄κ]) :
    mapExteriorGraded ρ_κ 1 (frobLiftOneForm κ p hpush₁ FW₁ ω) =
      frobLiftOneForm κ p hpush₂ FW₂ (mapSemilinear (frobTwistMap κ p ρ_κ) ω) := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p B₁) ω
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, map_add, h₁, h₂]
  | single b' a' =>
    rw [Finsupp.linearCombination_single, (frobLiftOneForm κ p hpush₁ FW₁).map_smul,
      mapSemilinear_smul, mapSemilinear_D, (frobLiftOneForm κ p hpush₂ FW₂).map_smul]
    have hsm : mapExteriorGraded ρ_κ 1 (a' • frobLiftOneForm κ p hpush₁ FW₁
        (D κ (FrobTwist κ p B₁) b')) =
        frobTwistMap κ p ρ_κ a' • mapExteriorGraded ρ_κ 1
          (frobLiftOneForm κ p hpush₁ FW₁ (D κ (FrobTwist κ p B₁) b')) :=
      Subtype.ext (by
        change mapExterior ρ_κ (a'.val ^ p • _) = (ρ_κ a'.val) ^ p • mapExterior ρ_κ _
        rw [mapExterior_smul, map_pow])
    rw [hsm]
    congr 1
    obtain ⟨x, hx⟩ := algebraMap_surjective_of_isPushout κ p hpush₁ b'.val
    have hb' : b' = ⟨algebraMap BW₁ B₁ x⟩ := FrobTwist.ext hx.symm
    subst hb'
    have hmap_b : frobTwistMap κ p ρ_κ ⟨algebraMap BW₁ B₁ x⟩ = ⟨algebraMap BW₂ B₂ (ρ x)⟩ :=
      FrobTwist.ext (hcomm x).symm
    rw [hmap_b]
    apply Subtype.ext
    rw [coe_mapExteriorGraded_apply, frobLiftOneForm_D_val, frobLiftOneForm_D_val, mapExterior_ι]
    congr 1
    let z₁ : LinearMap.ker (kaehlerRed κ p hpush₁) :=
      ⟨D (W2 κ p) BW₁ (FW₁.toAlgHom ⟨x⟩), frobLift_D_mem_ker κ p hpush₁ FW₁ x⟩
    have hsurjΩ : Function.Surjective (kaehlerRed κ p hpush₁) := by
      intro η
      obtain ⟨g, rfl⟩ := linearCombination_surjective κ B₁ η
      induction g using Finsupp.induction_linear with
      | zero => exact ⟨0, map_zero _⟩
      | add g₁ g₂ ih₁ ih₂ =>
        obtain ⟨u₁, hu₁⟩ := ih₁
        obtain ⟨u₂, hu₂⟩ := ih₂
        exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, map_add]⟩
      | single c r =>
        obtain ⟨cW, hcW⟩ := algebraMap_surjective_of_isPushout κ p hpush₁ c
        obtain ⟨rW, hrW⟩ := algebraMap_surjective_of_isPushout κ p hpush₁ r
        refine ⟨rW • D (W2 κ p) BW₁ cW, ?_⟩
        rw [map_smul, kaehlerRed_D, Finsupp.linearCombination_single,
          ← algebraMap_smul B₁ rW, hcW, hrW]
    obtain ⟨η₁, hη₁⟩ := hsurjΩ (divPΩ κ p hpush₁ z₁)
    have hz₁_eq : D (W2 κ p) BW₁ (FW₁.toAlgHom ⟨x⟩) = (p : W2 κ p) • η₁ := by
      have _ : Module.Flat (W2 κ p) Ω[BW₁⁄W2 κ p] := flat_kaehler_of_smooth κ p
      have h1 := congrArg Subtype.val ((divPΩ κ p hpush₁).symm_apply_apply z₁)
      rw [← hη₁] at h1
      have h2 := divPEquiv_symm_apply κ p (kaehlerRed κ p hpush₁)
        (isW2Lift_kaehler_equiv κ p hpush₁) η₁
      exact h1.symm.trans h2
    have hnat_D : ∀ u : Ω[BW₁⁄W2 κ p],
        mapSemilinear ρ_κ (kaehlerRed κ p hpush₁ u) =
          kaehlerRed κ p hpush₂ (mapSemilinear ρ u) := by
      intro u
      obtain ⟨g, rfl⟩ := linearCombination_surjective (W2 κ p) BW₁ u
      induction g using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
      | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
      | single c r =>
        rw [Finsupp.linearCombination_single, map_smul, kaehlerRed_D,
          ← algebraMap_smul B₁ r, mapSemilinear_smul, mapSemilinear_D,
          mapSemilinear_smul, mapSemilinear_D, map_smul, kaehlerRed_D,
          ← algebraMap_smul B₂ (ρ r), hcomm, hcomm]
    rw [← hη₁, hnat_D]
    have hD₂ : D (W2 κ p) BW₂ (FW₂.toAlgHom ⟨ρ x⟩) =
        (p : W2 κ p) • mapSemilinear ρ η₁ := by
      have hFx : FW₂.toAlgHom ⟨ρ x⟩ = ρ (FW₁.toAlgHom ⟨x⟩) := hF ⟨x⟩
      rw [hFx, ← mapSemilinear_D ρ, hz₁_eq, ← algebraMap_smul BW₁ (p : W2 κ p) η₁,
        mapSemilinear_smul, ρ.commutes, algebraMap_smul]
    have hmem₂ : (p : W2 κ p) • mapSemilinear ρ η₁ ∈
        LinearMap.ker (kaehlerRed κ p hpush₂) :=
      hD₂ ▸ frobLift_D_mem_ker κ p hpush₂ FW₂ (ρ x)
    have hsub₂ : (⟨D (W2 κ p) BW₂ (FW₂.toAlgHom ⟨ρ x⟩),
          frobLift_D_mem_ker κ p hpush₂ FW₂ (ρ x)⟩ :
            LinearMap.ker (kaehlerRed κ p hpush₂)) =
        ⟨(p : W2 κ p) • mapSemilinear ρ η₁, hmem₂⟩ := Subtype.ext hD₂
    rw [hsub₂, divPΩ_apply_p_smul]

/-- Naturality of `frobLiftHomotopy` under compatible `W2 κ p`-algebra maps. -/
theorem frobLiftHomotopy_naturality
    {BW₁ BW₂ B₁ B₂ : Type u} [CommRing BW₁] [CommRing BW₂] [CommRing B₁]
    [CommRing B₂] [Algebra (W2 κ p) BW₁] [Algebra (W2 κ p) BW₂]
    [Algebra κ B₁] [Algebra κ B₂] [Algebra BW₁ B₁] [Algebra BW₂ B₂]
    [Algebra.Smooth (W2 κ p) BW₁] [Algebra.Smooth (W2 κ p) BW₂]
    (hpush₁ : IsW2Lift κ p BW₁ B₁) (hpush₂ : IsW2Lift κ p BW₂ B₂)
    (ρ : BW₁ →ₐ[W2 κ p] BW₂) (ρ_κ : B₁ →ₐ[κ] B₂)
    (hcomm : ∀ x : BW₁, algebraMap BW₂ B₂ (ρ x) = ρ_κ (algebraMap BW₁ B₁ x))
    (FW₁ GW₁ : FrobLift κ p BW₁ B₁) (FW₂ GW₂ : FrobLift κ p BW₂ B₂)
    (hF : ∀ x : W2FrobTwist κ p BW₁,
      FW₂.toAlgHom (W2FrobTwist.map ρ x) = ρ (FW₁.toAlgHom x))
    (hG : ∀ x : W2FrobTwist κ p BW₁,
      GW₂.toAlgHom (W2FrobTwist.map ρ x) = ρ (GW₁.toAlgHom x))
    (ω : Ω[FrobTwist κ p B₁⁄κ]) :
    mapExteriorGraded ρ_κ 0 (frobLiftHomotopy κ p hpush₁ FW₁ GW₁ ω) =
      frobLiftHomotopy κ p hpush₂ FW₂ GW₂ (mapSemilinear (frobTwistMap κ p ρ_κ) ω) := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective κ (FrobTwist κ p B₁) ω
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, map_add, h₁, h₂]
  | single b' a' =>
    rw [Finsupp.linearCombination_single, (frobLiftHomotopy κ p hpush₁ FW₁ GW₁).map_smul,
      mapSemilinear_smul, mapSemilinear_D, (frobLiftHomotopy κ p hpush₂ FW₂ GW₂).map_smul]
    have hsm : mapExteriorGraded ρ_κ 0 (a' • frobLiftHomotopy κ p hpush₁ FW₁ GW₁
        (D κ (FrobTwist κ p B₁) b')) =
        frobTwistMap κ p ρ_κ a' • mapExteriorGraded ρ_κ 0
          (frobLiftHomotopy κ p hpush₁ FW₁ GW₁ (D κ (FrobTwist κ p B₁) b')) :=
      Subtype.ext (by
        change mapExterior ρ_κ (a'.val ^ p • _) = (ρ_κ a'.val) ^ p • mapExterior ρ_κ _
        rw [mapExterior_smul, map_pow])
    rw [hsm]
    congr 1
    obtain ⟨x, hx⟩ := algebraMap_surjective_of_isPushout κ p hpush₁ b'.val
    have hb' : b' = ⟨algebraMap BW₁ B₁ x⟩ := FrobTwist.ext hx.symm
    subst hb'
    have hmap_b : frobTwistMap κ p ρ_κ ⟨algebraMap BW₁ B₁ x⟩ = ⟨algebraMap BW₂ B₂ (ρ x)⟩ :=
      FrobTwist.ext (hcomm x).symm
    rw [hmap_b]
    have hker₁ : GW₁.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩ ∈
        LinearMap.ker (Algebra.linearMap BW₁ B₁) := by
      rw [LinearMap.mem_ker]; change algebraMap BW₁ B₁ _ = 0
      rw [map_sub, GW₁.mod_p, FW₁.mod_p, sub_self]
    have hker₂ : GW₂.toAlgHom ⟨ρ x⟩ - FW₂.toAlgHom ⟨ρ x⟩ ∈
        LinearMap.ker (Algebra.linearMap BW₂ B₂) := by
      rw [LinearMap.mem_ker]; change algebraMap BW₂ B₂ _ = 0
      rw [map_sub, GW₂.mod_p, FW₂.mod_p, sub_self]
    apply Subtype.ext
    rw [coe_mapExteriorGraded_apply, frobLiftHomotopy_D_val κ p hpush₁ FW₁ GW₁ x hker₁,
      frobLiftHomotopy_D_val κ p hpush₂ FW₂ GW₂ (ρ x) hker₂, mapExterior_algebraMap]
    congr 1
    obtain ⟨y₁, hy₁⟩ := algebraMap_surjective_of_isPushout κ p hpush₁
      (divPB κ p hpush₁ ⟨GW₁.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hker₁⟩)
    have hdiff₁ : GW₁.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩ = (p : W2 κ p) • y₁ := by
      have h1 := congrArg Subtype.val
        ((divPB κ p hpush₁).symm_apply_apply ⟨GW₁.toAlgHom ⟨x⟩ - FW₁.toAlgHom ⟨x⟩, hker₁⟩)
      rw [← hy₁, divPB_symm_apply] at h1
      exact h1.symm
    rw [← hy₁, ← hcomm y₁]
    have hdiff₂ : GW₂.toAlgHom ⟨ρ x⟩ - FW₂.toAlgHom ⟨ρ x⟩ = (p : W2 κ p) • ρ y₁ := by
      have hFx : FW₂.toAlgHom ⟨ρ x⟩ = ρ (FW₁.toAlgHom ⟨x⟩) := hF ⟨x⟩
      have hGx : GW₂.toAlgHom ⟨ρ x⟩ = ρ (GW₁.toAlgHom ⟨x⟩) := hG ⟨x⟩
      rw [hFx, hGx, ← map_sub, hdiff₁, map_smul]
    have hmem₂ : (p : W2 κ p) • ρ y₁ ∈ LinearMap.ker (Algebra.linearMap BW₂ B₂) :=
      hdiff₂ ▸ hker₂
    have hsub₂ : (⟨GW₂.toAlgHom ⟨ρ x⟩ - FW₂.toAlgHom ⟨ρ x⟩, hker₂⟩ :
          LinearMap.ker (Algebra.linearMap BW₂ B₂)) =
        ⟨(p : W2 κ p) • ρ y₁, hmem₂⟩ := Subtype.ext hdiff₂
    rw [hsub₂, divPB_apply_p_mul]

end LocalSplitting

end AlgebraicGeometry.Cohomology.DeligneSplittings

end
