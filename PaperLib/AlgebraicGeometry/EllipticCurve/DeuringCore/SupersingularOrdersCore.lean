module

public import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.QuaternionEndCore
public import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.QuaternionMaximalOrder
public import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
public import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.RingTheory.IntegralOrder.Maximal

import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyRankBound
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.HomModuleRank
import PaperLib.AlgebraicGeometry.SupersingularK3Unirationality.HasseInvariant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

/-!
# Realization of Maximal Quaternion Orders via Supersingular Elliptic Curves

This module proves, under standard Lean axioms, the surjectivity direction of Deuring's
classification of supersingular endomorphism orders over an algebraically closed field `Ω` of
prime characteristic `p`:

## Main results

1. **Isogeny transport of rational endomorphism algebras**:
   `PaperLib.WeierstrassCurve.endAlgEquivOfIsogeny` constructs the `ℚ`-algebra isomorphism
   `W₁.endAlg ≃ₐ[ℚ] W₂.endAlg` induced by conjugation with an isogeny `ψ : W₁ → W₂`.
2. **Existence of supersingular curves and elementary Vélu descent**:
   `PaperLib.WeierstrassCurve.exists_isSupersingular_curve`,
   `PaperLib.WeierstrassCurve.isSupersingular_veluCurve`, and `velu_step_strict_sub`
   construct an initial supersingular curve over `Ω` and show that whenever a `ℤ`-order `Λ` in
   `E.endAlg` is not contained in `E.endOrder`, there exists a prime `ℓ ≠ p` and a cyclic subgroup
   `Φ ≤ E[ℓ]` of order `ℓ` such that the Vélu quotient `E' = E / Φ` is supersingular and
   strictly reduces `[Λ : Λ ∩ E.endOrder]`.
3. **Realization of all maximal `ℤ`-orders**:
   `PaperLib.WeierstrassCurve.deuring_supersingular_surjective_core` proves that every maximal
   `ℤ`-order in a definite quaternion `ℚ`-algebra ramified exclusively at `p` and `∞` is realized
   as `E.endOrder` for some supersingular elliptic curve `E / Ω`, together with an unnamed
   characteristic-`2` example.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open PaperLib.WeierstrassCurve TauCeti
open scoped TensorProduct

universe u v

noncomputable section

/-! ### Section 1: Conjugation of rational endomorphism algebras along an isogeny -/

section IsogenyTransport

private def conjHomOfIsogeny {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    TauCeti.Isogeny.Hom W₁.toAffine W₁.toAffine →ₗ[ℤ]
      TauCeti.Isogeny.Hom W₂.toAffine W₂.toAffine where
  toFun f := (TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
    (f.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual))
  map_add' f g := by
    rw [TauCeti.Isogeny.Hom.add_comp, TauCeti.Isogeny.Hom.comp_add]
  map_smul' n f := by
    simp only [RingHom.id_apply, TauCeti.Isogeny.Hom.zsmul_comp,
      TauCeti.Isogeny.Hom.comp_zsmul]

private lemma conjHomOfIsogeny_one {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    conjHomOfIsogeny ψ 1 = (ψ.degree : ℤ) • (1 : TauCeti.Isogeny.Hom W₂.toAffine W₂.toAffine) := by
  dsimp [conjHomOfIsogeny]
  rw [TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.id_comp,
    TauCeti.Isogeny.ofIsogeny_comp_ofIsogeny_dual, ← TauCeti.Isogeny.Hom.one_def, natCast_zsmul]

private lemma conjHomOfIsogeny_mul {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine)
    (f g : TauCeti.Isogeny.Hom W₁.toAffine W₁.toAffine) :
    conjHomOfIsogeny ψ f * conjHomOfIsogeny ψ g =
      (ψ.degree : ℤ) • conjHomOfIsogeny ψ (f * g) := by
  dsimp [conjHomOfIsogeny]
  rw [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def]
  calc ((TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
        (f.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual))).comp
        ((TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
          (g.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)))
      = (TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
          (f.comp (((TauCeti.Isogeny.Hom.ofIsogeny ψ.dual).comp
            (TauCeti.Isogeny.Hom.ofIsogeny ψ)).comp
            (g.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)))) := by
        simp only [TauCeti.Isogeny.Hom.comp_assoc]
    _ = (TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
          (f.comp ((ψ.degree • TauCeti.Isogeny.Hom.id W₁.toAffine).comp
            (g.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)))) := by
        rw [TauCeti.Isogeny.ofIsogeny_dual_comp_ofIsogeny]
    _ = (ψ.degree : ℤ) • (TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
          ((f.comp g).comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)) := by
        rw [TauCeti.Isogeny.Hom.nsmul_comp, TauCeti.Isogeny.Hom.id_comp,
          TauCeti.Isogeny.Hom.comp_nsmul, TauCeti.Isogeny.Hom.comp_nsmul, natCast_zsmul]
        simp only [TauCeti.Isogeny.Hom.comp_assoc]

private lemma conjHomOfIsogeny_dual_comp {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine)
    (f : TauCeti.Isogeny.Hom W₁.toAffine W₁.toAffine) :
    conjHomOfIsogeny ψ.dual (conjHomOfIsogeny ψ f) = (ψ.degree ^ 2 : ℤ) • f := by
  dsimp [conjHomOfIsogeny]
  rw [TauCeti.Isogeny.dual_dual]
  calc (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual).comp
        (((TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
          (f.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual))).comp
          (TauCeti.Isogeny.Hom.ofIsogeny ψ))
      = ((TauCeti.Isogeny.Hom.ofIsogeny ψ.dual).comp (TauCeti.Isogeny.Hom.ofIsogeny ψ)).comp
          (f.comp ((TauCeti.Isogeny.Hom.ofIsogeny ψ.dual).comp
            (TauCeti.Isogeny.Hom.ofIsogeny ψ))) := by
        simp only [TauCeti.Isogeny.Hom.comp_assoc]
    _ = (ψ.degree • TauCeti.Isogeny.Hom.id W₁.toAffine).comp
          (f.comp (ψ.degree • TauCeti.Isogeny.Hom.id W₁.toAffine)) := by
        rw [TauCeti.Isogeny.ofIsogeny_dual_comp_ofIsogeny]
    _ = (ψ.degree ^ 2 : ℤ) • f := by
        rw [TauCeti.Isogeny.Hom.comp_nsmul, TauCeti.Isogeny.Hom.comp_id,
          TauCeti.Isogeny.Hom.nsmul_comp, TauCeti.Isogeny.Hom.comp_nsmul,
          TauCeti.Isogeny.Hom.id_comp, smul_smul, ← sq, ← Nat.cast_pow, natCast_zsmul]

private def endAlgHomOfIsogeny {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    endAlg W₁ →ₐ[ℚ] endAlg W₂ :=
  let L : endAlg W₁ →ₗ[ℚ] (endAlg W₂) :=
    (ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ)
  have hdeg_ne : (ψ.degree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ψ.degree_pos.ne'
  { toFun := L
    map_one' := by
      change (ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ) ((1 : ℚ) ⊗ₜ[ℤ] 1) =
        (1 : ℚ) ⊗ₜ[ℤ] 1
      rw [LinearMap.baseChange_tmul, conjHomOfIsogeny_one, TensorProduct.tmul_smul,
        ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, inv_mul_cancel₀ hdeg_ne, one_smul]
    map_mul' := fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => simp [add_mul, hx₁, hx₂]
      | tmul q₁ f₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => simp [mul_add, hy₁, hy₂]
        | tmul q₂ f₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          change (ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ)
              ((q₁ * q₂) ⊗ₜ[ℤ] (f₁ * f₂)) =
            ((ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ) (q₁ ⊗ₜ[ℤ] f₁)) *
              ((ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ) (q₂ ⊗ₜ[ℤ] f₂))
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, conjHomOfIsogeny_mul,
            TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
            mul_assoc, inv_mul_cancel₀ hdeg_ne, mul_one]
    map_zero' := L.map_zero
    map_add' := L.map_add
    commutes' := fun q ↦ by
      change L (algebraMap ℚ (endAlg W₁) q) = algebraMap ℚ (endAlg W₂) q
      rw [Algebra.algebraMap_eq_smul_one, map_smul, show L 1 = (1 : endAlg W₂) by
        change (ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ)
          ((1 : ℚ) ⊗ₜ[ℤ] 1) = (1 : ℚ) ⊗ₜ[ℤ] 1
        rw [LinearMap.baseChange_tmul, conjHomOfIsogeny_one, TensorProduct.tmul_smul,
          ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, inv_mul_cancel₀ hdeg_ne,
          one_smul],
        Algebra.algebraMap_eq_smul_one] }

/-- An isogeny `ψ : W₁ → W₂` between elliptic curves over `K` induces a `ℚ`-algebra isomorphism
`W₁.endAlg ≃ₐ[ℚ] W₂.endAlg` via `1 ⊗ₜ f ↦ ψ.degree⁻¹ • (1 ⊗ₜ (ψ ∘ f ∘ ψ̂))`. -/
def endAlgEquivOfIsogeny {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    endAlg W₁ ≃ₐ[ℚ] endAlg W₂ :=
  AlgEquiv.ofAlgHom (endAlgHomOfIsogeny ψ) (endAlgHomOfIsogeny ψ.dual)
    (AlgHom.ext fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx₁ hx₂
        change endAlgHomOfIsogeny ψ (endAlgHomOfIsogeny ψ.dual (x₁ + x₂)) = x₁ + x₂
        rw [map_add, map_add, hx₁, hx₂]
      | tmul q f =>
        have hdeg_ne : (ψ.degree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ψ.degree_pos.ne'
        change (ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ)
            ((ψ.dual.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ.dual)
              (q ⊗ₜ[ℤ] f)) = q ⊗ₜ[ℤ] f
        rw [LinearMap.baseChange_tmul, map_smul, LinearMap.baseChange_tmul,
          TauCeti.Isogeny.degree_dual, show conjHomOfIsogeny ψ (conjHomOfIsogeny ψ.dual f) =
            (ψ.degree ^ 2 : ℤ) • f by
              have h := conjHomOfIsogeny_dual_comp ψ.dual f
              rwa [TauCeti.Isogeny.dual_dual, TauCeti.Isogeny.degree_dual] at h,
          TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
        push_cast
        rw [show (ψ.degree : ℚ)⁻¹ * (ψ.degree : ℚ)⁻¹ * (ψ.degree : ℚ) ^ 2 = 1 by field_simp,
          one_smul])
    (AlgHom.ext fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx₁ hx₂
        change endAlgHomOfIsogeny ψ.dual (endAlgHomOfIsogeny ψ (x₁ + x₂)) = x₁ + x₂
        rw [map_add, map_add, hx₁, hx₂]
      | tmul q f =>
        have hdeg_ne : (ψ.degree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ψ.degree_pos.ne'
        change (ψ.dual.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ.dual)
            ((ψ.degree : ℚ)⁻¹ • LinearMap.baseChange ℚ (conjHomOfIsogeny ψ)
              (q ⊗ₜ[ℤ] f)) = q ⊗ₜ[ℤ] f
        rw [LinearMap.baseChange_tmul, map_smul, LinearMap.baseChange_tmul,
          TauCeti.Isogeny.degree_dual, conjHomOfIsogeny_dual_comp,
          TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
        push_cast
        rw [show (ψ.degree : ℚ)⁻¹ * (ψ.degree : ℚ)⁻¹ * (ψ.degree : ℚ) ^ 2 = 1 by field_simp,
          one_smul])

@[simp]
theorem endAlgEquivOfIsogeny_tmul {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine)
    (q : ℚ) (f : TauCeti.Isogeny.Hom W₁.toAffine W₁.toAffine) :
    endAlgEquivOfIsogeny ψ (q ⊗ₜ[ℤ] f) =
      (ψ.degree : ℚ)⁻¹ • (q ⊗ₜ[ℤ]
        ((TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
          (f.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)))) := by
  rfl

theorem endAlgEquivOfIsogeny_symm {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : TauCeti.Isogeny W₁.toAffine W₂.toAffine) :
    (endAlgEquivOfIsogeny ψ).symm = endAlgEquivOfIsogeny ψ.dual := by
  ext x
  rfl

/-- Supersingularity is preserved under Vélu quotient isogenies. -/
theorem isSupersingular_veluCurve {K : Type u} [Field K] [DecidableEq K] {p : ℕ}
    (E : WeierstrassCurve K) [E.IsElliptic] [ExpChar K p]
    (Φ : AddSubgroup (E.toAffine⁄K).toAffine.Point) [Finite Φ] :
    (Affine.veluCurve E.toAffine Φ).IsSupersingular p ↔ E.IsSupersingular p :=
  (TauCeti.Isogeny.isSupersingular_iff (Affine.veluIsogeny E.toAffine Φ) p).symm

end IsogenyTransport

/-! ### Section 2: Supersingular curve existence over algebraically closed fields -/

section CurveExistence

/-- Over any algebraically closed field `Ω` of prime characteristic `p`, there exists at least one
supersingular elliptic curve `E / Ω`. -/
theorem exists_isSupersingular_curve (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : ℕ)
    [Fact p.Prime] [CharP Ω p] :
    ∃ (E : WeierstrassCurve Ω) (_ : E.IsElliptic), E.IsSupersingular p := by
  by_cases hp2 : p = 2
  · subst hp2
    let _ : (deuringNormalForm (0 : Ω)).IsElliptic := isElliptic_deuringNormalForm_zero_of_char_two
    exact ⟨deuringNormalForm (0 : Ω), inferInstance,
      isSupersingular_iff_j_eq_zero_of_char_two.mpr j_deuringNormalForm_zero_of_char_two⟩
  · obtain ⟨l, hell, -, -, hss⟩ :=
      AlgebraicGeometry.SupersingularK3.exists_supersingular_freyCurve (k := Ω) p hp2
    exact ⟨freyCurve (1 : Ω) (-l), hell, hss⟩

end CurveExistence

/-! ### Section 3: Order transport, index finiteness, and Vélu descent -/

section VeluDescent

private lemma isOrder_map_algEquiv {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) {O : Subalgebra ℤ A} (hO : TauCeti.IntegralOrder.IsOrder ℚ O) :
    TauCeti.IntegralOrder.IsOrder ℚ (O.map (e.toAlgHom.restrictScalars ℤ)) := by
  rw [TauCeti.IntegralOrder.isOrder_iff] at hO ⊢
  obtain ⟨hfin, hspan⟩ := hO
  let eZ : O ≃ₗ[ℤ] O.map (e.toAlgHom.restrictScalars ℤ) :=
    { toFun := fun x ↦ ⟨e x.1, Subalgebra.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.mp y.2
        change e x = y.1 at hxy
        rwa [← hxy, e.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun n x ↦ Subtype.ext (by
        change e (n • x.1) = n • e x.1
        rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, map_smul]) }
  refine ⟨Module.Finite.equiv eZ, ?_⟩
  have him : ((O.map (e.toAlgHom.restrictScalars ℤ) : Subalgebra ℤ B) : Set B) =
      e '' (O : Set A) := by
    ext y
    simp
  rw [him, show (e '' (O : Set A)) = (e.toLinearEquiv.toLinearMap '' (O : Set A)) from rfl,
    ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
  exact e.surjective

private lemma isMaximalOrder_map_algEquiv {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] (e : A ≃ₐ[ℚ] B) {O : Subalgebra ℤ A}
    (hO : TauCeti.IntegralOrder.IsMaximalOrder ℚ O) :
    TauCeti.IntegralOrder.IsMaximalOrder ℚ (O.map (e.toAlgHom.restrictScalars ℤ)) := by
  rw [TauCeti.IntegralOrder.isMaximalOrder_iff_maximal] at hO ⊢
  refine ⟨isOrder_map_algEquiv e hO.1, fun Γ' hΓ' hle ↦ ?_⟩
  let Γ := Γ'.map (e.symm.toAlgHom.restrictScalars ℤ)
  have hO_le : O ≤ Γ := fun x hx ↦ by
    have hx' : e x ∈ Γ' := hle (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)
    exact Subalgebra.mem_map.mpr ⟨e x, hx', e.symm_apply_apply x⟩
  have hΓ_le : Γ ≤ O := hO.2 (isOrder_map_algEquiv e.symm hΓ') hO_le
  intro y hy
  have hy' : e.symm y ∈ O := hΓ_le (Subalgebra.mem_map.mpr ⟨y, hy, rfl⟩)
  exact Subalgebra.mem_map.mpr ⟨e.symm y, hy', e.apply_symm_apply y⟩

private lemma reducedTrace_and_reducedNorm_mem_int_of_isIntegral {A : Type*} [Ring A] [Algebra ℚ A]
    [Algebra.IsCentral ℚ A] [IsSimpleRing A] [FiniteDimensional ℚ A]
    (hdeg : TauCeti.Algebra.deg ℚ A = 2) {z : A} (hz : _root_.IsIntegral ℤ z) :
    TauCeti.Algebra.reducedTrace ℚ A z ∈ (algebraMap ℤ ℚ).range ∧
      TauCeti.Algebra.reducedNorm ℚ A z ∈ (algebraMap ℤ ℚ).range := by
  by_cases hscalar : z ∈ Set.range (algebraMap ℚ A)
  · obtain ⟨q, rfl⟩ := hscalar
    have hq_int : _root_.IsIntegral ℤ q :=
      (isIntegral_algHom_iff ((Algebra.ofId ℚ A).restrictScalars ℤ)
        (RingHom.injective (algebraMap ℚ A))).mp (by simpa using hz)
    obtain ⟨k, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    rw [TauCeti.Algebra.reducedTrace_algebraMap, TauCeti.Algebra.reducedNorm_algebraMap, hdeg]
    exact ⟨⟨2 * k, by simp [nsmul_eq_mul]⟩, ⟨k ^ 2, by simp⟩⟩
  · have hq_int : _root_.IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
    have hdvd : minpoly ℚ z ∣ TauCeti.Algebra.reducedCharpoly ℚ z :=
      TauCeti.Algebra.minpoly_dvd_reducedCharpoly ℚ z
    have hnat : (TauCeti.Algebra.reducedCharpoly ℚ z).natDegree = 2 := by
      rw [TauCeti.Algebra.natDegree_reducedCharpoly, hdeg]
    have hdeg_le : (minpoly ℚ z).natDegree ≤ 2 := by
      rw [← hnat]
      exact Polynomial.natDegree_le_of_dvd hdvd (TauCeti.Algebra.monic_reducedCharpoly ℚ z).ne_zero
    have hdeg_pos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hq_int
    have hdeg_ne1 : (minpoly ℚ z).natDegree ≠ 1 := fun h1 ↦ by
      have heq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      rw [show (minpoly ℚ z).coeff 1 = 1 from h1 ▸ (minpoly.monic hq_int).leadingCoeff,
        map_one, one_mul] at heq
      have h0 : Polynomial.aeval z (minpoly ℚ z) = 0 := minpoly.aeval ℚ z
      rw [heq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg,
        ← map_neg] at h0
      exact hscalar ⟨_, h0.symm⟩
    have hdeg2 : (minpoly ℚ z).natDegree = 2 := by omega
    have hmin_eq : minpoly ℚ z = TauCeti.Algebra.reducedCharpoly ℚ z :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hq_int)
        (TauCeti.Algebra.monic_reducedCharpoly ℚ z) hdvd (by rw [hnat, hdeg2])).symm
    obtain ⟨f, hf_monic, hfz⟩ := hz
    have hdvd_f : minpoly ℚ z ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ z (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq ℤ ℚ A]; exact hfz)
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := ℤ) ℚ hf_monic hdvd_f
    rw [(minpoly.monic hq_int).leadingCoeff, map_one, mul_one] at hg
    have hred : g.map (algebraMap ℤ ℚ) = TauCeti.Algebra.reducedCharpoly ℚ z := hg.trans hmin_eq
    have htr : TauCeti.Algebra.reducedTrace ℚ A z = (-(g.coeff 1) : ℤ) := by
      have h1 : (1 : ℕ) = TauCeti.Algebra.deg ℚ A - 1 := by omega
      rw [← neg_neg (TauCeti.Algebra.reducedTrace ℚ A z),
        ← TauCeti.Algebra.coeff_reducedCharpoly_deg_sub_one, ← h1, ← hred,
        Polynomial.coeff_map, Int.cast_neg]
      rfl
    have hnm : TauCeti.Algebra.reducedNorm ℚ A z = (g.coeff 0 : ℤ) := by
      have h0 := TauCeti.Algebra.coeff_reducedCharpoly_zero ℚ z
      rw [hdeg, neg_one_sq, one_mul, ← hred, Polynomial.coeff_map] at h0
      exact h0.symm
    exact ⟨⟨-(g.coeff 1), htr.symm⟩, ⟨g.coeff 0, hnm.symm⟩⟩

private def endOrderSubgroup {K : Type u} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]
    (Λ : Subalgebra ℤ (endAlg E)) : AddSubgroup Λ :=
  ((Subalgebra.toSubmodule (endOrder E)).comap Λ.toSubmodule.subtype).toAddSubgroup

private abbrev endOrderQuot {K : Type u} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]
    (Λ : Subalgebra ℤ (endAlg E)) : Type u :=
  Λ ⧸ endOrderSubgroup E Λ

private noncomputable def endOrderIndex {K : Type u} [Field K] (E : WeierstrassCurve K)
    [E.IsElliptic] (Λ : Subalgebra ℤ (endAlg E)) : ℕ :=
  Nat.card (endOrderQuot E Λ)

private lemma finite_endOrderQuot {K : Type u} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]
    {Λ : Subalgebra ℤ (endAlg E)} (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ) :
    Finite (endOrderQuot E Λ) := by
  classical
  have hfin : Module.Finite ℤ Λ := hΛ.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := Λ)
  have hex : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧ (N : ℚ) • (x : endAlg E) ∈ endOrder E := fun x ↦ by
    obtain ⟨N, φ, hN, hNφ⟩ := exists_nat_pos_nsmul_eq_tmul E (x : endAlg E)
    exact ⟨N, hN, (mem_endOrder_iff E _).mpr ⟨φ, hNφ.symm⟩⟩
  choose N hN_pos hN_mem using hex
  let M : ℕ := ∏ x ∈ s, N x
  have hM_pos : 0 < M := Finset.prod_pos fun x _ ↦ hN_pos x
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hM_mem : ∀ x ∈ s, M • (x : endAlg E) ∈ endOrder E := fun x hx ↦ by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem N hx
    have hdiv : M • (x : endAlg E) = (k : ℤ) • ((N x : ℚ) • (x : endAlg E)) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ M, show M = N x * k from hk, Nat.cast_mul, mul_comm,
        ← smul_smul, ← Int.cast_natCast k, Int.cast_smul_eq_zsmul]
    rw [hdiv]
    exact (endOrder E).zsmul_mem (hN_mem x) (k : ℤ)
  let f : (s → ZMod M) → endOrderQuot E Λ :=
    fun c ↦ QuotientAddGroup.mk (∑ x : s, (c x).val • x.1)
  refine Finite.of_surjective f fun q ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hy_span : y ∈ Submodule.span ℤ (s : Set Λ) := hs ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at hy_span
  obtain ⟨g, -, hg⟩ := hy_span
  refine ⟨fun x ↦ (g x.1 : ZMod M), ?_⟩
  change QuotientAddGroup.mk (∑ x : s, ((g x.1 : ZMod M).val) • x.1) = QuotientAddGroup.mk y
  rw [QuotientAddGroup.eq]
  let ι : Λ →ₗ[ℤ] (endAlg E) := Λ.toSubmodule.subtype
  have hmem : ι (-(∑ x : s, ((g x.1 : ZMod M).val) • x.1) + y) ∈ endOrder E := by
    rw [map_add, map_neg, map_sum, ← hg, ← Finset.sum_coe_sort s (fun a ↦ g a • a), map_sum]
    simp only [map_nsmul, map_zsmul]
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine (endOrder E).toSubmodule.toAddSubgroup.sum_mem fun x _ ↦ ?_
    have hdvd : (M : ℤ) ∣ g x.1 - ((g x.1 : ZMod M).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    obtain ⟨q₀, hq₀⟩ := hdvd
    have hterm : (g x.1 : ℤ) • ι x.1 - ((g x.1 : ZMod M).val) • ι x.1 =
        q₀ • (M • ι x.1) := by
      rw [← natCast_zsmul (ι x.1) ((g x.1 : ZMod M).val), ← sub_smul, hq₀, mul_comm, mul_smul,
        natCast_zsmul]
    rw [hterm]
    exact (endOrder E).zsmul_mem (hM_mem x.1 x.2) q₀
  exact hmem

private lemma reducedCharpoly_quadratic_hom {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ}
    [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic] (hE : E.IsSupersingular p)
    {ℓ : ℕ} {z : endAlg E} (hz_int : _root_.IsIntegral ℤ z)
    {φ : TauCeti.Isogeny.Hom E.toAffine E.toAffine} (hφ : (ℓ : ℚ) • z = (1 : ℚ) ⊗ₜ[ℤ] φ) :
    ∃ t₀ n₀ : ℤ, φ * φ = (ℓ * t₀ : ℤ) • φ - (ℓ ^ 2 * n₀ : ℤ) • 1 := by
  let _ := endAlg_isCentral_of_isSupersingular E hE
  let _ := endAlg_isSimpleRing_of_isSupersingular E hE
  let _ := endAlg_finiteDimensional_of_isElliptic E
  have hdeg := endAlg_deg_eq_two_of_isSupersingular E hE
  obtain ⟨⟨t₀, ht₀⟩, ⟨n₀, hn₀⟩⟩ :=
    reducedTrace_and_reducedNorm_mem_int_of_isIntegral hdeg hz_int
  refine ⟨t₀, n₀, ?_⟩
  have hmul := TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree φ
  have htr_q : ((QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
      (h.degree : ℤ)) φ 1 : ℤ) : ℚ) = ((ℓ * t₀ : ℤ) : ℚ) := by
    calc ((QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
          (h.degree : ℤ)) φ 1 : ℤ) : ℚ)
        = QuadraticMap.polar
            (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦ ((h.degree : ℤ) : ℚ)) φ 1 :=
          (QuadraticMap.polar_comp
            (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦ (h.degree : ℤ))
            (Int.castRingHom ℚ).toAddMonoidHom φ 1).symm
      _ = TauCeti.Algebra.reducedTrace ℚ (endAlg E) ((1 : ℚ) ⊗ₜ[ℤ] φ) :=
          (endAlg_reducedTrace_tmul_eq_polar E hdeg φ).symm
      _ = TauCeti.Algebra.reducedTrace ℚ (endAlg E) ((ℓ : ℚ) • z) := by rw [hφ]
      _ = (ℓ : ℚ) * TauCeti.Algebra.reducedTrace ℚ (endAlg E) z := by
          rw [map_smul, smul_eq_mul]
      _ = ((ℓ * t₀ : ℤ) : ℚ) := by rw [← ht₀]; simp
  have hnm_q : ((φ.degree : ℤ) : ℚ) = ((ℓ ^ 2 * n₀ : ℤ) : ℚ) := by
    calc ((φ.degree : ℤ) : ℚ)
        = TauCeti.Algebra.reducedNorm ℚ (endAlg E) ((1 : ℚ) ⊗ₜ[ℤ] φ) :=
          (endAlg_reducedNorm_tmul_eq_degree E hdeg φ).symm
      _ = TauCeti.Algebra.reducedNorm ℚ (endAlg E) ((ℓ : ℚ) • z) := by rw [hφ]
      _ = (ℓ : ℚ) ^ 2 * TauCeti.Algebra.reducedNorm ℚ (endAlg E) z := by
          rw [TauCeti.Algebra.reducedNorm_smul, hdeg]
      _ = ((ℓ ^ 2 * n₀ : ℤ) : ℚ) := by rw [← hn₀]; simp [sq]
  have htr : QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
      (h.degree : ℤ)) φ 1 = ℓ * t₀ := Int.cast_injective htr_q
  have hnm : (φ.degree : ℤ) = ℓ ^ 2 * n₀ := Int.cast_injective hnm_q
  rwa [htr, hnm] at hmul

private lemma cyclic_subgroup_of_prime_order {Ω : Type u} [Field Ω] [DecidableEq Ω]
    {E : WeierstrassCurve Ω} {ℓ : ℕ} [Fact ℓ.Prime]
    (Q : AddSubgroup.torsionBy E.toAffine.Point (ℓ : ℤ)) (hQ : Q ≠ 0) :
    let L₀ : AddSubgroup E.toAffine.Point := AddSubgroup.zmultiples (Q : E.toAffine.Point)
    Finite L₀ ∧ Nat.card L₀ = ℓ ∧
      ∀ R : AddSubgroup.torsionBy E.toAffine.Point (ℓ : ℤ),
        (R : E.toAffine.Point) ∈ L₀ ↔ R ∈ Submodule.span (ZMod ℓ) {Q} := by
  classical
  let L₀ : AddSubgroup E.toAffine.Point := AddSubgroup.zmultiples (Q : E.toAffine.Point)
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hQ_pt : (Q : E.toAffine.Point) ≠ 0 := fun h ↦ hQ (Subtype.ext h)
  have hℓQ_pt : ℓ • (Q : E.toAffine.Point) = 0 :=
    (natCast_zsmul (Q : E.toAffine.Point) ℓ).symm ▸ Q.2
  have hord : addOrderOf (Q : E.toAffine.Point) = ℓ := by
    have hdvd : addOrderOf (Q : E.toAffine.Point) ∣ ℓ :=
      addOrderOf_dvd_of_nsmul_eq_zero hℓQ_pt
    rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hdvd with h1 | heq
    · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero (x := (Q : E.toAffine.Point)))
        hQ_pt
    · exact heq
  let f : Fin ℓ → L₀ := fun i ↦
    ⟨i.1 • (Q : E.toAffine.Point),
      AddSubgroup.mem_zmultiples_iff.mpr ⟨(i.1 : ℤ), natCast_zsmul _ _⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun x ↦ ?_⟩
    · wlog hle : i.1 ≤ j.1 generalizing i j
      · exact (this j i hij.symm (le_of_not_ge hle)).symm
      have hij' : i.1 • (Q : E.toAffine.Point) = j.1 • (Q : E.toAffine.Point) :=
        congrArg Subtype.val hij
      have hdiff : (j.1 - i.1) • (Q : E.toAffine.Point) = 0 := by
        apply add_right_cancel (b := i.1 • (Q : E.toAffine.Point))
        rw [← add_nsmul, Nat.sub_add_cancel hle, hij', zero_add]
      have hdvd : ℓ ∣ j.1 - i.1 := by
        conv_lhs => rw [← hord]
        exact addOrderOf_dvd_of_nsmul_eq_zero hdiff
      have hsub : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact Fin.ext (by omega)
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.2
      let r : ℕ := (k % (ℓ : ℤ)).toNat
      have hr_lt : r < ℓ := by
        have hnn : 0 ≤ k % (ℓ : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hℓ_pos.ne')
        have hlt : k % (ℓ : ℤ) < (ℓ : ℤ) :=
          Int.emod_lt_of_pos k (Int.natCast_pos.mpr hℓ_pos)
        omega
      refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
      change r • (Q : E.toAffine.Point) = (x : E.toAffine.Point)
      have hr_int : (r : ℤ) = k % (ℓ : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hℓ_pos.ne'))
      have hk_split : k = (k / (ℓ : ℤ)) * (ℓ : ℤ) + (r : ℤ) := by
        rw [hr_int, mul_comm, Int.mul_ediv_add_emod]
      rw [← hk, hk_split, add_zsmul, mul_zsmul, natCast_zsmul (Q : E.toAffine.Point) ℓ, hℓQ_pt,
        zsmul_zero, zero_add, natCast_zsmul]
  let eFin : Fin ℓ ≃ L₀ := Equiv.ofBijective f hf_bij
  refine ⟨Finite.of_equiv (Fin ℓ) eFin, (Nat.card_congr eFin).symm.trans (Nat.card_fin ℓ),
    fun R ↦ ?_⟩
  constructor
  · intro hR
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hR
    refine Submodule.mem_span_singleton.mpr ⟨(k : ZMod ℓ), Subtype.ext ?_⟩
    rw [← hk, Int.cast_smul_eq_zsmul (ZMod ℓ) k Q]
    rfl
  · intro hR
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hR
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    have hc_pt : ((c • Q : AddSubgroup.torsionBy E.toAffine.Point (ℓ : ℤ)) : E.toAffine.Point) =
        (R : E.toAffine.Point) := congrArg Subtype.val hc
    conv_rhs => rw [← hc_pt, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod ℓ)]
    rw [AddSubgroupClass.coe_nsmul, natCast_zsmul]

private lemma velu_step_strict_sub {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic] (hE : E.IsSupersingular p)
    (Λ : Subalgebra ℤ (endAlg E)) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (hnot : ¬ Λ ≤ endOrder E) :
    ∃ (E' : WeierstrassCurve Ω) (_ : E'.IsElliptic)
      (ψ : TauCeti.Isogeny E.toAffine E'.toAffine),
      E'.IsSupersingular p ∧
      endOrderIndex E' (Λ.map ((endAlgEquivOfIsogeny ψ).toAlgHom.restrictScalars ℤ)) <
        endOrderIndex E Λ := by
  classical
  obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := Set.not_subset.mp hnot
  have hex : ∃ N : ℕ, 0 < N ∧ (N : ℚ) • z₀ ∈ endOrder E := by
    obtain ⟨N, φ, hN, hNφ⟩ := exists_nat_pos_nsmul_eq_tmul E z₀
    exact ⟨N, hN, (mem_endOrder_iff E _).mpr ⟨φ, hNφ.symm⟩⟩
  let N := Nat.find hex
  obtain ⟨hN_pos, hN_mem⟩ := Nat.find_spec hex
  have hN_ne1 : N ≠ 1 := fun h1 ↦ hz₀_not (by
    change (N : ℚ) • z₀ ∈ endOrder E at hN_mem; rwa [h1, Nat.cast_one, one_smul] at hN_mem)
  let ℓ := N.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime hN_ne1
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hℓ_dvd : ℓ ∣ N := Nat.minFac_dvd N
  let m := N / ℓ
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN_pos hℓ_dvd) hℓ_prime.pos
  have hm_lt : m < N := Nat.div_lt_self hN_pos hℓ_prime.one_lt
  have hℓm : ℓ * m = N := Nat.mul_div_cancel' hℓ_dvd
  let z : endAlg E := (m : ℤ) • z₀
  have hz_mem : z ∈ Λ := Λ.zsmul_mem hz₀_mem (m : ℤ)
  have hz_not : z ∉ endOrder E := fun hzE ↦ by
    have hm_mem : (m : ℚ) • z₀ ∈ endOrder E := by
      rwa [show (m : ℚ) • z₀ = z from by
        dsimp [z]; rw [natCast_zsmul z₀ m, ← Nat.cast_smul_eq_nsmul ℚ m z₀]]
    exact Nat.find_min hex hm_lt ⟨hm_pos, hm_mem⟩
  have hℓz_eq : (ℓ : ℚ) • z = (N : ℚ) • z₀ := by
    dsimp [z]
    rw [natCast_zsmul z₀ m, ← Nat.cast_smul_eq_nsmul ℚ m z₀, smul_smul, ← Nat.cast_mul, hℓm]
  obtain ⟨φ, hφ⟩ := (mem_endOrder_iff E ((ℓ : ℚ) • z)).mp (hℓz_eq ▸ hN_mem)
  have hℓq_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
  have hz_ne0 : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ (endOrder E).zero_mem)
  have hφ_ne0 : φ ≠ 0 := fun h0 ↦ hz_ne0 <| smul_right_injective (endAlg E) hℓq_ne <| by
    dsimp only; rw [← hφ, h0, TensorProduct.tmul_zero, smul_zero]
  have hℓp : ℓ ≠ p := fun heq ↦ by
    subst heq
    let _ := endAlg_isCentral_of_isSupersingular E hE
    let _ := endAlg_isSimpleRing_of_isSupersingular E hE
    let _ := endAlg_finiteDimensional_of_isElliptic E
    have hdeg := endAlg_deg_eq_two_of_isSupersingular E hE
    obtain ⟨n, hn⟩ := (reducedTrace_and_reducedNorm_mem_int_of_isIntegral hdeg
      (hΛ.isIntegral hz_mem)).2
    have hnorm_eq : (ℓ : ℚ) ^ 2 * (n : ℚ) = (φ.degree : ℚ) := by
      calc (ℓ : ℚ) ^ 2 * (n : ℚ)
          = (ℓ : ℚ) ^ 2 * TauCeti.Algebra.reducedNorm ℚ (endAlg E) z := by rw [← hn]; rfl
        _ = TauCeti.Algebra.reducedNorm ℚ (endAlg E) ((ℓ : ℚ) • z) := by
            rw [TauCeti.Algebra.reducedNorm_smul, hdeg]
        _ = (φ.degree : ℚ) := by rw [← hφ, endAlg_reducedNorm_tmul_eq_degree E hdeg φ]
    have hnorm_int : (ℓ : ℤ) ^ 2 * n = (φ.degree : ℤ) := by exact_mod_cast hnorm_eq
    have hn_nonneg : 0 ≤ n := by
      have h0 : (0 : ℚ) ≤ (ℓ : ℚ) ^ 2 * (n : ℚ) := hnorm_eq ▸ Nat.cast_nonneg _
      exact_mod_cast nonneg_of_mul_nonneg_right h0 (pow_pos (Nat.cast_pos.mpr hℓ_prime.pos) 2)
    lift n to ℕ using hn_nonneg
    obtain ⟨φ₀, rfl⟩ := exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq E hE hφ_ne0
      ⟨n, by exact_mod_cast hnorm_int.symm⟩
    apply hz_not
    exact (mem_endOrder_iff E z).mpr ⟨φ₀, smul_right_injective (endAlg E) hℓq_ne (by
      change (ℓ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] φ₀) = (ℓ : ℚ) • z
      rw [← hφ, ← Int.cast_natCast ℓ, Int.cast_smul_eq_zsmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul])⟩
  have hℓ : (ℓ : Ω) ≠ 0 := fun h0 ↦ hℓp
    ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((CharP.cast_eq_zero_iff Ω p ℓ).mp h0)).symm
  have hφ_tor_ne : φ.torsionLinearMap ℓ ≠ 0 := fun h0 ↦ by
    obtain ⟨φ₀, rfl⟩ := exists_zsmul_eq_of_torsionLinearMap_eq_zero hℓ h0
    apply hz_not
    exact (mem_endOrder_iff E z).mpr ⟨φ₀, smul_right_injective (endAlg E) hℓq_ne (by
      change (ℓ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] φ₀) = (ℓ : ℚ) • z
      rw [← hφ, ← Int.cast_natCast ℓ, Int.cast_smul_eq_zsmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul])⟩
  obtain ⟨t₀, n₀, hφ_quad⟩ := reducedCharpoly_quadratic_hom E hE (hΛ.isIntegral hz_mem) hφ.symm
  have hφ_tor_sq : ∀ P, φ.torsionLinearMap ℓ (φ.torsionLinearMap ℓ P) = 0 := fun P ↦ by
    have hcomp : (φ * φ).torsionLinearMap ℓ = 0 := by
      rw [hφ_quad, TauCeti.Isogeny.Hom.torsionLinearMap_sub,
        TauCeti.Isogeny.Hom.torsionLinearMap_zsmul, TauCeti.Isogeny.Hom.torsionLinearMap_zsmul]
      ext v
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      rw [← Int.cast_smul_eq_zsmul (ZMod ℓ), ← Int.cast_smul_eq_zsmul (ZMod ℓ)]
      simp [Int.cast_mul]
    have hP := congrArg (fun L ↦ L P) hcomp
    rwa [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.torsionLinearMap_comp,
      LinearMap.comp_apply, LinearMap.zero_apply] at hP
  obtain ⟨P₀, hQ_ne⟩ : ∃ P₀, φ.torsionLinearMap ℓ P₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ_tor_ne (LinearMap.ext h)
  let Q := φ.torsionLinearMap ℓ P₀
  have hφQ : φ.torsionLinearMap ℓ Q = 0 := hφ_tor_sq P₀
  let T := AddSubgroup.torsionBy E.toAffine.Point (ℓ : ℤ)
  have hT_basis_span : ∀ v : T, ∃ a c : ZMod ℓ, a • Q + c • P₀ = v := by
    let fLin : (ZMod ℓ × ZMod ℓ) →ₗ[ZMod ℓ] T :=
      { toFun := fun p ↦ p.1 • Q + p.2 • P₀
        map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul,
            smul_eq_mul] }
    have hf_inj : Function.Injective fLin := (injective_iff_map_eq_zero fLin).mpr fun ⟨a, c⟩ h ↦ by
      have h' : a • Q + c • P₀ = 0 := h
      have h1 : φ.torsionLinearMap ℓ (a • Q + c • P₀) = 0 := by rw [h', map_zero]
      rw [map_add, map_smul, map_smul, hφQ, smul_zero, zero_add] at h1
      have hc0 : c = 0 := (smul_eq_zero.mp h1).resolve_right hQ_ne
      rw [hc0, zero_smul, add_zero] at h'
      have ha0 : a = 0 := (smul_eq_zero.mp h').resolve_right hQ_ne
      exact Prod.ext ha0 hc0
    obtain ⟨bT⟩ := E.nonempty_basis_torsionBy ℓ hℓ
    have hfin_dom : Module.finrank (ZMod ℓ) (ZMod ℓ × ZMod ℓ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have hfin_cod : Module.finrank (ZMod ℓ) T = 2 := by
      rw [Module.finrank_eq_card_basis bT, Fintype.card_fin]
    let _ : Module.Finite (ZMod ℓ) T := Module.Finite.of_basis bT
    have hsurj : Function.Surjective fLin := by
      have htop : LinearMap.range fLin = ⊤ := Submodule.eq_top_of_finrank_eq <| by
        rw [LinearMap.finrank_range_of_inj hf_inj, hfin_dom, hfin_cod]
      intro v
      have hv : v ∈ LinearMap.range fLin := htop ▸ Submodule.mem_top
      exact hv
    intro v
    obtain ⟨⟨a, c⟩, hac⟩ := hsurj v
    exact ⟨a, c, hac⟩
  obtain ⟨hL₀_fin, hL₀_card, hL₀_iff⟩ := cyclic_subgroup_of_prime_order Q hQ_ne
  let L₀ : AddSubgroup E.toAffine.Point := AddSubgroup.zmultiples (Q : E.toAffine.Point)
  let eBase := WeierstrassCurve.Affine.Point.equivBaseChangeSelf E.toAffine
  let Φ : AddSubgroup (E.toAffine⁄Ω).toAffine.Point := L₀.map eBase.toAddMonoidHom
  have _ : Finite Φ := by
    let eΦ : L₀ ≃ Φ :=
      { toFun := fun x ↦ ⟨eBase x.1, AddSubgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨eBase.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := AddSubgroup.mem_map.mp y.2
          have : eBase.symm y.1 = x := by rw [← hxy]; exact eBase.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x ↦ Subtype.ext (eBase.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eBase.apply_symm_apply y.1) }
    exact Finite.of_equiv L₀ eΦ
  let E' : WeierstrassCurve Ω := WeierstrassCurve.Affine.veluCurve E.toAffine Φ
  have _ : E'.IsElliptic := WeierstrassCurve.Affine.isElliptic_veluCurve E.toAffine Φ
  let ψ : TauCeti.Isogeny E.toAffine E'.toAffine := WeierstrassCurve.Affine.veluIsogeny E.toAffine Φ
  have hE'_ss : E'.IsSupersingular p := (isSupersingular_veluCurve E Φ).mpr hE
  have hψ_deg : ψ.degree = ℓ := by
    rw [WeierstrassCurve.Affine.degree_veluIsogeny]
    let eΦ : L₀ ≃ Φ :=
      { toFun := fun x ↦ ⟨eBase x.1, AddSubgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨eBase.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := AddSubgroup.mem_map.mp y.2
          have : eBase.symm y.1 = x := by rw [← hxy]; exact eBase.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x ↦ Subtype.ext (eBase.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eBase.apply_symm_apply y.1) }
    exact (Nat.card_congr eΦ).symm.trans hL₀_card
  have hψ_ker : ∀ R : T,
      (TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap (R : E.toAffine.Point) = 0 ↔
        φ.torsionLinearMap ℓ R = 0 := fun R ↦ by
    rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero,
      WeierstrassCurve.Affine.ker_veluIsogeny]
    have hmemΦ : eBase (R : E.toAffine.Point) ∈ Φ ↔ (R : E.toAffine.Point) ∈ L₀ := by
      constructor
      · intro h
        obtain ⟨x, hx, hxeq⟩ := AddSubgroup.mem_map.mp h
        exact (eBase.injective hxeq) ▸ hx
      · intro h
        exact AddSubgroup.mem_map.mpr ⟨(R : E.toAffine.Point), h, rfl⟩
    rw [hmemΦ, hL₀_iff]
    constructor
    · intro hspan
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
      rw [← hc, map_smul, hφQ, smul_zero]
    · intro hR
      obtain ⟨a, c, hac⟩ := hT_basis_span R
      rw [← hac, map_add, map_smul, map_smul, hφQ, smul_zero, zero_add] at hR
      have hc0 : c = 0 := (smul_eq_zero.mp hR).resolve_right hQ_ne
      rw [hc0, zero_smul, add_zero] at hac
      exact Submodule.mem_span_singleton.mpr ⟨a, hac⟩
  have hdual_ker : ∀ R : AddSubgroup.torsionBy E'.toAffine.Point (ℓ : ℤ),
      φ.torsionLinearMap ℓ ((TauCeti.Isogeny.Hom.ofIsogeny ψ.dual).torsionLinearMap ℓ R) = 0 :=
    fun R ↦ by
      rw [← hψ_ker, TauCeti.Isogeny.Hom.torsionLinearMap_apply,
        ← TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.ofIsogeny_comp_ofIsogeny_dual,
        hψ_deg, TauCeti.Isogeny.Hom.nsmul_pointMap, TauCeti.Isogeny.Hom.id_pointMap]
      exact (natCast_zsmul (R : E'.toAffine.Point) ℓ).symm ▸ R.2
  have hφψ_comp : (φ.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)).torsionLinearMap ℓ = 0 := by
    apply LinearMap.ext
    intro R
    rw [TauCeti.Isogeny.Hom.torsionLinearMap_comp, LinearMap.comp_apply, LinearMap.zero_apply]
    exact hdual_ker R
  obtain ⟨γ, hγ⟩ := exists_zsmul_eq_of_torsionLinearMap_eq_zero hℓ hφψ_comp
  have hφγ : φ.comp γ =
      (ℓ * t₀ : ℤ) • γ - (ℓ * n₀ : ℤ) • (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual) := by
    have hcomp_quad : φ.comp (φ.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)) =
        ((ℓ * t₀ : ℤ) • φ - (ℓ ^ 2 * n₀ : ℤ) • 1).comp
          (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual) := by
      rw [← TauCeti.Isogeny.Hom.comp_assoc, ← TauCeti.Isogeny.Hom.mul_def, hφ_quad]
    rw [TauCeti.Isogeny.Hom.sub_comp, TauCeti.Isogeny.Hom.zsmul_comp,
      TauCeti.Isogeny.Hom.zsmul_comp, TauCeti.Isogeny.Hom.one_def,
      TauCeti.Isogeny.Hom.id_comp, hγ, TauCeti.Isogeny.Hom.comp_zsmul] at hcomp_quad
    have hrhs : (ℓ * t₀ : ℤ) • ((ℓ : ℤ) • γ) - (ℓ ^ 2 * n₀ : ℤ) •
        (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual) =
        (ℓ : ℤ) • ((ℓ * t₀ : ℤ) • γ - (ℓ * n₀ : ℤ) • (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)) := by
      rw [smul_sub, smul_smul, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [hrhs] at hcomp_quad
    let _ := isTorsionFree_hom_of_isElliptic E'.toAffine E.toAffine
    exact smul_right_injective _ (Int.natCast_ne_zero.mpr hℓ_prime.ne_zero) hcomp_quad
  have hψγ_tor : ((TauCeti.Isogeny.Hom.ofIsogeny ψ).comp γ).torsionLinearMap ℓ = 0 := by
    apply LinearMap.ext
    intro R
    have hR0 : (φ.comp γ).torsionLinearMap ℓ R = 0 := by
      rw [hφγ, TauCeti.Isogeny.Hom.torsionLinearMap_sub,
        TauCeti.Isogeny.Hom.torsionLinearMap_zsmul, TauCeti.Isogeny.Hom.torsionLinearMap_zsmul]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply]
      rw [← Int.cast_smul_eq_zsmul (ZMod ℓ), ← Int.cast_smul_eq_zsmul (ZMod ℓ)]
      simp [Int.cast_mul]
    rw [TauCeti.Isogeny.Hom.torsionLinearMap_comp, LinearMap.comp_apply] at hR0
    have hψ_pt : (TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap
        ((γ.torsionLinearMap ℓ R : T) : E.toAffine.Point) = 0 :=
      (hψ_ker (γ.torsionLinearMap ℓ R)).mpr hR0
    apply Subtype.ext
    rw [TauCeti.Isogeny.Hom.torsionLinearMap_apply, TauCeti.Isogeny.Hom.comp_pointMap,
      ← TauCeti.Isogeny.Hom.torsionLinearMap_apply]
    exact hψ_pt
  obtain ⟨δ, hδ⟩ := exists_zsmul_eq_of_torsionLinearMap_eq_zero hℓ hψγ_tor
  have hz_image : endAlgEquivOfIsogeny ψ z ∈ endOrder E' := by
    have hδ_eq : (ℓ ^ 2 : ℤ) • δ =
        (TauCeti.Isogeny.Hom.ofIsogeny ψ).comp (φ.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)) := by
      calc (ℓ ^ 2 : ℤ) • δ = (ℓ : ℤ) • ((ℓ : ℤ) • δ) := by rw [smul_smul]; congr 1; ring
        _ = (ℓ : ℤ) • ((TauCeti.Isogeny.Hom.ofIsogeny ψ).comp γ) := by rw [hδ]
        _ = (TauCeti.Isogeny.Hom.ofIsogeny ψ).comp ((ℓ : ℤ) • γ) :=
            (TauCeti.Isogeny.Hom.comp_zsmul _ _ _).symm
        _ = (TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
              (φ.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual)) := by
            rw [hγ]
    refine (mem_endOrder_iff E' (endAlgEquivOfIsogeny ψ z)).mpr ⟨δ, ?_⟩
    refine smul_right_injective (endAlg E') hℓq_ne (Eq.symm ?_)
    change (ℓ : ℚ) • endAlgEquivOfIsogeny ψ z = (ℓ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] δ)
    rw [← map_smul, ← hφ, endAlgEquivOfIsogeny_tmul, hψ_deg, ← hδ_eq,
      TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    push_cast
    rw [show (ℓ : ℚ)⁻¹ * (ℓ : ℚ) ^ 2 = (ℓ : ℚ) by field_simp]
  have hinter : ∀ x ∈ Λ, x ∈ endOrder E → endAlgEquivOfIsogeny ψ x ∈ endOrder E' := by
    intro x hxΛ hxE
    obtain ⟨α, rfl⟩ := (mem_endOrder_iff E x).mp hxE
    have hzx_ℓ : (ℓ : ℚ) • (z * ((1 : ℚ) ⊗ₜ[ℤ] α)) = (1 : ℚ) ⊗ₜ[ℤ] (φ * α) := by
      rw [← smul_mul_assoc, ← hφ, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    obtain ⟨t₁, n₁, hφα_quad⟩ :=
      reducedCharpoly_quadratic_hom E hE (hΛ.isIntegral (Λ.mul_mem hz_mem hxΛ)) hzx_ℓ
    have hφα_sq : ∀ P, (φ * α).torsionLinearMap ℓ ((φ * α).torsionLinearMap ℓ P) = 0 := fun P ↦ by
      have hcomp : ((φ * α) * (φ * α)).torsionLinearMap ℓ = 0 := by
        rw [hφα_quad, TauCeti.Isogeny.Hom.torsionLinearMap_sub,
          TauCeti.Isogeny.Hom.torsionLinearMap_zsmul, TauCeti.Isogeny.Hom.torsionLinearMap_zsmul]
        ext v
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply]
        rw [← Int.cast_smul_eq_zsmul (ZMod ℓ), ← Int.cast_smul_eq_zsmul (ZMod ℓ)]
        simp [Int.cast_mul]
      have hP := congrArg (fun L ↦ L P) hcomp
      rwa [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.torsionLinearMap_comp,
        LinearMap.comp_apply, LinearMap.zero_apply] at hP
    obtain ⟨a, c, hac⟩ := hT_basis_span (α.torsionLinearMap ℓ Q)
    have hφαQ : (φ * α).torsionLinearMap ℓ Q = c • Q := by
      rw [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.torsionLinearMap_comp,
        LinearMap.comp_apply, ← hac, map_add, map_smul, map_smul, hφQ, smul_zero, zero_add]
    have hccQ : (c * c) • Q = 0 := by
      have h2 := hφα_sq Q
      rw [hφαQ, map_smul, hφαQ, smul_smul] at h2
      exact h2
    have hc0 : c = 0 := by
      rcases smul_eq_zero.mp hccQ with hcc | hq
      · exact mul_self_eq_zero.mp hcc
      · exact absurd hq hQ_ne
    have hφ_αQ : φ.torsionLinearMap ℓ (α.torsionLinearMap ℓ Q) = 0 := by
      have h1 := hφαQ
      rw [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.torsionLinearMap_comp,
        LinearMap.comp_apply, hc0, zero_smul] at h1
      exact h1
    have hψαψ_tor : ((TauCeti.Isogeny.Hom.ofIsogeny ψ).comp
        (α.comp (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual))).torsionLinearMap ℓ = 0 := by
      apply LinearMap.ext
      intro R
      let R₁ : T := (TauCeti.Isogeny.Hom.ofIsogeny ψ.dual).torsionLinearMap ℓ R
      have hR₁ : φ.torsionLinearMap ℓ R₁ = 0 := hdual_ker R
      obtain ⟨a₁, c₁, ha₁⟩ := hT_basis_span R₁
      have hc₁ : c₁ = 0 := by
        rw [← ha₁, map_add, map_smul, map_smul, hφQ, smul_zero, zero_add] at hR₁
        exact (smul_eq_zero.mp hR₁).resolve_right hQ_ne
      have hR₁_span : a₁ • Q = R₁ := by simpa [hc₁] using ha₁
      have hφ_αR₁ : φ.torsionLinearMap ℓ (α.torsionLinearMap ℓ R₁) = 0 := by
        rw [← hR₁_span, map_smul, map_smul, hφ_αQ, smul_zero]
      have hψ_pt : (TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap
          ((α.torsionLinearMap ℓ R₁ : T) : E.toAffine.Point) = 0 :=
        (hψ_ker (α.torsionLinearMap ℓ R₁)).mpr hφ_αR₁
      apply Subtype.ext
      rw [TauCeti.Isogeny.Hom.torsionLinearMap_apply, TauCeti.Isogeny.Hom.comp_pointMap,
        TauCeti.Isogeny.Hom.comp_pointMap, ← TauCeti.Isogeny.Hom.torsionLinearMap_apply,
        ← TauCeti.Isogeny.Hom.torsionLinearMap_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
      exact hψ_pt
    obtain ⟨α', hα'⟩ := exists_zsmul_eq_of_torsionLinearMap_eq_zero hℓ hψαψ_tor
    refine (mem_endOrder_iff E' (endAlgEquivOfIsogeny ψ ((1 : ℚ) ⊗ₜ[ℤ] α))).mpr ⟨α', ?_⟩
    refine smul_right_injective (endAlg E') hℓq_ne (Eq.symm ?_)
    change (ℓ : ℚ) • endAlgEquivOfIsogeny ψ ((1 : ℚ) ⊗ₜ[ℤ] α) = (ℓ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] α')
    rw [endAlgEquivOfIsogeny_tmul, hψ_deg, hα', TensorProduct.tmul_smul,
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ hℓq_ne, one_smul, Int.cast_natCast]
  let e := endAlgEquivOfIsogeny ψ
  let Λ' := Λ.map (e.toAlgHom.restrictScalars ℤ)
  have hΛ' : TauCeti.IntegralOrder.IsOrder ℚ Λ' := isOrder_map_algEquiv e hΛ
  have _ : Finite (endOrderQuot E Λ) := finite_endOrderQuot E hΛ
  have _ : Finite (endOrderQuot E' Λ') := finite_endOrderQuot E' hΛ'
  let eΛ : Λ →+ Λ' :=
    { toFun := fun x ↦ ⟨e x.1, Subalgebra.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }
  let qMap : endOrderQuot E Λ →+ endOrderQuot E' Λ' :=
    QuotientAddGroup.lift (endOrderSubgroup E Λ)
      ((QuotientAddGroup.mk' (endOrderSubgroup E' Λ')).comp eΛ) fun x hx ↦ by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff]
        exact hinter x.1 x.2 hx
  have hq_surj : Function.Surjective qMap := fun y ↦ by
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp w.2
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, ?_⟩
    change QuotientAddGroup.mk (eΛ ⟨x, hx⟩) = QuotientAddGroup.mk w
    congr 1
    exact Subtype.ext hxe
  have hker_ne : (QuotientAddGroup.mk ⟨z, hz_mem⟩ : endOrderQuot E Λ) ≠ 0 := by
    rw [ne_eq, QuotientAddGroup.eq_zero_iff]
    exact hz_not
  have hker_mem : (QuotientAddGroup.mk ⟨z, hz_mem⟩ : endOrderQuot E Λ) ∈ qMap.ker := by
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (eΛ ⟨z, hz_mem⟩) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact hz_image
  have hcard_mul : Nat.card (endOrderQuot E Λ) =
      Nat.card (endOrderQuot E' Λ') * Nat.card qMap.ker := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup qMap.ker
    have h2 : Nat.card (endOrderQuot E Λ ⧸ qMap.ker) = Nat.card (endOrderQuot E' Λ') :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective qMap hq_surj).toEquiv
    rw [h1, h2]
  have hker_gt : 1 < Nat.card qMap.ker := by
    let _ := Fintype.ofFinite qMap.ker
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨0, ⟨_, hker_mem⟩, fun h ↦ hker_ne (congrArg Subtype.val h).symm⟩
  have hcod_pos : 0 < Nat.card (endOrderQuot E' Λ') := Nat.card_pos
  exact ⟨E', inferInstance, ψ, hE'_ss,
    by rw [endOrderIndex, endOrderIndex, hcard_mul]; exact lt_mul_of_one_lt_right hcod_pos hker_gt⟩

private lemma exists_isSupersingular_endOrder_eq_of_isMaximalOrder {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] :
    ∀ n : ℕ, ∀ (E : WeierstrassCurve Ω) (_ : E.IsElliptic),
      E.IsSupersingular p → ∀ (Λ : Subalgebra ℤ (endAlg E)),
      TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ → endOrderIndex E Λ ≤ n →
      ∃ (E' : WeierstrassCurve Ω) (_ : E'.IsElliptic) (e : endAlg E ≃ₐ[ℚ] endAlg E'),
        E'.IsSupersingular p ∧ Λ.map (e.toAlgHom.restrictScalars ℤ) = endOrder E' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hEll hE Λ hΛ hle
    by_cases hsub : Λ ≤ endOrder E
    · have heq : Λ = endOrder E := by
        have hmax := (TauCeti.IntegralOrder.isMaximalOrder_iff_maximal).mp hΛ
        have hEnd_ord : TauCeti.IntegralOrder.IsOrder ℚ (endOrder E) :=
          (isMaximalOrder_endOrder_of_isSupersingular E hE).isOrder
        exact le_antisymm hsub (hmax.2 hEnd_ord hsub)
      refine ⟨E, hEll, AlgEquiv.refl, hE, ?_⟩
      ext y
      simp [heq]
    · obtain ⟨E₁, hEll₁, ψ, hE₁_ss, hlt⟩ := velu_step_strict_sub E hE Λ hΛ.isOrder hsub
      let e₁ := endAlgEquivOfIsogeny ψ
      let Λ₁ := Λ.map (e₁.toAlgHom.restrictScalars ℤ)
      have hΛ₁ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ₁ := isMaximalOrder_map_algEquiv e₁ hΛ
      have hlt_n : endOrderIndex E₁ Λ₁ < n := lt_of_lt_of_le hlt hle
      obtain ⟨E', hEll', e₂, hE'_ss, heq⟩ :=
        ih (endOrderIndex E₁ Λ₁) hlt_n E₁ hEll₁ hE₁_ss Λ₁ hΛ₁ le_rfl
      refine ⟨E', hEll', e₁.trans e₂, hE'_ss, ?_⟩
      rw [show Λ.map ((e₁.trans e₂).toAlgHom.restrictScalars ℤ) =
          Λ₁.map (e₂.toAlgHom.restrictScalars ℤ) from by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨e₁ x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩, heq]

end VeluDescent

/-! ### Section 4: Deuring's surjectivity theorem and witness -/

section DeuringSurjective

/-- **Deuring's Supersingular Realization Theorem (core theorem-form, standard Lean axioms)**:
over an algebraically closed field `Ω` of prime characteristic `p`, every maximal `ℤ`-order `O`
in any definite quaternion algebra `B` over `ℚ` ramified exclusively at `p` and `∞` is realized via
an isomorphism `e : B ≃ₐ[ℚ] E.endAlg` by a supersingular elliptic curve `E / Ω`. -/
theorem deuring_supersingular_surjective_core
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (B : Type v) [Ring B] [Algebra ℚ B] (hB : IsQuaternionDefiniteAtPrime p B)
    (O : Subalgebra ℤ B) (hO : TauCeti.IntegralOrder.IsMaximalOrder ℚ O) :
    ∃ (E : WeierstrassCurve Ω) (_ : E.IsElliptic) (e : B ≃ₐ[ℚ] endAlg E),
      E.IsSupersingular p ∧
      O.map (e.toAlgHom.restrictScalars ℤ) = endOrder E := by
  obtain ⟨E₀, hEll₀, hE₀_ss⟩ := exists_isSupersingular_curve Ω p
  have hB₀ : IsQuaternionDefiniteAtPrime p (endAlg E₀) :=
    isQuaternionDefiniteAtPrime_endAlg_of_isSupersingular E₀ hE₀_ss
  obtain ⟨e₀⟩ := exists_algEquiv_of_isQuaternionDefiniteAtPrime B hB (endAlg E₀) hB₀
  let Λ := O.map (e₀.toAlgHom.restrictScalars ℤ)
  have hΛ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ := isMaximalOrder_map_algEquiv e₀ hO
  obtain ⟨E, hEll, e₁, hE_ss, heq⟩ :=
    exists_isSupersingular_endOrder_eq_of_isMaximalOrder (endOrderIndex E₀ Λ) E₀ hEll₀ hE₀_ss Λ hΛ
      le_rfl
  refine ⟨E, hEll, e₀.trans e₁, hE_ss, ?_⟩
  rw [show O.map ((e₀.trans e₁).toAlgHom.restrictScalars ℤ) =
      Λ.map (e₁.toAlgHom.restrictScalars ℤ) from by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨e₀ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩, heq]

/- Non-degenerate characteristic-`2` witness: over `AlgebraicClosure (ZMod 2)`, the maximal
`ℤ`-order `(deuringNormalForm 0).endOrder` in the definite quaternion algebra
`(deuringNormalForm 0).endAlg` satisfies all hypotheses of
`deuring_supersingular_surjective_core` and is realized by a supersingular elliptic curve whose
endomorphism ring is noncommutative of `ℤ`-rank `4`. -/
example :
    let _ : (deuringNormalForm (0 : AlgebraicClosure (ZMod 2))).IsElliptic :=
      isElliptic_deuringNormalForm_zero_of_char_two
    let E₀ := deuringNormalForm (0 : AlgebraicClosure (ZMod 2))
    ∃ (E : WeierstrassCurve (AlgebraicClosure (ZMod 2))) (_ : E.IsElliptic)
      (e : endAlg E₀ ≃ₐ[ℚ] endAlg E),
      E.IsSupersingular 2 ∧
      (endOrder E₀).map (e.toAlgHom.restrictScalars ℤ) = endOrder E ∧
      Module.finrank ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine) = 4 ∧
      ∃ f g : TauCeti.Isogeny.Hom E.toAffine E.toAffine, f * g ≠ g * f := by
  let _ : (deuringNormalForm (0 : AlgebraicClosure (ZMod 2))).IsElliptic :=
    isElliptic_deuringNormalForm_zero_of_char_two
  let E₀ := deuringNormalForm (0 : AlgebraicClosure (ZMod 2))
  have hE₀_ss : E₀.IsSupersingular 2 :=
    isSupersingular_iff_j_eq_zero_of_char_two.mpr j_deuringNormalForm_zero_of_char_two
  obtain ⟨hB, hO⟩ := deuring_ratEnd_maximalOrder_of_isSupersingular E₀ hE₀_ss
  obtain ⟨E, hEll, e, hE_ss, heq⟩ :=
    deuring_supersingular_surjective_core (AlgebraicClosure (ZMod 2)) 2 (endAlg E₀) hB (endOrder E₀)
      hO
  exact ⟨E, hEll, e, hE_ss, heq,
    (hom_free_finrank_eq_four_of_isSupersingular E hE_ss).2.2.2,
    exists_mul_ne_end_of_isSupersingular E hE_ss⟩

end DeuringSurjective

end

end PaperLib.WeierstrassCurve

end
