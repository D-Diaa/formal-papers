/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Building.UnitaryTree
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic

import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.PrestabilizationKappaSum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Unitary Realizations and Inert-Prime Orbit Obstructions

Provides concrete arithmetic and unitary-matrix foundations over the quadratic number field
$\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q} / \mathbb{Q}$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Quadratic–cyclotomic conjugation**: constructs `quadAlgEquivCyclotomicFour`
   (`QuadraticAlgebra ℚ (-1) 0 ≃ₐ[ℚ] CyclotomicField 4 ℚ`), the Galois conjugation involution
   `cyclotomicFourConj`, `finrank_cyclotomicFour`, `isGalois_cyclotomicFour`, rational-coordinate
   elements `gaussianRatElem`, and norm-one units `cyclotomicUnitOfNormOne`.
2. **Inert-prime norm descent**: proves `twoSquares_eq_zero_mod_descent` and
   `gaussianRatConj_ne_of_inert_prime` showing that $p \cdot \mathrm{Nm}(z) \neq 1$ for every
   inert prime $p \equiv 3 \pmod{4}$ and $z \in \mathbb{Q}(i)$.
3. **Scaled-Hermitian conjugation criterion**: proves `conjOfScaled_mem_unitaryGroup` for
   general $n \times n$ unitary groups `BruhatTits.unitaryGroup` and
   `gl2DiagUnitary_not_conj_of_scaled` for $2 \times 2$ diagonal Hermitian forms.
4. **Dirac orbital evaluator**: defines `discreteDiracOrbital` and the parametrized two-point
   indicator family `discreteIndicatorOrbitalFamily` over an arbitrary `[Group Γ]`.

## Main definitions

* `PaperLib.AutomorphicForm.quadAlgEquivCyclotomicFour`,
  `PaperLib.AutomorphicForm.cyclotomicFourConj`,
  `PaperLib.AutomorphicForm.gaussianRatElem`,
  `PaperLib.AutomorphicForm.cyclotomicUnitOfNormOne`: explicit quadratic–cyclotomic equivalence,
  Galois conjugation, Gaussian rational coordinates, and norm-one units in $\mathbb{Q}(i)$.
* `PaperLib.AutomorphicForm.discreteDiracOrbital`,
  `PaperLib.AutomorphicForm.discreteIndicatorOrbitalFamily`: discrete Dirac Bochner orbital
  evaluator and general two-point indicator family evaluator on `[Group Γ]`.

## Main results

* `PaperLib.AutomorphicForm.finrank_cyclotomicFour`,
  `PaperLib.AutomorphicForm.isGalois_cyclotomicFour`: Galois and degree invariants of
  $\mathbb{Q}(i)/\mathbb{Q}$.
* `PaperLib.AutomorphicForm.twoSquares_eq_zero_mod_descent`,
  `PaperLib.AutomorphicForm.gaussianRatConj_ne_of_inert_prime`: Fermat descent for inert primes
  $p \equiv 3 \pmod{4}$ in $\mathbb{Q}(i)$.
* `PaperLib.AutomorphicForm.conjOfScaled_mem_unitaryGroup`,
  `PaperLib.AutomorphicForm.gl2DiagUnitary_not_conj_of_scaled`: scaled-Hermitian conjugation
  invariance and non-conjugacy obstructions in `BruhatTits.unitaryGroup`.

## References

* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986),
  365–399.
* J. D. Rogawski, *Automorphic representations of unitary groups in three variables*, Princeton
  University Press, 1990.
-/

public section

open scoped BigOperators Matrix MatrixGroups

namespace PaperLib.AutomorphicForm

/-! ### 1. Quadratic–Cyclotomic Conjugation and Field Invariants -/

section CyclotomicFourConjugation

private lemma cyclotomicFour_zeta_sq
    (_ : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ)) :
    IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ) *
      IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ) =
      (-1 : ℚ) • (1 : CyclotomicField 4 ℚ) +
        (0 : ℚ) • IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ) := by
  let ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hprim : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hζ4 : ζ ^ 4 = 1 := hprim.pow_eq_one
  have hζ2_ne : ζ ^ 2 ≠ 1 := fun h ↦ absurd (hprim.dvd_of_pow_eq_one 2 h) (by decide)
  have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
    calc (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
    _ = 0 := sub_eq_zero.mpr hζ4
  have hneg1 : ζ ^ 2 = -1 := by
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hζ2_ne
    · exact add_eq_zero_iff_eq_neg.mp h0
  rw [← sq, hneg1, show (0 : ℚ) • ζ = 0 from zero_smul _ _, add_zero,
    show (-1 : ℚ) • (1 : CyclotomicField 4 ℚ) = -1 from neg_one_smul ℚ 1]

/-- Explicit $\mathbb{Q}$-algebra equivalence
`QuadraticAlgebra ℚ (-1) 0 ≃ₐ[ℚ] CyclotomicField 4 ℚ` sending `QuadraticAlgebra.omega` to
`IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)`. -/
noncomputable def quadAlgEquivCyclotomicFour :
    QuadraticAlgebra ℚ (-1) 0 ≃ₐ[ℚ] CyclotomicField 4 ℚ := by
  have hcyc : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hprim : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  let f : QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] CyclotomicField 4 ℚ :=
    QuadraticAlgebra.lift ⟨ζ, cyclotomicFour_zeta_sq hcyc⟩
  have hinj : Function.Injective f := by
    have hker : ∀ z : QuadraticAlgebra ℚ (-1) 0, f z = 0 → z = 0 := by
      intro z hz
      by_contra hz0
      have hnz : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
        intro hs
        have hz1 : z.re ^ 2 = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
        have hz2 : z.im ^ 2 = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
        exact hz0 (QuadraticAlgebra.ext (sq_eq_zero_iff.mp hz1) (sq_eq_zero_iff.mp hz2))
      let zinv : QuadraticAlgebra ℚ (-1) 0 :=
        ⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩
      have hmul : z * zinv = 1 := by
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
          dsimp only [zinv]
          field_simp [hnz]
        · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
          dsimp only [zinv]
          field_simp [hnz]; ring
      have h1 : (1 : CyclotomicField 4 ℚ) = 0 := by
        calc (1 : CyclotomicField 4 ℚ) = f 1 := (map_one f).symm
        _ = f (z * zinv) := by rw [hmul]
        _ = f z * f zinv := map_mul f z zinv
        _ = 0 := by rw [hz, zero_mul]
      exact one_ne_zero h1
    intro x y hxy
    have hz : f (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp (hker (x - y) hz)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField 4 ℚ)) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hprim]
      exact Algebra.mem_top
    have hsub : Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField 4 ℚ)) ≤ f.range :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨QuadraticAlgebra.omega, by
        dsimp only [f]
        simp⟩)
    exact hsub hy
  exact AlgEquiv.ofBijective f ⟨hinj, hsurj⟩

@[simp]
theorem quadAlgEquivCyclotomicFour_omega_sq :
    quadAlgEquivCyclotomicFour QuadraticAlgebra.omega ^ 2 = -1 := by
  rw [← map_pow]
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0) ^ 2 = -1 := by
    rw [sq]
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [hω, map_neg, map_one]

theorem quadAlgEquivCyclotomicFour_apply (w : QuadraticAlgebra ℚ (-1) 0) :
    quadAlgEquivCyclotomicFour w =
      algebraMap ℚ (CyclotomicField 4 ℚ) w.re +
        algebraMap ℚ (CyclotomicField 4 ℚ) w.im *
          quadAlgEquivCyclotomicFour QuadraticAlgebra.omega := by
  have hw : w = algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) w.re +
      algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) w.im * QuadraticAlgebra.omega := by
    apply QuadraticAlgebra.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]

/-- Galois conjugation $\sigma : \mathbb{Q}(i) \simeq_{\mathbb{Q}} \mathbb{Q}(i)$ sending
$a + bi \mapsto a - bi$. -/
noncomputable def cyclotomicFourConj :
    CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ :=
  quadAlgEquivCyclotomicFour.symm.trans
    ((QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := (-1 : ℚ)) (b := 0)).trans
      quadAlgEquivCyclotomicFour)

theorem cyclotomicFourConj_apply (z : CyclotomicField 4 ℚ) :
    cyclotomicFourConj z =
      quadAlgEquivCyclotomicFour (star (quadAlgEquivCyclotomicFour.symm z)) := (rfl)

theorem cyclotomicFourConj_involutive : Function.Involutive cyclotomicFourConj := by
  intro z
  dsimp only [cyclotomicFourConj]
  simp [QuadraticAlgebra.starAlgEquiv_apply]

theorem cyclotomicFourConj_mul_self (z : CyclotomicField 4 ℚ) :
    cyclotomicFourConj z * z =
      algebraMap ℚ (CyclotomicField 4 ℚ)
        ((quadAlgEquivCyclotomicFour.symm z).re ^ 2 +
          (quadAlgEquivCyclotomicFour.symm z).im ^ 2) := by
  let w := quadAlgEquivCyclotomicFour.symm z
  have h1 : cyclotomicFourConj z * z = quadAlgEquivCyclotomicFour (star w * w) := by
    dsimp only [cyclotomicFourConj, w]
    simp only [AlgEquiv.trans_apply, QuadraticAlgebra.starAlgEquiv_apply,
      AlgEquiv.apply_symm_apply, map_mul]
  rw [h1]
  have hw : star w * w = algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) (w.re ^ 2 + w.im ^ 2) := by
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.algebraMap_re]
      ring
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.algebraMap_im]
      ring
  rw [hw, AlgEquiv.commutes]

/-- Rank identity $[\mathbb{Q}(i) : \mathbb{Q}] = 2$. -/
theorem finrank_cyclotomicFour : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

/-- Galois property for `CyclotomicField 4 ℚ / ℚ`. -/
theorem isGalois_cyclotomicFour : IsGalois ℚ (CyclotomicField 4 ℚ) := by
  have _ : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact IsCyclotomicExtension.isGalois (S := {4}) (K := ℚ) (L := CyclotomicField 4 ℚ)

/-- Element $x + y i \in \mathbb{Q}(i)$ constructed from rational coordinates $(x, y)$. -/
noncomputable def gaussianRatElem (x y : ℚ) : CyclotomicField 4 ℚ :=
  quadAlgEquivCyclotomicFour ⟨x, y⟩

@[simp]
theorem quadAlgEquivCyclotomicFour_symm_gaussianRatElem (x y : ℚ) :
    quadAlgEquivCyclotomicFour.symm (gaussianRatElem x y) = ⟨x, y⟩ :=
  AlgEquiv.symm_apply_apply quadAlgEquivCyclotomicFour ⟨x, y⟩

theorem gaussianRatElem_eq_iff (x₁ y₁ x₂ y₂ : ℚ) :
    gaussianRatElem x₁ y₁ = gaussianRatElem x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have hs := congrArg quadAlgEquivCyclotomicFour.symm h
    rw [quadAlgEquivCyclotomicFour_symm_gaussianRatElem,
      quadAlgEquivCyclotomicFour_symm_gaussianRatElem] at hs
    exact ⟨congrArg QuadraticAlgebra.re hs, congrArg QuadraticAlgebra.im hs⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem cyclotomicFourConj_gaussianRatElem (x y : ℚ) :
    cyclotomicFourConj (gaussianRatElem x y) = gaussianRatElem x (-y) := by
  rw [cyclotomicFourConj_apply, quadAlgEquivCyclotomicFour_symm_gaussianRatElem]
  refine congrArg quadAlgEquivCyclotomicFour ?_
  apply QuadraticAlgebra.ext <;> simp

theorem gaussianRatElem_mul (x₁ y₁ x₂ y₂ : ℚ) :
    gaussianRatElem x₁ y₁ * gaussianRatElem x₂ y₂ =
      gaussianRatElem (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
  dsimp only [gaussianRatElem]
  rw [← map_mul]
  refine congrArg quadAlgEquivCyclotomicFour ?_
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_mul]; ring
  · rw [QuadraticAlgebra.im_mul]; ring

theorem gaussianRatElem_unit_norm_conj {x y : ℚ} (hxy : x ^ 2 + y ^ 2 = 1) :
    cyclotomicFourConj (gaussianRatElem x y) * gaussianRatElem x y = 1 := by
  rw [cyclotomicFourConj_mul_self, quadAlgEquivCyclotomicFour_symm_gaussianRatElem]
  simp [hxy]

/-- Invertible norm-1 unit $x + y i \in \mathbb{Q}(i)^\times$ whenever $x^2 + y^2 = 1$. -/
noncomputable def cyclotomicUnitOfNormOne (x y : ℚ) (hxy : x ^ 2 + y ^ 2 = 1) :
    (CyclotomicField 4 ℚ)ˣ :=
  Units.mkOfMulEqOne (gaussianRatElem x y) (cyclotomicFourConj (gaussianRatElem x y))
    (by rw [mul_comm, gaussianRatElem_unit_norm_conj hxy])

@[simp]
theorem coe_cyclotomicUnitOfNormOne (x y : ℚ) (hxy : x ^ 2 + y ^ 2 = 1) :
    (cyclotomicUnitOfNormOne x y hxy : CyclotomicField 4 ℚ) = gaussianRatElem x y := (rfl)

theorem coe_inv_cyclotomicUnitOfNormOne (x y : ℚ) (hxy : x ^ 2 + y ^ 2 = 1) :
    (((cyclotomicUnitOfNormOne x y hxy)⁻¹ : (CyclotomicField 4 ℚ)ˣ) : CyclotomicField 4 ℚ) =
      gaussianRatElem x (-y) := by
  rw [Units.val_inv_eq_inv_val, coe_cyclotomicUnitOfNormOne]
  exact (eq_inv_of_mul_eq_one_left (gaussianRatElem_unit_norm_conj hxy)).symm.trans
    (cyclotomicFourConj_gaussianRatElem x y)

theorem inv_gaussianRatElem_of_unit_norm {x y : ℚ} (hxy : x ^ 2 + y ^ 2 = 1) :
    (gaussianRatElem x y)⁻¹ = gaussianRatElem x (-y) :=
  (eq_inv_of_mul_eq_one_left (gaussianRatElem_unit_norm_conj hxy)).symm.trans
    (cyclotomicFourConj_gaussianRatElem x y)

end CyclotomicFourConjugation

/-! ### 2. Inert-Prime Descent and Unitary Conjugation Obstructions -/

section InertPrimeObstruction

/-- Fermat descent for rational norm-`1/p` equations: if `1 < p` and `a² + b² ≡ 0 (mod p)` has
only the trivial solution `a = b = 0` in `Fin p`, then `p * (x² + y²) ≠ 1` for all `x, y : ℚ`. -/
theorem twoSquares_eq_zero_mod_descent (p : ℕ) (hp : 1 < p)
    (hmod : ∀ a b : Fin p, (a.1 ^ 2 + b.1 ^ 2) % p = 0 → a.1 = 0 ∧ b.1 = 0)
    (x y : ℚ) : (p : ℚ) * (x ^ 2 + y ^ 2) ≠ 1 := by
  intro heq
  have hd_pos : 0 < x.den * y.den := Nat.mul_pos x.pos y.pos
  let d : ℤ := (x.den * y.den : ℕ)
  let a : ℤ := x.num * y.den
  let b : ℤ := y.num * x.den
  have hax : x = (a : ℚ) / (d : ℚ) := by
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    calc x = (x.num : ℚ) / (x.den : ℚ) := hx
    _ = ((x.num : ℚ) * (y.den : ℚ)) / ((x.den : ℚ) * (y.den : ℚ)) := by
          field_simp [hyd]
    _ = (a : ℚ) / (d : ℚ) := by push_cast [a, d]; rfl
  have hby : y = (b : ℚ) / (d : ℚ) := by
    have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    calc y = (y.num : ℚ) / (y.den : ℚ) := hy
    _ = ((y.num : ℚ) * (x.den : ℚ)) / ((x.den : ℚ) * (y.den : ℚ)) := by
          field_simp [hxd]
    _ = (b : ℚ) / (d : ℚ) := by push_cast [b, d]; rfl
  rw [hax, hby] at heq
  have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hd_pos.ne')
  have hint : (p : ℤ) * (a ^ 2 + b ^ 2) = d ^ 2 := by
    have hq : ((p : ℤ) * (a ^ 2 + b ^ 2) : ℚ) = (d ^ 2 : ℚ) := by
      field_simp [hd0] at heq
      push_cast
      exact heq
    exact_mod_cast hq
  have hnat : p * (a.natAbs ^ 2 + b.natAbs ^ 2) = d.natAbs ^ 2 := by
    have hz : ((p * (a.natAbs ^ 2 + b.natAbs ^ 2) : ℕ) : ℤ) = ((d.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; simp only [sq_abs]; exact hint
    exact Nat.cast_injective hz
  have hD0 : 0 < d.natAbs := by
    change 0 < ((x.den * y.den : ℕ) : ℤ).natAbs
    rw [Int.natAbs_natCast]
    exact hd_pos
  have hmain : ∀ D : ℕ, 0 < D → ∀ A B : ℕ, p * (A ^ 2 + B ^ 2) = D ^ 2 → False := by
    intro D
    induction D using Nat.strongRecOn with
    | ind D ih =>
      intro hDpos A B hEq
      have hmod0 : ((D % p) ^ 2 + (0 : ℕ) ^ 2) % p = 0 := by
        have hdvd : p ∣ D ^ 2 := ⟨A ^ 2 + B ^ 2, hEq.symm⟩
        have hd0 : (D ^ 2) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
        rw [zero_pow (by decide), add_zero]
        simpa [Nat.pow_mod] using hd0
      have hDmod : D % p = 0 := (hmod ⟨D % p, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩ hmod0).1
      obtain ⟨D', rfl⟩ := Nat.dvd_of_mod_eq_zero hDmod
      have hD'pos : 0 < D' := Nat.pos_of_mul_pos_left hDpos
      have hD'lt : D' < p * D' := lt_mul_of_one_lt_left hD'pos hp
      have hEq2 : A ^ 2 + B ^ 2 = p * D' ^ 2 := by
        have hmul : p * (A ^ 2 + B ^ 2) = p * (p * D' ^ 2) := by
          calc p * (A ^ 2 + B ^ 2) = (p * D') ^ 2 := hEq
          _ = p * (p * D' ^ 2) := by ring
        exact Nat.mul_left_cancel (by omega) hmul
      have hABmod : ((A % p) ^ 2 + (B % p) ^ 2) % p = 0 := by
        have h1 : (A ^ 2 + B ^ 2) % p = 0 := by rw [hEq2, Nat.mul_mod_right]
        simpa [Nat.add_mod, Nat.pow_mod] using h1
      have hpair := hmod ⟨A % p, Nat.mod_lt _ (by omega)⟩ ⟨B % p, Nat.mod_lt _ (by omega)⟩ hABmod
      obtain ⟨A', rfl⟩ := Nat.dvd_of_mod_eq_zero hpair.1
      obtain ⟨B', rfl⟩ := Nat.dvd_of_mod_eq_zero hpair.2
      have hEq3 : p * (A' ^ 2 + B' ^ 2) = D' ^ 2 := by
        have hmul : p * (p * (A' ^ 2 + B' ^ 2)) = p * D' ^ 2 := by
          calc p * (p * (A' ^ 2 + B' ^ 2)) = (p * A') ^ 2 + (p * B') ^ 2 := by ring
          _ = p * D' ^ 2 := hEq2
        exact Nat.mul_left_cancel (by omega) hmul
      exact ih D' hD'lt hD'pos A' B' hEq3
  exact hmain d.natAbs hD0 a.natAbs b.natAbs hnat

private lemma zmod_sq_ne_neg_one_of_prime_mod_four_eq_three {p : ℕ}
    (hp : Nat.Prime p) (hp4 : p % 4 = 3) (y : ZMod p) : y ^ 2 ≠ -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hy
  have hne : (-1 : ZMod p) ≠ 0 := by
    intro h
    exact one_ne_zero (neg_eq_zero.mp h)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hy
    exact hne hy.symm
  have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hpow : y ^ (p - 1) = -1 := by
    have hdecomp : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
    rw [hdecomp, pow_mul, hy]
    exact Odd.neg_one_pow ⟨p / 4, rfl⟩
  have h2 : (2 : ZMod p) = 0 := by
    have h1 : (1 : ZMod p) = -1 := hflt.symm.trans hpow
    calc (2 : ZMod p) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [← h1]
    _ = 0 := add_neg_cancel 1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma twoSquares_mod_eq_zero_of_prime_mod_four_eq_three {p : ℕ}
    (hp : Nat.Prime p) (hp4 : p % 4 = 3) (a b : Fin p)
    (h : (a.1 ^ 2 + b.1 ^ 2) % p = 0) : a.1 = 0 ∧ b.1 = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ a.1 ^ 2 + b.1 ^ 2 := Nat.dvd_of_mod_eq_zero h
  have hz : (a.1 : ZMod p) ^ 2 + (b.1 : ZMod p) ^ 2 = 0 := by
    have hcast : ((a.1 ^ 2 + b.1 ^ 2 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hcast
    exact hcast
  have hb0 : (b.1 : ZMod p) = 0 := by
    by_contra hb
    have hsq : ((a.1 : ZMod p) * (b.1 : ZMod p)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, inv_pow, eq_neg_of_add_eq_zero_left hz, neg_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 hb)]
    exact zmod_sq_ne_neg_one_of_prime_mod_four_eq_three hp hp4 _ hsq
  have ha0 : (a.1 : ZMod p) = 0 := by
    rw [hb0, zero_pow (by decide), add_zero] at hz
    exact sq_eq_zero_iff.mp hz
  have ha_dvd : p ∣ a.1 := (ZMod.natCast_eq_zero_iff _ _).mp ha0
  have hb_dvd : p ∣ b.1 := (ZMod.natCast_eq_zero_iff _ _).mp hb0
  exact ⟨Nat.eq_zero_of_dvd_of_lt ha_dvd a.isLt, Nat.eq_zero_of_dvd_of_lt hb_dvd b.isLt⟩

/-- Inertness criterion for primes $p \equiv 3 \pmod{4}$ in $\mathbb{Q}(i)$:
$p \cdot \mathrm{Nm}(z) \neq 1$ for every $z \in \mathrm{CyclotomicField}\,4\,\mathbb{Q}$. -/
theorem gaussianRatConj_ne_of_inert_prime {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3)
    (z : CyclotomicField 4 ℚ) :
    (p : CyclotomicField 4 ℚ) * (cyclotomicFourConj z * z) ≠ 1 := by
  rw [cyclotomicFourConj_mul_self, ← map_natCast (algebraMap ℚ (CyclotomicField 4 ℚ)) p,
    ← map_mul, ← map_one (algebraMap ℚ (CyclotomicField 4 ℚ))]
  intro h
  have hq := (algebraMap ℚ (CyclotomicField 4 ℚ)).injective h
  exact twoSquares_eq_zero_mod_descent p hp.one_lt
    (twoSquares_mod_eq_zero_of_prime_mod_four_eq_three hp hp4)
    (quadAlgEquivCyclotomicFour.symm z).re (quadAlgEquivCyclotomicFour.symm z).im hq

/-- If $A \in \mathrm{GL}_n(K)$ scales a Hermitian form $H$ by $p$ ($A^* H A = p H$) and
$\gamma_0 \in U(\sigma, H)$, then $A \gamma_0 A^{-1} \in U(\sigma, H)$. -/
theorem conjOfScaled_mem_unitaryGroup {K : Type*} [CommRing K] {σ : K →+* K} {n : ℕ}
    {H : Matrix (Fin n) (Fin n) K} {A γ₀ : GL (Fin n) K} (p : K)
    (hγ₀ : γ₀ ∈ BruhatTits.unitaryGroup σ H)
    (hAH : ((A : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (A : Matrix (Fin n) (Fin n) K) =
      p • H) :
    A * γ₀ * A⁻¹ ∈ BruhatTits.unitaryGroup σ H := by
  rw [BruhatTits.mem_unitaryGroup_iff]
  have hγ₀m := BruhatTits.mem_unitaryGroup_iff.mp hγ₀
  have hL :
      (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
        ((A : Matrix (Fin n) (Fin n) K).map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one]
  have hR : (A : Matrix (Fin n) (Fin n) K) *
      ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := Units.mul_inv A
  have hA_inv :
      (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (p • H) *
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = H := by
    calc (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (p • H) *
            ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
            (((A : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (A : Matrix (Fin n) (Fin n) K)) *
            ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by rw [hAH]
    _ = ((((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          ((A : Matrix (Fin n) (Fin n) K).map σ)ᵀ) *
          (H * ((A : Matrix (Fin n) (Fin n) K) *
            ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))) := by
          simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin n) (Fin n) K) * (H * (1 : Matrix (Fin n) (Fin n) K)) := by rw [hL, hR]
    _ = H := by rw [Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  have hmid :
      (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          (((γ₀ : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
            ((A : Matrix (Fin n) (Fin n) K).map σ)ᵀ) *
          H * ((A : Matrix (Fin n) (Fin n) K) * (γ₀ : Matrix (Fin n) (Fin n) K) *
            ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
        (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          ((γ₀ : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          (((A : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * (A : Matrix (Fin n) (Fin n) K)) *
          (γ₀ : Matrix (Fin n) (Fin n) K) *
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp only [Matrix.mul_assoc]
  rw [hmid, hAH]
  have hmid2 :
      ((γ₀ : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (p • H) *
        (γ₀ : Matrix (Fin n) (Fin n) K) = p • H := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hγ₀m]
  have h_assoc :
      (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          ((γ₀ : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (p • H) *
          (γ₀ : Matrix (Fin n) (Fin n) K) *
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          (((γ₀ : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (p • H) *
            (γ₀ : Matrix (Fin n) (Fin n) K)) *
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp only [Matrix.mul_assoc]
  rw [h_assoc, hmid2, hA_inv]

/-- Rational non-conjugacy criterion in $U(\sigma, \mathrm{diag}(h_0, h_1))$: when $\gamma_0$ has
diagonal matrix $\mathrm{diag}(t_1, t_2)$ ($t_1 \neq t_2$) and $A^* H A = p H$ with
$p \cdot \sigma(z) z \neq 1$ for all $z \in K$, $A \gamma_0 A^{-1}$ is not conjugate to $\gamma_0$
in $U(\sigma, H)$. -/
theorem gl2DiagUnitary_not_conj_of_scaled {K : Type*} [Field K] {σ : K →+* K}
    {h₀ h₁ : Kˣ} {t₁ t₂ : K} (ht : t₁ ≠ t₂) {A : GL (Fin 2) K} {p : K}
    (hAH : ((A : Matrix (Fin 2) (Fin 2) K).map σ)ᵀ *
        Matrix.diagonal ![(h₀ : K), (h₁ : K)] * (A : Matrix (Fin 2) (Fin 2) K) =
      p • Matrix.diagonal ![(h₀ : K), (h₁ : K)])
    {γ₀ γp : GL (Fin 2) K}
    (hγ₀ : (γ₀ : Matrix (Fin 2) (Fin 2) K) = Matrix.diagonal ![t₁, t₂])
    (hγp : γp = A * γ₀ * A⁻¹)
    (hnot : ∀ z : K, p * (σ z * z) ≠ 1) :
    ¬ ∃ g : BruhatTits.unitaryGroup σ (Matrix.diagonal ![(h₀ : K), (h₁ : K)]),
      ((g : GL (Fin 2) K))⁻¹ * γp * (g : GL (Fin 2) K) = γ₀ := by
  rintro ⟨⟨g, hgU⟩, hconj⟩
  let k : GL (Fin 2) K := A⁻¹ * g
  have hk_comm : γ₀ * k = k * γ₀ := by
    have h1 : A⁻¹ * γp * A = γ₀ := by rw [hγp]; group
    calc γ₀ * k = (A⁻¹ * γp * A) * (A⁻¹ * g) := by rw [h1]
    _ = A⁻¹ * (γp * g) := by group
    _ = A⁻¹ * (g * γ₀) := by rw [← hconj]; group
    _ = k * γ₀ := by simp [k, mul_assoc]
  have hk_diag : (k : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧
      (k : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    have hm : (γ₀ : Matrix (Fin 2) (Fin 2) K) * (k : Matrix (Fin 2) (Fin 2) K) =
        (k : Matrix (Fin 2) (Fin 2) K) * (γ₀ : Matrix (Fin 2) (Fin 2) K) := by
      simpa [Matrix.GeneralLinearGroup.coe_mul] using
        congrArg (fun x : GL (Fin 2) K ↦ (x : Matrix (Fin 2) (Fin 2) K)) hk_comm
    have h01 := congrFun (congrFun hm 0) 1
    have h10 := congrFun (congrFun hm 1) 0
    simp only [hγ₀, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
    have h01' : (t₁ - t₂) * (k : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
      linear_combination h01
    have h10' : (t₂ - t₁) * (k : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
      linear_combination h10
    exact ⟨(mul_eq_zero.mp h01').resolve_left (sub_ne_zero.mpr ht),
      (mul_eq_zero.mp h10').resolve_left (sub_ne_zero.mpr ht.symm)⟩
  let D : Matrix (Fin 2) (Fin 2) K :=
    Matrix.diagonal ![(k : Matrix (Fin 2) (Fin 2) K) 0 0, (k : Matrix (Fin 2) (Fin 2) K) 1 1]
  have hkD : (k : Matrix (Fin 2) (Fin 2) K) = D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, hk_diag.1, hk_diag.2]
  have hg_eq : g = A * k := by simp [k]
  let H : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![(h₀ : K), (h₁ : K)]
  have hg_mem := BruhatTits.mem_unitaryGroup_iff.mp hgU
  change ((g : Matrix (Fin 2) (Fin 2) K).map σ)ᵀ * H * (g : Matrix (Fin 2) (Fin 2) K) = H at hg_mem
  have hmul_eq :
      ((g : Matrix (Fin 2) (Fin 2) K).map σ)ᵀ * H * (g : Matrix (Fin 2) (Fin 2) K) =
        (D.map σ)ᵀ * (p • H) * D := by
    rw [hg_eq, Matrix.GeneralLinearGroup.coe_mul, hkD, Matrix.map_mul, Matrix.transpose_mul]
    calc (D.map σ)ᵀ * ((A : Matrix (Fin 2) (Fin 2) K).map σ)ᵀ * H *
          ((A : Matrix (Fin 2) (Fin 2) K) * D)
        = (D.map σ)ᵀ * (((A : Matrix (Fin 2) (Fin 2) K).map σ)ᵀ * H *
            (A : Matrix (Fin 2) (Fin 2) K)) * D := by simp only [Matrix.mul_assoc]
    _ = (D.map σ)ᵀ * (p • H) * D := by rw [hAH]
  rw [hmul_eq] at hg_mem
  dsimp only [D] at hg_mem
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose,
    Matrix.mul_smul, Matrix.smul_mul] at hg_mem
  have h00 := congrFun (congrFun hg_mem 0) 0
  simp only [H, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  have hscal : (h₀ : K) * (p * (σ ((k : Matrix (Fin 2) (Fin 2) K) 0 0) *
      (k : Matrix (Fin 2) (Fin 2) K) 0 0)) = (h₀ : K) := by
    linear_combination h00
  have h1 : p * (σ ((k : Matrix (Fin 2) (Fin 2) K) 0 0) *
      (k : Matrix (Fin 2) (Fin 2) K) 0 0) = 1 :=
    mul_left_cancel₀ h₀.ne_zero (hscal.trans (mul_one _).symm)
  exact hnot ((k : Matrix (Fin 2) (Fin 2) K) 0 0) h1

end InertPrimeObstruction

/-! ### 3. Discrete Dirac Bochner Orbital Evaluator -/

section DiracOrbitalEvaluator

open MeasureTheory

/-- Dirac Borel Bochner orbital integral of `f` evaluated at basepoint `γ` on a group `Γ` equipped
with the discrete topology. -/
noncomputable def discreteDiracOrbital {Γ : Type*} [Group Γ] (γ : Γ) (f : Γ → ℂ) : ℂ :=
  let _ : TopologicalSpace Γ := ⊥
  _root_.AutomorphicForm.groupOrbitalIntegral γ f
    (@Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel (Subgroup.centralizer {γ})) 1))

@[simp]
theorem discreteDiracOrbital_eq {Γ : Type*} [Group Γ] (γ : Γ) (f : Γ → ℂ) :
    discreteDiracOrbital γ f = f γ := by
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let _ : DiscreteTopology
      (_root_.AutomorphicForm.RightCosetQuotient (Subgroup.centralizer {γ})) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)
  have hmeas : @MeasureTheory.StronglyMeasurable _ _ _ (borel _)
      (fun q ↦ f (_root_.AutomorphicForm.groupConjOrbEval γ q)) := by
    let _ : MeasurableSpace
        (_root_.AutomorphicForm.RightCosetQuotient (Subgroup.centralizer {γ})) := borel _
    refine Measurable.stronglyMeasurable fun s _ ↦ ?_
    change (borel _).MeasurableSet' _
    rw [borel_eq_top_of_discrete]
    trivial
  rw [discreteDiracOrbital, _root_.AutomorphicForm.groupOrbitalIntegral_dirac_mk γ 1 hmeas,
    inv_one, one_mul, mul_one]

/-- Discrete Dirac orbital evaluator for a family of two-point indicator test functions indexed
by `ι` on an arbitrary group `Γ`, assigning weights `c₀ v` at `γ₀ v` and `c₁ v` at `γ₁ v`. -/
noncomputable def discreteIndicatorOrbitalFamily {ι Γ : Type*} [Group Γ]
    (γ₀ γ₁ : ι → Γ) (c₀ c₁ : ι → ℂ) (v : ι) (b : Bool) : ℂ :=
  let _ := Classical.decEq Γ
  let γ := if b then γ₀ v else γ₁ v
  let f : Γ → ℂ := fun x ↦ if x = γ₀ v then c₀ v else if x = γ₁ v then c₁ v else 0
  discreteDiracOrbital γ f

@[simp]
theorem discreteIndicatorOrbitalFamily_apply_true {ι Γ : Type*} [Group Γ]
    (γ₀ γ₁ : ι → Γ) (c₀ c₁ : ι → ℂ) (v : ι) :
    discreteIndicatorOrbitalFamily γ₀ γ₁ c₀ c₁ v true = c₀ v := by
  simp [discreteIndicatorOrbitalFamily]

theorem discreteIndicatorOrbitalFamily_apply_false {ι Γ : Type*} [Group Γ]
    (γ₀ γ₁ : ι → Γ) (c₀ c₁ : ι → ℂ) {v : ι} (hne : γ₀ v ≠ γ₁ v) :
    discreteIndicatorOrbitalFamily γ₀ γ₁ c₀ c₁ v false = c₁ v := by
  simp [discreteIndicatorOrbitalFamily, hne.symm]

example (z : CyclotomicField 4 ℚ) :
    (11 : CyclotomicField 4 ℚ) * (cyclotomicFourConj z * z) ≠ 1 :=
  gaussianRatConj_ne_of_inert_prime (by decide) (by decide) z

example {K : Type*} [CommRing K] {σ : K →+* K} {H : Matrix (Fin 3) (Fin 3) K}
    {A γ₀ : GL (Fin 3) K} (p : K) (hγ₀ : γ₀ ∈ BruhatTits.unitaryGroup σ H)
    (hAH : ((A : Matrix (Fin 3) (Fin 3) K).map σ)ᵀ * H * (A : Matrix (Fin 3) (Fin 3) K) =
      p • H) :
    A * γ₀ * A⁻¹ ∈ BruhatTits.unitaryGroup σ H :=
  conjOfScaled_mem_unitaryGroup p hγ₀ hAH

example (γ₀ : Equiv.Perm (Fin 3)) (h01 : γ₀ ≠ 1) :
    discreteIndicatorOrbitalFamily (fun _ : Unit ↦ γ₀) (fun _ ↦ 1)
      (fun _ ↦ (5 : ℂ)) (fun _ ↦ 7) () false = 7 :=
  discreteIndicatorOrbitalFamily_apply_false _ _ _ _ h01

end DiracOrbitalEvaluator

end PaperLib.AutomorphicForm
