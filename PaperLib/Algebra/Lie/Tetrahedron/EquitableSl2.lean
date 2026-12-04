/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Sl2.Spectrum

import TauCeti.Algebra.DirectSum.Internal

/-!
# Equitable presentation of `𝔰𝔩₂` and parity-segregated `𝔰𝔩₂`-modules

This module develops the equitable presentation of the three-dimensional simple Lie algebra `𝔰𝔩₂`
and the parity decomposition of finite-dimensional `𝔰𝔩₂`-modules into even and odd weight spaces:

1. **Equitable triples (`LieAlgebra.IsEquitableTriple`)**: triples `(X, Y, Z)` in a Lie ring
   satisfying `⁅X, Y⁆ = 2 • X + 2 • Y`, `⁅Y, Z⁆ = 2 • Y + 2 • Z`, and `⁅Z, X⁆ = 2 • Z + 2 • X`,
   their cyclic symmetry, functoriality along Lie homomorphisms, and construction from any
   `sl₂`-triple `IsSl2Triple h e f` via both `(2 • e - h, -(2 • f) - h, h)` and
   `(h, -(2 • e) - h, 2 • f - h)`.
2. **Equitable basis and universal property of `SpecialLinear.sl (Fin 2) K`**: the equitable
   generators `LieAlgebra.SpecialLinear.slFinTwoEquitX`,
   `LieAlgebra.SpecialLinear.slFinTwoEquitY`, `LieAlgebra.SpecialLinear.slFinTwoEquitZ`, the
   equitable basis `LieAlgebra.SpecialLinear.slFinTwoEquitableBasis` over any field `K` with
   `(2 : K) ≠ 0`, the universal homomorphism `LieAlgebra.SpecialLinear.lieHomOfEquitableTriple`
   out of `sl (Fin 2) K`, and the converse presentation isomorphism
   `LieAlgebra.SpecialLinear.lieEquivSlFinTwoOfEquitableBasis`.
3. **Rescaled standard `sl₂`-module basis and segregated modules**: the binomial-rescaled basis
   `LieModule.sl2StdScaledBasis` of `Sl2Std K d` (Humphreys §7.2), the even and odd weight
   Lie submodules `LieModule.sl2EvenSubmodule` and `LieModule.sl2OddSubmodule`, their
   complementation `LieModule.isCompl_sl2EvenSubmodule_sl2OddSubmodule` on every
   finite-dimensional `sl (Fin 2) K`-module in characteristic zero, the segregated-module predicate
   `LieModule.IsSegregatedSl2` (Funk-Neubauer 2013, Lemma 3.7, Def. 3.8), and proofs that every
   finite-dimensional irreducible module and every `Sl2Std K d` is segregated.
4. **Non-vacuity and sharpness witnesses**: `LieModule.isSegregatedSl2_sl2Std_two` on
   `Sl2Std ℚ 2` and `LieModule.not_isSegregatedSl2_sl2Std_one_prod_two` on
   `Sl2Std ℚ 1 × Sl2Std ℚ 2`.

## Main declarations

* `LieAlgebra.IsEquitableTriple`, `LieAlgebra.isEquitableTriple_def`,
  `LieAlgebra.isEquitableTriple_iff`, `LieAlgebra.isEquitableTriple_iff_smul`,
  `LieAlgebra.IsEquitableTriple.cycle`, `LieAlgebra.IsEquitableTriple.map`,
  `LieAlgebra.lieHomOfEquitableBasis`, `LieAlgebra.lieHomOfEquitableBasis_apply`.
* `IsSl2Triple.isEquitableTriple_of_sl2`, `IsSl2Triple.isEquitableTriple_cartan_of_sl2`.
* `LieAlgebra.SpecialLinear.slFinTwoEquitX`, `LieAlgebra.SpecialLinear.slFinTwoEquitY`,
  `LieAlgebra.SpecialLinear.slFinTwoEquitZ`,
  `LieAlgebra.SpecialLinear.isEquitableTriple_slFinTwoEquit`,
  `LieAlgebra.SpecialLinear.slFinTwoEquitableBasis`,
  `LieAlgebra.SpecialLinear.lieHomOfEquitableTriple`,
  `LieAlgebra.SpecialLinear.lieHom_ext_equitable`,
  `LieAlgebra.SpecialLinear.lieEquivSlFinTwoOfEquitableBasis`.
* `LieModule.sl2StdScaledBasis`, `LieModule.sl2StdScaledBasis_eq`,
  `LieModule.diag_sl2StdScaledBasis`, `LieModule.lower_sl2StdScaledBasis`,
  `LieModule.raise_sl2StdScaledBasis`.
* `LieModule.sl2EvenSubmodule`, `LieModule.sl2OddSubmodule`,
  `LieModule.isCompl_sl2EvenSubmodule_sl2OddSubmodule`, `LieModule.IsSegregatedSl2`,
  `LieModule.isSegregatedSl2_of_isIrreducible`,
  `LieModule.sl2EvenSubmodule_sl2Std_eq_top_of_even`,
  `LieModule.sl2OddSubmodule_sl2Std_eq_top_of_odd`, `LieModule.isSegregatedSl2_sl2Std`.
* `LieModule.isSegregatedSl2_sl2Std_two`, `LieModule.not_isSegregatedSl2_sl2Std_one_prod_two`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972, §7.2.
* D. Funk-Neubauer, *Bidiagonal pairs, the Lie algebra $\mathfrak{sl}_2$, and the quantum group
  $U_q(\mathfrak{sl}_2)$*, J. Algebra Appl. **12** (2013), no. 5, 1250207, Lemma 3.7 and
  Definition 3.8.
-/

public section

/-! ### Equitable triples in a Lie ring -/

namespace LieAlgebra

section EquitableTriple

variable {L : Type*} [LieRing L]

/-- An **equitable triple** in a Lie ring `L` is a triple `(X, Y, Z)` obeying the symmetric
presentation relations `⁅X, Y⁆ = 2 • X + 2 • Y`, `⁅Y, Z⁆ = 2 • Y + 2 • Z`, and
`⁅Z, X⁆ = 2 • Z + 2 • X`. -/
def IsEquitableTriple (X Y Z : L) : Prop :=
  ⁅X, Y⁆ = 2 • X + 2 • Y ∧ ⁅Y, Z⁆ = 2 • Y + 2 • Z ∧ ⁅Z, X⁆ = 2 • Z + 2 • X

/-- Unfolded characterization of `LieAlgebra.IsEquitableTriple`. -/
theorem isEquitableTriple_def (X Y Z : L) :
    IsEquitableTriple X Y Z ↔
      ⁅X, Y⁆ = 2 • X + 2 • Y ∧ ⁅Y, Z⁆ = 2 • Y + 2 • Z ∧ ⁅Z, X⁆ = 2 • Z + 2 • X :=
  Iff.rfl

/-- Simp characterization of `LieAlgebra.IsEquitableTriple`. -/
@[simp, grind =]
theorem isEquitableTriple_iff (X Y Z : L) :
    IsEquitableTriple X Y Z ↔
      ⁅X, Y⁆ = 2 • X + 2 • Y ∧ ⁅Y, Z⁆ = 2 • Y + 2 • Z ∧ ⁅Z, X⁆ = 2 • Z + 2 • X :=
  Iff.rfl

/-- Characterization of `LieAlgebra.IsEquitableTriple` using scalar multiplication by `(2 : R)` in
an `R`-module. -/
theorem isEquitableTriple_iff_smul (R : Type*) [CommRing R] [Module R L] (X Y Z : L) :
    IsEquitableTriple X Y Z ↔
      ⁅X, Y⁆ = (2 : R) • X + (2 : R) • Y ∧
      ⁅Y, Z⁆ = (2 : R) • Y + (2 : R) • Z ∧
      ⁅Z, X⁆ = (2 : R) • Z + (2 : R) • X := by
  simp only [isEquitableTriple_iff, two_smul]

/-- Cyclic permutation preserves the equitable triple relations. -/
theorem IsEquitableTriple.cycle {X Y Z : L} (h : IsEquitableTriple X Y Z) :
    IsEquitableTriple Y Z X :=
  ⟨h.2.1, h.2.2, h.1⟩

/-- A Lie algebra homomorphism maps an equitable triple to an equitable triple. -/
theorem IsEquitableTriple.map {R L' : Type*} [CommRing R] [LieAlgebra R L] [LieRing L']
    [LieAlgebra R L'] {X Y Z : L} (h : IsEquitableTriple X Y Z) (φ : L →ₗ⁅R⁆ L') :
    IsEquitableTriple (φ X) (φ Y) (φ Z) := by
  rw [isEquitableTriple_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [← LieHom.map_lie, h.1, map_add, map_nsmul, map_nsmul]
  · rw [← LieHom.map_lie, h.2.1, map_add, map_nsmul, map_nsmul]
  · rw [← LieHom.map_lie, h.2.2, map_add, map_nsmul, map_nsmul]

end EquitableTriple

end LieAlgebra

namespace IsSl2Triple

/-- Every `sl₂`-triple `(h, e, f)` in a Lie ring yields the equitable triple
`(2 • e - h, -(2 • f) - h, h)`. -/
theorem isEquitableTriple_of_sl2 {L : Type*} [LieRing L] {h e f : L} (t : IsSl2Triple h e f) :
    LieAlgebra.IsEquitableTriple (2 • e - h) (-(2 • f) - h) h := by
  rw [LieAlgebra.isEquitableTriple_iff]
  have hef : ⁅e, f⁆ = h := t.lie_e_f
  have hhe : ⁅h, e⁆ = 2 • e := t.lie_h_e_nsmul
  have hhf : ⁅h, f⁆ = -(2 • f) := t.lie_h_f_nsmul
  have heh : ⁅e, h⁆ = -(2 • e) := by rw [← lie_skew, hhe]
  have hfh : ⁅f, h⁆ = 2 • f := by rw [← lie_skew, hhf, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_lie, lie_sub, nsmul_lie, lie_nsmul, lie_neg, lie_self,
      hef, heh, hhf, sub_zero]
    abel
  · simp only [sub_lie, neg_lie, nsmul_lie, lie_self, hfh, sub_zero]
    abel
  · simp only [lie_sub, lie_nsmul, lie_self, hhe, sub_zero]
    abel

/-- Rotating signs of `e` and `f` in an `sl₂`-triple `(h, e, f)` yields the Cartan-first equitable
triple `(h, -(2 • e) - h, 2 • f - h)`. -/
theorem isEquitableTriple_cartan_of_sl2 {L : Type*} [LieRing L] {h e f : L}
    (t : IsSl2Triple h e f) :
    LieAlgebra.IsEquitableTriple h (-(2 • e) - h) (2 • f - h) := by
  have t' : IsSl2Triple h (-e) (-f) :=
    { h_ne_zero := t.h_ne_zero
      lie_e_f := by simp [t.lie_e_f]
      lie_h_e_nsmul := by simp [t.lie_h_e_nsmul]
      lie_h_f_nsmul := by simp [t.lie_h_f_nsmul] }
  simpa [smul_neg] using t'.isEquitableTriple_of_sl2.cycle.cycle

end IsSl2Triple

/-! ### Universal property of an equitable basis -/

namespace LieAlgebra

section EquitableBasis

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Universal property of an equitable basis**: any `Fin 3`-basis of a Lie algebra `L` over `R`
satisfying the equitable triple relations induces a Lie algebra homomorphism `L →ₗ⁅R⁆ L'`
sending the basis vectors to any equitable triple `(X, Y, Z)` in `L'`. -/
noncomputable def lieHomOfEquitableBasis {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (b : Module.Basis (Fin 3) R L)
    (hb : IsEquitableTriple (b 0) (b 1) (b 2)) {X Y Z : L'} (hXYZ : IsEquitableTriple X Y Z) :
    L →ₗ⁅R⁆ L' :=
  { b.constr R ![X, Y, Z] with
    map_lie' := by
      set φ := b.constr R ![X, Y, Z] with hφ
      have h0 : φ (b 0) = X := by rw [hφ, Module.Basis.constr_basis]; rfl
      have h1 : φ (b 1) = Y := by rw [hφ, Module.Basis.constr_basis]; rfl
      have h2 : φ (b 2) = Z := by rw [hφ, Module.Basis.constr_basis]; rfl
      rw [isEquitableTriple_iff_smul R] at hb hXYZ
      have hb01 : ⁅b 0, b 1⁆ = (2 : R) • b 0 + (2 : R) • b 1 := hb.1
      have hb12 : ⁅b 1, b 2⁆ = (2 : R) • b 1 + (2 : R) • b 2 := hb.2.1
      have hb20 : ⁅b 2, b 0⁆ = (2 : R) • b 2 + (2 : R) • b 0 := hb.2.2
      have hb10 : ⁅b 1, b 0⁆ = -((2 : R) • b 0 + (2 : R) • b 1) := by rw [← hb01, lie_skew]
      have hb21 : ⁅b 2, b 1⁆ = -((2 : R) • b 1 + (2 : R) • b 2) := by rw [← hb12, lie_skew]
      have hb02 : ⁅b 0, b 2⁆ = -((2 : R) • b 2 + (2 : R) • b 0) := by rw [← hb20, lie_skew]
      have hXY : ⁅X, Y⁆ = (2 : R) • X + (2 : R) • Y := hXYZ.1
      have hYZ : ⁅Y, Z⁆ = (2 : R) • Y + (2 : R) • Z := hXYZ.2.1
      have hZX : ⁅Z, X⁆ = (2 : R) • Z + (2 : R) • X := hXYZ.2.2
      have hYX : ⁅Y, X⁆ = -((2 : R) • X + (2 : R) • Y) := by rw [← hXY, lie_skew]
      have hZY : ⁅Z, Y⁆ = -((2 : R) • Y + (2 : R) • Z) := by rw [← hYZ, lie_skew]
      have hXZ : ⁅X, Z⁆ = -((2 : R) • Z + (2 : R) • X) := by rw [← hZX, lie_skew]
      have key : ∀ i j : Fin 3, φ ⁅b i, b j⁆ = ⁅φ (b i), φ (b j)⁆ := by
        have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
        intro i j
        rcases hcases i with rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl <;>
          simp only [hb01, hb10, hb12, hb21, hb20, hb02, h0, h1, h2, lie_self, map_zero, map_neg,
            map_add, map_smul, hXY, hYX, hYZ, hZY, hZX, hXZ]
      have hB : LinearMap.compr₂ (LieAlgebra.ad R L).toLinearMap φ =
          LinearMap.compl₂ ((LieAlgebra.ad R L').toLinearMap ∘ₗ φ) φ :=
        LinearMap.ext_basis b b (by simpa using key)
      intro x y
      simpa using DFunLike.congr_fun (DFunLike.congr_fun hB x) y }

/-- Application of `LieAlgebra.lieHomOfEquitableBasis` to basis vectors. -/
theorem lieHomOfEquitableBasis_apply {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (b : Module.Basis (Fin 3) R L)
    (hb : IsEquitableTriple (b 0) (b 1) (b 2)) {X Y Z : L'} (hXYZ : IsEquitableTriple X Y Z)
    (i : Fin 3) :
    lieHomOfEquitableBasis b hb hXYZ (b i) = ![X, Y, Z] i :=
  Module.Basis.constr_basis b R ![X, Y, Z] i

end EquitableBasis

end LieAlgebra

/-! ### Equitable basis and universal property of `SpecialLinear.sl (Fin 2) K` -/

namespace LieAlgebra.SpecialLinear

open TauCeti

section SlFinTwoEquitable

/-- The first equitable generator `X = 2e - h` of `SpecialLinear.sl (Fin 2) R`. -/
noncomputable def slFinTwoEquitX (R : Type*) [CommRing R] : sl (Fin 2) R :=
  (2 : R) • slFinTwoBasis R 0 - slFinTwoBasis R 2

/-- The second equitable generator `Y = -2f - h` of `SpecialLinear.sl (Fin 2) R`. -/
noncomputable def slFinTwoEquitY (R : Type*) [CommRing R] : sl (Fin 2) R :=
  -((2 : R) • slFinTwoBasis R 1) - slFinTwoBasis R 2

/-- The third equitable generator `Z = h` of `SpecialLinear.sl (Fin 2) R`. -/
noncomputable def slFinTwoEquitZ (R : Type*) [CommRing R] : sl (Fin 2) R :=
  slFinTwoBasis R 2

/-- Definitional formula for `LieAlgebra.SpecialLinear.slFinTwoEquitX`. -/
theorem slFinTwoEquitX_def (R : Type*) [CommRing R] :
    slFinTwoEquitX R = (2 : R) • slFinTwoBasis R 0 - slFinTwoBasis R 2 :=
  (rfl)

/-- Definitional formula for `LieAlgebra.SpecialLinear.slFinTwoEquitY`. -/
theorem slFinTwoEquitY_def (R : Type*) [CommRing R] :
    slFinTwoEquitY R = -((2 : R) • slFinTwoBasis R 1) - slFinTwoBasis R 2 :=
  (rfl)

/-- Definitional formula for `LieAlgebra.SpecialLinear.slFinTwoEquitZ`. -/
theorem slFinTwoEquitZ_def (R : Type*) [CommRing R] :
    slFinTwoEquitZ R = slFinTwoBasis R 2 :=
  (rfl)

/-- The canonical equitable triple `(X, Y, Z)` of `SpecialLinear.sl (Fin 2) R` satisfies the
equitable relations over any commutative ring `R`. -/
theorem isEquitableTriple_slFinTwoEquit (R : Type*) [CommRing R] :
    IsEquitableTriple (slFinTwoEquitX R) (slFinTwoEquitY R) (slFinTwoEquitZ R) := by
  rw [slFinTwoEquitX_def, slFinTwoEquitY_def, slFinTwoEquitZ_def,
    isEquitableTriple_iff_smul R]
  have hef : ⁅slFinTwoBasis R 0, slFinTwoBasis R 1⁆ = slFinTwoBasis R 2 :=
    lie_slFinTwoBasis_zero_one R
  have hhe : ⁅slFinTwoBasis R 2, slFinTwoBasis R 0⁆ = (2 : R) • slFinTwoBasis R 0 :=
    lie_slFinTwoBasis_two_zero R
  have hhf : ⁅slFinTwoBasis R 2, slFinTwoBasis R 1⁆ = -((2 : R) • slFinTwoBasis R 1) :=
    lie_slFinTwoBasis_two_one R
  have heh : ⁅slFinTwoBasis R 0, slFinTwoBasis R 2⁆ = -((2 : R) • slFinTwoBasis R 0) := by
    rw [← lie_skew, hhe]
  have hfh : ⁅slFinTwoBasis R 1, slFinTwoBasis R 2⁆ = (2 : R) • slFinTwoBasis R 1 := by
    rw [← lie_skew, hhf, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_lie, lie_sub, smul_lie, lie_smul, lie_neg, lie_self,
      hef, heh, hhf, sub_zero]
    module
  · simp only [sub_lie, neg_lie, smul_lie, lie_self, hfh, sub_zero]
    module
  · simp only [lie_sub, lie_smul, lie_self, hhe, sub_zero]
    module

/-- Expression of the standard Cartan element `h` in terms of the equitable triple. -/
theorem slFinTwoBasis_two_eq_equit (R : Type*) [CommRing R] :
    slFinTwoBasis R 2 = slFinTwoEquitZ R :=
  (slFinTwoEquitZ_def R).symm

section Field

variable (K : Type*) [Field K] [NeZero (2 : K)]

/-- Expression of the standard raising element `e` in terms of the equitable triple. -/
theorem slFinTwoBasis_zero_eq_equit :
    slFinTwoBasis K 0 = (2 : K)⁻¹ • (slFinTwoEquitX K + slFinTwoEquitZ K) := by
  rw [slFinTwoEquitX_def, slFinTwoEquitZ_def, sub_add_cancel, smul_smul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]

/-- Expression of the standard lowering element `f` in terms of the equitable triple. -/
theorem slFinTwoBasis_one_eq_equit :
    slFinTwoBasis K 1 = -((2 : K)⁻¹ • (slFinTwoEquitY K + slFinTwoEquitZ K)) := by
  rw [slFinTwoEquitY_def, slFinTwoEquitZ_def, sub_add_cancel, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]

private theorem linearIndependent_slFinTwoEquit :
    LinearIndependent K ![slFinTwoEquitX K, slFinTwoEquitY K, slFinTwoEquitZ K] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • slFinTwoEquitX K + c 1 • slFinTwoEquitY K + c 2 • slFinTwoEquitZ K = 0 at hc
  rw [slFinTwoEquitX_def, slFinTwoEquitY_def, slFinTwoEquitZ_def] at hc
  have hsum :
      ((2 : K) * c 0) • slFinTwoBasis K 0 + (-((2 : K) * c 1)) • slFinTwoBasis K 1 +
        (c 2 - c 0 - c 1) • slFinTwoBasis K 2 = 0 := by
    rw [← hc]
    module
  have hcomb :
      ∑ i : Fin 3, ![2 * c 0, -(2 * c 1), c 2 - c 0 - c 1] i • slFinTwoBasis K i = 0 := by
    rw [Fin.sum_univ_three]
    exact hsum
  have hzero := Fintype.linearIndependent_iff.mp (slFinTwoBasis K).linearIndependent
    ![2 * c 0, -(2 * c 1), c 2 - c 0 - c 1] hcomb
  have h0 : c 0 = 0 := (mul_eq_zero.mp (hzero 0)).resolve_left (NeZero.ne (2 : K))
  have h1 : c 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (hzero 1))).resolve_left (NeZero.ne (2 : K))
  have h2 : c 2 = 0 := by
    have hz := hzero 2
    change c 2 - c 0 - c 1 = 0 at hz
    rw [h0, h1, sub_zero, sub_zero] at hz
    exact hz
  have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  intro i
  rcases hcases i with rfl | rfl | rfl <;> assumption

private theorem span_slFinTwoEquit_eq_top :
    ⊤ ≤ Submodule.span K (Set.range ![slFinTwoEquitX K, slFinTwoEquitY K, slFinTwoEquitZ K]) := by
  rw [← (slFinTwoBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hcases i with rfl | rfl | rfl
  · rw [slFinTwoBasis_zero_eq_equit]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩))
  · rw [slFinTwoBasis_one_eq_equit]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩)))
  · rw [slFinTwoBasis_two_eq_equit]
    exact Submodule.subset_span ⟨2, rfl⟩

/-- **The equitable basis of `SpecialLinear.sl (Fin 2) K`**, consisting of the equitable triple
`(X, Y, Z) = (2e - h, -2f - h, h)` over any field `K` with `(2 : K) ≠ 0`. -/
noncomputable def slFinTwoEquitableBasis :
    Module.Basis (Fin 3) K (sl (Fin 2) K) :=
  Module.Basis.mk (linearIndependent_slFinTwoEquit K) (span_slFinTwoEquit_eq_top K)

/-- Coordinate formula for `LieAlgebra.SpecialLinear.slFinTwoEquitableBasis`. -/
theorem slFinTwoEquitableBasis_apply (i : Fin 3) :
    slFinTwoEquitableBasis K i = ![slFinTwoEquitX K, slFinTwoEquitY K, slFinTwoEquitZ K] i :=
  Module.Basis.mk_apply (linearIndependent_slFinTwoEquit K) (span_slFinTwoEquit_eq_top K) i

/-- The zeroth vector of `slFinTwoEquitableBasis` is `slFinTwoEquitX`. -/
@[simp]
theorem slFinTwoEquitableBasis_zero : slFinTwoEquitableBasis K 0 = slFinTwoEquitX K :=
  slFinTwoEquitableBasis_apply K 0

/-- The first vector of `slFinTwoEquitableBasis` is `slFinTwoEquitY`. -/
@[simp]
theorem slFinTwoEquitableBasis_one : slFinTwoEquitableBasis K 1 = slFinTwoEquitY K :=
  slFinTwoEquitableBasis_apply K 1

/-- The second vector of `slFinTwoEquitableBasis` is `slFinTwoEquitZ`. -/
@[simp]
theorem slFinTwoEquitableBasis_two : slFinTwoEquitableBasis K 2 = slFinTwoEquitZ K :=
  slFinTwoEquitableBasis_apply K 2

end Field

section Presentation

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- **Universal property of `SpecialLinear.sl (Fin 2) K` in equitable generators**: any
equitable triple `(X, Y, Z)` in a `K`-Lie algebra `L` determines a Lie homomorphism
`SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ L` sending `(slFinTwoEquitX K, slFinTwoEquitY K,
slFinTwoEquitZ K)` to `(X, Y, Z)`. -/
noncomputable def lieHomOfEquitableTriple {L : Type*} [LieRing L] [LieAlgebra K L] {X Y Z : L}
    (hXYZ : IsEquitableTriple X Y Z) : sl (Fin 2) K →ₗ⁅K⁆ L :=
  lieHomOfEquitableBasis (slFinTwoEquitableBasis K)
    (by
      rw [slFinTwoEquitableBasis_zero, slFinTwoEquitableBasis_one, slFinTwoEquitableBasis_two]
      exact isEquitableTriple_slFinTwoEquit K)
    hXYZ

/-- Application of `LieAlgebra.SpecialLinear.lieHomOfEquitableTriple` to the equitable basis
vectors. -/
theorem lieHomOfEquitableTriple_apply_basis {L : Type*} [LieRing L] [LieAlgebra K L]
    {X Y Z : L} (hXYZ : IsEquitableTriple X Y Z) (i : Fin 3) :
    lieHomOfEquitableTriple (K := K) hXYZ (slFinTwoEquitableBasis K i) = ![X, Y, Z] i :=
  lieHomOfEquitableBasis_apply _ _ hXYZ i

/-- `LieAlgebra.SpecialLinear.lieHomOfEquitableTriple` sends `slFinTwoEquitX K` to `X`. -/
@[simp]
theorem lieHomOfEquitableTriple_apply_x {L : Type*} [LieRing L] [LieAlgebra K L] {X Y Z : L}
    (hXYZ : IsEquitableTriple X Y Z) :
    lieHomOfEquitableTriple (K := K) hXYZ (slFinTwoEquitX K) = X := by
  simpa using lieHomOfEquitableTriple_apply_basis (K := K) hXYZ 0

/-- `LieAlgebra.SpecialLinear.lieHomOfEquitableTriple` sends `slFinTwoEquitY K` to `Y`. -/
@[simp]
theorem lieHomOfEquitableTriple_apply_y {L : Type*} [LieRing L] [LieAlgebra K L] {X Y Z : L}
    (hXYZ : IsEquitableTriple X Y Z) :
    lieHomOfEquitableTriple (K := K) hXYZ (slFinTwoEquitY K) = Y := by
  simpa using lieHomOfEquitableTriple_apply_basis (K := K) hXYZ 1

/-- `LieAlgebra.SpecialLinear.lieHomOfEquitableTriple` sends `slFinTwoEquitZ K` to `Z`. -/
@[simp]
theorem lieHomOfEquitableTriple_apply_z {L : Type*} [LieRing L] [LieAlgebra K L] {X Y Z : L}
    (hXYZ : IsEquitableTriple X Y Z) :
    lieHomOfEquitableTriple (K := K) hXYZ (slFinTwoEquitZ K) = Z := by
  simpa using lieHomOfEquitableTriple_apply_basis (K := K) hXYZ 2

/-- Two Lie algebra homomorphisms out of `SpecialLinear.sl (Fin 2) K` agreeing on the three
equitable generators `slFinTwoEquitX K`, `slFinTwoEquitY K`, `slFinTwoEquitZ K` are equal. -/
theorem lieHom_ext_equitable {L : Type*} [LieRing L] [LieAlgebra K L]
    {φ ψ : sl (Fin 2) K →ₗ⁅K⁆ L}
    (hx : φ (slFinTwoEquitX K) = ψ (slFinTwoEquitX K))
    (hy : φ (slFinTwoEquitY K) = ψ (slFinTwoEquitY K))
    (hz : φ (slFinTwoEquitZ K) = ψ (slFinTwoEquitZ K)) : φ = ψ := by
  have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hlin : (φ : sl (Fin 2) K →ₗ[K] L) = ψ :=
    Module.Basis.ext (slFinTwoEquitableBasis K) fun i ↦ by
      rcases hcases i with rfl | rfl | rfl
      · simpa using hx
      · simpa using hy
      · simpa using hz
  exact LieHom.ext fun x ↦ LinearMap.congr_fun hlin x

/-- **Converse presentation equivalence**: if a Lie algebra `L` over `K` admits a `Fin 3`-basis
whose elements form an equitable triple, then `L` is isomorphic as a `K`-Lie algebra to
`SpecialLinear.sl (Fin 2) K`. -/
noncomputable def lieEquivSlFinTwoOfEquitableBasis {L : Type*} [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) (hb : IsEquitableTriple (b 0) (b 1) (b 2)) :
    L ≃ₗ⁅K⁆ sl (Fin 2) K :=
  let φ : L →ₗ⁅K⁆ sl (Fin 2) K :=
    lieHomOfEquitableBasis b hb (isEquitableTriple_slFinTwoEquit K)
  let ψ : sl (Fin 2) K →ₗ⁅K⁆ L := lieHomOfEquitableTriple (K := K) hb
  { φ with
    invFun := ψ
    left_inv := fun x ↦ by
      have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      have hcomp : ((ψ.comp φ : L →ₗ⁅K⁆ L) : L →ₗ[K] L) = LinearMap.id :=
        Module.Basis.ext b fun i ↦ by
          change ψ (φ (b i)) = b i
          rcases hcases i with rfl | rfl | rfl
          · simp [φ, ψ, lieHomOfEquitableBasis_apply]
          · simp [φ, ψ, lieHomOfEquitableBasis_apply]
          · simp [φ, ψ, lieHomOfEquitableBasis_apply]
      exact LinearMap.congr_fun hcomp x
    right_inv := fun y ↦ by
      have hcomp : φ.comp ψ = LieHom.id := by
        refine lieHom_ext_equitable ?_ ?_ ?_
        · simp [φ, ψ, lieHomOfEquitableBasis_apply]
        · simp [φ, ψ, lieHomOfEquitableBasis_apply]
        · simp [φ, ψ, lieHomOfEquitableBasis_apply]
      exact LieHom.congr_fun hcomp y }

/-- Forward application of `lieEquivSlFinTwoOfEquitableBasis` on the zeroth basis vector. -/
@[simp]
theorem lieEquivSlFinTwoOfEquitableBasis_apply_zero {L : Type*} [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) (hb : IsEquitableTriple (b 0) (b 1) (b 2)) :
    lieEquivSlFinTwoOfEquitableBasis b hb (b 0) = slFinTwoEquitX K :=
  lieHomOfEquitableBasis_apply b hb (isEquitableTriple_slFinTwoEquit K) 0

/-- Forward application of `lieEquivSlFinTwoOfEquitableBasis` on the first basis vector. -/
@[simp]
theorem lieEquivSlFinTwoOfEquitableBasis_apply_one {L : Type*} [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) (hb : IsEquitableTriple (b 0) (b 1) (b 2)) :
    lieEquivSlFinTwoOfEquitableBasis b hb (b 1) = slFinTwoEquitY K :=
  lieHomOfEquitableBasis_apply b hb (isEquitableTriple_slFinTwoEquit K) 1

/-- Forward application of `lieEquivSlFinTwoOfEquitableBasis` on the second basis vector. -/
@[simp]
theorem lieEquivSlFinTwoOfEquitableBasis_apply_two {L : Type*} [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) (hb : IsEquitableTriple (b 0) (b 1) (b 2)) :
    lieEquivSlFinTwoOfEquitableBasis b hb (b 2) = slFinTwoEquitZ K :=
  lieHomOfEquitableBasis_apply b hb (isEquitableTriple_slFinTwoEquit K) 2

/-- Inverse application of `lieEquivSlFinTwoOfEquitableBasis` on `slFinTwoEquitX K`. -/
@[simp]
theorem lieEquivSlFinTwoOfEquitableBasis_symm_apply_x {L : Type*} [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) (hb : IsEquitableTriple (b 0) (b 1) (b 2)) :
    (lieEquivSlFinTwoOfEquitableBasis b hb).symm (slFinTwoEquitX K) = b 0 := by
  apply (lieEquivSlFinTwoOfEquitableBasis b hb).injective
  simp

/-- Inverse application of `lieEquivSlFinTwoOfEquitableBasis` on `slFinTwoEquitY K`. -/
@[simp]
theorem lieEquivSlFinTwoOfEquitableBasis_symm_apply_y {L : Type*} [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) (hb : IsEquitableTriple (b 0) (b 1) (b 2)) :
    (lieEquivSlFinTwoOfEquitableBasis b hb).symm (slFinTwoEquitY K) = b 1 := by
  apply (lieEquivSlFinTwoOfEquitableBasis b hb).injective
  simp

/-- Inverse application of `lieEquivSlFinTwoOfEquitableBasis` on `slFinTwoEquitZ K`. -/
@[simp]
theorem lieEquivSlFinTwoOfEquitableBasis_symm_apply_z {L : Type*} [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) (hb : IsEquitableTriple (b 0) (b 1) (b 2)) :
    (lieEquivSlFinTwoOfEquitableBasis b hb).symm (slFinTwoEquitZ K) = b 2 := by
  apply (lieEquivSlFinTwoOfEquitableBasis b hb).injective
  simp

end Presentation

end SlFinTwoEquitable

end LieAlgebra.SpecialLinear

/-! ### Rescaled standard `sl₂`-module basis (Humphreys §7.2) -/

namespace LieModule

open LieAlgebra TauCeti TauCeti.Sl2Std

section ScaledBasis

variable (K : Type*) [Field K] [CharZero K] (d : ℕ)

/-- **Binomial-rescaled standard basis of `V(d)`**, defined by
`wᵢ = (d choose i) • vᵢ` so that `e · wᵢ = (d - i + 1) • wᵢ₋₁`,
`f · wᵢ = (i + 1) • wᵢ₊₁`, and `h · wᵢ = (d - 2i) • wᵢ`. -/
noncomputable def sl2StdScaledBasis : Module.Basis (Fin (d + 1)) K (Sl2Std K d) :=
  (basis K d).unitsSMul fun i ↦
    Units.mk0 (d.choose (i : ℕ) : K)
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne')

variable {K d}

/-- The `i`-th vector of `LieModule.sl2StdScaledBasis` is `(d choose i) • basis K d i`. -/
theorem sl2StdScaledBasis_eq (i : Fin (d + 1)) :
    sl2StdScaledBasis K d i = (d.choose (i : ℕ) : K) • basis K d i := by
  rw [sl2StdScaledBasis, Module.Basis.unitsSMul_apply]
  rfl

/-- Action of the Cartan operator `diag` on `sl2StdScaledBasis`: `h · wᵢ = (d - 2i) • wᵢ`. -/
theorem diag_sl2StdScaledBasis (i : Fin (d + 1)) :
    diag K d (sl2StdScaledBasis K d i) = ((d : K) - 2 * (i : ℕ)) • sl2StdScaledBasis K d i := by
  rw [sl2StdScaledBasis_eq, map_smul, diag_basis, smul_comm]

/-- Action of the lowering operator `lower` on `sl2StdScaledBasis`:
`f · wᵢ = (i + 1) • wᵢ₊₁` for `i < d`, and `0` at `i = d`. -/
theorem lower_sl2StdScaledBasis (i : Fin (d + 1)) :
    lower K d (sl2StdScaledBasis K d i) =
      if h : (i : ℕ) < d then
        (((i : ℕ) : K) + 1) • sl2StdScaledBasis K d ⟨(i : ℕ) + 1, by omega⟩
      else 0 := by
  rw [sl2StdScaledBasis_eq, map_smul]
  split_ifs with h
  · rw [lower_basis i h, sl2StdScaledBasis_eq, smul_smul, smul_smul]
    congr 1
    have hchoose := Nat.choose_succ_right_eq d (i : ℕ)
    have hcast := congrArg (Nat.cast (R := K)) hchoose
    push_cast [Nat.cast_sub (le_of_lt h)] at hcast
    linear_combination -hcast
  · have hi : i = Fin.last d := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    rw [hi, lower_basis_last, smul_zero]

/-- Action of the raising operator `raise` on `sl2StdScaledBasis`:
`e · wᵢ = (d - i + 1) • wᵢ₋₁` for `0 < i`, and `0` at `i = 0`. -/
theorem raise_sl2StdScaledBasis (i : Fin (d + 1)) :
    raise K d (sl2StdScaledBasis K d i) =
      if h : 0 < (i : ℕ) then
        ((d : K) - (i : ℕ) + 1) • sl2StdScaledBasis K d ⟨(i : ℕ) - 1, by omega⟩
      else 0 := by
  rw [sl2StdScaledBasis_eq, map_smul]
  split_ifs with h
  · rw [raise_basis i, sl2StdScaledBasis_eq, smul_smul, smul_smul]
    congr 1
    have hchoose := Nat.choose_succ_right_eq d ((i : ℕ) - 1)
    have hsub1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
    have hsub2 : d - ((i : ℕ) - 1) = d - (i : ℕ) + 1 := by omega
    rw [hsub1, hsub2] at hchoose
    have hcast := congrArg (Nat.cast (R := K)) hchoose
    have hile : (i : ℕ) ≤ d := by omega
    push_cast [Nat.cast_sub hile] at hcast
    linear_combination hcast
  · have hi : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hi, raise_basis_zero, smul_zero]

end ScaledBasis

/-! ### Even and odd parity submodules of `sl (Fin 2) K`-modules -/

section ParitySubmodules

open Module

variable (K V : Type*) [CommRing K] [Nontrivial K] [AddCommGroup V] [Module K V]
  [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
  [LieModule K (SpecialLinear.sl (Fin 2) K) V]

private noncomputable def slFinTwoLieSubmoduleOfStable (S : Submodule K V)
    (he : ∀ v ∈ S, ⁅slFinTwoBasis K 0, v⁆ ∈ S)
    (hf : ∀ v ∈ S, ⁅slFinTwoBasis K 1, v⁆ ∈ S) :
    LieSubmodule K (SpecialLinear.sl (Fin 2) K) V :=
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  lieSubmoduleOrderIsoOfEqTop
    (toLieSubalgebra_isSl2Triple_single_eq_top (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1))
    (t.lieSubmoduleOfStable S
      (fun m hm ↦ by simpa [slFinTwoBasis_zero] using he m hm)
      (fun m hm ↦ by simpa [slFinTwoBasis_one] using hf m hm))

private theorem slFinTwoLieSubmoduleOfStable_toSubmodule (S : Submodule K V)
    {he : ∀ v ∈ S, ⁅slFinTwoBasis K 0, v⁆ ∈ S}
    {hf : ∀ v ∈ S, ⁅slFinTwoBasis K 1, v⁆ ∈ S} :
    (slFinTwoLieSubmoduleOfStable K V S he hf).toSubmodule = S := by
  simp only [slFinTwoLieSubmoduleOfStable, lieSubmoduleOrderIsoOfEqTop_apply_toSubmodule,
    IsSl2Triple.lieSubmoduleOfStable_toSubmodule]

private noncomputable def sl2ParitySubmodule (r : ℤ) :
    LieSubmodule K (SpecialLinear.sl (Fin 2) K) V :=
  let S : Submodule K V :=
    ⨆ k : ℤ, (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2)).eigenspace
      ((2 * k + r : ℤ) : K)
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have he : S ≤ S.comap (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 0)) := by
    refine iSup_le fun k ↦ Submodule.map_le_iff_le_comap.mp ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.mem_iSup_of_mem (k + 1) ?_
    rw [slFinTwoBasis_two] at hw
    have hmem := lie_mem_eigenspace_add_two t hw
    rw [← slFinTwoBasis_zero, ← slFinTwoBasis_two] at hmem
    simpa only [toEnd_apply_apply,
      show ((2 * k + r : ℤ) : K) + 2 = ((2 * (k + 1) + r : ℤ) : K) by
        push_cast; ring] using hmem
  have hf : S ≤ S.comap (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 1)) := by
    refine iSup_le fun k ↦ Submodule.map_le_iff_le_comap.mp ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.mem_iSup_of_mem (k - 1) ?_
    rw [slFinTwoBasis_two] at hw
    have hmem := lie_mem_eigenspace_sub_two t hw
    rw [← slFinTwoBasis_one, ← slFinTwoBasis_two] at hmem
    simpa only [toEnd_apply_apply,
      show ((2 * k + r : ℤ) : K) - 2 = ((2 * (k - 1) + r : ℤ) : K) by
        push_cast; ring] using hmem
  slFinTwoLieSubmoduleOfStable K V S (fun _ hv ↦ he hv) (fun _ hv ↦ hf hv)

private theorem sl2ParitySubmodule_toSubmodule (r : ℤ) :
    (sl2ParitySubmodule K V r).toSubmodule =
      ⨆ k : ℤ, (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2)).eigenspace
        ((2 * k + r : ℤ) : K) := by
  rw [sl2ParitySubmodule]
  exact slFinTwoLieSubmoduleOfStable_toSubmodule K V _

/-- **The even-weight Lie submodule** of an `sl (Fin 2) K`-module `V`: the span of all
`(2 * k : ℤ)`-eigenspaces of the Cartan generator `h = slFinTwoBasis K 2`. Since `e` shifts weights
by `+2` and `f` by `-2`, this subspace is invariant under `sl (Fin 2) K`. -/
noncomputable def sl2EvenSubmodule : LieSubmodule K (SpecialLinear.sl (Fin 2) K) V :=
  sl2ParitySubmodule K V 0

/-- **The odd-weight Lie submodule** of an `sl (Fin 2) K`-module `V`: the span of all
`(2 * k + 1 : ℤ)`-eigenspaces of the Cartan generator `h = slFinTwoBasis K 2`. Since `e` shifts
weights by `+2` and `f` by `-2`, this subspace is invariant under `sl (Fin 2) K`. -/
noncomputable def sl2OddSubmodule : LieSubmodule K (SpecialLinear.sl (Fin 2) K) V :=
  sl2ParitySubmodule K V 1

/-- The underlying submodule of `LieModule.sl2EvenSubmodule` is the supremum of the even-integer
eigenspaces of `slFinTwoBasis K 2`. -/
@[simp]
theorem sl2EvenSubmodule_toSubmodule :
    (sl2EvenSubmodule K V).toSubmodule =
      ⨆ k : ℤ, (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2)).eigenspace
        ((2 * k : ℤ) : K) := by
  rw [sl2EvenSubmodule]
  simpa only [add_zero] using sl2ParitySubmodule_toSubmodule K V 0

/-- The underlying submodule of `LieModule.sl2OddSubmodule` is the supremum of the odd-integer
eigenspaces of `slFinTwoBasis K 2`. -/
@[simp]
theorem sl2OddSubmodule_toSubmodule :
    (sl2OddSubmodule K V).toSubmodule =
      ⨆ k : ℤ, (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2)).eigenspace
        ((2 * k + 1 : ℤ) : K) := by
  rw [sl2OddSubmodule]
  exact sl2ParitySubmodule_toSubmodule K V 1

variable {K V}

/-- Every eigenvector of `slFinTwoBasis K 2` with eigenvalue `(2 * k : ℤ)` lies in
`LieModule.sl2EvenSubmodule`. -/
theorem mem_sl2EvenSubmodule_of_mem_eigenspace {k : ℤ} {v : V}
    (hv : v ∈ (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2)).eigenspace
      ((2 * k : ℤ) : K)) :
    v ∈ sl2EvenSubmodule K V := by
  rw [← LieSubmodule.mem_toSubmodule, sl2EvenSubmodule_toSubmodule]
  exact Submodule.mem_iSup_of_mem k hv

/-- Every eigenvector of `slFinTwoBasis K 2` with eigenvalue `(2 * k + 1 : ℤ)` lies in
`LieModule.sl2OddSubmodule`. -/
theorem mem_sl2OddSubmodule_of_mem_eigenspace {k : ℤ} {v : V}
    (hv : v ∈ (toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2)).eigenspace
      ((2 * k + 1 : ℤ) : K)) :
    v ∈ sl2OddSubmodule K V := by
  rw [← LieSubmodule.mem_toSubmodule, sl2OddSubmodule_toSubmodule]
  exact Submodule.mem_iSup_of_mem k hv

end ParitySubmodules

/-- **Parity decomposition of finite-dimensional `sl (Fin 2) K`-modules**: over any field `K` of
characteristic zero, every finite-dimensional `sl (Fin 2) K`-module decomposes as the direct sum
of its even-weight and odd-weight Lie submodules. -/
theorem isCompl_sl2EvenSubmodule_sl2OddSubmodule
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    IsCompl (sl2EvenSubmodule K V) (sl2OddSubmodule K V) := by
  let P : ℤ → Submodule K V := fun z ↦
    (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2)).eigenspace (z : K)
  have hP : DirectSum.IsInternal P := isInternal_eigenspace_toEnd_intCast_slFinTwo
  have hQ := hP.iSup_fiber (fun z : ℤ ↦ decide (z % 2 = 0))
  have htrue :
      (⨆ z : ℤ, ⨆ _ : decide (z % 2 = 0) = true, P z) = (sl2EvenSubmodule K V).toSubmodule := by
    rw [sl2EvenSubmodule_toSubmodule]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (iSup_le fun k ↦ ?_)
    · have hz' : z % 2 = 0 := of_decide_eq_true hz
      dsimp only [P]
      exact le_iSup_of_le (z / 2) (by rw [show 2 * (z / 2) = z by omega])
    · dsimp only [P]
      exact le_iSup₂_of_le (2 * k) (decide_eq_true (by omega)) le_rfl
  have hfalse :
      (⨆ z : ℤ, ⨆ _ : decide (z % 2 = 0) = false, P z) = (sl2OddSubmodule K V).toSubmodule := by
    rw [sl2OddSubmodule_toSubmodule]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (iSup_le fun k ↦ ?_)
    · have hz' : z % 2 ≠ 0 := of_decide_eq_false hz
      dsimp only [P]
      exact le_iSup_of_le (z / 2) (by rw [show 2 * (z / 2) + 1 = z by omega])
    · dsimp only [P]
      exact le_iSup₂_of_le (2 * k + 1) (decide_eq_false (by omega)) le_rfl
  have hcompl : IsCompl (⨆ z : ℤ, ⨆ _ : decide (z % 2 = 0) = true, P z)
      (⨆ z : ℤ, ⨆ _ : decide (z % 2 = 0) = false, P z) :=
    hQ.isCompl (i := true) (j := false) (by decide) (by ext b; cases b <;> simp)
  rw [htrue, hfalse] at hcompl
  exact LieSubmodule.isCompl_toSubmodule.mp hcompl

/-! ### Parity-segregated `sl₂`-modules (Funk-Neubauer Lemma 3.7 & Definition 3.8) -/

/-- A finite-dimensional `SpecialLinear.sl (Fin 2) K`-module `V` is **segregated** (also called
equitable-parity or single-parity) if it is nonzero, finite-dimensional, and all its Cartan
weights have the same parity, i.e., either the even-weight Lie submodule or the odd-weight Lie
submodule is all of `V`. -/
def IsSegregatedSl2 (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] : Prop :=
  FiniteDimensional K V ∧ (sl2EvenSubmodule K V = ⊤ ∨ sl2OddSubmodule K V = ⊤) ∧ Nontrivial V

/-- Unfolded characterization of `LieModule.IsSegregatedSl2`. -/
theorem isSegregatedSl2_def (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] :
    IsSegregatedSl2 K V ↔
      FiniteDimensional K V ∧ (sl2EvenSubmodule K V = ⊤ ∨ sl2OddSubmodule K V = ⊤) ∧ Nontrivial V :=
  Iff.rfl

/-- Simp characterization of `LieModule.IsSegregatedSl2` for finite-dimensional modules. -/
@[simp]
theorem isSegregatedSl2_iff (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    IsSegregatedSl2 K V ↔ (sl2EvenSubmodule K V = ⊤ ∨ sl2OddSubmodule K V = ⊤) ∧ Nontrivial V :=
  and_iff_right inferInstance

/-- A segregated `sl (Fin 2) K`-module is nontrivial. -/
theorem IsSegregatedSl2.nontrivial {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (h : IsSegregatedSl2 K V) : Nontrivial V :=
  h.2.2

/-- A segregated `sl (Fin 2) K`-module is finite-dimensional. -/
theorem IsSegregatedSl2.finiteDimensional {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (h : IsSegregatedSl2 K V) :
    FiniteDimensional K V :=
  h.1

/-- **Every finite-dimensional irreducible `sl (Fin 2) K`-module over a field of characteristic
zero is segregated** (Funk-Neubauer 2013, Lemma 3.7): the even-weight Lie submodule is either
`⊤` or `⊥`, and by complementation (`LieModule.isCompl_sl2EvenSubmodule_sl2OddSubmodule`) the latter
forces the odd-weight Lie submodule to be `⊤`. -/
theorem isSegregatedSl2_of_isIrreducible {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V]
    [IsIrreducible K (SpecialLinear.sl (Fin 2) K) V] :
    IsSegregatedSl2 K V := by
  refine (isSegregatedSl2_iff K V).mpr
    ⟨?_, nontrivial_of_isIrreducible K (SpecialLinear.sl (Fin 2) K) V⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top (sl2EvenSubmodule K V) with hbot | htop
  · right
    have hcompl := isCompl_sl2EvenSubmodule_sl2OddSubmodule (K := K) (V := V)
    have hsup := hcompl.sup_eq_top
    rwa [hbot, bot_sup_eq] at hsup
  · exact Or.inl htop

open LieAlgebra TauCeti TauCeti.Sl2Std in
/-- On `Sl2Std K d` with `d` even, every weight `d - 2i` is even, so
`sl2EvenSubmodule K (Sl2Std K d) = ⊤`. -/
theorem sl2EvenSubmodule_sl2Std_eq_top_of_even {K : Type*} [Field K] {d : ℕ} (hd : Even d) :
    sl2EvenSubmodule K (Sl2Std K d) = ⊤ := by
  obtain ⟨m, rfl⟩ := hd
  refine (LieSubmodule.toSubmodule_eq_top _).mp (eq_top_iff.mpr ?_)
  rw [← (basis K (m + m)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine mem_sl2EvenSubmodule_of_mem_eigenspace (k := (m : ℤ) - (i : ℕ)) ?_
  rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, lie_slFinTwoBasis_two, diag_basis]
  congr 1
  push_cast
  ring

open LieAlgebra TauCeti TauCeti.Sl2Std in
/-- On `Sl2Std K d` with `d` odd, every weight `d - 2i` is odd, so
`sl2OddSubmodule K (Sl2Std K d) = ⊤`. -/
theorem sl2OddSubmodule_sl2Std_eq_top_of_odd {K : Type*} [Field K] {d : ℕ} (hd : Odd d) :
    sl2OddSubmodule K (Sl2Std K d) = ⊤ := by
  obtain ⟨m, rfl⟩ := hd
  refine (LieSubmodule.toSubmodule_eq_top _).mp (eq_top_iff.mpr ?_)
  rw [← (basis K (2 * m + 1)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine mem_sl2OddSubmodule_of_mem_eigenspace (k := (m : ℤ) - (i : ℕ)) ?_
  rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, lie_slFinTwoBasis_two, diag_basis]
  congr 1
  push_cast
  ring

open LieAlgebra TauCeti in
/-- Every standard `sl₂`-module `Sl2Std K d` over any field `K` is segregated. -/
theorem isSegregatedSl2_sl2Std {K : Type*} [Field K] {d : ℕ} :
    IsSegregatedSl2 K (Sl2Std K d) := by
  refine (isSegregatedSl2_iff K (Sl2Std K d)).mpr ⟨?_, inferInstance⟩
  rcases Nat.even_or_odd d with hd | hd
  · exact Or.inl (sl2EvenSubmodule_sl2Std_eq_top_of_even hd)
  · exact Or.inr (sl2OddSubmodule_sl2Std_eq_top_of_odd hd)

/-! ### Non-vacuity and sharpness witnesses -/

/-- **Positive witness**: the 3-dimensional standard module `Sl2Std ℚ 2` is segregated. -/
theorem isSegregatedSl2_sl2Std_two :
    IsSegregatedSl2 ℚ (Sl2Std ℚ 2) :=
  isSegregatedSl2_sl2Std

/-- **Negative sharpness witness**: the direct product `Sl2Std ℚ 1 × Sl2Std ℚ 2` mixes odd and even
weights (`1` on the first factor and `2` on the second), so it is not segregated. -/
theorem not_isSegregatedSl2_sl2Std_one_prod_two :
    ¬ IsSegregatedSl2 ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2) := by
  intro hseg
  rcases (isSegregatedSl2_iff ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2)).mp hseg with ⟨hpar, _⟩
  have hcompl := isCompl_sl2EvenSubmodule_sl2OddSubmodule (K := ℚ) (V := Sl2Std ℚ 1 × Sl2Std ℚ 2)
  have hodd_mem : ((Sl2Std.basis ℚ 1 0, (0 : Sl2Std ℚ 2)) : Sl2Std ℚ 1 × Sl2Std ℚ 2) ∈
      sl2OddSubmodule ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2) := by
    refine mem_sl2OddSubmodule_of_mem_eigenspace (k := 0) ?_
    rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, lie_prod_apply,
      Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basis, lie_zero]
    ext
    · simp
    · simp
  have heven_mem : (((0 : Sl2Std ℚ 1), Sl2Std.basis ℚ 2 0) : Sl2Std ℚ 1 × Sl2Std ℚ 2) ∈
      sl2EvenSubmodule ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2) := by
    refine mem_sl2EvenSubmodule_of_mem_eigenspace (k := 1) ?_
    rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, lie_prod_apply,
      lie_zero, Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basis]
    ext
    · simp
    · simp
  have hodd_ne : (Sl2Std.basis ℚ 1 0, (0 : Sl2Std ℚ 2)) ≠ 0 := by
    intro h0
    exact (Sl2Std.basis ℚ 1).ne_zero 0 (congrArg Prod.fst h0)
  have heven_ne : ((0 : Sl2Std ℚ 1), Sl2Std.basis ℚ 2 0) ≠ 0 := by
    intro h0
    exact (Sl2Std.basis ℚ 2).ne_zero 0 (congrArg Prod.snd h0)
  rcases hpar with heven_top | hodd_top
  · have hmem : (Sl2Std.basis ℚ 1 0, (0 : Sl2Std ℚ 2)) ∈
        sl2EvenSubmodule ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2) ⊓
          sl2OddSubmodule ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2) :=
      ⟨by rw [heven_top]; exact LieSubmodule.mem_top _, hodd_mem⟩
    rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hmem
    exact hodd_ne hmem
  · have hmem : ((0 : Sl2Std ℚ 1), Sl2Std.basis ℚ 2 0) ∈
        sl2EvenSubmodule ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2) ⊓
          sl2OddSubmodule ℚ (Sl2Std ℚ 1 × Sl2Std ℚ 2) :=
      ⟨heven_mem, by rw [hodd_top]; exact LieSubmodule.mem_top _⟩
    rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hmem
    exact heven_ne hmem

end LieModule
