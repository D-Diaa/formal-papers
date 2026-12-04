module

public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import Mathlib.Tactic.Abel

/-!
# Semistrict Lie Two-Algebras, Chevalley–Eilenberg Three-Cocycles, and String Two-Algebras

This module develops the algebraic theory of semistrict `2`-term $L_\infty$-algebras (Lie
`2`-algebras in the sense of Baez–Crans and Lada–Stasheff), their weak `1`-morphisms, their
cohomological classification in the skeletal case via the Chevalley–Eilenberg complex, and the
construction of string Lie `2`-algebras from invariant symmetric bilinear forms:

1. **Semistrict `2`-term $L_\infty$-algebras**: `DifferentialGraded.LieTwoAlgebra`, packaging
   `(d₁, l₂, l₂Mixed, l₃)` on `(L₀, L₁)` subject to `d₁`-equivariance, the Peiffer homotopy law,
   homotopy Jacobi on `L₀`, homotopy module compatibility on `L₀ × L₁`, and the `4`-ary strong
   homotopy Jacobiator identity (`jacobiator_four`), together with strict (`l₃ = 0`) and skeletal
   (`d₁ = 0`) predicates and ordinary Lie algebra embeddings (`LieTwoAlgebra.ofLieAlgebra`).
2. **Chevalley–Eilenberg `3`-cocycles and skeletal Lie `2`-algebras**: explicit `4`-tuple expansion
   `DifferentialGraded.ceDiffThree_apply_four` of `TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ`,
   construction `DifferentialGraded.LieTwoAlgebra.skeletalOfCocycle` from any `3`-cocycle `d μ = 0`,
   and the exact iff `DifferentialGraded.ceDiffThree_eq_zero_iff_jacobiator_four`.
3. **Cartan `3`-cocycles and string Lie `2`-algebras**: given a Lie algebra `L₀` and a symmetric
   ad-invariant bilinear form `k : L₀ →ₗ[R] L₀ →ₗ[R] R` satisfying `k ⁅x, y⁆ y = 0` (automatic
   under `[NoZeroSMulDivisors ℕ R]`), constructs the alternating Cartan `3`-form
   `DifferentialGraded.cartanThreeForm` (`(x, y, z) ↦ k ⁅x, y⁆ z`), proves its `4`-ary cocycle
   vanishing, and builds `DifferentialGraded.LieTwoAlgebra.stringLieTwoAlgebra`.
4. **Weak morphisms (`LieTwoHom`) and skeletal coboundary equivalences**:
   `DifferentialGraded.LieTwoHom` `(f₀, f₁, f₂)`, identity and composition (`LieTwoHom.comp`), and
   `DifferentialGraded.skeletalGaugeHom_iff_ceDiffTwo`, proving that `(id, id, f₂)` is a weak
   morphism from `(L₀, L₁, μ)` to `(L₀, L₁, μ')` iff `μ - μ' = d f₂`.

## Main declarations

* `DifferentialGraded.LieTwoAlgebra`, `DifferentialGraded.LieTwoAlgebra.IsStrict`,
  `DifferentialGraded.LieTwoAlgebra.IsSkeletal`, `DifferentialGraded.lieBracketAlt`,
  `DifferentialGraded.LieTwoAlgebra.ofLieAlgebra`.
* `DifferentialGraded.ceDiffThree_apply_four`,
  `DifferentialGraded.ceDiffThree_eq_zero_iff_jacobiator_four`,
  `DifferentialGraded.LieTwoAlgebra.skeletalOfCocycle`.
* `DifferentialGraded.IsInvariantSymmBilinear`, `DifferentialGraded.cartanThreeForm`,
  `DifferentialGraded.cartanThreeForm_jacobiator_four`,
  `DifferentialGraded.LieTwoAlgebra.stringLieTwoAlgebra`.
* `DifferentialGraded.LieTwoHom`, `DifferentialGraded.LieTwoHom.id`,
  `DifferentialGraded.LieTwoHom.comp`, `DifferentialGraded.skeletalGaugeHom_iff_ceDiffTwo`.
-/

public section

open AlternatingMap Fin

namespace DifferentialGraded

/-! ### Semistrict `2`-term $L_\infty$-algebras (`LieTwoAlgebra`) -/

section Defs

/-- A semistrict `2`-term $L_\infty$-algebra (`Lie 2-algebra`) over a commutative ring `R`,
concentrated in degrees `0` (`L₀`) and `1` (`L₁`), equipped with unary differential
`d₁ : L₁ →ₗ[R] L₀`, binary brackets `l₂` on `L₀` and `l₂Mixed` on `L₀ × L₁`, and ternary
Jacobiator `l₃ : L₀ [⋀^Fin 3]→ₗ[R] L₁`. -/
structure LieTwoAlgebra (R L₀ L₁ : Type*) [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁] where
  /-- Unary bracket `[-]_1 : L₁ →ₗ[R] L₀` of degree `-1`. -/
  d₁ : L₁ →ₗ[R] L₀
  /-- Alternating binary bracket `[-, -]_2 : L₀ [⋀^Fin 2]→ₗ[R] L₀` in degree `0`. -/
  l₂ : L₀ [⋀^Fin 2]→ₗ[R] L₀
  /-- Mixed binary bracket `[-, -]_2 : L₀ →ₗ[R] L₁ →ₗ[R] L₁` of `L₀` on `L₁`. -/
  l₂Mixed : L₀ →ₗ[R] L₁ →ₗ[R] L₁
  /-- Alternating ternary Jacobiator `[-, -, -]_3 : L₀ [⋀^Fin 3]→ₗ[R] L₁` of degree `+1`. -/
  l₃ : L₀ [⋀^Fin 3]→ₗ[R] L₁
  /-- `2`-ary homotopy identity in degree `0`: `d₁ [x, m]₂ = [x, d₁ m]₂`. -/
  d₁_mixed (x : L₀) (m : L₁) : d₁ (l₂Mixed x m) = l₂ ![x, d₁ m]
  /-- `2`-ary Peiffer homotopy identity in degree `1`: `[d₁ m, n]₂ + [d₁ n, m]₂ = 0`. -/
  mixed_d₁ (m n : L₁) : l₂Mixed (d₁ m) n + l₂Mixed (d₁ n) m = 0
  /-- `3`-ary homotopy Jacobi identity on `L₀`:
  `[[x, y]₂, z]₂ + [[y, z]₂, x]₂ + [[z, x]₂, y]₂ = d₁ [x, y, z]₃`. -/
  jacobi_l₀ (x y z : L₀) :
    l₂ ![l₂ ![x, y], z] + l₂ ![l₂ ![y, z], x] + l₂ ![l₂ ![z, x], y] = d₁ (l₃ ![x, y, z])
  /-- `3`-ary homotopy representation identity on `L₀ × L₀ × L₁`:
  `[[x, y]₂, m]₂ - [x, [y, m]₂]₂ + [y, [x, m]₂]₂ = [x, y, d₁ m]₃`. -/
  jacobi_mixed (x y : L₀) (m : L₁) :
    l₂Mixed (l₂ ![x, y]) m - l₂Mixed x (l₂Mixed y m) + l₂Mixed y (l₂Mixed x m) =
      l₃ ![x, y, d₁ m]
  /-- `4`-ary strong homotopy Jacobiator coherence on `L₀`: `Jac₄(w, x, y, z) = 0`. -/
  jacobiator_four (w x y z : L₀) :
    l₂Mixed w (l₃ ![x, y, z]) - l₂Mixed x (l₃ ![w, y, z]) +
      l₂Mixed y (l₃ ![w, x, z]) - l₂Mixed z (l₃ ![w, x, y]) -
      l₃ ![l₂ ![w, x], y, z] + l₃ ![l₂ ![w, y], x, z] - l₃ ![l₂ ![w, z], x, y] -
      l₃ ![l₂ ![x, y], w, z] + l₃ ![l₂ ![x, z], w, y] - l₃ ![l₂ ![y, z], w, x] = 0

namespace LieTwoAlgebra

variable {R L₀ L₁ : Type*} [CommRing R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]

/-- Diagonal vanishing `[x, x]₂ = 0` on `L₀`. -/
@[simp, grind =]
theorem l₂_self (A : LieTwoAlgebra R L₀ L₁) (x : L₀) : A.l₂ ![x, x] = 0 :=
  A.l₂.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

/-- Skew-symmetry `[y, x]₂ = -[x, y]₂` on `L₀`. -/
theorem l₂_swap (A : LieTwoAlgebra R L₀ L₁) (x y : L₀) :
    A.l₂ ![y, x] = -A.l₂ ![x, y] := by
  have hvec : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    ext i; fin_cases i <;> rfl
  simpa [hvec] using A.l₂.map_swap ![x, y] (i := 0) (j := 1) (by decide)

/-- A Lie `2`-algebra is *strict* if its ternary Jacobiator vanishes (`l₃ = 0`). -/
def IsStrict (A : LieTwoAlgebra R L₀ L₁) : Prop := A.l₃ = 0

@[simp, grind =]
theorem isStrict_iff (A : LieTwoAlgebra R L₀ L₁) : A.IsStrict ↔ A.l₃ = 0 := Iff.rfl

/-- A Lie `2`-algebra is *skeletal* if its unary differential vanishes (`d₁ = 0`). -/
def IsSkeletal (A : LieTwoAlgebra R L₀ L₁) : Prop := A.d₁ = 0

@[simp, grind =]
theorem isSkeletal_iff (A : LieTwoAlgebra R L₀ L₁) : A.IsSkeletal ↔ A.d₁ = 0 := Iff.rfl

end LieTwoAlgebra

/-- Bundled alternating bilinear Lie bracket `(x, y) ↦ ⁅x, y⁆` of an ordinary Lie algebra `L`. -/
def lieBracketAlt (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L [⋀^Fin 2]→ₗ[R] L :=
  (TauCeti.LieModule.Cohomology.twoCochainEquiv R L L).symm ⟨LieAlgebra.ad R L, lie_self⟩

@[simp, grind =]
theorem lieBracketAlt_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    lieBracketAlt R L ![x, y] = ⁅x, y⁆ := by
  rw [lieBracketAlt, TauCeti.LieModule.Cohomology.twoCochainEquiv_symm_apply]
  rfl

private lemma lie_cyclic_jacobi {L : Type*} [LieRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h1 : ⁅⁅y, z⁆, x⁆ = -⁅x, ⁅y, z⁆⁆ := by
    rw [← lie_skew x ⁅y, z⁆, neg_neg]
  have h2 : ⁅⁅z, x⁆, y⁆ = ⁅y, ⁅x, z⁆⁆ := by
    rw [← lie_skew z x, neg_lie, lie_skew y ⁅x, z⁆]
  rw [h1, h2, leibniz_lie x y z]
  abel

/-- Canonical strict and skeletal Lie `2`-algebra associated with an ordinary Lie algebra `L₀`
with trivial degree-`1` carrier `PUnit`. -/
def LieTwoAlgebra.ofLieAlgebra (R L₀ : Type*) [CommRing R] [LieRing L₀] [LieAlgebra R L₀] :
    LieTwoAlgebra R L₀ PUnit where
  d₁ := 0
  l₂ := lieBracketAlt R L₀
  l₂Mixed := 0
  l₃ := 0
  d₁_mixed _ _ := by simp
  mixed_d₁ _ _ := rfl
  jacobi_l₀ x y z := by
    simp only [lieBracketAlt_apply, LinearMap.zero_apply, zero_apply]
    exact lie_cyclic_jacobi x y z
  jacobi_mixed _ _ _ := rfl
  jacobiator_four _ _ _ _ := rfl

end Defs

/-! ### Chevalley–Eilenberg `3`-cocycles and skeletal Lie `2`-algebras -/

section SkeletalCE

variable {R L₀ L₁ : Type*} [CommRing R] [LieRing L₀] [LieAlgebra R L₀]
  [AddCommGroup L₁] [Module R L₁] [LieRingModule L₀ L₁] [LieModule R L₀ L₁]

private def lieActionLinearMap : L₀ →ₗ[R] L₁ →ₗ[R] L₁ where
  toFun x :=
    { toFun m := ⁅x, m⁆
      map_add' := lie_add x
      map_smul' c m := by simp [lie_smul] }
  map_add' x y := by ext m; exact add_lie x y m
  map_smul' c x := by ext m; simp [smul_lie]

@[simp]
private theorem lieActionLinearMap_apply (x : L₀) (m : L₁) :
    (lieActionLinearMap (R := R) (L₀ := L₀) (L₁ := L₁)) x m = ⁅x, m⁆ := rfl

private theorem ceDiffOne_apply_two (f₁ : L₀ [⋀^Fin 1]→ₗ[R] L₁) (x y : L₀) :
    TauCeti.LieModule.Cohomology.d R L₀ L₁ 1 f₁ ![x, y] =
      ⁅x, f₁ ![y]⁆ - ⁅y, f₁ ![x]⁆ - f₁ ![⁅x, y⁆] := by
  have hcons : (![x, y] : Fin 2 → L₀) = Matrix.vecCons x ![y] := rfl
  rw [hcons, ← AlternatingMap.curryLeft_apply_apply,
    TauCeti.LieModule.Cohomology.curryLeft_d_succ, sub_apply, AlternatingMap.lie_apply,
    TauCeti.LieModule.Cohomology.d_zero_apply]
  have hup : Function.update (![y] : Fin 1 → L₀) 0 ⁅x, y⁆ = ![⁅x, y⁆] := by
    ext i; fin_cases i; rfl
  have hcur : f₁.curryLeft x ![] = f₁ ![x] := by
    rw [AlternatingMap.curryLeft_apply_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
    hup, hcur]
  abel

/-- Explicit `3`-argument evaluation of the degree-`2` Chevalley–Eilenberg differential
`TauCeti.LieModule.Cohomology.d R L₀ L₁ 2 f₂ ![x, y, z]`. -/
theorem ceDiffTwo_apply_three (f₂ : L₀ [⋀^Fin 2]→ₗ[R] L₁) (x y z : L₀) :
    TauCeti.LieModule.Cohomology.d R L₀ L₁ 2 f₂ ![x, y, z] =
      ⁅x, f₂ ![y, z]⁆ - ⁅y, f₂ ![x, z]⁆ + ⁅z, f₂ ![x, y]⁆ -
        f₂ ![⁅x, y⁆, z] + f₂ ![⁅x, z⁆, y] - f₂ ![⁅y, z⁆, x] := by
  have hcons : (![x, y, z] : Fin 3 → L₀) = Matrix.vecCons x ![y, z] := rfl
  rw [hcons, ← AlternatingMap.curryLeft_apply_apply,
    TauCeti.LieModule.Cohomology.curryLeft_d_succ, sub_apply, AlternatingMap.lie_apply,
    ceDiffOne_apply_two]
  have hup0 : Function.update (![y, z] : Fin 2 → L₀) 0 ⁅x, y⁆ = ![⁅x, y⁆, z] := by
    ext i; fin_cases i <;> rfl
  have hup1 : Function.update (![y, z] : Fin 2 → L₀) 1 ⁅x, z⁆ = ![y, ⁅x, z⁆] := by
    ext i; fin_cases i <;> rfl
  have hc : ∀ a : L₀, f₂.curryLeft x ![a] = f₂ ![x, a] := fun a ↦ by
    rw [AlternatingMap.curryLeft_apply_apply]
  have hsw : ∀ a b : L₀, f₂ ![b, a] = -f₂ ![a, b] := fun a b ↦ by
    have hv : (![a, b] ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by ext i; fin_cases i <;> rfl
    simpa [hv] using f₂.map_swap ![a, b] (i := 0) (j := 1) (by decide)
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    hup0, hup1, hc, hsw ⁅x, z⁆ y, hsw ⁅y, z⁆ x]
  abel

/-- Explicit `4`-argument evaluation of the degree-`3` Chevalley–Eilenberg differential
`TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ ![w, x, y, z]`. -/
theorem ceDiffThree_apply_four (μ : L₀ [⋀^Fin 3]→ₗ[R] L₁) (w x y z : L₀) :
    TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ ![w, x, y, z] =
      ⁅w, μ ![x, y, z]⁆ - ⁅x, μ ![w, y, z]⁆ + ⁅y, μ ![w, x, z]⁆ - ⁅z, μ ![w, x, y]⁆ -
        μ ![⁅w, x⁆, y, z] + μ ![⁅w, y⁆, x, z] - μ ![⁅w, z⁆, x, y] -
        μ ![⁅x, y⁆, w, z] + μ ![⁅x, z⁆, w, y] - μ ![⁅y, z⁆, w, x] := by
  have hcons : (![w, x, y, z] : Fin 4 → L₀) = Matrix.vecCons w ![x, y, z] := rfl
  rw [hcons, ← AlternatingMap.curryLeft_apply_apply,
    TauCeti.LieModule.Cohomology.curryLeft_d_succ, sub_apply, AlternatingMap.lie_apply,
    ceDiffTwo_apply_three]
  have hup0 : Function.update (![x, y, z] : Fin 3 → L₀) 0 ⁅w, x⁆ = ![⁅w, x⁆, y, z] := by
    ext i; fin_cases i <;> rfl
  have hup1 : Function.update (![x, y, z] : Fin 3 → L₀) 1 ⁅w, y⁆ = ![x, ⁅w, y⁆, z] := by
    ext i; fin_cases i <;> rfl
  have hup2 : Function.update (![x, y, z] : Fin 3 → L₀) 2 ⁅w, z⁆ = ![x, y, ⁅w, z⁆] := by
    ext i; fin_cases i <;> rfl
  have hc : ∀ a b : L₀, μ.curryLeft w ![a, b] = μ ![w, a, b] := fun a b ↦ by
    rw [AlternatingMap.curryLeft_apply_apply]
  have hsw01 : ∀ a b c : L₀, μ ![b, a, c] = -μ ![a, b, c] := fun a b c ↦ by
    have hv : (![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1) = ![b, a, c] := by
      ext i; fin_cases i <;> rfl
    simpa [hv] using μ.map_swap ![a, b, c] (i := 0) (j := 1) (by decide)
  have hsw12 : ∀ a b c : L₀, μ ![a, c, b] = -μ ![a, b, c] := fun a b c ↦ by
    have hv : (![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2) = ![a, c, b] := by
      ext i; fin_cases i <;> rfl
    simpa [hv] using μ.map_swap ![a, b, c] (i := 1) (j := 2) (by decide)
  have hcyc : μ ![x, y, ⁅w, z⁆] = μ ![⁅w, z⁆, x, y] := by
    rw [hsw12 x ⁅w, z⁆ y, hsw01 ⁅w, z⁆ x y, neg_neg]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (![x, y, z] : Fin 3 → L₀) 2 = z from rfl, hup0, hup1, hup2, hc,
    hsw01 ⁅w, y⁆ x z, hcyc, hsw01 ⁅x, y⁆ w z, hsw01 ⁅x, z⁆ w y, hsw01 ⁅y, z⁆ w x]
  abel

/-- An alternating `3`-cochain `μ : L₀ [⋀^Fin 3]→ₗ[R] L₁` is a Chevalley–Eilenberg `3`-cocycle
(`d μ = 0`) if and only if it satisfies the `4`-ary skeletal Jacobiator identity. -/
theorem ceDiffThree_eq_zero_iff_jacobiator_four (μ : L₀ [⋀^Fin 3]→ₗ[R] L₁) :
    TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ = 0 ↔
      ∀ w x y z : L₀,
        ⁅w, μ ![x, y, z]⁆ - ⁅x, μ ![w, y, z]⁆ + ⁅y, μ ![w, x, z]⁆ - ⁅z, μ ![w, x, y]⁆ -
          μ ![⁅w, x⁆, y, z] + μ ![⁅w, y⁆, x, z] - μ ![⁅w, z⁆, x, y] -
          μ ![⁅x, y⁆, w, z] + μ ![⁅x, z⁆, w, y] - μ ![⁅y, z⁆, w, x] = 0 := by
  constructor
  · intro h w x y z
    rw [← ceDiffThree_apply_four, h, zero_apply]
  · intro h
    ext v
    have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
    rw [hv, ceDiffThree_apply_four]
    exact h (v 0) (v 1) (v 2) (v 3)

/-- Construction of a skeletal Lie `2`-algebra (`d₁ = 0`) from a Lie algebra `L₀`, an `L₀`-module
`L₁`, and a Chevalley–Eilenberg `3`-cocycle `μ : L₀ [⋀^Fin 3]→ₗ[R] L₁` (`d μ = 0`). -/
def LieTwoAlgebra.skeletalOfCocycle {μ : L₀ [⋀^Fin 3]→ₗ[R] L₁}
    (hμ : TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ = 0) :
    LieTwoAlgebra R L₀ L₁ where
  d₁ := 0
  l₂ := lieBracketAlt R L₀
  l₂Mixed := lieActionLinearMap (R := R) (L₀ := L₀) (L₁ := L₁)
  l₃ := μ
  d₁_mixed _ _ := by simp
  mixed_d₁ _ _ := by simp
  jacobi_l₀ x y z := by
    simp only [lieBracketAlt_apply, LinearMap.zero_apply]
    exact lie_cyclic_jacobi x y z
  jacobi_mixed x y m := by
    simp only [lieBracketAlt_apply, lieActionLinearMap_apply, LinearMap.zero_apply]
    have h0 : μ ![x, y, 0] = 0 := μ.map_coord_zero 2 rfl
    rw [h0, leibniz_lie x y m]
    abel
  jacobiator_four w x y z := by
    simpa only [lieBracketAlt_apply, lieActionLinearMap_apply] using
      (ceDiffThree_eq_zero_iff_jacobiator_four μ).mp hμ w x y z

/-- `LieTwoAlgebra.skeletalOfCocycle hμ` is skeletal. -/
theorem LieTwoAlgebra.isSkeletal_skeletalOfCocycle {μ : L₀ [⋀^Fin 3]→ₗ[R] L₁}
    (hμ : TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ = 0) :
    (LieTwoAlgebra.skeletalOfCocycle hμ).IsSkeletal := by
  rw [LieTwoAlgebra.isSkeletal_iff]
  rfl

end SkeletalCE

/-! ### Cartan `3`-forms and the string Lie `2`-algebra `𝔰𝔱𝔯𝔦𝔫𝔤(𝔤, k)` -/

section StringLieTwoAlgebra

variable {R L₀ : Type*} [CommRing R] [LieRing L₀] [LieAlgebra R L₀]

/-- Predicate on an `R`-bilinear form `k : L₀ →ₗ[R] L₀ →ₗ[R] R` expressing symmetry, ad-invariance
(`k ⁅x, y⁆ z + k y ⁅x, z⁆ = 0`), and isotropy `k ⁅x, y⁆ y = 0` (the last condition is automatic
whenever `2` is torsion-free in `R`). -/
def IsInvariantSymmBilinear (k : L₀ →ₗ[R] L₀ →ₗ[R] R) : Prop :=
  (∀ x y : L₀, k x y = k y x) ∧
    (∀ x y z : L₀, k ⁅x, y⁆ z + k y ⁅x, z⁆ = 0) ∧
    (∀ x y : L₀, k ⁅x, y⁆ y = 0)

@[simp, grind =]
theorem isInvariantSymmBilinear_iff (k : L₀ →ₗ[R] L₀ →ₗ[R] R) :
    IsInvariantSymmBilinear k ↔
      (∀ x y : L₀, k x y = k y x) ∧
        (∀ x y z : L₀, k ⁅x, y⁆ z + k y ⁅x, z⁆ = 0) ∧
        (∀ x y : L₀, k ⁅x, y⁆ y = 0) := Iff.rfl

/-- Over `[NoZeroSMulDivisors ℕ R]`, symmetry and ad-invariance automatically imply
`k ⁅x, y⁆ y = 0`. -/
theorem IsInvariantSymmBilinear.lie_self_right_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ R]
    {k : L₀ →ₗ[R] L₀ →ₗ[R] R}
    (hsymm : ∀ x y : L₀, k x y = k y x)
    (hinv : ∀ x y z : L₀, k ⁅x, y⁆ z + k y ⁅x, z⁆ = 0) :
    IsInvariantSymmBilinear k := by
  refine ⟨hsymm, hinv, fun x y ↦ ?_⟩
  have h1 := hinv x y y
  rw [hsymm y ⁅x, y⁆, ← two_nsmul] at h1
  exact (smul_eq_zero.mp h1).resolve_left (by decide)

/-- Cyclic invariance `k ⁅x, y⁆ z = k ⁅y, z⁆ x` for any `IsInvariantSymmBilinear k`. -/
theorem IsInvariantSymmBilinear.cyclic_lie {k : L₀ →ₗ[R] L₀ →ₗ[R] R}
    (hk : IsInvariantSymmBilinear k) (x y z : L₀) :
    k ⁅x, y⁆ z = k ⁅y, z⁆ x := by
  rcases hk with ⟨hsymm, hinv, _⟩
  have h1 : k ⁅x, y⁆ z = -k ⁅y, x⁆ z := by rw [← lie_skew x y, map_neg, LinearMap.neg_apply]
  have h2 : -k ⁅y, x⁆ z = k x ⁅y, z⁆ := neg_eq_iff_add_eq_zero.mpr (hinv y x z)
  rw [h1, h2, hsymm]

/-- Alternating Cartan `3`-form `μ_k(x, y, z) = k ⁅x, y⁆ z` associated with an invariant symmetric
bilinear form `k : L₀ →ₗ[R] L₀ →ₗ[R] R`. -/
def cartanThreeForm (k : L₀ →ₗ[R] L₀ →ₗ[R] R) (hk : IsInvariantSymmBilinear k) :
    L₀ [⋀^Fin 3]→ₗ[R] R :=
  AlternatingMap.mk
    (MultilinearMap.mk' (fun v ↦ k ⁅v 0, v 1⁆ (v 2))
      (fun v i p q ↦ by
        fin_cases i
        · simp [Function.update_self, add_lie]
        · simp [Function.update_self, lie_add]
        · simp [Function.update_self])
      (fun v i c p ↦ by
        fin_cases i
        · simp [Function.update_self]
        · simp [Function.update_self]
        · simp [Function.update_self]))
    (fun v i j hv hij ↦ by
      rcases hk with ⟨_, _, halt⟩
      change k ⁅v 0, v 1⁆ (v 2) = 0
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp at hv; rw [hv, lie_self, _root_.map_zero, LinearMap.zero_apply]
      · dsimp at hv
        have hsk : ⁅v 2, v 1⁆ = -⁅v 1, v 2⁆ := by rw [← lie_skew (v 1) (v 2), neg_neg]
        rw [hv, hsk, map_neg, LinearMap.neg_apply, halt, neg_zero]
      · dsimp at hv; rw [← hv, lie_self, _root_.map_zero, LinearMap.zero_apply]
      · exact absurd rfl hij
      · dsimp at hv; rw [← hv, halt]
      · dsimp at hv
        have hsk : ⁅v 0, v 1⁆ = -⁅v 1, v 0⁆ := by rw [← lie_skew (v 1) (v 0), neg_neg]
        rw [hv, hsk, map_neg, LinearMap.neg_apply, halt, neg_zero]
      · dsimp at hv; rw [hv, halt]
      · exact absurd rfl hij)

@[simp, grind =]
theorem cartanThreeForm_apply (k : L₀ →ₗ[R] L₀ →ₗ[R] R) (hk : IsInvariantSymmBilinear k)
    (x y z : L₀) :
    cartanThreeForm k hk ![x, y, z] = k ⁅x, y⁆ z := by rfl

/-- The Cartan `3`-form `cartanThreeForm k hk` satisfies the `4`-ary cocycle identity with trivial
coefficients in `R`. -/
theorem cartanThreeForm_jacobiator_four (k : L₀ →ₗ[R] L₀ →ₗ[R] R) (hk : IsInvariantSymmBilinear k)
    (w x y z : L₀) :
    -cartanThreeForm k hk ![⁅w, x⁆, y, z] + cartanThreeForm k hk ![⁅w, y⁆, x, z] -
      cartanThreeForm k hk ![⁅w, z⁆, x, y] - cartanThreeForm k hk ![⁅x, y⁆, w, z] +
      cartanThreeForm k hk ![⁅x, z⁆, w, y] - cartanThreeForm k hk ![⁅y, z⁆, w, x] = 0 := by
  simp only [cartanThreeForm_apply]
  have hcy := hk.cyclic_lie
  rcases hk with ⟨_, hinv, _⟩
  have h1 : k ⁅⁅w, y⁆, x⁆ z = -k ⁅x, ⁅w, y⁆⁆ z := by
    rw [← lie_skew ⁅w, y⁆ x, map_neg, LinearMap.neg_apply]
  have h2 : k ⁅⁅x, y⁆, w⁆ z = -k ⁅w, ⁅x, y⁆⁆ z := by
    rw [← lie_skew ⁅x, y⁆ w, map_neg, LinearMap.neg_apply]
  have h3 : k ⁅⁅w, z⁆, x⁆ y = -k ⁅w, ⁅x, y⁆⁆ z := by
    rw [hcy ⁅w, z⁆ x y]
    exact eq_neg_of_add_eq_zero_right (hinv w ⁅x, y⁆ z)
  have h4 : k ⁅⁅x, z⁆, w⁆ y = -k ⁅x, ⁅w, y⁆⁆ z := by
    rw [hcy ⁅x, z⁆ w y]
    exact eq_neg_of_add_eq_zero_right (hinv x ⁅w, y⁆ z)
  have h5 : k ⁅⁅y, z⁆, w⁆ x = k ⁅⁅w, x⁆, y⁆ z := by
    rw [hcy ⁅y, z⁆ w x]
    have hy : k ⁅w, x⁆ ⁅y, z⁆ = -k ⁅y, ⁅w, x⁆⁆ z :=
      eq_neg_of_add_eq_zero_right (hinv y ⁅w, x⁆ z)
    rw [hy, ← lie_skew y ⁅w, x⁆, map_neg, LinearMap.neg_apply, neg_neg]
  have hj : k ⁅w, ⁅x, y⁆⁆ z = k ⁅⁅w, x⁆, y⁆ z + k ⁅x, ⁅w, y⁆⁆ z := by
    rw [leibniz_lie w x y, map_add, LinearMap.add_apply]
  rw [h1, h2, h3, h4, h5, hj]
  abel

/-- **String Lie `2`-algebra `𝔰𝔱𝔯𝔦𝔫𝔤(L₀, k)`**: the skeletal Lie `2`-algebra on `(L₀, R)` whose
binary bracket is the Lie bracket of `L₀` and whose ternary Jacobiator is `cartanThreeForm k hk`. -/
def LieTwoAlgebra.stringLieTwoAlgebra (k : L₀ →ₗ[R] L₀ →ₗ[R] R) (hk : IsInvariantSymmBilinear k) :
    LieTwoAlgebra R L₀ R where
  d₁ := 0
  l₂ := lieBracketAlt R L₀
  l₂Mixed := 0
  l₃ := cartanThreeForm k hk
  d₁_mixed _ _ := by simp
  mixed_d₁ _ _ := by simp
  jacobi_l₀ x y z := by
    simp only [lieBracketAlt_apply, LinearMap.zero_apply]
    exact lie_cyclic_jacobi x y z
  jacobi_mixed _ _ _ := by
    simp only [LinearMap.zero_apply, sub_zero, add_zero]
    exact ((cartanThreeForm k hk).map_coord_zero 2 rfl).symm
  jacobiator_four w x y z := by
    simp only [lieBracketAlt_apply, LinearMap.zero_apply]
    have h := cartanThreeForm_jacobiator_four k hk w x y z
    abel_nf at h ⊢
    exact h

/-- `LieTwoAlgebra.stringLieTwoAlgebra k hk` is skeletal. -/
theorem LieTwoAlgebra.isSkeletal_stringLieTwoAlgebra (k : L₀ →ₗ[R] L₀ →ₗ[R] R)
    (hk : IsInvariantSymmBilinear k) :
    (LieTwoAlgebra.stringLieTwoAlgebra k hk).IsSkeletal := by
  rw [LieTwoAlgebra.isSkeletal_iff]
  rfl

end StringLieTwoAlgebra

/-! ### Weak homomorphisms (`LieTwoHom`) and skeletal coboundary classification -/

section Homomorphisms

/-- Weak `1`-morphism `(f₀, f₁, f₂)` between semistrict Lie `2`-algebras `A` and `B` over `R`. -/
structure LieTwoHom {R L₀ L₁ M₀ M₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    (A : LieTwoAlgebra R L₀ L₁) (B : LieTwoAlgebra R M₀ M₁) where
  /-- Degree-`0` linear map `f₀ : L₀ →ₗ[R] M₀`. -/
  f₀ : L₀ →ₗ[R] M₀
  /-- Degree-`1` linear map `f₁ : L₁ →ₗ[R] M₁`. -/
  f₁ : L₁ →ₗ[R] M₁
  /-- Alternating `2`-ary homotopy component `f₂ : L₀ [⋀^Fin 2]→ₗ[R] M₁`. -/
  f₂ : L₀ [⋀^Fin 2]→ₗ[R] M₁
  /-- Chain map condition `B.d₁ (f₁ m) = f₀ (A.d₁ m)`. -/
  comm_d₁ (m : L₁) : B.d₁ (f₁ m) = f₀ (A.d₁ m)
  /-- Homotopy bracket preservation `f₀ [x, y]₂ - [f₀ x, f₀ y]₂ = B.d₁ (f₂(x, y))`. -/
  hom_l₂ (x y : L₀) : f₀ (A.l₂ ![x, y]) - B.l₂ ![f₀ x, f₀ y] = B.d₁ (f₂ ![x, y])
  /-- Mixed homotopy compatibility `f₁ [x, m]₂ - [f₀ x, f₁ m]₂ = f₂(x, A.d₁ m)`. -/
  hom_mixed (x : L₀) (m : L₁) :
    f₁ (A.l₂Mixed x m) - B.l₂Mixed (f₀ x) (f₁ m) = f₂ ![x, A.d₁ m]
  /-- `3`-ary Jacobiator homotopy coherence. -/
  hom_l₃ (x y z : L₀) :
    f₁ (A.l₃ ![x, y, z]) - B.l₃ ![f₀ x, f₀ y, f₀ z] =
      B.l₂Mixed (f₀ x) (f₂ ![y, z]) - B.l₂Mixed (f₀ y) (f₂ ![x, z]) +
        B.l₂Mixed (f₀ z) (f₂ ![x, y]) -
        f₂ ![A.l₂ ![x, y], z] + f₂ ![A.l₂ ![x, z], y] - f₂ ![A.l₂ ![y, z], x]

namespace LieTwoHom

variable {R L₀ L₁ M₀ M₁ N₀ N₁ : Type*} [CommRing R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁]

/-- Identity weak morphism on a Lie `2`-algebra `A`. -/
def id (A : LieTwoAlgebra R L₀ L₁) : LieTwoHom A A where
  f₀ := LinearMap.id
  f₁ := LinearMap.id
  f₂ := 0
  comm_d₁ _ := rfl
  hom_l₂ _ _ := by simp
  hom_mixed _ _ := by simp
  hom_l₃ _ _ _ := by simp

private lemma alt_swap₂ {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (ω : P [⋀^Fin 2]→ₗ[R] Q) (a b : P) :
    ω ![b, a] = -ω ![a, b] := by
  have hvec : (![a, b] ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
    ext i; fin_cases i <;> rfl
  simpa [hvec] using ω.map_swap ![a, b] (i := 0) (j := 1) (by decide)

/-- Composition of weak `1`-morphisms `(g ∘ f)` of semistrict Lie `2`-algebras, with `2`-ary
homotopy `(x, y) ↦ g₁(f₂(x, y)) + g₂(f₀ x, f₀ y)`. -/
def comp {A : LieTwoAlgebra R L₀ L₁} {B : LieTwoAlgebra R M₀ M₁} {C : LieTwoAlgebra R N₀ N₁}
    (g : LieTwoHom B C) (f : LieTwoHom A B) : LieTwoHom A C where
  f₀ := g.f₀.comp f.f₀
  f₁ := g.f₁.comp f.f₁
  f₂ := g.f₁.compAlternatingMap f.f₂ + g.f₂.compLinearMap f.f₀
  comm_d₁ m := by simp [g.comm_d₁, f.comm_d₁]
  hom_l₂ x y := by
    simp only [LinearMap.comp_apply, add_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.compLinearMap_apply]
    have hf := sub_eq_iff_eq_add.mp (f.hom_l₂ x y)
    have hg := sub_eq_iff_eq_add.mp (g.hom_l₂ (f.f₀ x) (f.f₀ y))
    have hvec : (fun i ↦ f.f₀ (![x, y] i)) = ![f.f₀ x, f.f₀ y] := by ext i; fin_cases i <;> rfl
    rw [hf, map_add, hg, ← g.comm_d₁, map_add, hvec]
    abel
  hom_mixed x m := by
    simp only [LinearMap.comp_apply, add_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.compLinearMap_apply]
    have hf := sub_eq_iff_eq_add.mp (f.hom_mixed x m)
    have hg := sub_eq_iff_eq_add.mp (g.hom_mixed (f.f₀ x) (f.f₁ m))
    have hvec : (fun i ↦ f.f₀ (![x, A.d₁ m] i)) = ![f.f₀ x, f.f₀ (A.d₁ m)] := by
      ext i; fin_cases i <;> rfl
    rw [hf, map_add, hg, f.comm_d₁, hvec]
    abel
  hom_l₃ x y z := by
    have hvyz : (fun i ↦ f.f₀ (![y, z] i)) = ![f.f₀ y, f.f₀ z] := by ext i; fin_cases i <;> rfl
    have hvxz : (fun i ↦ f.f₀ (![x, z] i)) = ![f.f₀ x, f.f₀ z] := by ext i; fin_cases i <;> rfl
    have hvxy : (fun i ↦ f.f₀ (![x, y] i)) = ![f.f₀ x, f.f₀ y] := by ext i; fin_cases i <;> rfl
    have hv_xy_z : (fun i ↦ f.f₀ (![A.l₂ ![x, y], z] i)) = ![f.f₀ (A.l₂ ![x, y]), f.f₀ z] := by
      ext i; fin_cases i <;> rfl
    have hv_xz_y : (fun i ↦ f.f₀ (![A.l₂ ![x, z], y] i)) = ![f.f₀ (A.l₂ ![x, z]), f.f₀ y] := by
      ext i; fin_cases i <;> rfl
    have hv_yz_x : (fun i ↦ f.f₀ (![A.l₂ ![y, z], x] i)) = ![f.f₀ (A.l₂ ![y, z]), f.f₀ x] := by
      ext i; fin_cases i <;> rfl
    simp only [LinearMap.comp_apply, add_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.compLinearMap_apply, hvyz, hvxz, hvxy, hv_xy_z, hv_xz_y, hv_yz_x]
    have hf3 := sub_eq_iff_eq_add.mp (f.hom_l₃ x y z)
    have hg3' := sub_eq_iff_eq_add.mp (g.hom_l₃ (f.f₀ x) (f.f₀ y) (f.f₀ z))
    have hmx := sub_eq_iff_eq_add.mp (g.hom_mixed (f.f₀ x) (f.f₂ ![y, z]))
    have hmy := sub_eq_iff_eq_add.mp (g.hom_mixed (f.f₀ y) (f.f₂ ![x, z]))
    have hmz := sub_eq_iff_eq_add.mp (g.hom_mixed (f.f₀ z) (f.f₂ ![x, y]))
    have hl_xy := sub_eq_iff_eq_add.mp (f.hom_l₂ x y)
    have hl_xz := sub_eq_iff_eq_add.mp (f.hom_l₂ x z)
    have hl_yz := sub_eq_iff_eq_add.mp (f.hom_l₂ y z)
    have had2 : ∀ p q r : M₀, g.f₂ ![p + q, r] = g.f₂ ![p, r] + g.f₂ ![q, r] := fun p q r ↦ by
      have hu := g.f₂.map_update_add ![p, r] 0 p q
      have h0 : Function.update ![p, r] 0 (p + q) = ![p + q, r] := by ext i; fin_cases i <;> rfl
      have h1 : Function.update ![p, r] 0 p = ![p, r] := by ext i; fin_cases i <;> rfl
      have h2 : Function.update ![p, r] 0 q = ![q, r] := by ext i; fin_cases i <;> rfl
      rwa [h0, h1, h2] at hu
    rw [hf3, map_add, map_sub, map_add, map_sub, map_add, map_sub,
      hmx, hmy, hmz, hl_xy, hl_xz, hl_yz, had2, had2, had2,
      alt_swap₂ g.f₂ (B.d₁ (f.f₂ ![x, y])) (f.f₀ z),
      alt_swap₂ g.f₂ (B.d₁ (f.f₂ ![x, z])) (f.f₀ y),
      alt_swap₂ g.f₂ (B.d₁ (f.f₂ ![y, z])) (f.f₀ x), hg3']
    simp only [map_add]
    abel

end LieTwoHom

section SkeletalCoboundary

variable {R L₀ L₁ : Type*} [CommRing R] [LieRing L₀] [LieAlgebra R L₀]
  [AddCommGroup L₁] [Module R L₁] [LieRingModule L₀ L₁] [LieModule R L₀ L₁]

/-- **Cohomological classification of skeletal gauge equivalences**: between two skeletal Lie
`2`-algebras `skeletalOfCocycle hμ` and `skeletalOfCocycle hμ'` on `(L₀, L₁)`, an alternating
`2`-cochain `f₂ : L₀ [⋀^Fin 2]→ₗ[R] L₁` forms a weak morphism `(id, id, f₂)` if and only if
`μ - μ' = d f₂` in the Chevalley–Eilenberg complex. -/
theorem skeletalGaugeHom_iff_ceDiffTwo {μ μ' : L₀ [⋀^Fin 3]→ₗ[R] L₁}
    (hμ : TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ = 0)
    (hμ' : TauCeti.LieModule.Cohomology.d R L₀ L₁ 3 μ' = 0)
    (f₂ : L₀ [⋀^Fin 2]→ₗ[R] L₁) :
    (∃ Φ : LieTwoHom (LieTwoAlgebra.skeletalOfCocycle hμ) (LieTwoAlgebra.skeletalOfCocycle hμ'),
      Φ.f₀ = LinearMap.id ∧ Φ.f₁ = LinearMap.id ∧ Φ.f₂ = f₂) ↔
      μ - μ' = TauCeti.LieModule.Cohomology.d R L₀ L₁ 2 f₂ := by
  constructor
  · rintro ⟨Φ, hf₀, hf₁, hf₂⟩
    ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, sub_apply, ceDiffTwo_apply_three]
    have h3 := Φ.hom_l₃ (v 0) (v 1) (v 2)
    rw [hf₀, hf₁, hf₂] at h3
    simpa [LieTwoAlgebra.skeletalOfCocycle] using h3
  · intro hdf
    refine ⟨{
      f₀ := LinearMap.id
      f₁ := LinearMap.id
      f₂ := f₂
      comm_d₁ := fun _ ↦ rfl
      hom_l₂ := fun _ _ ↦ by simp [LieTwoAlgebra.skeletalOfCocycle]
      hom_mixed := fun x _ ↦ by
        simp only [LieTwoAlgebra.skeletalOfCocycle, LinearMap.id_apply, sub_self,
          LinearMap.zero_apply]
        exact (f₂.map_coord_zero 1 rfl).symm
      hom_l₃ := fun x y z ↦ by
        have hv := congrArg (fun ω : L₀ [⋀^Fin 3]→ₗ[R] L₁ ↦ ω ![x, y, z]) hdf
        rw [sub_apply, ceDiffTwo_apply_three] at hv
        simpa [LieTwoAlgebra.skeletalOfCocycle] using hv
    }, rfl, rfl, rfl⟩

end SkeletalCoboundary

end Homomorphisms

end DifferentialGraded
