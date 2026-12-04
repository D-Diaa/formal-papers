/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Pauli Grading on the Special Linear Lie Algebra $\mathfrak{sl}_m(K)$

This module constructs the canonical **Pauli grading** (the fine
$(\mathbb{Z}/m\mathbb{Z})^2$-grading associated with generalized Pauli clock and shift matrices)
on the special linear Lie algebra `LieAlgebra.SpecialLinear.sl (ZMod m) K` over a field `K`
containing a primitive `m`-th root of unity `ε` (`IsPrimitiveRoot ε m`, with `[NeZero m]`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized Pauli matrices**: the clock matrix
   $A = \mathrm{diag}(1, \varepsilon, \dots, \varepsilon^{m-1})$ and shift matrix $B$ in
   `Matrix (ZMod m) (ZMod m) K`, satisfying $B A = \varepsilon A B$, $A^m = B^m = I$, and for
   $g = (i, j) \in (\mathbb{Z}/m\mathbb{Z})^2$, $X_{i,j} = A^i B^j$ with multiplication law
   $X_{i,j} X_{r,s} = \varepsilon^{\overline{r j}} X_{i+r, j+s}$.
2. **Traceless basis and commutator formula**: for $g \ne (0, 0)$, $\mathrm{tr}(X_g) = 0$, giving
   $X_g \in \mathfrak{sl}_m(K)$ with
   $[X_{i,j}, X_{r,s}] = (\varepsilon^{\overline{r j}} - \varepsilon^{\overline{i s}}) X_{i+r, j+s}$
   (and $X_{0,0} := 0$ in $\mathfrak{sl}_m(K)$).
3. **Internal `GradedLieAlgebra` structure**: the $(\mathbb{Z}/m\mathbb{Z})^2$-grading with
   component `K ∙ pauliElem hε g` for `g ≠ (0, 0)` and `⊥` for `g = (0, 0)`, forming an internal
   direct sum of `sl (ZMod m) K` with `Module.rank K (pauliGrading hε g) ≤ 1` for all `g` (and
   nontrivial off `(0, 0)`).
4. **Concrete `[Nontrivial]` witness over `ℚ`**: explicit verification for `m = 2`, `ε = -1`.

## Main definitions

* `LieAlgebra.SpecialLinear.pauliMat`, `LieAlgebra.SpecialLinear.pauliClock`,
  `LieAlgebra.SpecialLinear.pauliShift`: generalized Pauli matrices $X_{i,j}$, clock matrix $A$,
  and shift matrix $B$ in `Matrix (ZMod m) (ZMod m) K`.
* `LieAlgebra.SpecialLinear.zmodPow`: `ZMod m`-indexed power $\varepsilon^{\bar{z}}$ in `K`.
* `LieAlgebra.SpecialLinear.pauliElem`: traceless generalized Pauli element in `sl (ZMod m) K`.
* `LieAlgebra.SpecialLinear.pauliGrading`,
  `LieAlgebra.SpecialLinear.instGradedBracketPauliGrading`,
  `LieAlgebra.SpecialLinear.instGradedLieAlgebraPauliGrading`: internal
  $(\mathbb{Z}/m\mathbb{Z})^2$-grading on `sl (ZMod m) K`.

## Main results

* `LieAlgebra.SpecialLinear.natCast_ne_zero_of_isPrimitiveRoot`,
  `LieAlgebra.SpecialLinear.pauliMat_mul_pauliMat`,
  `LieAlgebra.SpecialLinear.pauliShift_mul_pauliClock`: characteristic non-divisibility, Pauli
  multiplication law, and clock-shift commutation relation.
* `LieAlgebra.SpecialLinear.trace_pauliMat_eq_zero`,
  `LieAlgebra.SpecialLinear.linearIndependent_pauliMat`,
  `LieAlgebra.SpecialLinear.span_range_pauliMat_eq_top`: trace-zero property off `(0, 0)`, linear
  independence, and full span of `pauliMat ε` in `Matrix (ZMod m) (ZMod m) K`.
* `LieAlgebra.SpecialLinear.pauliElem_ne_zero`, `LieAlgebra.SpecialLinear.lie_pauliElem`,
  `LieAlgebra.SpecialLinear.pauliGrading_zero`, `LieAlgebra.SpecialLinear.pauliGrading_ne_bot`,
  `LieAlgebra.SpecialLinear.rank_pauliGrading_le_one`,
  `LieAlgebra.SpecialLinear.pauliGrading_iSupIndep`,
  `LieAlgebra.SpecialLinear.iSup_pauliGrading_eq_top`,
  `LieAlgebra.SpecialLinear.isInternal_pauliGrading`: Lie bracket formula, component rank-one
  bound, independence, span, and internal direct-sum decomposition of `sl (ZMod m) K`.
* `LieAlgebra.SpecialLinear.pauliGrading_witness_rat`: concrete rational witness at `m = 2`,
  `ε = -1`.

## References

* J. Patera and H. Zassenhaus, *"The Pauli matrices in $n$ dimensions and finest gradings of
  simple Lie algebras of type $A_{n-1}$"*, *J. Math. Phys.* 29 (1988), no. 3, 665–673.
* A. Elduque and M. Kochetov, *Gradings on Simple Lie Algebras*, Mathematical Surveys and
  Monographs, Vol. 189, American Mathematical Society, Providence, RI, 2013.
* Yu. Bahturin and M. Kochetov, *"Classification of group gradings on simple Lie algebras of
  types $A$, $B$, $C$ and $D$"*, *J. Algebra* 324 (2010), 2971–2989.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  Graduate Texts in Mathematics, Vol. 9, Springer-Verlag, New York–Berlin, 1972, MR323842.
* [R. W. Carter, *Lie Algebras of Finite and Affine Type*][carter2005], Cambridge Studies in
  Advanced Mathematics, Vol. 96, Cambridge University Press, Cambridge, 2005,
  doi:10.1017/CBO9780511614910, ISBN 978-0-521-85138-1, MR2188930.
* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Springer New York, NY, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Lie algebra, special linear Lie algebra, Pauli grading, fine grading, primitive root of unity
-/

public section

open scoped DirectSum

namespace LieAlgebra.SpecialLinear

section PauliMatrices

variable {K : Type*} [Field K] {m : ℕ}

/-- The generalized Pauli matrix `X_{i,j} = A^i B^j` in `Matrix (ZMod m) (ZMod m) K`, with
`(r, c)`-entry `ε ^ (i.val * r.val)` when `c = r + j`, and `0` otherwise. -/
@[expose] def pauliMat (ε : K) (g : ZMod m × ZMod m) : Matrix (ZMod m) (ZMod m) K :=
  Matrix.of fun r c ↦ if c = r + g.2 then ε ^ (g.1.val * r.val) else 0

/-- The Pauli clock matrix `A = pauliMat ε (1, 0)`. -/
@[expose] def pauliClock (ε : K) : Matrix (ZMod m) (ZMod m) K :=
  pauliMat ε (1, 0)

/-- The Pauli shift matrix `B = pauliMat ε (0, 1)`. -/
@[expose] def pauliShift (ε : K) : Matrix (ZMod m) (ZMod m) K :=
  pauliMat ε (0, 1)

/-- Entry formula for `pauliMat`. -/
@[simp]
theorem pauliMat_apply (ε : K) (g : ZMod m × ZMod m) (r c : ZMod m) :
    pauliMat ε g r c = if c = r + g.2 then ε ^ (g.1.val * r.val) else 0 := rfl

/-- `pauliMat ε (0, 0)` is the identity matrix. -/
@[simp]
theorem pauliMat_zero (ε : K) : pauliMat (m := m) ε 0 = 1 := by
  ext r c
  by_cases h : r = c <;> simp [Matrix.one_apply, h, eq_comm]

/-- Power of a root of unity indexed by `ZMod m`: `ε ^ z.val`. -/
@[expose] def zmodPow (ε : K) (z : ZMod m) : K :=
  ε ^ z.val

/-- `zmodPow ε 0 = 1`. -/
@[simp]
theorem zmodPow_zero (ε : K) : zmodPow (m := m) ε 0 = 1 := by
  simp [zmodPow]

variable [NeZero m]

omit [NeZero m] in
/-- Helper: if `ε ^ m = 1`, then `ε ^ a = ε ^ b` whenever `(a : ZMod m) = (b : ZMod m)`. -/
theorem pow_eq_pow_of_zmod_eq {ε : K} (hε : ε ^ m = 1) {a b : ℕ}
    (h : (a : ZMod m) = (b : ZMod m)) : ε ^ a = ε ^ b :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff a b m).mp h) hε

/-- `zmodPow` is a homomorphism from additive `ZMod m` to multiplicative `K` when `ε ^ m = 1`. -/
theorem zmodPow_add {ε : K} (hε : ε ^ m = 1) (x y : ZMod m) :
    zmodPow ε (x + y) = zmodPow ε x * zmodPow ε y := by
  rw [zmodPow, zmodPow, zmodPow, ← pow_add]
  exact pow_eq_pow_of_zmod_eq hε (by simp)

/-- `zmodPow ε (a * b) = ε ^ (a.val * b.val)` when `ε ^ m = 1`. -/
theorem zmodPow_mul {ε : K} (hε : ε ^ m = 1) (a b : ZMod m) :
    zmodPow ε (a * b) = ε ^ (a.val * b.val) :=
  pow_eq_pow_of_zmod_eq hε (by simp)

/-- If `K` contains a primitive `m`-th root of unity (`[NeZero m]`), then `(m : K) ≠ 0`. -/
theorem natCast_ne_zero_of_isPrimitiveRoot {ε : K} (hε : IsPrimitiveRoot ε m) :
    (m : K) ≠ 0 :=
  (hε.neZero' (R := K)).ne

/-- Multiplication law for generalized Pauli matrices:
`pauliMat ε (i, j) * pauliMat ε (r, s) = zmodPow ε (r * j) • pauliMat ε (i + r, j + s)`. -/
theorem pauliMat_mul_pauliMat {ε : K} (hε : ε ^ m = 1) (g₁ g₂ : ZMod m × ZMod m) :
    pauliMat ε g₁ * pauliMat ε g₂ =
      zmodPow ε (g₂.1 * g₁.2) • pauliMat ε (g₁ + g₂) := by
  ext r c
  simp only [Matrix.mul_apply, pauliMat_apply, Matrix.smul_apply, smul_eq_mul, Prod.fst_add,
    Prod.snd_add]
  rw [Finset.sum_eq_single_of_mem (r + g₁.2) (Finset.mem_univ _)]
  · simp only [↓reduceIte]
    by_cases h : c = r + g₁.2 + g₂.2
    · have hassoc : r + (g₁.2 + g₂.2) = r + g₁.2 + g₂.2 := (add_assoc r g₁.2 g₂.2).symm
      rw [h]
      simp only [hassoc, ↓reduceIte]
      rw [← zmodPow_mul hε g₁.1 r, ← zmodPow_mul hε g₂.1 (r + g₁.2),
        ← zmodPow_mul hε (g₁.1 + g₂.1) r, ← zmodPow_add hε, ← zmodPow_add hε]
      congr 1
      ring
    · have h' : c ≠ r + (g₁.2 + g₂.2) := by simpa [add_assoc] using h
      simp [h, h']
  · intro k _ hk
    simp [hk]

/-- Clock-shift commutation relation:
`pauliShift ε * pauliClock ε = ε • (pauliClock ε * pauliShift ε)`. -/
theorem pauliShift_mul_pauliClock {ε : K} (hε : IsPrimitiveRoot ε m) (hm : 1 < m) :
    pauliShift (m := m) ε * pauliClock ε = ε • (pauliClock ε * pauliShift ε) := by
  rw [pauliShift, pauliClock, pauliMat_mul_pauliMat hε.pow_eq_one,
    pauliMat_mul_pauliMat hε.pow_eq_one]
  simp only [mul_one, mul_zero, zmodPow_zero, one_smul]
  have h1 : zmodPow (m := m) ε 1 = ε := by
    rw [zmodPow, ← Nat.cast_one, ZMod.val_natCast_of_lt hm, pow_one]
  rw [h1, add_comm ((0 : ZMod m), (1 : ZMod m))]

/-- Every non-identity Pauli matrix `pauliMat ε g` (`g ≠ (0, 0)`) has trace zero when `ε` is a
primitive `m`-th root of unity. -/
theorem trace_pauliMat_eq_zero {ε : K} (hε : IsPrimitiveRoot ε m) {g : ZMod m × ZMod m}
    (hg : g ≠ (0, 0)) :
    Matrix.trace (pauliMat ε g) = 0 := by
  rcases g with ⟨i, j⟩
  change ∑ r : ZMod m, pauliMat ε (i, j) r r = 0
  by_cases hj : j = 0
  · subst hj
    have hi : i ≠ 0 := fun h ↦ hg (by simp [h])
    simp only [pauliMat_apply, add_zero, ↓reduceIte]
    have hsum : (∑ r : ZMod m, ε ^ (i.val * r.val)) = ∑ k ∈ Finset.range m, (ε ^ i.val) ^ k := by
      refine Finset.sum_bij (fun (r : ZMod m) _ ↦ r.val) ?_ ?_ ?_ ?_
      · exact fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r)
      · exact fun r₁ _ r₂ _ h ↦ ZMod.val_injective m h
      · intro k hk
        exact ⟨(k : ZMod m), Finset.mem_univ _,
          by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩
      · exact fun r _ ↦ pow_mul ε i.val r.val
    rw [hsum]
    have hi_ne : i.val ≠ 0 := fun h ↦ hi ((ZMod.val_eq_zero i).mp h)
    have hne : ε ^ i.val ≠ 1 := hε.pow_ne_one_of_pos_of_lt hi_ne (ZMod.val_lt i)
    have hgeom : (ε ^ i.val - 1) * ∑ k ∈ Finset.range m, (ε ^ i.val) ^ k =
        (ε ^ i.val) ^ m - 1 := by
      rw [mul_comm]
      exact geom_sum_mul (ε ^ i.val) m
    have hpowm : (ε ^ i.val) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
    rw [hpowm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
  · simp only [pauliMat_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : r ≠ r + j := fun h ↦
      hj (by have h' := congrArg (· - r) h; simpa using h'.symm)
    simp [hne]

private theorem trace_pauliMat_mul_neg {ε : K} (hε : IsPrimitiveRoot ε m)
    (h g : ZMod m × ZMod m) :
    Matrix.trace (pauliMat ε h * pauliMat ε (-g)) =
      if h = g then zmodPow ε ((-g.1) * g.2) * (m : K) else 0 := by
  rw [pauliMat_mul_pauliMat hε.pow_eq_one, Matrix.trace_smul, smul_eq_mul]
  by_cases hhg : h = g
  · subst hhg
    simp only [↓reduceIte, add_neg_cancel, pauliMat_zero, Matrix.trace_one, ZMod.card, Prod.fst_neg]
  · simp only [hhg, ↓reduceIte]
    have hne : h + -g ≠ (0, 0) := fun h0 ↦ by
      apply hhg
      have h0' : h + -g = 0 := by simpa [Prod.mk_zero_zero] using h0
      rw [← sub_eq_add_neg] at h0'
      exact eq_of_sub_eq_zero h0'
    rw [trace_pauliMat_eq_zero hε hne, mul_zero]

/-- The `m²` generalized Pauli matrices `{pauliMat ε g | g : ZMod m × ZMod m}` are linearly
independent over `K`. -/
theorem linearIndependent_pauliMat {ε : K} (hε : IsPrimitiveRoot ε m) :
    LinearIndependent K (pauliMat (m := m) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have hmul : (∑ h : ZMod m × ZMod m, c h • pauliMat ε h) * pauliMat ε (-g) = 0 := by
    rw [hc, Matrix.zero_mul]
  rw [Finset.sum_mul] at hmul
  have htr : Matrix.trace (∑ h : ZMod m × ZMod m, (c h • pauliMat ε h) * pauliMat ε (-g)) = 0 := by
    rw [hmul, Matrix.trace_zero]
  rw [Matrix.trace_sum] at htr
  have hterm : ∀ h : ZMod m × ZMod m,
      Matrix.trace ((c h • pauliMat ε h) * pauliMat ε (-g)) =
        if h = g then c g * zmodPow ε ((-g.1) * g.2) * (m : K) else 0 := by
    intro h
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliMat_mul_neg hε h g]
    split_ifs with hhg
    · subst hhg; ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_ite_eq'] at htr
  simp only [Finset.mem_univ, ↓reduceIte] at htr
  have hm_ne : (m : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot hε
  have hpow_ne : zmodPow ε ((-g.1) * g.2) ≠ 0 := pow_ne_zero _ (hε.ne_zero (NeZero.ne m))
  exact ((mul_eq_zero.mp htr).resolve_right hm_ne |> mul_eq_zero.mp).resolve_right hpow_ne

/-- `pauliMat ε` spans all of `Matrix (ZMod m) (ZMod m) K`. -/
theorem span_range_pauliMat_eq_top {ε : K} (hε : IsPrimitiveRoot ε m) :
    Submodule.span K (Set.range (pauliMat (m := m) ε)) = ⊤ := by
  have hli := linearIndependent_pauliMat hε
  have hcard : Fintype.card (ZMod m × ZMod m) = Module.finrank K (Matrix (ZMod m) (ZMod m) K) := by
    rw [Module.finrank_matrix, Fintype.card_prod, Module.finrank_self, mul_one]
  exact hli.span_eq_top_of_card_eq_finrank hcard

end PauliMatrices

section PauliGrading

variable {K : Type*} [Field K] {m : ℕ} [NeZero m]

/-- The generalized Pauli element `pauliElem hε g : sl (ZMod m) K`: equals `⟨pauliMat ε g, ...⟩`
for `g ≠ (0, 0)`, and `0` for `g = (0, 0)`. -/
@[expose] def pauliElem {ε : K} (hε : IsPrimitiveRoot ε m) (g : ZMod m × ZMod m) :
    sl (ZMod m) K :=
  if hg : g = (0, 0) then 0
  else ⟨pauliMat ε g, LinearMap.mem_ker.mpr (trace_pauliMat_eq_zero hε hg)⟩

/-- `pauliElem hε (0, 0) = 0`. -/
@[simp]
theorem pauliElem_zero {ε : K} (hε : IsPrimitiveRoot ε m) :
    pauliElem hε (0, 0) = 0 := by
  simp [pauliElem]

/-- Underlying matrix of `pauliElem hε g` when `g ≠ (0, 0)`. -/
@[simp]
theorem pauliElem_val_of_ne {ε : K} (hε : IsPrimitiveRoot ε m) {g : ZMod m × ZMod m}
    (hg : g ≠ (0, 0)) :
    (pauliElem hε g).val = pauliMat ε g := by
  simp [pauliElem, hg]

/-- `pauliElem hε g ≠ 0` whenever `g ≠ (0, 0)`. -/
theorem pauliElem_ne_zero {ε : K} (hε : IsPrimitiveRoot ε m) {g : ZMod m × ZMod m}
    (hg : g ≠ (0, 0)) :
    pauliElem hε g ≠ 0 := by
  intro h0
  have hval : pauliMat ε g = 0 := by
    have := congrArg Subtype.val h0
    simpa [pauliElem, hg] using this
  have h00 := congrFun (congrFun hval 0) g.2
  simp [pauliMat_apply] at h00

/-- Commutator formula in `sl (ZMod m) K` for generalized Pauli elements:
`⁅pauliElem hε g₁, pauliElem hε g₂⁆ =
  (zmodPow ε (g₂.1 * g₁.2) - zmodPow ε (g₁.1 * g₂.2)) • pauliElem hε (g₁ + g₂)`. -/
theorem lie_pauliElem {ε : K} (hε : IsPrimitiveRoot ε m) (g₁ g₂ : ZMod m × ZMod m) :
    ⁅pauliElem hε g₁, pauliElem hε g₂⁆ =
      (zmodPow ε (g₂.1 * g₁.2) - zmodPow ε (g₁.1 * g₂.2)) • pauliElem hε (g₁ + g₂) := by
  by_cases hg₁ : g₁ = (0, 0)
  · subst hg₁
    simp
  · by_cases hg₂ : g₂ = (0, 0)
    · subst hg₂
      simp
    · apply Subtype.ext
      rw [sl_bracket, pauliElem_val_of_ne hε hg₁, pauliElem_val_of_ne hε hg₂,
        pauliMat_mul_pauliMat hε.pow_eq_one g₁ g₂, pauliMat_mul_pauliMat hε.pow_eq_one g₂ g₁,
        add_comm g₂ g₁, ← sub_smul]
      by_cases hsum : g₁ + g₂ = (0, 0)
      · have hg₂_eq : g₂ = -g₁ := eq_neg_of_add_eq_zero_right hsum
        have hcoef : zmodPow ε (g₂.1 * g₁.2) - zmodPow ε (g₁.1 * g₂.2) = 0 := by
          rw [hg₂_eq]
          simp [mul_comm]
        rw [hcoef, zero_smul, hsum, pauliElem_zero, smul_zero]
        rfl
      · simp [pauliElem, hsum]

/-- The Pauli `(ZMod m × ZMod m)`-grading on `sl (ZMod m) K`:
`K ∙ pauliElem hε g` (which is `⊥` at `(0, 0)` and 1-dimensional for `g ≠ (0, 0)`). -/
@[expose] def pauliGrading {ε : K} (hε : IsPrimitiveRoot ε m) (g : ZMod m × ZMod m) :
    Submodule K (sl (ZMod m) K) :=
  K ∙ pauliElem hε g

/-- Definitional characterization of `pauliGrading`. -/
theorem pauliGrading_def {ε : K} (hε : IsPrimitiveRoot ε m) (g : ZMod m × ZMod m) :
    pauliGrading hε g = K ∙ pauliElem hε g := rfl

/-- The `(0, 0)`-component of `pauliGrading` is `⊥`. -/
@[simp]
theorem pauliGrading_zero {ε : K} (hε : IsPrimitiveRoot ε m) :
    pauliGrading hε (0, 0) = ⊥ := by
  simp [pauliGrading]

/-- `pauliElem hε g` lies in `pauliGrading hε g`. -/
@[simp]
theorem pauliElem_mem_pauliGrading {ε : K} (hε : IsPrimitiveRoot ε m) (g : ZMod m × ZMod m) :
    pauliElem hε g ∈ pauliGrading hε g :=
  Submodule.mem_span_singleton_self _

/-- Every non-zero component `pauliGrading hε g` (`g ≠ (0, 0)`) is nontrivial. -/
theorem pauliGrading_ne_bot {ε : K} (hε : IsPrimitiveRoot ε m) {g : ZMod m × ZMod m}
    (hg : g ≠ (0, 0)) :
    pauliGrading hε g ≠ ⊥ := by
  intro hbot
  have hmem := pauliElem_mem_pauliGrading hε g
  rw [hbot, Submodule.mem_bot] at hmem
  exact pauliElem_ne_zero hε hg hmem

/-- Every component `pauliGrading hε g` has `Module.rank K ≤ 1`. -/
theorem rank_pauliGrading_le_one {ε : K} (hε : IsPrimitiveRoot ε m) (g : ZMod m × ZMod m) :
    Module.rank K (pauliGrading hε g) ≤ 1 := by
  rw [pauliGrading]
  exact (rank_span_le _).trans (by simp)

/-- `pauliGrading` satisfies `SetLike.GradedBracket`. -/
@[expose] instance instGradedBracketPauliGrading {ε : K} (hε : IsPrimitiveRoot ε m) :
    SetLike.GradedBracket (pauliGrading hε) (pauliGrading hε) where
  bracket_mem := by
    intro i j x y hx hy
    rw [pauliGrading, Submodule.mem_span_singleton] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    rw [smul_lie, lie_smul, lie_pauliElem, smul_smul, smul_smul, vadd_eq_add]
    exact (pauliGrading hε (i + j)).smul_mem _ (pauliElem_mem_pauliGrading hε (i + j))

/-- The Pauli components are mutually independent. -/
theorem pauliGrading_iSupIndep {ε : K} (hε : IsPrimitiveRoot ε m) :
    iSupIndep (pauliGrading hε) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  by_cases hi0 : i = (0, 0)
  · subst hi0
    have hvi := hv (0, 0) hi
    rwa [pauliGrading_zero, Submodule.mem_bot] at hvi
  · have hval : (∑ g ∈ s, (v g).val) = 0 := by
      have hcoe := AddSubmonoidClass.coe_finsetSum v s
      change (∑ g ∈ s, v g).val = ∑ g ∈ s, (v g).val at hcoe
      rw [← hcoe, hsum]
      rfl
    have hmul : (∑ g ∈ s, (v g).val) * pauliMat ε (-i) = 0 := by
      rw [hval, Matrix.zero_mul]
    rw [Finset.sum_mul] at hmul
    have htr : Matrix.trace (∑ g ∈ s, (v g).val * pauliMat ε (-i)) = 0 := by
      rw [hmul, Matrix.trace_zero]
    rw [Matrix.trace_sum] at htr
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hv i hi)
    have hsingle : (∑ g ∈ s, Matrix.trace ((v g).val * pauliMat ε (-i))) =
        r * zmodPow ε ((-i.1) * i.2) * (m : K) := by
      rw [Finset.sum_eq_single_of_mem i hi]
      · have hv_val : (v i).val = r • pauliMat ε i := by
          rw [← hr, SetLike.val_smul, pauliElem_val_of_ne hε hi0]
        rw [hv_val, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          trace_pauliMat_mul_neg hε i i]
        simp only [↓reduceIte]
        ring
      · intro g hg hgi
        by_cases hg0 : g = (0, 0)
        · subst hg0
          have hv0 := hv (0, 0) hg
          rw [pauliGrading_zero, Submodule.mem_bot] at hv0
          rw [hv0]
          change Matrix.trace ((0 : Matrix (ZMod m) (ZMod m) K) * pauliMat ε (-i)) = 0
          rw [Matrix.zero_mul, Matrix.trace_zero]
        · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv g hg)
          have hv_val : (v g).val = c • pauliMat ε g := by
            rw [← hc, SetLike.val_smul, pauliElem_val_of_ne hε hg0]
          rw [hv_val, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            trace_pauliMat_mul_neg hε g i]
          simp only [hgi, ↓reduceIte, mul_zero]
    rw [hsingle] at htr
    have hm_ne : (m : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot hε
    have hpow_ne : zmodPow ε ((-i.1) * i.2) ≠ 0 := pow_ne_zero _ (hε.ne_zero (NeZero.ne m))
    have hr0 : r = 0 :=
      ((mul_eq_zero.mp htr).resolve_right hm_ne |> mul_eq_zero.mp).resolve_right hpow_ne
    rw [← hr, hr0, zero_smul]

/-- The Pauli components span all of `sl (ZMod m) K`. -/
theorem iSup_pauliGrading_eq_top {ε : K} (hε : IsPrimitiveRoot ε m) :
    (⨆ g : ZMod m × ZMod m, pauliGrading hε g) = ⊤ := by
  apply top_unique
  intro X _
  have hmem : X.val ∈ Submodule.span K (Set.range (pauliMat (m := m) ε)) := by
    rw [span_range_pauliMat_eq_top hε]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have htr : Matrix.trace X.val = 0 := LinearMap.mem_ker.mp X.property
  rw [← hc, Matrix.trace_sum] at htr
  have hc0 : c (0, 0) = 0 := by
    have hterm : ∀ g : ZMod m × ZMod m,
        Matrix.trace (c g • pauliMat ε g) = if g = (0, 0) then c (0, 0) * (m : K) else 0 := by
      intro g
      rw [Matrix.trace_smul, smul_eq_mul]
      by_cases hg : g = (0, 0)
      · subst hg
        simp only [↓reduceIte]
        have h0 : ((0 : ZMod m), (0 : ZMod m)) = 0 := rfl
        rw [h0, pauliMat_zero, Matrix.trace_one, ZMod.card]
      · simp [hg, trace_pauliMat_eq_zero hε hg]
    rw [Finset.sum_congr rfl fun g _ ↦ hterm g, Finset.sum_ite_eq'] at htr
    simp only [Finset.mem_univ, ↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (natCast_ne_zero_of_isPrimitiveRoot hε)
  have hXeq : X = ∑ g : ZMod m × ZMod m, c g • pauliElem hε g := by
    apply Subtype.ext
    have hcoe : (∑ g : ZMod m × ZMod m, c g • pauliElem hε g).val =
        ∑ g : ZMod m × ZMod m, c g • (pauliElem hε g).val := by
      have hsum := AddSubmonoidClass.coe_finsetSum
        (fun g : ZMod m × ZMod m ↦ c g • pauliElem hε g) Finset.univ
      change (∑ g : ZMod m × ZMod m, c g • pauliElem hε g).val =
        ∑ g : ZMod m × ZMod m, (c g • pauliElem hε g).val at hsum
      exact hsum
    rw [hcoe, ← hc]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g = (0, 0)
    · subst hg
      simp only [hc0, zero_smul, pauliElem_zero]
    · change c g • pauliMat ε g = c g • (pauliElem hε g).val
      rw [pauliElem_val_of_ne hε hg]
  rw [hXeq]
  exact Submodule.sum_mem _ fun g _ ↦
    Submodule.mem_iSup_of_mem g ((pauliGrading hε g).smul_mem _ (pauliElem_mem_pauliGrading hε g))

/-- The Pauli grading forms an internal direct sum of `sl (ZMod m) K`. -/
theorem isInternal_pauliGrading {ε : K} (hε : IsPrimitiveRoot ε m) :
    DirectSum.IsInternal (pauliGrading hε) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (pauliGrading_iSupIndep hε) (iSup_pauliGrading_eq_top hε)

/-- Internal `GradedLieAlgebra` instance on `sl (ZMod m) K` for the Pauli grading. -/
noncomputable instance instGradedLieAlgebraPauliGrading {ε : K}
    (hε : IsPrimitiveRoot ε m) :
    GradedLieAlgebra (pauliGrading hε) where
  toGradedBracket := instGradedBracketPauliGrading hε
  toDecomposition := (isInternal_pauliGrading hε).chooseDecomposition

end PauliGrading

/-! ### Concrete `[Nontrivial]` witness over `ℚ` for `m = 2`, `ε = -1` -/

/-- Witness over `ℚ`: `-1` is a primitive `2`-nd root of unity in `ℚ`, and the Pauli grading on
`sl (ZMod 2) ℚ` satisfies `⁅X_{(1,0)}, X_{(0,1)}⁆ = 2 • X_{(1,1)} ≠ 0`. -/
theorem pauliGrading_witness_rat :
    ∃ hε : IsPrimitiveRoot (-1 : ℚ) 2,
      ⁅pauliElem hε (1, 0), pauliElem hε (0, 1)⁆ ≠ 0 := by
  have hε : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  refine ⟨hε, ?_⟩
  rw [lie_pauliElem]
  have hcoef : zmodPow (-1 : ℚ) ((0 : ZMod 2) * (0 : ZMod 2)) -
      zmodPow (-1 : ℚ) ((1 : ZMod 2) * (1 : ZMod 2)) = 2 := by
    simp only [mul_zero, mul_one, zmodPow, ZMod.val_zero, pow_zero, ZMod.val_one, pow_one]
    norm_num
  rw [hcoef]
  intro h0
  have hne : pauliElem hε ((1, 0) + (0, 1)) ≠ 0 := by
    apply pauliElem_ne_zero
    decide
  exact hne ((smul_eq_zero.mp h0).resolve_left (by norm_num))

end LieAlgebra.SpecialLinear
