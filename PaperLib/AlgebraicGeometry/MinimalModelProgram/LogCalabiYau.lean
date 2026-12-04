module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.BCHM.ProjectiveLine
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.SectionRing
public import PaperLib.AlgebraicGeometry.Positivity.AmpleModulo
public import Mathlib.NumberTheory.NumberField.Basic

import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LinearEquivalence

/-!
# Log Calabi--Yau Varieties, Almost Ample Divisors, and the Lang--Vojta Conjecture

This module develops three interconnected components of birational and Diophantine geometry on
genuine schemes (`AlgebraicGeometry.Scheme`) and Weil / $\mathbb{R}$-Weil divisors
(`SchemeWeilDivisor`, `SchemeRatWeilDivisor`, `SchemeRealWeilDivisor`), proved in Lean with standard
axioms:

1. **Almost ample $\mathbb{R}$- and $\mathbb{Q}$-Weil divisors**:
   - `SchemeRealWeilDivisor.IsAlmostAmple B`: $B$ is $\mathbb{R}$-Cartier and for every
     $\mathbb{R}$-ample divisor $A$ there exists $b > 0$ such that $b B - A$ is $\mathbb{R}$-nef.
   - `SchemeRatWeilDivisor.IsAlmostAmple`: rational counterpart with rational $b > 0$, shown
     equivalent to `SchemeRealWeilDivisor.IsAlmostAmple` on the scalar extension
     `RatWeilDivisor.toRealWeilDivisor B`.
   - Algebraic and positivity API: invariance under $\mathbb{R}$-linear equivalence, closure under
     positive scaling and adding $\mathbb{R}$-nef divisors, and the exact positivity consequences
     when $X$ carries an $\mathbb{R}$-ample divisor (`IsAlmostAmple.isRAmple_of_exists_isRAmple`,
     `IsAlmostAmple.isRNef_of_exists_isRAmple`, `IsAlmostAmple.isRBig_of_exists_isRAmple`).
2. **Reduced effective boundary divisors, log Calabi--Yau pairs, and log Calabi--Yau varieties**:
   - `SchemeWeilDivisor.IsReducedEffective D`: every codimension-one coefficient lies in $\{0, 1\}$.
   - `SchemeWeilDivisor.IsLogCalabiYauPair k K D`: $K$ is a canonical divisor on $Z / k$, $D$ is
     reduced effective, and $K + D \sim 0$ (integral linear equivalence of Weil divisors, implying
     $\mathbb{Q}$- and $\mathbb{R}$-linear triviality), with the $D = 0$ projective Calabi--Yau
     specialization.
   - `Scheme.IsLogCalabiYau k X`: existence of a normal integral Noetherian projective
     compactification $Z / k$, an open immersion $j : X \hookrightarrow Z$ over $k$, a canonical
     divisor $K_Z$, and a reduced effective boundary divisor $D$ supported exactly on the
     codimension-one points outside $j(X)$ such that `IsLogCalabiYauPair k K_Z D`.
   - Projective Calabi--Yau varieties (`D = 0`, `j = 𝟙 Z`) are log Calabi--Yau.
3. **Canonical Open Lang--Vojta Conjecture (`Prop`, `Mathlib` `RiemannHypothesis` pattern)**:
   - `integralPointSet`, `NotZariskiDenseIntegralPoints`, `LangVojtaFor`, and
     `LangVojtaConjecture` (all (under standard Lean axioms) `Prop` definitions, never `megatheorem`
     or `axiom`),
     together with clean `_def`/`_iff` unfolding lemmas, Zariski-closure characterization, and
     conditional specialization to the projective ($D = 0$) case relating to
     `NotZariskiDenseRationalPoints`.
4. **Domain-authentic `[Nontrivial]` witnesses on $\mathbb{P}^1_k$**:
   - Positive witness: on $\mathbb{P}^1_k$, $K_{\mathbb{P}^1_k} = -2[\infty]$ and the reduced
     effective boundary $D = [0] + [\infty]$ satisfy $K_{\mathbb{P}^1_k} + D \sim 0$, giving
     `IsLogCalabiYauPair k (projectiveLineCanonicalDivisor k) ([0] + [\infty])` and showing that
     the multiplicative torus $\mathbb{G}_{m,k} = \mathbb{P}^1_k \setminus \{0, \infty\}$ is
     log Calabi--Yau (`IsLogCalabiYau k`).
   - Negative witness: $D = 0$ fails `IsLogCalabiYauPair` on $\mathbb{P}^1_k$ (since
     $-2[\infty] \not\sim 0$).

## Main declarations

* `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsAlmostAmple`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.isAlmostAmple_def`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.isAlmostAmple_iff`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.isAlmostAmple_iff_exists_rat`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRLinearEquiv.isAlmostAmple_iff`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsAlmostAmple.smul_of_pos`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsAlmostAmple.add_of_isRNef`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsAlmostAmple.add`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsAlmostAmple.isRAmple_of_exists_isRAmple`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsAlmostAmple.isRNef_of_exists_isRAmple`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsAlmostAmple.isRBig_of_exists_isRAmple`,
  `TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.IsAlmostAmple`,
  `TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.isAlmostAmple_iff_toReal`
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsReducedEffective`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isReducedEffective_def`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isReducedEffective_iff`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isReducedEffective_zero`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isReducedEffective_ofPoint`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsReducedEffective.nonneg`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isReducedEffective_ofPoint_add_ofPoint_of_ne`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLogCalabiYauPair`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isLogCalabiYauPair_def`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isLogCalabiYauPair_iff`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLogCalabiYauPair.isRLinearEquiv_zero`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLogCalabiYauPair.of_linearlyEquivalent_canonical`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.isLogCalabiYauPair_zero_iff`,
  `TauCeti.AlgebraicGeometry.Scheme.IsLogCalabiYau`,
  `TauCeti.AlgebraicGeometry.Scheme.isLogCalabiYau_def`,
  `TauCeti.AlgebraicGeometry.Scheme.isLogCalabiYau_iff`,
  `TauCeti.AlgebraicGeometry.Scheme.isLogCalabiYau_of_projectiveCalabiYau`
* `TauCeti.AlgebraicGeometry.integralPointSet`,
  `TauCeti.AlgebraicGeometry.integralPointSet_def`,
  `TauCeti.AlgebraicGeometry.mem_integralPointSet_iff`,
  `TauCeti.AlgebraicGeometry.NotZariskiDenseIntegralPoints`,
  `TauCeti.AlgebraicGeometry.notZariskiDenseIntegralPoints_def`,
  `TauCeti.AlgebraicGeometry.notZariskiDenseIntegralPoints_iff`,
  `TauCeti.AlgebraicGeometry.notZariskiDenseIntegralPoints_iff_closure_ne_univ`,
  `TauCeti.AlgebraicGeometry.LangVojtaFor`,
  `TauCeti.AlgebraicGeometry.langVojtaFor_def`,
  `TauCeti.AlgebraicGeometry.langVojtaFor_iff`,
  `TauCeti.AlgebraicGeometry.LangVojtaConjecture`,
  `TauCeti.AlgebraicGeometry.langVojtaConjecture_def`,
  `TauCeti.AlgebraicGeometry.langVojtaConjecture_iff`,
  `TauCeti.AlgebraicGeometry.NotZariskiDenseIntegralPoints`
* `TauCeti.AlgebraicGeometry.projectiveLineOriginCodimOne`,
  `TauCeti.AlgebraicGeometry.projectiveLineTorusBoundary`,
  `TauCeti.AlgebraicGeometry.isReducedEffective_projectiveLineTorusBoundary`,
  `TauCeti.AlgebraicGeometry.isLogCalabiYauPair_projectiveLine_torusBoundary`,
  `TauCeti.AlgebraicGeometry.isLogCalabiYau_projectiveLineTorus`,
  `TauCeti.AlgebraicGeometry.not_isLogCalabiYauPair_projectiveLine_zero`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

/-! ### Part 1: Almost Ample $\mathbb{R}$- and $\mathbb{Q}$-Weil Divisors -/

namespace SchemeRealWeilDivisor

section AlmostAmple

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  {B B₁ B₂ D : SchemeRealWeilDivisor X}

/-- An $\mathbb{R}$-Weil divisor $B$ is **almost ample** if it is $\mathbb{R}$-Cartier and for
every $\mathbb{R}$-ample divisor $A$ on $X$, there exists a real scalar $b > 0$ such that
$b B - A$ is $\mathbb{R}$-nef. -/
def IsAlmostAmple (B : SchemeRealWeilDivisor X) : Prop :=
  IsRCartier B ∧ ∀ A : SchemeRealWeilDivisor X, IsRAmple A → ∃ b : ℝ, 0 < b ∧ IsRNef (b • B - A)

/-- Definitional unfolding of `SchemeRealWeilDivisor.IsAlmostAmple`. -/
theorem isAlmostAmple_def (B : SchemeRealWeilDivisor X) :
    IsAlmostAmple B =
      (IsRCartier B ∧
        ∀ A : SchemeRealWeilDivisor X, IsRAmple A → ∃ b : ℝ, 0 < b ∧ IsRNef (b • B - A)) := rfl

/-- Characterization of `SchemeRealWeilDivisor.IsAlmostAmple`. -/
@[grind =]
theorem isAlmostAmple_iff :
    IsAlmostAmple B ↔
      IsRCartier B ∧
        ∀ A : SchemeRealWeilDivisor X, IsRAmple A → ∃ b : ℝ, 0 < b ∧ IsRNef (b • B - A) := Iff.rfl

/-- Every almost ample divisor is $\mathbb{R}$-Cartier. -/
theorem IsAlmostAmple.isRCartier (hB : IsAlmostAmple B) : IsRCartier B := hB.1

/-- Almost ampleness is invariant under $\mathbb{R}$-linear equivalence. -/
theorem IsRLinearEquiv.isAlmostAmple_iff (h : IsRLinearEquiv B₁ B₂) :
    IsAlmostAmple B₁ ↔ IsAlmostAmple B₂ := by
  refine and_congr h.isRCartier_iff <| forall_congr' fun A ↦ imp_congr_right fun _ ↦
    exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
  have hsub : IsRLinearEquiv (b • B₁ - A) (b • B₂ - A) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact (h.smul b).add (.refl (-A))
  exact hsub.isRNef_iff

/-- Positive real scaling preserves almost ampleness. -/
theorem IsAlmostAmple.smul_of_pos (hB : IsAlmostAmple B) {r : ℝ} (hr : 0 < r) :
    IsAlmostAmple (r • B) := by
  refine ⟨hB.1.smul r, fun A hA ↦ ?_⟩
  obtain ⟨b, hb, hnef⟩ := hB.2 A hA
  refine ⟨b / r, div_pos hb hr, ?_⟩
  rwa [smul_smul, div_mul_cancel₀ b hr.ne']

/-- Positive real scaling invariance of almost ampleness. -/
theorem isAlmostAmple_smul_of_pos_iff {r : ℝ} (hr : 0 < r) :
    IsAlmostAmple (r • B) ↔ IsAlmostAmple B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hr.ne'] using h.smul_of_pos (inv_pos.mpr hr),
   fun h ↦ h.smul_of_pos hr⟩

/-- Adding an $\mathbb{R}$-nef divisor to an almost ample divisor yields an almost ample divisor. -/
theorem IsAlmostAmple.add_of_isRNef (hB : IsAlmostAmple B) (hD : IsRNef D) :
    IsAlmostAmple (B + D) := by
  refine ⟨hB.1.add hD.1, fun A hA ↦ ?_⟩
  obtain ⟨b, hb, hnef⟩ := hB.2 A hA
  refine ⟨b, hb, ?_⟩
  have hsum : b • (B + D) - A = (b • B - A) + b • D := by rw [smul_add]; abel
  rw [hsum]
  exact hnef.add (hD.smul hb.le)

/-- If $X$ admits at least one $\mathbb{R}$-ample divisor, then every almost ample divisor $B$ is
$\mathbb{R}$-ample (since $b B = (b B - A) + A$ is the sum of an $\mathbb{R}$-nef and an
$\mathbb{R}$-ample divisor, hence $\mathbb{R}$-ample, and scaling by $b^{-1} > 0$ preserves
$\mathbb{R}$-ampleness). -/
theorem IsAlmostAmple.isRAmple_of_exists_isRAmple (hB : IsAlmostAmple B)
    (hEx : ∃ A : SchemeRealWeilDivisor X, IsRAmple A) :
    IsRAmple B := by
  obtain ⟨A, hA⟩ := hEx
  obtain ⟨b, hb, hnef⟩ := hB.2 A hA
  have hbB : IsRAmple (b • B) := by
    have heq : b • B = (b • B - A) + A := (sub_add_cancel (b • B) A).symm
    rw [heq]
    exact hnef.2 A hA
  simpa [inv_smul_smul₀ hb.ne'] using hbB.smul (inv_pos.mpr hb)

/-- If $X$ admits an $\mathbb{R}$-ample divisor, then every almost ample divisor is
$\mathbb{R}$-nef. -/
theorem IsAlmostAmple.isRNef_of_exists_isRAmple (hB : IsAlmostAmple B)
    (hEx : ∃ A : SchemeRealWeilDivisor X, IsRAmple A) :
    IsRNef B :=
  (hB.isRAmple_of_exists_isRAmple hEx).isRNef

/-- If $X$ admits an $\mathbb{R}$-ample divisor, then every almost ample divisor is
$\mathbb{R}$-big. -/
theorem IsAlmostAmple.isRBig_of_exists_isRAmple (hB : IsAlmostAmple B)
    (hEx : ∃ A : SchemeRealWeilDivisor X, IsRAmple A) :
    IsRBig B :=
  (hB.isRAmple_of_exists_isRAmple hEx).isRBig

/-- The sum of two almost ample divisors is almost ample. -/
theorem IsAlmostAmple.add (h₁ : IsAlmostAmple B₁) (h₂ : IsAlmostAmple B₂) :
    IsAlmostAmple (B₁ + B₂) := by
  refine ⟨h₁.1.add h₂.1, fun A hA ↦ ?_⟩
  have h2nef : IsRNef B₂ := h₂.isRNef_of_exists_isRAmple ⟨A, hA⟩
  exact (h₁.add_of_isRNef h2nef).2 A hA

/-- Almost ampleness is equivalent to requiring the scaling constant $b$ to be a positive rational
number $q \in \mathbb{Q}_{>0}$. -/
theorem isAlmostAmple_iff_exists_rat :
    IsAlmostAmple B ↔
      IsRCartier B ∧
        ∀ A : SchemeRealWeilDivisor X, IsRAmple A →
          ∃ q : ℚ, 0 < q ∧ IsRNef ((q : ℝ) • B - A) := by
  refine and_congr_right fun hRC ↦ ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨b, hb, hnef⟩ := h A hA
    obtain ⟨q, hbq⟩ := exists_rat_gt b
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hb.trans hbq
    have hBnef : IsRNef B :=
      IsAlmostAmple.isRNef_of_exists_isRAmple ⟨hRC, h⟩ ⟨A, hA⟩
    refine ⟨q, hq_pos, ?_⟩
    have hsplit : (q : ℝ) • B - A = (b • B - A) + ((q : ℝ) - b) • B := by
      rw [sub_smul]; abel
    rw [hsplit]
    exact hnef.add (hBnef.smul (sub_pos.mpr hbq).le)
  · obtain ⟨q, hq, hnef⟩ := h A hA
    exact ⟨(q : ℝ), by exact_mod_cast hq, hnef⟩

end AlmostAmple

end SchemeRealWeilDivisor

namespace SchemeRatWeilDivisor

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] {B : SchemeRatWeilDivisor X}

/-- A $\mathbb{Q}$-Weil divisor $B$ is **almost ample** if it is $\mathbb{Q}$-Cartier and for every
$\mathbb{R}$-ample divisor $A$ on $X$, there exists $q \in \mathbb{Q}_{>0}$ such that
$(q B)_{\mathbb{R}} - A$ is $\mathbb{R}$-nef. -/
def IsAlmostAmple (B : SchemeRatWeilDivisor X) : Prop :=
  IsQCartier B ∧ ∀ A : SchemeRealWeilDivisor X, SchemeRealWeilDivisor.IsRAmple A →
    ∃ q : ℚ, 0 < q ∧ SchemeRealWeilDivisor.IsRNef (RatWeilDivisor.toRealWeilDivisor (q • B) - A)

/-- Definitional unfolding of `SchemeRatWeilDivisor.IsAlmostAmple`. -/
theorem isAlmostAmple_def (B : SchemeRatWeilDivisor X) :
    IsAlmostAmple B =
      (IsQCartier B ∧
        ∀ A : SchemeRealWeilDivisor X, SchemeRealWeilDivisor.IsRAmple A →
          ∃ q : ℚ, 0 < q ∧
            SchemeRealWeilDivisor.IsRNef (RatWeilDivisor.toRealWeilDivisor (q • B) - A)) := rfl

/-- Characterization of `SchemeRatWeilDivisor.IsAlmostAmple`. -/
@[grind =]
theorem isAlmostAmple_iff :
    IsAlmostAmple B ↔
      IsQCartier B ∧
        ∀ A : SchemeRealWeilDivisor X, SchemeRealWeilDivisor.IsRAmple A →
          ∃ q : ℚ, 0 < q ∧
            SchemeRealWeilDivisor.IsRNef (RatWeilDivisor.toRealWeilDivisor (q • B) - A) := Iff.rfl

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
private lemma toRealWeilDivisor_qsmul (q : ℚ) (B : SchemeRatWeilDivisor X) :
    RatWeilDivisor.toRealWeilDivisor (q • B) = (q : ℝ) • RatWeilDivisor.toRealWeilDivisor B := by
  ext x
  simp [RatWeilDivisor.toRealWeilDivisor_apply, Rat.smul_def]

/-- A $\mathbb{Q}$-Cartier $\mathbb{Q}$-Weil divisor $B$ is almost ample as a $\mathbb{Q}$-divisor
if and only if its real scalar extension $B_{\mathbb{R}}$ is almost ample as an $\mathbb{R}$-Weil
divisor. -/
theorem isAlmostAmple_iff_toReal (hQ : IsQCartier B) :
    IsAlmostAmple B ↔ SchemeRealWeilDivisor.IsAlmostAmple (RatWeilDivisor.toRealWeilDivisor B) := by
  rw [isAlmostAmple_iff, SchemeRealWeilDivisor.isAlmostAmple_iff_exists_rat]
  simp only [hQ, hQ.toReal_isRCartier, true_and, toRealWeilDivisor_qsmul]

end SchemeRatWeilDivisor

/-! ### Part 2: Reduced Effective Divisors and Log Calabi--Yau Pairs and Varieties -/

namespace SchemeWeilDivisor

section ReducedEffective

variable {X : Scheme.{u}} {D : SchemeWeilDivisor X}

/-- A Weil divisor $D$ on $X$ is **reduced effective** if every codimension-one coefficient $D(x)$
is either $0$ or $1$. -/
def IsReducedEffective (D : SchemeWeilDivisor X) : Prop :=
  ∀ x : CodimensionOnePoint X, D x = 0 ∨ D x = 1

/-- Definitional unfolding of `SchemeWeilDivisor.IsReducedEffective`. -/
theorem isReducedEffective_def (D : SchemeWeilDivisor X) :
    IsReducedEffective D = ∀ x : CodimensionOnePoint X, D x = 0 ∨ D x = 1 := rfl

/-- Characterization of `SchemeWeilDivisor.IsReducedEffective`. -/
@[grind =]
theorem isReducedEffective_iff :
    IsReducedEffective D ↔ ∀ x : CodimensionOnePoint X, D x = 0 ∨ D x = 1 := Iff.rfl

/-- The zero Weil divisor is reduced effective. -/
@[simp]
theorem isReducedEffective_zero : IsReducedEffective (0 : SchemeWeilDivisor X) :=
  fun _ ↦ Or.inl rfl

/-- Every prime divisor `[x]` is reduced effective. -/
@[simp]
theorem isReducedEffective_ofPoint (x : CodimensionOnePoint X) :
    IsReducedEffective (WeilDivisor.ofPoint x) := by
  intro y
  by_cases hy : y = x
  · subst hy; exact Or.inr (WeilDivisor.coeff_ofPoint_self y)
  · exact Or.inl (WeilDivisor.coeff_ofPoint_of_ne hy)

/-- Every reduced effective Weil divisor is effective (`0 ≤ D`). -/
theorem IsReducedEffective.nonneg (hD : IsReducedEffective D) : 0 ≤ D := fun x ↦ by
  rcases hD x with h0 | h1
  · simp [h0]
  · simp [h1]

/-- A sum `[x] + [y]` of two distinct prime divisors is reduced effective. -/
theorem isReducedEffective_ofPoint_add_ofPoint_of_ne {x y : CodimensionOnePoint X} (hxy : x ≠ y) :
    IsReducedEffective (WeilDivisor.ofPoint x + WeilDivisor.ofPoint y) := by
  intro z
  change WeilDivisor.coeff (WeilDivisor.ofPoint x) z +
      WeilDivisor.coeff (WeilDivisor.ofPoint y) z = 0 ∨
    WeilDivisor.coeff (WeilDivisor.ofPoint x) z +
      WeilDivisor.coeff (WeilDivisor.ofPoint y) z = 1
  by_cases hzx : z = x
  · subst hzx
    rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hxy]
    exact Or.inr rfl
  · by_cases hzy : z = y
    · subst hzy
      rw [WeilDivisor.coeff_ofPoint_of_ne hxy.symm, WeilDivisor.coeff_ofPoint_self]
      exact Or.inr rfl
    · rw [WeilDivisor.coeff_ofPoint_of_ne hzx, WeilDivisor.coeff_ofPoint_of_ne hzy]
      exact Or.inl rfl

end ReducedEffective

section LogCalabiYauPair

variable (k : Type u) [Field k] {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of k))]
  [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of k))]

/-- A pair $(Z, D)$ equipped with a Weil divisor $K$ on a normal integral Noetherian $k$-variety
$Z$ is a **log Calabi--Yau pair** if $K$ is a canonical divisor on $Z / k$, $D$ is a reduced
effective Weil divisor, and $K + D \sim 0$ (integral linear equivalence of Weil divisors). -/
def IsLogCalabiYauPair (K D : SchemeWeilDivisor Z) : Prop :=
  K.IsCanonicalDivisor k ∧ D.IsReducedEffective ∧
    (WeilDivisor.OrderSystem.ofScheme Z).LinearlyEquivalent (K + D) 0

/-- Definitional unfolding of `SchemeWeilDivisor.IsLogCalabiYauPair`. -/
theorem isLogCalabiYauPair_def (K D : SchemeWeilDivisor Z) :
    IsLogCalabiYauPair k K D =
      (K.IsCanonicalDivisor k ∧ D.IsReducedEffective ∧
        (WeilDivisor.OrderSystem.ofScheme Z).LinearlyEquivalent (K + D) 0) := rfl

/-- Characterization of `SchemeWeilDivisor.IsLogCalabiYauPair`. -/
@[grind =]
theorem isLogCalabiYauPair_iff {K D : SchemeWeilDivisor Z} :
    IsLogCalabiYauPair k K D ↔
      K.IsCanonicalDivisor k ∧ D.IsReducedEffective ∧
        (WeilDivisor.OrderSystem.ofScheme Z).LinearlyEquivalent (K + D) 0 := Iff.rfl

omit [IsNormalScheme Z] in
/-- Integral linear equivalence $D_1 \sim D_2$ implies $\mathbb{R}$-linear equivalence
$(D_1)_{\mathbb{R}} \sim_{\mathbb{R}} (D_2)_{\mathbb{R}}$. -/
theorem isRLinearEquiv_of_linearlyEquivalent {D₁ D₂ : SchemeWeilDivisor Z}
    (hlin : (WeilDivisor.OrderSystem.ofScheme Z).LinearlyEquivalent D₁ D₂) :
    SchemeRealWeilDivisor.IsRLinearEquiv
      (WeilDivisor.toRealWeilDivisor D₁) (WeilDivisor.toRealWeilDivisor D₂) := by
  obtain ⟨g, hg⟩ :=
    (WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor _).mp hlin
  rw [SchemeRealWeilDivisor.isRLinearEquiv_iff, ← map_sub, ← hg]
  exact Submodule.subset_span ⟨g, rfl⟩

/-- Every log Calabi--Yau pair satisfies $K + D \sim_{\mathbb{R}} 0$. -/
theorem IsLogCalabiYauPair.isRLinearEquiv_zero {K D : SchemeWeilDivisor Z}
    (h : IsLogCalabiYauPair k K D) :
    SchemeRealWeilDivisor.IsRLinearEquiv
      (WeilDivisor.toRealWeilDivisor K + WeilDivisor.toRealWeilDivisor D) 0 := by
  simpa [map_add, map_zero] using isRLinearEquiv_of_linearlyEquivalent h.2.2

/-- Replacing the canonical divisor $K$ by a linearly equivalent divisor $K'$ preserves the log
Calabi--Yau pair property. -/
theorem IsLogCalabiYauPair.of_linearlyEquivalent_canonical {K K' D : SchemeWeilDivisor Z}
    (h : IsLogCalabiYauPair k K D)
    (hlin : (WeilDivisor.OrderSystem.ofScheme Z).LinearlyEquivalent K K') :
    IsLogCalabiYauPair k K' D :=
  ⟨h.1.of_linearlyEquivalent k hlin, h.2.1,
    (WeilDivisor.OrderSystem.LinearlyEquivalent.add_right _ hlin.symm D).trans h.2.2⟩

/-- When the boundary divisor is zero ($D = 0$), $(Z, 0)$ is a log Calabi--Yau pair if and only if
$K$ is a canonical divisor linearly equivalent to $0$ (a Calabi--Yau variety). -/
@[simp]
theorem isLogCalabiYauPair_zero_iff {K : SchemeWeilDivisor Z} :
    IsLogCalabiYauPair k K 0 ↔
      K.IsCanonicalDivisor k ∧ (WeilDivisor.OrderSystem.ofScheme Z).LinearlyEquivalent K 0 := by
  simp only [isLogCalabiYauPair_iff, isReducedEffective_zero, true_and, add_zero]

end LogCalabiYauPair

end SchemeWeilDivisor

namespace Scheme

section LogCalabiYau

variable (k : Type u) [Field k]

/-- A $k$-scheme $X$ is **log Calabi--Yau** if it admits a normal integral Noetherian projective
compactification $Z / k$ with an open immersion $j : X \hookrightarrow Z$ over $k$, a canonical
divisor $K_Z$ on $Z$, and a reduced effective boundary divisor $D$ supported on the codimension-one
points outside $j(X)$ (meaning $D(x) = 1 \iff x \notin \mathrm{range}(j)$ for every
$x \in Z^{(1)}$) such that $(Z, D)$ is a log Calabi--Yau pair ($K_Z + D \sim 0$). -/
def IsLogCalabiYau (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
    (_ : IsNoetherian Z) (_ : Z.IsProjectiveOver k)
    (j : X ⟶ Z) (_ : IsOpenImmersion j) (_ : j.IsOver (Spec (.of k)))
    (K_Z D : SchemeWeilDivisor Z),
      SchemeWeilDivisor.IsLogCalabiYauPair k K_Z D ∧
        ∀ x : CodimensionOnePoint Z, D x = 1 ↔ (x : Z) ∉ Set.range j.base

/-- Definitional unfolding of `Scheme.IsLogCalabiYau`. -/
theorem isLogCalabiYau_def (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsLogCalabiYau k X =
      (∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
        (_ : IsNoetherian Z) (_ : Z.IsProjectiveOver k)
        (j : X ⟶ Z) (_ : IsOpenImmersion j) (_ : j.IsOver (Spec (.of k)))
        (K_Z D : SchemeWeilDivisor Z),
          SchemeWeilDivisor.IsLogCalabiYauPair k K_Z D ∧
            ∀ x : CodimensionOnePoint Z, D x = 1 ↔ (x : Z) ∉ Set.range j.base) := rfl

/-- Characterization of `Scheme.IsLogCalabiYau`. -/
@[grind =]
theorem isLogCalabiYau_iff (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsLogCalabiYau k X ↔
      ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
        (_ : IsNoetherian Z) (_ : Z.IsProjectiveOver k)
        (j : X ⟶ Z) (_ : IsOpenImmersion j) (_ : j.IsOver (Spec (.of k)))
        (K_Z D : SchemeWeilDivisor Z),
          SchemeWeilDivisor.IsLogCalabiYauPair k K_Z D ∧
            ∀ x : CodimensionOnePoint Z, D x = 1 ↔ (x : Z) ∉ Set.range j.base := Iff.rfl

/-- Every normal projective Calabi--Yau variety ($K_Z \sim 0$, empty boundary $D = 0$, identity
compactification $j = \mathrm{id}_Z$) is log Calabi--Yau. -/
theorem isLogCalabiYau_of_projectiveCalabiYau (Z : Scheme.{u}) [Z.Over (Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [Z.IsProjectiveOver k]
    {K_Z : SchemeWeilDivisor Z} (hK : K_Z.IsCanonicalDivisor k)
    (htriv : (WeilDivisor.OrderSystem.ofScheme Z).LinearlyEquivalent K_Z 0) :
    IsLogCalabiYau k Z := by
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    𝟙 Z, inferInstance, inferInstance, K_Z, 0,
    (SchemeWeilDivisor.isLogCalabiYauPair_zero_iff k).mpr ⟨hK, htriv⟩, fun x ↦ ?_⟩
  simp

end LogCalabiYau

end Scheme

/-! ### Part 3: Integral Points and the Canonical Open Lang--Vojta Conjecture -/

section LangVojta

/-- The set of points in a $K$-scheme $X$ lying in the image of the generic-fiber restriction of
$\mathcal{O}_K$-integral points of a model $\mathcal{X} / \mathrm{Spec}\,\mathcal{O}_K$ along a
base-change morphism $\iota : X \to \mathcal{X}$ over
$\mathrm{Spec}\,K \to \mathrm{Spec}\,\mathcal{O}_K$: concretely, the underlying points
$p(\mathrm{closedPoint}\,K) \in X$ of $K$-rational points $p \in X(K)$ whose pushforward
$p \gg \iota : \mathrm{Spec}\,K \to \mathcal{X}$ extends to an $\mathcal{O}_K$-section
$s : \mathrm{Spec}\,\mathcal{O}_K \to \mathcal{X}$. -/
def integralPointSet (K : Type u) [Field K]
    (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳) : Set X :=
  { x : X | ∃ (p : (X ↘ Spec (.of K)).RationalPoint K)
      (s : Spec (.of (NumberField.RingOfIntegers K)) ⟶ 𝒳),
      s ≫ (𝒳 ↘ Spec (.of (NumberField.RingOfIntegers K))) = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K)) ≫ s = p.hom ≫ ι ∧
      p.hom (IsLocalRing.closedPoint K) = x }

/-- Definitional unfolding of `integralPointSet`. -/
theorem integralPointSet_def (K : Type u) [Field K]
    (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳) :
    integralPointSet K X 𝒳 ι =
      { x : X | ∃ (p : (X ↘ Spec (.of K)).RationalPoint K)
          (s : Spec (.of (NumberField.RingOfIntegers K)) ⟶ 𝒳),
          s ≫ (𝒳 ↘ Spec (.of (NumberField.RingOfIntegers K))) = 𝟙 _ ∧
          Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K)) ≫ s =
            p.hom ≫ ι ∧
          p.hom (IsLocalRing.closedPoint K) = x } := rfl

/-- Membership characterization for `integralPointSet`. -/
@[grind =]
theorem mem_integralPointSet_iff {K : Type u} [Field K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] {ι : X ⟶ 𝒳} {x : X} :
    x ∈ integralPointSet K X 𝒳 ι ↔
      ∃ (p : (X ↘ Spec (.of K)).RationalPoint K)
        (s : Spec (.of (NumberField.RingOfIntegers K)) ⟶ 𝒳),
        s ≫ (𝒳 ↘ Spec (.of (NumberField.RingOfIntegers K))) = 𝟙 _ ∧
        Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K)) ≫ s =
          p.hom ≫ ι ∧
        p.hom (IsLocalRing.closedPoint K) = x := Iff.rfl

/-- Every integral point of $X$ lies in the set of $K$-rational points `rationalPointSet K X`. -/
theorem integralPointSet_subset_rationalPointSet (K : Type u) [Field K]
    (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳) :
    integralPointSet K X 𝒳 ι ⊆ PaperLib.AlgebraicGeometry.rationalPointSet K X := by
  rintro x ⟨p, -, -, -, rfl⟩
  exact (PaperLib.AlgebraicGeometry.mem_rationalPointSet_iff).mpr ⟨p, rfl⟩

/-- Predicate that the $\mathcal{O}_K$-integral points of $(X, \mathcal{X}, \iota)$ are **not
Zariski dense** in $X$: there exists a proper closed subset $W \subsetneq X$ containing every
integral point. -/
def NotZariskiDenseIntegralPoints (K : Type u) [Field K]
    (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳) : Prop :=
  ∃ W : Set X, IsClosed W ∧ W ≠ Set.univ ∧ integralPointSet K X 𝒳 ι ⊆ W

/-- Definitional unfolding of `NotZariskiDenseIntegralPoints`. -/
theorem notZariskiDenseIntegralPoints_def (K : Type u) [Field K]
    (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳) :
    NotZariskiDenseIntegralPoints K X 𝒳 ι =
      (∃ W : Set X, IsClosed W ∧ W ≠ Set.univ ∧ integralPointSet K X 𝒳 ι ⊆ W) := rfl

/-- Characterization of `NotZariskiDenseIntegralPoints`. -/
@[grind =]
theorem notZariskiDenseIntegralPoints_iff (K : Type u) [Field K]
    (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳) :
    NotZariskiDenseIntegralPoints K X 𝒳 ι ↔
      ∃ W : Set X, IsClosed W ∧ W ≠ Set.univ ∧ integralPointSet K X 𝒳 ι ⊆ W := Iff.rfl

/-- `NotZariskiDenseIntegralPoints` holds iff the Zariski closure of `integralPointSet` is a proper
subset of `X`. -/
theorem notZariskiDenseIntegralPoints_iff_closure_ne_univ (K : Type u) [Field K]
    (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳) :
    NotZariskiDenseIntegralPoints K X 𝒳 ι ↔ closure (integralPointSet K X 𝒳 ι) ≠ Set.univ := by
  constructor
  · rintro ⟨W, hWcl, hWne, hsub⟩ hcl
    exact hWne (Set.eq_univ_of_univ_subset (hcl ▸ closure_minimal hsub hWcl))
  · intro hne
    exact ⟨closure (integralPointSet K X 𝒳 ι), isClosed_closure, hne, subset_closure⟩

/-- Non-Zariski-density of $K$-rational points automatically implies non-Zariski-density of
$\mathcal{O}_K$-integral points for any integral model $(\mathcal{X}, \iota)$. -/
theorem notZariskiDenseIntegralPoints_of_notZariskiDenseRationalPoints
    {K : Type u} [Field K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] (ι : X ⟶ 𝒳)
    (h : PaperLib.AlgebraicGeometry.NotZariskiDenseRationalPoints K X) :
    NotZariskiDenseIntegralPoints K X 𝒳 ι := by
  rw [PaperLib.AlgebraicGeometry.notZariskiDenseRationalPoints_iff] at h
  obtain ⟨W, hWcl, hWne, hsub⟩ := h
  exact ⟨W, hWcl, hWne, (integralPointSet_subset_rationalPointSet K X 𝒳 ι).trans hsub⟩

/-- **Projective ($D = 0$) specialization**: if every $K$-rational point of $X$ extends to an
$\mathcal{O}_K$-integral point of the model $(\mathcal{X}, \iota)$ (as occurs for a proper model
by the valuative criterion / clearing denominators in homogeneous coordinates), then
`integralPointSet K X 𝒳 ι = rationalPointSet K X`, and hence `NotZariskiDenseIntegralPoints`
implies `NotZariskiDenseRationalPoints`. -/
theorem NotZariskiDenseIntegralPoints.notZariskiDenseRationalPoints_of_valuative
    {K : Type u} [Field K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NumberField.RingOfIntegers K)))] {ι : X ⟶ 𝒳}
    (hval : ∀ p : (X ↘ Spec (.of K)).RationalPoint K,
      ∃ s : Spec (.of (NumberField.RingOfIntegers K)) ⟶ 𝒳,
        s ≫ (𝒳 ↘ Spec (.of (NumberField.RingOfIntegers K))) = 𝟙 _ ∧
        Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K)) ≫ s = p.hom ≫ ι)
    (h : NotZariskiDenseIntegralPoints K X 𝒳 ι) :
    PaperLib.AlgebraicGeometry.NotZariskiDenseRationalPoints K X := by
  rw [PaperLib.AlgebraicGeometry.notZariskiDenseRationalPoints_iff]
  obtain ⟨W, hWcl, hWne, hsub⟩ := h
  refine ⟨W, hWcl, hWne, fun x hx ↦ ?_⟩
  obtain ⟨p, rfl⟩ := (PaperLib.AlgebraicGeometry.mem_rationalPointSet_iff).mp hx
  obtain ⟨s, hs1, hs2⟩ := hval p
  exact hsub ⟨p, s, hs1, hs2, rfl⟩

/-- Object-wise **Lang--Vojta property** for a pair $(Z, D)$ over a number field $K$, an open
complement $j : X \hookrightarrow Z$ with $D$ supported outside $j(X)$, and an integral model
$(\mathcal{X}, \iota)$ of $X$ over $\mathcal{O}_K$: if $K_Z + D$ is almost ample, then the
$\mathcal{O}_K$-integral points of $(X, \mathcal{X}, \iota)$ are not Zariski dense in $X$. -/
def LangVojtaFor (K : Type u) [Field K]
    (Z X 𝒳 : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NumberField.RingOfIntegers K)))]
    [IsIntegral Z] [IsNoetherian Z]
    (K_Z D : SchemeWeilDivisor Z) (ι : X ⟶ 𝒳) : Prop :=
  SchemeRealWeilDivisor.IsAlmostAmple (WeilDivisor.toRealWeilDivisor (K_Z + D)) →
    NotZariskiDenseIntegralPoints K X 𝒳 ι

/-- Definitional unfolding of `LangVojtaFor`. -/
theorem langVojtaFor_def (K : Type u) [Field K]
    (Z X 𝒳 : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NumberField.RingOfIntegers K)))]
    [IsIntegral Z] [IsNoetherian Z]
    (K_Z D : SchemeWeilDivisor Z) (ι : X ⟶ 𝒳) :
    LangVojtaFor K Z X 𝒳 K_Z D ι =
      (SchemeRealWeilDivisor.IsAlmostAmple (WeilDivisor.toRealWeilDivisor (K_Z + D)) →
        NotZariskiDenseIntegralPoints K X 𝒳 ι) := rfl

/-- Characterization of `LangVojtaFor`. -/
@[grind =]
theorem langVojtaFor_iff (K : Type u) [Field K]
    (Z X 𝒳 : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NumberField.RingOfIntegers K)))]
    [IsIntegral Z] [IsNoetherian Z]
    (K_Z D : SchemeWeilDivisor Z) (ι : X ⟶ 𝒳) :
    LangVojtaFor K Z X 𝒳 K_Z D ι ↔
      (SchemeRealWeilDivisor.IsAlmostAmple (WeilDivisor.toRealWeilDivisor (K_Z + D)) →
        NotZariskiDenseIntegralPoints K X 𝒳 ι) := Iff.rfl

/-- **Lang--Vojta Conjecture** (canonical open `Prop` statement following the `Mathlib`
`RiemannHypothesis` pattern, `PaperLib/CONJECTURES.md`): for every algebraic number field $K$,
every smooth projective geometrically integral variety $Z / K$ with canonical divisor $K_Z$, every
reduced effective boundary divisor $D$ on $Z$, every open complement $j : X \hookrightarrow Z$ over
$K$ with $D$ supported on the codimension-one points outside $j(X)$, and every integral model
$\mathcal{X} / \mathrm{Spec}\,\mathcal{O}_K$ with generic-fiber identification
$\iota : X \to \mathcal{X}$ forming a Cartesian square with
$\mathrm{Spec}\,K \to \mathrm{Spec}\,\mathcal{O}_K$, if $K_Z + D$ is almost ample then the
$\mathcal{O}_K$-integral points of $(X, \mathcal{X}, \iota)$ are contained in a proper Zariski
closed subset of $X$. -/
def LangVojtaConjecture : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K]
    (Z X 𝒳 : Scheme.{u}) [Scheme.Over Z (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NumberField.RingOfIntegers K)))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [Scheme.IsProjectiveOver (X := Z) K]
    [Smooth (Z ↘ Spec (.of K))] [GeometricallyIntegral (Z ↘ Spec (.of K))]
    (j : X ⟶ Z) [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of K))]
    (ι : X ⟶ 𝒳)
    (_ : IsPullback ι (X ↘ Spec (.of K)) (𝒳 ↘ Spec (.of (NumberField.RingOfIntegers K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K))))
    (K_Z D : SchemeWeilDivisor Z),
      K_Z.IsCanonicalDivisor K →
      D.IsReducedEffective →
      (∀ x : CodimensionOnePoint Z, D x = 1 ↔ (x : Z) ∉ Set.range j.base) →
      LangVojtaFor K Z X 𝒳 K_Z D ι

/-- Definitional unfolding of `LangVojtaConjecture`. -/
theorem langVojtaConjecture_def :
    LangVojtaConjecture.{u} =
      (∀ (K : Type u) [Field K] [NumberField K]
        (Z X 𝒳 : Scheme.{u}) [Scheme.Over Z (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
        [Scheme.Over 𝒳 (Spec (.of (NumberField.RingOfIntegers K)))]
        [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [Scheme.IsProjectiveOver (X := Z) K]
        [Smooth (Z ↘ Spec (.of K))] [GeometricallyIntegral (Z ↘ Spec (.of K))]
        (j : X ⟶ Z) [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of K))]
        (ι : X ⟶ 𝒳)
        (_ : IsPullback ι (X ↘ Spec (.of K)) (𝒳 ↘ Spec (.of (NumberField.RingOfIntegers K)))
          (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K))))
        (K_Z D : SchemeWeilDivisor Z),
          K_Z.IsCanonicalDivisor K →
          D.IsReducedEffective →
          (∀ x : CodimensionOnePoint Z, D x = 1 ↔ (x : Z) ∉ Set.range j.base) →
          LangVojtaFor K Z X 𝒳 K_Z D ι) := rfl

/-- Characterization of `LangVojtaConjecture`. -/
@[grind =]
theorem langVojtaConjecture_iff :
    LangVojtaConjecture.{u} ↔
      ∀ (K : Type u) [Field K] [NumberField K]
        (Z X 𝒳 : Scheme.{u}) [Scheme.Over Z (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
        [Scheme.Over 𝒳 (Spec (.of (NumberField.RingOfIntegers K)))]
        [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [Scheme.IsProjectiveOver (X := Z) K]
        [Smooth (Z ↘ Spec (.of K))] [GeometricallyIntegral (Z ↘ Spec (.of K))]
        (j : X ⟶ Z) [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of K))]
        (ι : X ⟶ 𝒳)
        (_ : IsPullback ι (X ↘ Spec (.of K)) (𝒳 ↘ Spec (.of (NumberField.RingOfIntegers K)))
          (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K))))
        (K_Z D : SchemeWeilDivisor Z),
          K_Z.IsCanonicalDivisor K →
          D.IsReducedEffective →
          (∀ x : CodimensionOnePoint Z, D x = 1 ↔ (x : Z) ∉ Set.range j.base) →
          LangVojtaFor K Z X 𝒳 K_Z D ι := Iff.rfl

/-- Conditional specialization of `LangVojtaConjecture` to the projective ($D = 0$) case: if a
smooth projective geometrically integral variety $Z / K$ has almost ample canonical divisor $K_Z$
and admits an integral model $(\mathcal{Z}, \iota)$ over $\mathcal{O}_K$ satisfying valuative
extension of $K$-rational points, then `LangVojtaConjecture` implies
`NotZariskiDenseRationalPoints K Z`. -/
theorem LangVojtaConjecture.notZariskiDenseRationalPoints_of_projective
    (hLV : LangVojtaConjecture.{u})
    {K : Type u} [Field K] [NumberField K]
    (Z 𝒵 : Scheme.{u}) [Z.Over (Spec (.of K))]
    [𝒵.Over (Spec (.of (NumberField.RingOfIntegers K)))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [Z.IsProjectiveOver K]
    [Smooth (Z ↘ Spec (.of K))] [GeometricallyIntegral (Z ↘ Spec (.of K))]
    (ι : Z ⟶ 𝒵)
    (hpb : IsPullback ι (Z ↘ Spec (.of K)) (𝒵 ↘ Spec (.of (NumberField.RingOfIntegers K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K))))
    (hval : ∀ p : (Z ↘ Spec (.of K)).RationalPoint K,
      ∃ s : Spec (.of (NumberField.RingOfIntegers K)) ⟶ 𝒵,
        s ≫ (𝒵 ↘ Spec (.of (NumberField.RingOfIntegers K))) = 𝟙 _ ∧
        Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K)) ≫ s = p.hom ≫ ι)
    {K_Z : SchemeWeilDivisor Z} (hK : K_Z.IsCanonicalDivisor K)
    (hamp : SchemeRealWeilDivisor.IsAlmostAmple (WeilDivisor.toRealWeilDivisor K_Z)) :
    PaperLib.AlgebraicGeometry.NotZariskiDenseRationalPoints K Z := by
  have hint : NotZariskiDenseIntegralPoints K Z 𝒵 ι :=
    hLV K Z Z 𝒵 (𝟙 Z) ι hpb K_Z 0 hK SchemeWeilDivisor.isReducedEffective_zero (by simp)
      (by simpa [add_zero] using hamp)
  exact hint.notZariskiDenseRationalPoints_of_valuative hval

end LangVojta

/-! ### Part 4: Concrete `[Nontrivial]` Witnesses on $\mathbb{P}^1_k$ -/

section ProjectiveLineWitnesses

variable (k : Type u) [Field k]

/-- The origin codimension-one point $[0] \in (\mathbb{P}^1_k)^{(1)}$ corresponding to the
irreducible polynomial $X \in k[X]$. -/
def projectiveLineOriginCodimOne : CodimensionOnePoint (projectiveLine k) :=
  (projectiveLineCodimOneEquivPlace k).symm
    (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : k)))

/-- The origin $[0]$ and infinity $[\infty]$ are distinct codimension-one points on
$\mathbb{P}^1_k$. -/
theorem projectiveLineOriginCodimOne_ne_infinity :
    projectiveLineOriginCodimOne k ≠ projectiveLineInfinityCodimOne k := by
  intro h
  have h1 := congrArg (projectiveLineCodimOneEquivPlace k) h
  rw [projectiveLineOriginCodimOne, Equiv.apply_symm_apply,
    projectiveLineCodimOneEquivPlace_infinity] at h1
  exact Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C (0 : k)) h1

/-- The reduced effective torus boundary divisor $D = [0] + [\infty]$ on $\mathbb{P}^1_k$. -/
def projectiveLineTorusBoundary : SchemeWeilDivisor (projectiveLine k) :=
  WeilDivisor.ofPoint (projectiveLineOriginCodimOne k) +
    WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k)

/-- Definitional unfolding of `projectiveLineTorusBoundary`. -/
theorem projectiveLineTorusBoundary_def :
    projectiveLineTorusBoundary k =
      WeilDivisor.ofPoint (projectiveLineOriginCodimOne k) +
        WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k) := rfl

/-- The torus boundary divisor $[0] + [\infty]$ on $\mathbb{P}^1_k$ is reduced effective. -/
theorem isReducedEffective_projectiveLineTorusBoundary :
    (projectiveLineTorusBoundary k).IsReducedEffective :=
  SchemeWeilDivisor.isReducedEffective_ofPoint_add_ofPoint_of_ne
    (projectiveLineOriginCodimOne_ne_infinity k)

private lemma residueDegree_projectiveLineOrigin :
    (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineOriginCodimOne k : projectiveLine k) = 1 := by
  have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
    (x := (projectiveLineOriginCodimOne k : projectiveLine k))
  have h2 : (projectiveLineCodimOneEquivPlace k (projectiveLineOriginCodimOne k)).degree = 1 := by
    rw [projectiveLineOriginCodimOne, Equiv.apply_symm_apply]
    exact Place.degree_adicOfIrreducible_X_sub_C (0 : k)
  have h3 : (projectiveLineCodimOneEquivPlace k (projectiveLineOriginCodimOne k)).degree =
      ((projectiveLine k).toPlace (k := k)
        (projectiveLineOriginCodimOne k : projectiveLine k)).degree :=
    projectiveLineCodimOneEquivPlace_degree k (projectiveLineOriginCodimOne k)
  omega

private lemma residueDegree_projectiveLineInfinity_local :
    (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineInfinityCodimOne k : projectiveLine k) = 1 := by
  have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
    (x := (projectiveLineInfinityCodimOne k : projectiveLine k))
  have h2 :
      (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree = 1 := by
    rw [projectiveLineCodimOneEquivPlace_infinity]; exact Place.degree_infty k
  have h3 : (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree =
      ((projectiveLine k).toPlace (k := k)
        (projectiveLineInfinityCodimOne k : projectiveLine k)).degree :=
    projectiveLineCodimOneEquivPlace_degree k (projectiveLineInfinityCodimOne k)
  omega

private lemma projectiveLine_locallyPrincipal (D : SchemeWeilDivisor (projectiveLine k)) :
    SchemeWeilDivisor.IsLocallyPrincipal D := by
  have hUFD : ∀ x : projectiveLine k,
      UniqueFactorizationMonoid ((projectiveLine k).presheaf.stalk x) := fun x ↦ by
    have hx : x ∈ Set.range (projectiveLine.polynomialChartι k 0) ∪
        Set.range (projectiveLine.polynomialChartι k 1) := by
      rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]; trivial
    have hpir : ∀ (i : Fin 2) (y : Spec (.of k[X])),
        projectiveLine.polynomialChartι k i y = x →
        IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := fun i y hy ↦ by
      subst hy
      have : y.asIdeal.IsPrime := y.isPrime
      let e₁ := (Spec.stalkIso (.of k[X]) y).commRingCatIsoToRingEquiv
      have hpir₀ : IsPrincipalIdealRing ((Spec (.of k[X])).presheaf.stalk y) :=
        IsPrincipalIdealRing.of_surjective e₁.symm.toRingHom e₁.symm.surjective
      let e₂ :=
        (asIso ((projectiveLine.polynomialChartι k i).stalkMap y)).commRingCatIsoToRingEquiv
      exact IsPrincipalIdealRing.of_surjective e₂.symm.toRingHom e₂.symm.surjective
    have : IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := by
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact hpir 0 y hy
      · exact hpir 1 y hy
    infer_instance
  exact SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial D

private lemma projectiveLine_linearlyEquivalent_zero_iff
    (D : SchemeWeilDivisor (projectiveLine k)) :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).LinearlyEquivalent D 0 ↔
      SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) D = 0 := by
  have hP := projectiveLine_locallyPrincipal k D
  let C := hP.cartierDivisorOfIsNormalScheme
  have hC : C.toWeilDivisor = D := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  have hdegC : C.toLineBundleClass.eulerDegree k =
      SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) D := by
    rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
      (Scheme.IsCurveOver.coheight_le_one (k := k)) C,
      Scheme.CartierDivisor.relativeDegree_apply, hC]
  rw [← SchemeWeilDivisor.nonempty_iso_sheaf_iff_linearlyEquivalent hP
    SchemeWeilDivisor.isLocallyPrincipal_zero]
  have hsheaf_iso : Nonempty (SchemeWeilDivisor.sheaf D ≅ SchemeWeilDivisor.sheaf 0) ↔
      C.toLineBundleClass = 1 := by
    have h0 : Nonempty (SchemeWeilDivisor.sheaf (0 : SchemeWeilDivisor (projectiveLine k)) ≅
        (InvertibleSheaf.trivial (projectiveLine k)).obj) := by
      have hcz : (0 : Scheme.CartierDivisor (projectiveLine k)).toWeilDivisor = 0 := by
        rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero]
      rw [← hcz]
      exact ⟨(Scheme.CartierDivisor.sheafIsoToWeilDivisorOfIsNormalScheme
        (0 : Scheme.CartierDivisor (projectiveLine k))).symm ≪≫
        (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mp
          (by rw [Scheme.CartierDivisor.toLineBundleClass_zero, LineBundleClass.mk_trivial])).some⟩
    have hD : Nonempty (SchemeWeilDivisor.sheaf D ≅ C.sheaf) :=
      ⟨(eqToIso (congrArg SchemeWeilDivisor.sheaf hC)).symm ≪≫
        (Scheme.CartierDivisor.sheafIsoToWeilDivisorOfIsNormalScheme C).symm⟩
    rw [← LineBundleClass.mk_trivial (X := projectiveLine k),
      Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff]
    exact ⟨fun ⟨e⟩ ↦ ⟨hD.some.symm ≪≫ e ≪≫ h0.some⟩,
      fun ⟨e⟩ ↦ ⟨hD.some ≪≫ e ≪≫ h0.some.symm⟩⟩
  rw [hsheaf_iso]
  constructor
  · intro h1
    rw [← hdegC, h1, LineBundleClass.eulerDegree_one]
  · intro hdeg
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, hdegC,
      hdeg, LineBundleClass.eulerDegree_one]

/-- Positive `[Nontrivial]` witness: on $\mathbb{P}^1_k$, $(K_{\mathbb{P}^1_k}, [0] + [\infty])$
with $K_{\mathbb{P}^1_k} = -2[\infty]$ is a log Calabi--Yau pair ($K_{\mathbb{P}^1_k} + [0] +
[\infty] \sim 0$). -/
theorem isLogCalabiYauPair_projectiveLine_torusBoundary :
    SchemeWeilDivisor.IsLogCalabiYauPair k
      (projectiveLineCanonicalDivisor k) (projectiveLineTorusBoundary k) := by
  refine ⟨isCanonicalDivisor_projectiveLineCanonicalDivisor k,
    isReducedEffective_projectiveLineTorusBoundary k, ?_⟩
  rw [projectiveLine_linearlyEquivalent_zero_iff, projectiveLineCanonicalDivisor_def,
    projectiveLineTorusBoundary_def, map_add, map_zsmul, map_add,
    SchemeWeilDivisor.relativeDegree_ofPoint, SchemeWeilDivisor.relativeDegree_ofPoint,
    residueDegree_projectiveLineOrigin k, residueDegree_projectiveLineInfinity_local k]
  norm_num

/-- Positive `[Nontrivial]` variety witness: the open complement
$\mathbb{G}_{m,k} = \mathbb{P}^1_k \setminus \{0, \infty\}$ is a log Calabi--Yau variety
over $k$. -/
theorem isLogCalabiYau_projectiveLineTorus :
    let U : (projectiveLine k).Opens :=
      ⟨({(projectiveLineOriginCodimOne k : projectiveLine k),
          (projectiveLineInfinityCodimOne k : projectiveLine k)} : Set (projectiveLine k))ᶜ,
        ((TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
            (Scheme.IsCurveOver.coheight_le_one (k := k)) (projectiveLineOriginCodimOne k).2).union
          (TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
            (Scheme.IsCurveOver.coheight_le_one (k := k))
            (projectiveLineInfinityCodimOne k).2)).isOpen_compl⟩
    let _ : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ (projectiveLine k ↘ Spec (.of k))⟩
    Scheme.IsLogCalabiYau k U.toScheme := by
  intro U _
  have hproj : (projectiveLine k).IsProjectiveOver k :=
    Scheme.isProjectiveOver_proj k (Fin 2 → k)
  have hU_over : U.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  refine ⟨projectiveLine k, inferInstance, inferInstance, inferInstance, inferInstance, hproj,
    U.ι, inferInstance, hU_over,
    projectiveLineCanonicalDivisor k, projectiveLineTorusBoundary k,
    isLogCalabiYauPair_projectiveLine_torusBoundary k, fun x ↦ ?_⟩
  have hrange : Set.range U.ι.base = (U : Set (projectiveLine k)) := Scheme.Opens.range_ι U
  rw [hrange]
  have hne := projectiveLineOriginCodimOne_ne_infinity k
  have hcompl : (x : projectiveLine k) ∉ (U : Set (projectiveLine k)) ↔
      (x : projectiveLine k) = (projectiveLineOriginCodimOne k : projectiveLine k) ∨
      (x : projectiveLine k) = (projectiveLineInfinityCodimOne k : projectiveLine k) := by
    change (x : projectiveLine k) ∉
      ({(projectiveLineOriginCodimOne k : projectiveLine k),
        (projectiveLineInfinityCodimOne k : projectiveLine k)} : Set (projectiveLine k))ᶜ ↔ _
    rw [Set.notMem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hcompl]
  change WeilDivisor.coeff (projectiveLineTorusBoundary k) x = 1 ↔ _
  rw [projectiveLineTorusBoundary_def, WeilDivisor.coeff_add]
  constructor
  · intro hx
    by_contra hnot
    push Not at hnot
    have hx0 : x ≠ projectiveLineOriginCodimOne k := fun h ↦ hnot.1 (congrArg Subtype.val h)
    have hxi : x ≠ projectiveLineInfinityCodimOne k := fun h ↦ hnot.2 (congrArg Subtype.val h)
    rw [WeilDivisor.coeff_ofPoint_of_ne hx0, WeilDivisor.coeff_ofPoint_of_ne hxi] at hx
    omega
  · rintro (h0 | hi)
    · have hx0 : x = projectiveLineOriginCodimOne k := Subtype.ext h0
      subst hx0
      rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne]
      norm_num
    · have hxi : x = projectiveLineInfinityCodimOne k := Subtype.ext hi
      subst hxi
      rw [WeilDivisor.coeff_ofPoint_of_ne hne.symm, WeilDivisor.coeff_ofPoint_self]
      norm_num

/-- Negative `[Nontrivial]` witness: on $\mathbb{P}^1_k$, the empty boundary $D = 0$ is **not** a
log Calabi--Yau pair (since $K_{\mathbb{P}^1_k} = -2[\infty]$ has degree $-2 \neq 0$, hence
$K_{\mathbb{P}^1_k} \not\sim 0$). -/
theorem not_isLogCalabiYauPair_projectiveLine_zero :
    ¬ SchemeWeilDivisor.IsLogCalabiYauPair k (projectiveLineCanonicalDivisor k) 0 := by
  rw [SchemeWeilDivisor.isLogCalabiYauPair_zero_iff,
    projectiveLine_linearlyEquivalent_zero_iff, projectiveLineCanonicalDivisor_def, map_zsmul,
    SchemeWeilDivisor.relativeDegree_ofPoint, residueDegree_projectiveLineInfinity_local k]
  norm_num

end ProjectiveLineWitnesses

end

end TauCeti.AlgebraicGeometry
