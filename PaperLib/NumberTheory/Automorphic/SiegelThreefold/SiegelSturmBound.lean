/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genus-$2$ Sturm Trace Truncation Box, Free Integral Lattices, and Congruence Detection

Formalizes the finite half-integral trace truncation box
`sturmBox B := {T : HalfIntSym2Pos | T.n + T.m ≤ B}` and its strictly positive-definite cuspidal
sub-box `sturmSiegelPosDefBox B`, proves exact explicit cubic cardinality bounds
`(sturmBox B).card ≤ (B + 1)^2 * (4 * B + 1) ≤ 5 * (B + 1)^3`, establishes finite-dimensionality
over arbitrary fields and finite-generation plus freeness over arbitrary principal ideal domains
(including $\mathbb{Z}$) with explicit rank bounds $5 d (B + 1)^3$ (and $10 m (B + 1)^3$ for
regular vector weight $(2m + 2, 3)$), proves global Sturm prime-power congruence detection
modulo $\varpi^e$ across all Fourier indices, and certifies concrete zero-hypothesis ground
realizations and sharpness.

## Main definitions

* `sturmBox`, `sturmSiegelPosDefBox`: finite trace-$B$ half-integral positive semi-definite and
  strictly positive-definite matrix boxes inside $\Lambda_2^+$.
* `SturmSiegelVecQExp`: rank-$d$ vector-valued formal genus-$2$ Siegel $q$-expansions
  `Fin d → SiegelQExp R`.
* `sturmSiegelVecTrunc`, `sturmSiegelPosDefTrunc`: $R$-linear Sturm truncation maps onto
  `sturmBox B → Fin d → R` and `sturmSiegelPosDefBox B → Fin d → R`.
* `SturmSiegelIsCuspidalVec`: vector-valued cuspidality predicate.
* `sturmSiegelIntegralLattice`: $\mathcal{O}$-integral lattice inside a $K$-subspace of formal
  vector-valued $q$-expansions along an injective ring homomorphism $\iota : \mathcal{O} \to K$.
* `SturmSiegelHasModSturm`: mod-$\varpi$ Sturm saturation / vanishing criterion on an
  $\mathcal{O}$-submodule of formal vector-valued $q$-expansions.
* `sturmSiegelDeltaVec`: singleton Fourier-mode vector-valued $q$-expansion used in ground
  realizations and sharpness constructions.

## Main results

* `sturmSiegel_mem_sturmBox`, `sturmSiegel_mem_posDefBox`, `sturmSiegel_abs_r_le_of_mem`:
  exact box membership and off-diagonal bound $|r| \le B \le 2B$.
* `sturmSiegel_card_sturmBox_chain`, `sturmSiegel_card_posDefBox_le_cube`: exact cubic cardinality
  bounds `(sturmBox B).card ≤ (B + 1)^2 * (4 * B + 1) ≤ 5 * (B + 1)^3`.
* `sturmSiegel_finiteDimensional_of_injective`, `sturmSiegel_finrank_regularWeight_le`,
  `sturmSiegel_submodule_finiteDimensional`: unconditional finite-dimensionality over any field $K$
  with explicit bound `Module.finrank K V ≤ 5 * d * (B + 1)^3`.
* `sturmSiegel_pid_finite_free_of_injective`, `sturmSiegel_int_finite_free_of_injective`,
  `sturmSiegel_integralLattice_finite_free`: finite generation, freeness, and cubic rank bound over
  any PID $\mathcal{O}$ and over $\mathbb{Z}$.
* `sturmSiegel_congruence_pow`, `sturmSiegel_injective_of_hasModSturm_pid`,
  `sturmSiegel_congruence_of_split`: global prime-power $\varpi^e$ and ideal congruence detection
  at all positive-definite Fourier indices $T$.
* `sturmSiegel_card_low_bounds`, `sturmSiegel_ground_int_lattice_B1`,
  `sturmSiegel_ground_cusp_lattice_B2`, `sturmSiegel_sharpness_general`,
  `sturmSiegel_sharpness_cuspidal`, `sturmSiegel_sharpness_mod_saturation`: concrete
  zero-hypothesis realizations at $B = 1, 2, 3$ and sharpness theorems.

## References

* J. Sturm, *On the congruence of modular forms*, Lecture Notes in Math. **1240**, Springer,
  Berlin (1987), 275–280.
* C. Poor and D. S. Yuen, *Linear dependence among Siegel modular forms*, Math. Ann. **318**
  (2000), 205–234.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin
  (1983).
-/

public section

open Finset
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Finite Genus-$2$ Sturm Trace Truncation Box and Cubic Cardinality Bound -/

section SturmBox

/-- Sharp AM–GM off-diagonal bound $|r| \le n + m$ for every $T = (n, r, m) \in \Lambda_2^+$,
tightening `HalfIntSym2Pos.abs_r_le` by a factor of $2$. -/
theorem sturmSiegel_abs_r_le_trace (T : HalfIntSym2Pos) :
    -((T.n + T.m : ℕ) : ℤ) ≤ T.r ∧ T.r ≤ ((T.n + T.m : ℕ) : ℤ) := by
  have h := T.r_sq_le
  have ham : 4 * (T.n : ℤ) * (T.m : ℤ) ≤ ((T.n + T.m : ℕ) : ℤ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((T.n : ℤ) - (T.m : ℤ))]
  have hsq : T.r ^ 2 ≤ ((T.n + T.m : ℕ) : ℤ) ^ 2 := le_trans h ham
  constructor <;> nlinarith [hsq, Int.natCast_nonneg (T.n + T.m)]

/-- Finite half-integral trace truncation box
`sturmBox B := {T : HalfIntSym2Pos | T.n + T.m ≤ B}` inside $\Lambda_2^+$. -/
@[expose]
def sturmBox (B : ℕ) : Finset HalfIntSym2Pos :=
  ((Finset.range (B + 1)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
    (Finset.range (B + 1))).filterMap
    (fun t ↦
      if h : t.1 + t.2.2 ≤ B ∧ t.2.1 ^ 2 ≤ 4 * (t.1 : ℤ) * (t.2.2 : ℤ) then
        some (HalfIntSym2Pos.mk t.1 t.2.1 t.2.2 h.2)
      else none)
    (by
      intro a b T ha hb
      split_ifs at ha hb with h₁ h₂
      · simp only [Option.mem_def, Option.some.injEq] at ha hb
        have heq : HalfIntSym2Pos.mk a.1 a.2.1 a.2.2 h₁.2 =
            HalfIntSym2Pos.mk b.1 b.2.1 b.2.2 h₂.2 := ha.trans hb.symm
        rcases a with ⟨an, ar, am⟩
        rcases b with ⟨bn, br, bm⟩
        have h1 : an = bn := congrArg HalfIntSym2Pos.n heq
        have h2 : ar = br := congrArg HalfIntSym2Pos.r heq
        have h3 : am = bm := congrArg HalfIntSym2Pos.m heq
        subst h1; subst h2; subst h3; rfl
      · simp at hb
      · simp at ha
      · simp at ha)

/-- Exact membership characterization `T ∈ sturmBox B ↔ T.n + T.m ≤ B`. -/
@[simp]
theorem sturmSiegel_mem_sturmBox {B : ℕ} {T : HalfIntSym2Pos} :
    T ∈ sturmBox B ↔ T.n + T.m ≤ B := by
  unfold sturmBox
  rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨t, -, ht⟩
    split_ifs at ht with h
    simp only [Option.some.injEq] at ht
    subst ht
    exact h.1
  · intro htr
    refine ⟨(T.n, T.r, T.m), ?_, ?_⟩
    · have habs := sturmSiegel_abs_r_le_trace T
      have hB : ((T.n + T.m : ℕ) : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr htr
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
          Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
    · have hcond : T.n + T.m ≤ B ∧ T.r ^ 2 ≤ 4 * (T.n : ℤ) * (T.m : ℤ) :=
        ⟨htr, T.r_sq_le⟩
      dsimp only
      rw [dite_eq_left hcond]
      rfl

/-- Off-diagonal bounds `|T.r| ≤ B` and `|T.r| ≤ 2 * B` for every `T ∈ sturmBox B`. -/
theorem sturmSiegel_abs_r_le_of_mem {B : ℕ} {T : HalfIntSym2Pos} (hT : T ∈ sturmBox B) :
    |T.r| ≤ (B : ℤ) ∧ |T.r| ≤ 2 * (B : ℤ) := by
  rw [sturmSiegel_mem_sturmBox] at hT
  have habs := sturmSiegel_abs_r_le_trace T
  have hB : ((T.n + T.m : ℕ) : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hT
  have hle1 : |T.r| ≤ (B : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hle1, by linarith [Int.natCast_nonneg B]⟩

/-- Monotonicity of `sturmBox`: if `B₁ ≤ B₂` then `sturmBox B₁ ⊆ sturmBox B₂`. -/
theorem sturmSiegel_sturmBox_mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    sturmBox B₁ ⊆ sturmBox B₂ := by
  intro T hT
  rw [sturmSiegel_mem_sturmBox] at hT ⊢
  omega

/-- Strictly positive-definite cuspidal trace box
`sturmSiegelPosDefBox B := {T ∈ sturmBox B | T.IsPosDef}`. -/
@[expose]
def sturmSiegelPosDefBox (B : ℕ) : Finset HalfIntSym2Pos :=
  (sturmBox B).filter (fun T ↦ 0 < T.disc4)

/-- Exact membership characterization `T ∈ sturmSiegelPosDefBox B ↔ T.IsPosDef ∧ T.n + T.m ≤ B`.
-/
@[simp]
theorem sturmSiegel_mem_posDefBox {B : ℕ} {T : HalfIntSym2Pos} :
    T ∈ sturmSiegelPosDefBox B ↔ T.IsPosDef ∧ T.n + T.m ≤ B := by
  unfold sturmSiegelPosDefBox
  rw [Finset.mem_filter, sturmSiegel_mem_sturmBox, HalfIntSym2Pos.isPosDef_iff_disc4_pos, and_comm]

/-- `sturmSiegelPosDefBox B` is a subset of `sturmBox B`. -/
theorem sturmSiegel_posDefBox_subset (B : ℕ) :
    sturmSiegelPosDefBox B ⊆ sturmBox B :=
  Finset.filter_subset _ _

/-- Tight cubic cardinality bound `(sturmBox B).card ≤ (B + 1) ^ 2 * (2 * B + 1)`. -/
theorem sturmSiegel_card_sturmBox_le_tight (B : ℕ) :
    (sturmBox B).card ≤ (B + 1) ^ 2 * (2 * B + 1) := by
  have hcard :
      ((Finset.range (B + 1)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
        (Finset.range (B + 1))).card = (B + 1) ^ 2 * (2 * B + 1) := by
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc]
    have hIcc : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
    rw [hIcc]
    ring
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun T : HalfIntSym2Pos ↦ (T.n, T.r, T.m)) ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, sturmSiegel_mem_sturmBox] at hT
    have habs := sturmSiegel_abs_r_le_trace T
    have hB : ((T.n + T.m : ℕ) : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hT
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨by omega, ⟨by linarith, by linarith⟩, by omega⟩
  · intro T₁ _ T₂ _ h
    simp only [Prod.mk.injEq] at h
    exact HalfIntSym2Pos.ext h.1 h.2.1 h.2.2

/-- **Explicit Genus-$2$ Sturm Box Cubic Cardinality Chain**:
`(sturmBox B).card ≤ (B + 1) ^ 2 * (4 * B + 1) ≤ 5 * (B + 1) ^ 3` for ALL `B : ℕ`. -/
theorem sturmSiegel_card_sturmBox_chain (B : ℕ) :
    (sturmBox B).card ≤ (B + 1) ^ 2 * (4 * B + 1) ∧
      (B + 1) ^ 2 * (4 * B + 1) ≤ 5 * (B + 1) ^ 3 := by
  have htight := sturmSiegel_card_sturmBox_le_tight B
  have h1 : (B + 1) ^ 2 * (2 * B + 1) ≤ (B + 1) ^ 2 * (4 * B + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (B + 1) ^ 2 * (4 * B + 1) ≤ 5 * (B + 1) ^ 3 := by
    have hlin : 4 * B + 1 ≤ 5 * (B + 1) := by omega
    calc (B + 1) ^ 2 * (4 * B + 1)
        ≤ (B + 1) ^ 2 * (5 * (B + 1)) := Nat.mul_le_mul_left _ hlin
      _ = 5 * (B + 1) ^ 3 := by ring
  exact ⟨le_trans htight h1, h2⟩

/-- Explicit cubic bound `(sturmBox B).card ≤ 5 * (B + 1) ^ 3` for ALL `B : ℕ`. -/
theorem sturmSiegel_card_sturmBox_le_cube (B : ℕ) :
    (sturmBox B).card ≤ 5 * (B + 1) ^ 3 :=
  le_trans (sturmSiegel_card_sturmBox_chain B).1 (sturmSiegel_card_sturmBox_chain B).2

/-- Strictly positive-definite Sturm box cardinality bound
`(sturmSiegelPosDefBox B).card ≤ (B + 1) ^ 2 * (4 * B + 1) ≤ 5 * (B + 1) ^ 3`. -/
theorem sturmSiegel_card_posDefBox_le_cube (B : ℕ) :
    (sturmSiegelPosDefBox B).card ≤ (B + 1) ^ 2 * (4 * B + 1) ∧
      (sturmSiegelPosDefBox B).card ≤ 5 * (B + 1) ^ 3 := by
  have hsub : (sturmSiegelPosDefBox B).card ≤ (sturmBox B).card :=
    Finset.card_le_card (sturmSiegel_posDefBox_subset B)
  exact ⟨le_trans hsub (sturmSiegel_card_sturmBox_chain B).1,
    le_trans hsub (sturmSiegel_card_sturmBox_le_cube B)⟩

end SturmBox

/-! ### 2. Vector-Valued $q$-Expansions and Field Sturm Finite-Dimensionality -/

section VectorValuedSturmField

/-- Rank-$d$ vector-valued formal genus-$2$ Siegel $q$-expansions `Fin d → SiegelQExp R` over a
commutative ring `R`. -/
abbrev SturmSiegelVecQExp (R : Type*) (d : ℕ) : Type _ :=
  Fin d → SiegelQExp R

/-- Vector-valued cuspidality predicate: every component `F i` is cuspidal (`a(T; F i) = 0` for
all degenerate `T`). -/
@[expose]
def SturmSiegelIsCuspidalVec {R : Type*} [CommRing R] {d : ℕ}
    (F : SturmSiegelVecQExp R d) : Prop :=
  ∀ i : Fin d, SiegelQExp.IsCuspidal (F i)

/-- $R$-linear Sturm trace truncation map `SturmSiegelVecQExp R d →ₗ[R] (sturmBox B → Fin d → R)`
extracting Fourier coefficients on `sturmBox B`. -/
@[expose]
def sturmSiegelVecTrunc (R : Type*) [CommRing R] (d B : ℕ) :
    SturmSiegelVecQExp R d →ₗ[R] (sturmBox B → Fin d → R) where
  toFun F T i := (F i).coeff T.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sturmSiegel_vecTrunc_apply {R : Type*} [CommRing R] {d B : ℕ}
    (F : SturmSiegelVecQExp R d) (T : sturmBox B) (i : Fin d) :
    sturmSiegelVecTrunc R d B F T i = (F i).coeff T.1 :=
  rfl

/-- $R$-linear strictly positive-definite Sturm truncation map
`SturmSiegelVecQExp R d →ₗ[R] (sturmSiegelPosDefBox B → Fin d → R)`. -/
@[expose]
def sturmSiegelPosDefTrunc (R : Type*) [CommRing R] (d B : ℕ) :
    SturmSiegelVecQExp R d →ₗ[R] (sturmSiegelPosDefBox B → Fin d → R) where
  toFun F T i := (F i).coeff T.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sturmSiegel_posDefTrunc_apply {R : Type*} [CommRing R] {d B : ℕ}
    (F : SturmSiegelVecQExp R d) (T : sturmSiegelPosDefBox B) (i : Fin d) :
    sturmSiegelPosDefTrunc R d B F T i = (F i).coeff T.1 :=
  rfl

/-- On any cuspidal vector-valued $q$-expansion `F`, vanishing on `sturmBox B` is equivalent to
vanishing on the strictly positive-definite box `sturmSiegelPosDefBox B`. -/
theorem sturmSiegel_vecTrunc_eq_zero_iff_posDef {R : Type*} [CommRing R] {d B : ℕ}
    {F : SturmSiegelVecQExp R d} (hcusp : SturmSiegelIsCuspidalVec F) :
    sturmSiegelVecTrunc R d B F = 0 ↔ sturmSiegelPosDefTrunc R d B F = 0 := by
  constructor
  · intro h
    ext T i
    have hmem : T.1 ∈ sturmBox B := sturmSiegel_posDefBox_subset B T.2
    exact congrFun (congrFun h ⟨T.1, hmem⟩) i
  · intro h
    ext T i
    by_cases hpos : T.1.IsPosDef
    · have hmem : T.1 ∈ sturmSiegelPosDefBox B :=
        sturmSiegel_mem_posDefBox.mpr ⟨hpos, sturmSiegel_mem_sturmBox.mp T.2⟩
      exact congrFun (congrFun h ⟨T.1, hmem⟩) i
    · exact hcusp i T.1 hpos

/-- Rank of the truncation target `sturmBox B → Fin d → R` over any nontrivial commutative ring
`R` equals `d * (sturmBox B).card`. -/
theorem sturmSiegel_finrank_truncTarget (R : Type*) [CommRing R] [Nontrivial R] (d B : ℕ) :
    Module.finrank R (sturmBox B → Fin d → R) = d * (sturmBox B).card := by
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one, mul_comm]

/-- Rank of the strictly positive-definite truncation target `sturmSiegelPosDefBox B → Fin d → R`
over any nontrivial commutative ring `R` equals `d * (sturmSiegelPosDefBox B).card`. -/
theorem sturmSiegel_finrank_posDefTruncTarget (R : Type*) [CommRing R] [Nontrivial R] (d B : ℕ) :
    Module.finrank R (sturmSiegelPosDefBox B → Fin d → R) =
      d * (sturmSiegelPosDefBox B).card := by
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one, mul_comm]

/-- **Sturm-Criterion Finite-Dimensionality Theorem (Field Form)**: over ANY field `K`, any
`K`-vector space `V` equipped with an injective `K`-linear Sturm truncation map
`trunc : V →ₗ[K] (sturmBox B → Fin d → K)` is unconditionally finite-dimensional with
`Module.finrank K V ≤ d * (sturmBox B).card ≤ 5 * d * (B + 1) ^ 3`. -/
theorem sturmSiegel_finiteDimensional_of_injective {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {d B : ℕ} (trunc : V →ₗ[K] (sturmBox B → Fin d → K))
    (hinj : Function.Injective trunc) :
    FiniteDimensional K V ∧
      Module.finrank K V ≤ d * (sturmBox B).card ∧
      Module.finrank K V ≤ 5 * d * (B + 1) ^ 3 := by
  have hfin : FiniteDimensional K V := Module.Finite.of_injective trunc hinj
  have hrank : Module.finrank K V ≤ d * (sturmBox B).card := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [sturmSiegel_finrank_truncTarget] at h
  have hcube : d * (sturmBox B).card ≤ 5 * d * (B + 1) ^ 3 := by
    calc d * (sturmBox B).card
        ≤ d * (5 * (B + 1) ^ 3) := Nat.mul_le_mul_left d (sturmSiegel_card_sturmBox_le_cube B)
      _ = 5 * d * (B + 1) ^ 3 := by ring
  exact ⟨hfin, hrank, le_trans hrank hcube⟩

/-- **Regular-Weight `(2m + 2, 3)` Vector-Valued Dimension Bound (`d = 2 * m`)**:
any `K`-vector space of rank-`2m` vector-valued Siegel forms with injective Sturm truncation at
trace `B` is finite-dimensional with `Module.finrank K V ≤ 10 * m * (B + 1) ^ 3`. -/
theorem sturmSiegel_finrank_regularWeight_le {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m B : ℕ} (trunc : V →ₗ[K] (sturmBox B → Fin (2 * m) → K))
    (hinj : Function.Injective trunc) :
    FiniteDimensional K V ∧ Module.finrank K V ≤ 10 * m * (B + 1) ^ 3 := by
  obtain ⟨hfin, -, hcube⟩ := sturmSiegel_finiteDimensional_of_injective trunc hinj
  refine ⟨hfin, ?_⟩
  calc Module.finrank K V
      ≤ 5 * (2 * m) * (B + 1) ^ 3 := hcube
    _ = 10 * m * (B + 1) ^ 3 := by ring

private theorem sturm_trunc_injective_of_vanish {R : Type*} [CommRing R] {d : ℕ}
    {S : Finset HalfIntSym2Pos} (M : Submodule R (SturmSiegelVecQExp R d))
    (trunc : SturmSiegelVecQExp R d →ₗ[R] (S → Fin d → R))
    (htrunc : ∀ F (T : S) i, trunc F T i = (F i).coeff T.1)
    (hsturm : ∀ F ∈ M, (∀ T ∈ S, ∀ i : Fin d, (F i).coeff T = 0) → F = 0) :
    Function.Injective (trunc.comp M.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  apply Subtype.ext
  refine hsturm F.1 F.2 fun T hT i ↦ ?_
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, htrunc, Pi.zero_apply] using
    congrFun (congrFun hF ⟨T, hT⟩) i

/-- **Sturm Vanishing Criterion on a `K`-Subspace of Vector-Valued `q`-Expansions**:
if `V : Submodule K (SturmSiegelVecQExp K d)` satisfies the Sturm vanishing criterion
`(∀ F ∈ V, (∀ T ∈ sturmBox B, ∀ i, (F i).coeff T = 0) → F = 0)`, then `V` is finite-dimensional
with `Module.finrank K V ≤ 5 * d * (B + 1) ^ 3`. -/
theorem sturmSiegel_submodule_finiteDimensional {K : Type*} [Field K] {d B : ℕ}
    (V : Submodule K (SturmSiegelVecQExp K d))
    (hsturm : ∀ F ∈ V, (∀ T ∈ sturmBox B, ∀ i : Fin d, (F i).coeff T = 0) → F = 0) :
    FiniteDimensional K V ∧ Module.finrank K V ≤ 5 * d * (B + 1) ^ 3 := by
  have hinj := sturm_trunc_injective_of_vanish V (sturmSiegelVecTrunc K d B)
    (fun _ _ _ ↦ rfl) hsturm
  obtain ⟨hfin, -, hcube⟩ := sturmSiegel_finiteDimensional_of_injective _ hinj
  exact ⟨hfin, hcube⟩

/-- **Cuspidal Sturm Vanishing Criterion**: if `V : Submodule K (SturmSiegelVecQExp K d)`
satisfies `(∀ F ∈ V, (∀ T ∈ sturmSiegelPosDefBox B, ∀ i, (F i).coeff T = 0) → F = 0)`, then `V`
is finite-dimensional with `Module.finrank K V ≤ 5 * d * (B + 1) ^ 3`. -/
theorem sturmSiegel_cuspSubmodule_finiteDimensional {K : Type*} [Field K] {d B : ℕ}
    (V : Submodule K (SturmSiegelVecQExp K d))
    (hsturm : ∀ F ∈ V,
      (∀ T ∈ sturmSiegelPosDefBox B, ∀ i : Fin d, (F i).coeff T = 0) → F = 0) :
    FiniteDimensional K V ∧ Module.finrank K V ≤ 5 * d * (B + 1) ^ 3 := by
  let trunc : V →ₗ[K] (sturmSiegelPosDefBox B → Fin d → K) :=
    (sturmSiegelPosDefTrunc K d B).comp V.subtype
  have hinj : Function.Injective trunc :=
    sturm_trunc_injective_of_vanish V (sturmSiegelPosDefTrunc K d B) (fun _ _ _ ↦ rfl) hsturm
  have hfin : FiniteDimensional K V := Module.Finite.of_injective trunc hinj
  have hrank : Module.finrank K V ≤ d * (sturmSiegelPosDefBox B).card := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [sturmSiegel_finrank_posDefTruncTarget] at h
  have hcube : d * (sturmSiegelPosDefBox B).card ≤ 5 * d * (B + 1) ^ 3 := by
    calc d * (sturmSiegelPosDefBox B).card
        ≤ d * (5 * (B + 1) ^ 3) :=
          Nat.mul_le_mul_left d (sturmSiegel_card_posDefBox_le_cube B).2
      _ = 5 * d * (B + 1) ^ 3 := by ring
  exact ⟨hfin, le_trans hrank hcube⟩

end VectorValuedSturmField

/-! ### 3. Integral Lattice Finite Generation and Freeness over PIDs and $\mathbb{Z}$ -/

section IntegralFreeLattice

/-- **PID Integral Lattice Finite-Generation and Freeness Theorem**: over ANY principal ideal
domain `𝒪`, any `𝒪`-module `L` equipped with an injective `𝒪`-linear Sturm truncation map
`trunc : L →ₗ[𝒪] (sturmBox B → Fin d → 𝒪)` is unconditionally finitely generated AND free, with
`Module.finrank 𝒪 L ≤ d * (sturmBox B).card ≤ 5 * d * (B + 1) ^ 3`. -/
theorem sturmSiegel_pid_finite_free_of_injective {𝒪 L : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsPrincipalIdealRing 𝒪] [AddCommGroup L] [Module 𝒪 L] {d B : ℕ}
    (trunc : L →ₗ[𝒪] (sturmBox B → Fin d → 𝒪)) (hinj : Function.Injective trunc) :
    Module.Finite 𝒪 L ∧ Module.Free 𝒪 L ∧
      Module.finrank 𝒪 L ≤ d * (sturmBox B).card ∧
      Module.finrank 𝒪 L ≤ 5 * d * (B + 1) ^ 3 := by
  have hnoeth_target : IsNoetherian 𝒪 (sturmBox B → Fin d → 𝒪) := inferInstance
  have hnoeth_L : IsNoetherian 𝒪 L := isNoetherian_of_injective trunc hinj
  let _ : IsNoetherian 𝒪 L := hnoeth_L
  have hfin : Module.Finite 𝒪 L := inferInstance
  have htf : Module.IsTorsionFree 𝒪 L := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx ↦ ?_
    have hmap : r • trunc x = 0 := by rw [← map_smul, hrx, map_zero]
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · right
      apply hinj
      rw [map_zero]
      ext T i
      have hTi : r * trunc x T i = 0 := congrFun (congrFun hmap T) i
      exact (mul_eq_zero.mp hTi).resolve_left hr0
  let _ : Module.Finite 𝒪 L := hfin
  let _ : Module.IsTorsionFree 𝒪 L := htf
  have hfree : Module.Free 𝒪 L := Module.free_of_finite_type_torsion_free'
  have hrank : Module.finrank 𝒪 L ≤ d * (sturmBox B).card := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [sturmSiegel_finrank_truncTarget] at h
  have hcube : d * (sturmBox B).card ≤ 5 * d * (B + 1) ^ 3 := by
    calc d * (sturmBox B).card
        ≤ d * (5 * (B + 1) ^ 3) := Nat.mul_le_mul_left d (sturmSiegel_card_sturmBox_le_cube B)
      _ = 5 * d * (B + 1) ^ 3 := by ring
  exact ⟨hfin, hfree, hrank, le_trans hrank hcube⟩

/-- **$\mathbb{Z}$-Integral Lattice Freeness Theorem**: any $\mathbb{Z}$-module `L` with an
injective $\mathbb{Z}$-linear Sturm truncation `trunc : L →ₗ[ℤ] (sturmBox B → Fin d → ℤ)` is
finitely generated AND free over $\mathbb{Z}$ with `Module.finrank ℤ L ≤ 5 * d * (B + 1) ^ 3`. -/
theorem sturmSiegel_int_finite_free_of_injective {L : Type*} [AddCommGroup L] {d B : ℕ}
    (trunc : L →ₗ[ℤ] (sturmBox B → Fin d → ℤ)) (hinj : Function.Injective trunc) :
    Module.Finite ℤ L ∧ Module.Free ℤ L ∧ Module.finrank ℤ L ≤ 5 * d * (B + 1) ^ 3 := by
  obtain ⟨hfin, hfree, -, hcube⟩ := sturmSiegel_pid_finite_free_of_injective trunc hinj
  exact ⟨hfin, hfree, hcube⟩

/-- **Regular-Weight `(2m + 2, 3)` $\mathbb{Z}$-Free Integral Lattice Theorem**:
for `d = 2 * m`, any $\mathbb{Z}$-submodule `L` of integral `q`-expansions on which `trunc_B` is
injective is finitely generated and free over $\mathbb{Z}$ of rank `≤ 10 * m * (B + 1) ^ 3`. -/
theorem sturmSiegel_int_regularWeight_finite_free {m B : ℕ}
    (L : Submodule ℤ (SturmSiegelVecQExp ℤ (2 * m)))
    (hsturm : ∀ F ∈ L, (∀ T ∈ sturmBox B, ∀ i : Fin (2 * m), (F i).coeff T = 0) → F = 0) :
    Module.Finite ℤ L ∧ Module.Free ℤ L ∧ Module.finrank ℤ L ≤ 10 * m * (B + 1) ^ 3 := by
  have hinj := sturm_trunc_injective_of_vanish L (sturmSiegelVecTrunc ℤ (2 * m) B)
    (fun _ _ _ ↦ rfl) hsturm
  obtain ⟨hfin, hfree, hcube⟩ := sturmSiegel_int_finite_free_of_injective _ hinj
  refine ⟨hfin, hfree, ?_⟩
  calc Module.finrank ℤ L
      ≤ 5 * (2 * m) * (B + 1) ^ 3 := hcube
    _ = 10 * m * (B + 1) ^ 3 := by ring

/-- **PID Submodule Sturm Freeness Theorem**: any $\mathcal{O}$-submodule
`L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d)` satisfying the Sturm vanishing criterion at trace `B`
is finitely generated and free over $\mathcal{O}$ with `Module.finrank 𝒪 L ≤ 5 * d * (B + 1) ^ 3`.
-/
theorem sturmSiegel_pid_submodule_finite_free {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsPrincipalIdealRing 𝒪] {d B : ℕ}
    (L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d))
    (hsturm : ∀ F ∈ L, (∀ T ∈ sturmBox B, ∀ i : Fin d, (F i).coeff T = 0) → F = 0) :
    Module.Finite 𝒪 L ∧ Module.Free 𝒪 L ∧ Module.finrank 𝒪 L ≤ 5 * d * (B + 1) ^ 3 := by
  have hinj := sturm_trunc_injective_of_vanish L (sturmSiegelVecTrunc 𝒪 d B)
    (fun _ _ _ ↦ rfl) hsturm
  obtain ⟨hfin, hfree, -, hcube⟩ := sturmSiegel_pid_finite_free_of_injective _ hinj
  exact ⟨hfin, hfree, hcube⟩

/-- Componentwise base-change map on vector-valued formal Siegel $q$-expansions induced by a ring
homomorphism $\iota : \mathcal{O} \to K$. -/
@[expose]
def sturmSiegelVecMap {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] (ι : 𝒪 →+* K) (d : ℕ)
    (F : SturmSiegelVecQExp 𝒪 d) : SturmSiegelVecQExp K d :=
  fun i ↦ SiegelQExp.map ι (F i)

/-- The $\mathcal{O}$-integral lattice `sturmSiegelIntegralLattice ι V` inside
`SturmSiegelVecQExp 𝒪 d` consisting of all $\mathcal{O}$-integral $q$-expansions whose base
change along $\iota : \mathcal{O} \to K$ lands in a $K$-subspace `V`. -/
@[expose]
def sturmSiegelIntegralLattice {𝒪 K : Type*} [CommRing 𝒪] [Field K] (ι : 𝒪 →+* K) {d : ℕ}
    (V : Submodule K (SturmSiegelVecQExp K d)) : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d) where
  carrier := {F | sturmSiegelVecMap ι d F ∈ V}
  zero_mem' := by
    have hz : sturmSiegelVecMap ι d (0 : SturmSiegelVecQExp 𝒪 d) = 0 := by
      ext _ _; exact map_zero ι
    change sturmSiegelVecMap ι d 0 ∈ V
    rw [hz]
    exact V.zero_mem
  add_mem' {F G} hF hG := by
    have hadd : sturmSiegelVecMap ι d (F + G) =
        sturmSiegelVecMap ι d F + sturmSiegelVecMap ι d G := by
      ext _ _; exact map_add ι _ _
    change sturmSiegelVecMap ι d (F + G) ∈ V
    rw [hadd]
    exact V.add_mem hF hG
  smul_mem' c {F} hF := by
    have hsm : sturmSiegelVecMap ι d (c • F) = ι c • sturmSiegelVecMap ι d F := by
      ext _ _; exact map_mul ι _ _
    change sturmSiegelVecMap ι d (c • F) ∈ V
    rw [hsm]
    exact V.smul_mem (ι c) hF

/-- **Integral Lattice Extraction from a Field Space**: if `ι : 𝒪 →+* K` is an injective ring
homomorphism from a PID `𝒪` into a field `K` (e.g., `ℤ ↪ ℚ` or `ℤ ↪ ℂ`) and
`V : Submodule K (SturmSiegelVecQExp K d)` satisfies the Sturm vanishing criterion at trace `B`,
then `sturmSiegelIntegralLattice ι V` is unconditionally finitely generated and free over `𝒪`
with `Module.finrank 𝒪 (sturmSiegelIntegralLattice ι V) ≤ 5 * d * (B + 1) ^ 3`. -/
theorem sturmSiegel_integralLattice_finite_free {𝒪 K : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsPrincipalIdealRing 𝒪] [Field K] {ι : 𝒪 →+* K} (hι : Function.Injective ι) {d B : ℕ}
    (V : Submodule K (SturmSiegelVecQExp K d))
    (hsturm : ∀ F ∈ V, (∀ T ∈ sturmBox B, ∀ i : Fin d, (F i).coeff T = 0) → F = 0) :
    Module.Finite 𝒪 (sturmSiegelIntegralLattice ι V) ∧
      Module.Free 𝒪 (sturmSiegelIntegralLattice ι V) ∧
      Module.finrank 𝒪 (sturmSiegelIntegralLattice ι V) ≤ 5 * d * (B + 1) ^ 3 := by
  refine sturmSiegel_pid_submodule_finite_free (sturmSiegelIntegralLattice ι V) fun F hF hzero ↦ ?_
  have hzeroK : ∀ T ∈ sturmBox B, ∀ i : Fin d, (sturmSiegelVecMap ι d F i).coeff T = 0 := by
    intro T hT i
    change ι ((F i).coeff T) = 0
    rw [hzero T hT i, map_zero]
  have hFK : sturmSiegelVecMap ι d F = 0 := hsturm _ hF hzeroK
  ext i T
  apply hι
  simp only [Pi.zero_apply, SiegelQExp.coeff_zero, map_zero]
  exact congrArg (fun E : SiegelQExp K ↦ E.coeff T) (congrFun hFK i)

end IntegralFreeLattice

/-! ### 4. Global Sturm Prime-Power and Ideal Congruence Detection -/

section SturmCongruenceDetection

/-- Mod-$\varpi$ Sturm saturation / vanishing criterion on an $\mathcal{O}$-submodule
`L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d)`: any `H ∈ L` whose Fourier coefficients on `sturmBox B`
are all divisible by `ϖ` lies in `(ϖ) • L`. -/
@[expose]
def SturmSiegelHasModSturm {𝒪 : Type*} [CommRing 𝒪] {d : ℕ}
    (L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d)) (B : ℕ) (ϖ : 𝒪) : Prop :=
  ∀ H ∈ L, (∀ T ∈ sturmBox B, ∀ i : Fin d, ϖ ∣ (H i).coeff T) → H ∈ Ideal.span {ϖ} • L

private theorem mem_span_singleton_smul_iff {𝒪 M : Type*} [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] (a : 𝒪) (L : Submodule 𝒪 M) (x : M) :
    x ∈ Ideal.span {a} • L ↔ ∃ y ∈ L, x = a • y := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr m hm
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨c, rfl⟩
      exact ⟨c • m, L.smul_mem c hm, by rw [mul_smul]⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, L.add_mem hy₁ hy₂, (smul_add a y₁ y₂).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hy

/-- **Sturm Prime-Power Congruence Detection**: over any integral domain `𝒪` with nonzero `ϖ : 𝒪`,
if `L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d)` satisfies `SturmSiegelHasModSturm L B ϖ`, then for
EVERY exponent `e : ℕ` and ALL `F, G ∈ L`, agreement on `sturmBox B` modulo `ϖ ^ e` implies
1. `F - G ∈ Ideal.span {ϖ ^ e} • L`,
2. `∃ H ∈ L, F - G = ϖ ^ e • H`, and
3. `∀ T : HalfIntSym2Pos, ∀ i : Fin d, ϖ ^ e ∣ (F i).coeff T - (G i).coeff T` globally at EVERY
   Fourier index `T` (in particular at every strictly positive-definite index `T`). -/
theorem sturmSiegel_congruence_pow {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] {d B : ℕ}
    {L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d)} {ϖ : 𝒪} (hϖ : ϖ ≠ 0)
    (hmod : SturmSiegelHasModSturm L B ϖ) (e : ℕ) {F G : SturmSiegelVecQExp 𝒪 d}
    (hF : F ∈ L) (hG : G ∈ L)
    (hcong : ∀ T ∈ sturmBox B, ∀ i : Fin d, ϖ ^ e ∣ (F i).coeff T - (G i).coeff T) :
    F - G ∈ Ideal.span {ϖ ^ e} • L ∧
      (∃ H ∈ L, F - G = ϖ ^ e • H) ∧
      (∀ T : HalfIntSym2Pos, ∀ i : Fin d, ϖ ^ e ∣ (F i).coeff T - (G i).coeff T) := by
  have hsingle : ∀ (n : ℕ) (X : SturmSiegelVecQExp 𝒪 d), X ∈ L →
      (∀ T ∈ sturmBox B, ∀ i : Fin d, ϖ ^ n ∣ (X i).coeff T) →
      ∃ H ∈ L, X = ϖ ^ n • H := by
    intro n
    induction n with
    | zero =>
      intro X hX _
      exact ⟨X, hX, by simp⟩
    | succ n ih =>
      intro X hX hdiv
      have hdiv1 : ∀ T ∈ sturmBox B, ∀ i : Fin d, ϖ ∣ (X i).coeff T := fun T hT i ↦
        dvd_trans (dvd_pow_self ϖ (Nat.succ_ne_zero n)) (hdiv T hT i)
      obtain ⟨Y, hY, hXY⟩ := (mem_span_singleton_smul_iff ϖ L X).mp (hmod X hX hdiv1)
      have hdivY : ∀ T ∈ sturmBox B, ∀ i : Fin d, ϖ ^ n ∣ (Y i).coeff T := by
        intro T hT i
        obtain ⟨q, hq⟩ := hdiv T hT i
        have hcoef : (X i).coeff T = ϖ * (Y i).coeff T := by
          rw [hXY]; rfl
        rw [hcoef, pow_succ'] at hq
        have hmul : ϖ * (Y i).coeff T = ϖ * (ϖ ^ n * q) := by
          simpa only [mul_assoc] using hq
        exact ⟨q, mul_left_cancel₀ hϖ hmul⟩
      obtain ⟨H, hH, hYH⟩ := ih Y hY hdivY
      refine ⟨H, hH, ?_⟩
      rw [hXY, hYH, smul_smul, pow_succ']
  have hsub_mem : F - G ∈ L := L.sub_mem hF hG
  have hsub_div : ∀ T ∈ sturmBox B, ∀ i : Fin d, ϖ ^ e ∣ ((F - G) i).coeff T := fun T hT i ↦ by
    simpa only [Pi.sub_apply, SiegelQExp.coeff_sub] using hcong T hT i
  obtain ⟨H, hH, hFG⟩ := hsingle e (F - G) hsub_mem hsub_div
  refine ⟨(mem_span_singleton_smul_iff (ϖ ^ e) L (F - G)).mpr ⟨H, hH, hFG⟩, ⟨H, hH, hFG⟩, ?_⟩
  intro T i
  refine ⟨(H i).coeff T, ?_⟩
  have hcoef : ((F - G) i).coeff T = ϖ ^ e * (H i).coeff T := by
    rw [hFG]; rfl
  simpa only [Pi.sub_apply, SiegelQExp.coeff_sub] using hcoef

/-- **Mod-$\varpi$ Sturm Criterion Implies Characteristic-$0$ Injectivity and PID Freeness**:
over any PID `𝒪` and any nonzero non-unit `ϖ : 𝒪` (e.g., any prime `p` in `ℤ`),
`SturmSiegelHasModSturm L B ϖ` automatically implies that `trunc_B` is injective on `L`, and hence
that `L` is finitely generated and free over `𝒪` of rank `≤ 5 * d * (B + 1) ^ 3`. -/
theorem sturmSiegel_injective_of_hasModSturm_pid {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsPrincipalIdealRing 𝒪] {d B : ℕ} {L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d)} {ϖ : 𝒪}
    (hϖ : ϖ ≠ 0) (hnu : ¬ IsUnit ϖ) (hmod : SturmSiegelHasModSturm L B ϖ) :
    (∀ F ∈ L, (∀ T ∈ sturmBox B, ∀ i : Fin d, (F i).coeff T = 0) → F = 0) ∧
      Module.Finite 𝒪 L ∧ Module.Free 𝒪 L ∧ Module.finrank 𝒪 L ≤ 5 * d * (B + 1) ^ 3 := by
  have hinj : ∀ F ∈ L, (∀ T ∈ sturmBox B, ∀ i : Fin d, (F i).coeff T = 0) → F = 0 := by
    intro F hF hzero
    have hall : ∀ e : ℕ, ∀ T : HalfIntSym2Pos, ∀ i : Fin d, ϖ ^ e ∣ (F i).coeff T := by
      intro e
      have hcong := (sturmSiegel_congruence_pow hϖ hmod e hF L.zero_mem fun T hT i ↦ by
        simp [hzero T hT i]).2.2
      intro T i
      simpa only [Pi.zero_apply, SiegelQExp.coeff_zero, sub_zero] using hcong T i
    have hzero_all : ∀ c : 𝒪, (∀ e : ℕ, ϖ ^ e ∣ c) → c = 0 := by
      intro c hc
      by_contra hc0
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hϖ
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hpe : ∀ e : ℕ, p ^ e ∣ c := fun e ↦ dvd_trans (pow_dvd_pow_of_dvd hp_dvd e) (hc e)
      classical
      let k := (UniqueFactorizationMonoid.factors c).card
      have hne_pow : ¬ (p ^ (k + 1) ∣ c) := by
        intro hdiv
        obtain ⟨q, hq⟩ := hdiv
        have hq0 : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hq
          exact hc0 hq
        have hcard_mul := UniqueFactorizationMonoid.factors_mul
          (pow_ne_zero (k + 1) hp_prime.ne_zero) hq0
        have hcard_eq : (UniqueFactorizationMonoid.factors c).card =
            (UniqueFactorizationMonoid.factors (p ^ (k + 1))).card +
              (UniqueFactorizationMonoid.factors q).card := by
          rw [hq, Multiset.card_eq_card_of_rel hcard_mul, Multiset.card_add]
        have hcard_pow : k + 1 ≤ (UniqueFactorizationMonoid.factors (p ^ (k + 1))).card := by
          have hrel := UniqueFactorizationMonoid.factors_pow (x := p) (k + 1)
          have hpos_p : 1 ≤ (UniqueFactorizationMonoid.factors p).card := by
            by_contra h0
            have hemp : UniqueFactorizationMonoid.factors p = 0 :=
              Multiset.card_eq_zero.mp (by omega)
            have hassoc := UniqueFactorizationMonoid.factors_prod hp_prime.ne_zero
            rw [hemp, Multiset.prod_zero] at hassoc
            exact hp_irr.not_isUnit (associated_one_iff_isUnit.mp hassoc.symm)
          rw [Multiset.card_eq_card_of_rel hrel, Multiset.card_nsmul]
          nlinarith
        dsimp only [k] at hcard_eq hcard_pow
        omega
      exact hne_pow (hpe (k + 1))
    ext i T
    exact hzero_all ((F i).coeff T) (fun e ↦ hall e T i)
  obtain ⟨hfin, hfree, hrank⟩ := sturmSiegel_pid_submodule_finite_free L hinj
  exact ⟨hinj, hfin, hfree, hrank⟩

/-- **Split / Direct-Summand Unconditional Ideal Congruence Detection**: over ANY commutative ring
`𝒪`, if the restriction of `sturmSiegelVecTrunc 𝒪 d B` to `L` admits an `𝒪`-linear left inverse
`s : (sturmBox B → Fin d → 𝒪) →ₗ[𝒪] L`, then for EVERY ideal `I : Ideal 𝒪` and ALL `F, G ∈ L`,
agreement on `sturmBox B` modulo `I` implies:
1. `F - G ∈ I • L`,
2. `∀ T : HalfIntSym2Pos, ∀ i : Fin d, (F i).coeff T - (G i).coeff T ∈ I`, and
3. `∀ i : Fin d, F i - G i ∈ SiegelQExp.qExpIdeal I`. -/
theorem sturmSiegel_congruence_of_split {𝒪 : Type*} [CommRing 𝒪] {d B : ℕ}
    {L : Submodule 𝒪 (SturmSiegelVecQExp 𝒪 d)}
    (s : (sturmBox B → Fin d → 𝒪) →ₗ[𝒪] L)
    (hs : ∀ x : L, s (sturmSiegelVecTrunc 𝒪 d B x.1) = x)
    (I : Ideal 𝒪) {F G : SturmSiegelVecQExp 𝒪 d} (hF : F ∈ L) (hG : G ∈ L)
    (hcong : ∀ T ∈ sturmBox B, ∀ i : Fin d, (F i).coeff T - (G i).coeff T ∈ I) :
    F - G ∈ I • L ∧
      (∀ T : HalfIntSym2Pos, ∀ i : Fin d, (F i).coeff T - (G i).coeff T ∈ I) ∧
      (∀ i : Fin d, F i - G i ∈ SiegelQExp.qExpIdeal I) := by
  let x : L := ⟨F - G, L.sub_mem hF hG⟩
  let eBasis : (sturmBox B) → Fin d → (sturmBox B → Fin d → 𝒪) :=
    fun T i U j ↦ if U = T ∧ j = i then 1 else 0
  have hv_eq : sturmSiegelVecTrunc 𝒪 d B x.1 =
      ∑ T : sturmBox B, ∑ i : Fin d,
        (((F i).coeff T.1 - (G i).coeff T.1) • eBasis T i) := by
    ext U j
    simp only [sturmSiegel_vecTrunc_apply, x, Pi.sub_apply, SiegelQExp.coeff_sub,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eBasis]
    rw [Finset.sum_eq_single U]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    · intro T _ hTU
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hTU.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ U))
  have hx_eq : F - G =
      ∑ T : sturmBox B, ∑ i : Fin d,
        (((F i).coeff T.1 - (G i).coeff T.1) • (s (eBasis T i)).1) := by
    have h1 := congrArg (fun z : L ↦ z.1) (hs x)
    rw [hv_eq, map_sum] at h1
    change x.1 = _
    rw [← h1]
    change (∑ T : sturmBox B, s (∑ i : Fin d, (((F i).coeff T.1 - (G i).coeff T.1) •
      eBasis T i))).1 = _
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, SetLike.val_smul]
  have hmem_IL : F - G ∈ I • L := by
    rw [hx_eq]
    refine Submodule.sum_mem _ fun T _ ↦ Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.smul_mem_smul (hcong T.1 T.2 i) (s (eBasis T i)).2
  have hglobal : ∀ T : HalfIntSym2Pos, ∀ i : Fin d, (F i).coeff T - (G i).coeff T ∈ I := by
    intro T i
    have hcoef : (F i).coeff T - (G i).coeff T =
        ∑ U : sturmBox B, ∑ j : Fin d,
          ((F j).coeff U.1 - (G j).coeff U.1) * ((s (eBasis U j)).1 i).coeff T := by
      have hsub : ((F - G) i).coeff T = (F i).coeff T - (G i).coeff T := rfl
      rw [← hsub, hx_eq]
      simp only [Finset.sum_apply, SiegelQExp.coeff_sum, Pi.smul_apply, SiegelQExp.coeff_smul]
    rw [hcoef]
    refine I.sum_mem fun U _ ↦ I.sum_mem fun j _ ↦ ?_
    exact I.mul_mem_right _ (hcong U.1 U.2 j)
  have hideal : ∀ i : Fin d, F i - G i ∈ SiegelQExp.qExpIdeal I := fun i ↦
    (SiegelQExp.mem_qExpIdeal_iff I (F i - G i)).mpr fun T ↦ hglobal T i
  exact ⟨hmem_IL, hglobal, hideal⟩

end SturmCongruenceDetection

/-! ### 5. Concrete Zero-Hypothesis Ground Realizations and Sharpness -/

section GroundRealizationsAndSharpness

/-- Singleton Fourier-mode vector-valued $q$-expansion `sturmSiegelDeltaVec R d T₀ i₀`, equal to
`1` at `(T₀, i₀)` and `0` elsewhere. -/
@[expose]
def sturmSiegelDeltaVec (R : Type*) [CommRing R] (d : ℕ)
    (T₀ : HalfIntSym2Pos) (i₀ : Fin d) : SturmSiegelVecQExp R d :=
  fun i ↦ ⟨fun T ↦ if i = i₀ ∧ T = T₀ then 1 else 0⟩

@[simp]
theorem sturmSiegel_deltaVec_coeff {R : Type*} [CommRing R] {d : ℕ}
    (T₀ : HalfIntSym2Pos) (i₀ i : Fin d) (T : HalfIntSym2Pos) :
    (sturmSiegelDeltaVec R d T₀ i₀ i).coeff T = if i = i₀ ∧ T = T₀ then 1 else 0 :=
  rfl

private theorem card_sturmBox_eq_tupleCard (B : ℕ) :
    (sturmBox B).card =
      (((Finset.range (B + 1)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
        (Finset.range (B + 1))).filter
        (fun t ↦ t.1 + t.2.2 ≤ B ∧ t.2.1 ^ 2 ≤ 4 * (t.1 : ℤ) * (t.2.2 : ℤ))).card := by
  refine Finset.card_bij (fun T _ ↦ (T.n, T.r, T.m)) ?_ ?_ ?_
  · intro T hT
    rw [sturmSiegel_mem_sturmBox] at hT
    have habs := sturmSiegel_abs_r_le_trace T
    have hB : ((T.n + T.m : ℕ) : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hT
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨by omega, ⟨by linarith, by linarith⟩, by omega⟩, hT, T.r_sq_le⟩
  · intro T₁ _ T₂ _ h
    simp only [Prod.mk.injEq] at h
    exact HalfIntSym2Pos.ext h.1 h.2.1 h.2.2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ht
    refine ⟨HalfIntSym2Pos.mk t.1 t.2.1 t.2.2 ht.2.2,
      sturmSiegel_mem_sturmBox.mpr ht.2.1, rfl⟩

private theorem card_posDefBox_eq_tupleCard (B : ℕ) :
    (sturmSiegelPosDefBox B).card =
      (((Finset.range (B + 1)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
        (Finset.range (B + 1))).filter
        (fun t ↦ t.1 + t.2.2 ≤ B ∧ t.2.1 ^ 2 < 4 * (t.1 : ℤ) * (t.2.2 : ℤ))).card := by
  refine Finset.card_bij (fun T _ ↦ (T.n, T.r, T.m)) ?_ ?_ ?_
  · intro T hT
    rw [sturmSiegel_mem_posDefBox] at hT
    have habs := sturmSiegel_abs_r_le_trace T
    have hB : ((T.n + T.m : ℕ) : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hT.2
    have hpos : (0 : ℤ) < 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 := by
      have hd := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT.1
      rw [← T.disc4_cast]; exact Int.natCast_pos.mpr hd
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨by omega, ⟨by linarith, by linarith⟩, by omega⟩, hT.2, by linarith⟩
  · intro T₁ _ T₂ _ h
    simp only [Prod.mk.injEq] at h
    exact HalfIntSym2Pos.ext h.1 h.2.1 h.2.2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ht
    refine ⟨HalfIntSym2Pos.mk t.1 t.2.1 t.2.2 (le_of_lt ht.2.2), ?_, rfl⟩
    rw [sturmSiegel_mem_posDefBox, HalfIntSym2Pos.isPosDef_iff_disc4_pos]
    refine ⟨?_, ht.2.1⟩
    have hcast := (HalfIntSym2Pos.mk t.1 t.2.1 t.2.2 (le_of_lt ht.2.2)).disc4_cast
    have hposZ : (0 : ℤ) < ((HalfIntSym2Pos.mk t.1 t.2.1 t.2.2 (le_of_lt ht.2.2)).disc4 : ℤ) := by
      rw [hcast]
      simp only [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      linarith [ht.2.2]
    exact Int.natCast_pos.mp hposZ

/-- Concrete zero-hypothesis cardinality table for `sturmBox B` and `sturmSiegelPosDefBox B` at
`B = 0, 1, 2, 3`, together with explicit cubic bound verification. -/
theorem sturmSiegel_card_low_bounds :
    (sturmBox 0).card = 1 ∧ (sturmBox 1).card = 3 ∧
      (sturmBox 2).card = 10 ∧ (sturmBox 3).card = 22 ∧
      (sturmSiegelPosDefBox 1).card = 0 ∧ (sturmSiegelPosDefBox 2).card = 3 ∧
      (sturmSiegelPosDefBox 3).card = 13 ∧
      (sturmBox 1).card ≤ 5 * (1 + 1) ^ 3 ∧
      (sturmBox 2).card ≤ 5 * (2 + 1) ^ 3 ∧
      (sturmBox 3).card ≤ 5 * (3 + 1) ^ 3 := by
  simp only [card_sturmBox_eq_tupleCard, card_posDefBox_eq_tupleCard]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [← card_sturmBox_eq_tupleCard]; exact sturmSiegel_card_sturmBox_le_cube 1
  · rw [← card_sturmBox_eq_tupleCard]; exact sturmSiegel_card_sturmBox_le_cube 2
  · rw [← card_sturmBox_eq_tupleCard]; exact sturmSiegel_card_sturmBox_le_cube 3

/-- Concrete zero-hypothesis $\mathbb{Z}$-free lattice extraction and global congruence detection
at `B = 1`: the rank-$2$ lattice `L₁ = ℤ·F₁ + ℤ·F₂` where
`F₁ = q^{(0,0,0)} + q^{(2,0,2)}` and `F₂ = q^{(1,0,0)} + 3 q^{(1,1,1)}` has nontrivial Fourier
support outside `sturmBox 1`, satisfies `Module.Finite ℤ L₁`, `Module.Free ℤ L₁`,
`Module.finrank ℤ L₁ = 2 ≤ 5 * (1 + 1)^3`, and obeys global prime-power congruence detection at
`T = (2, 0, 2) ∉ sturmBox 1` for every modulus `p ^ e`. -/
theorem sturmSiegel_ground_int_lattice_B1 :
    ∃ (L : Submodule ℤ (SturmSiegelVecQExp ℤ 1)),
      Module.Finite ℤ L ∧ Module.Free ℤ L ∧
        Module.finrank ℤ L = 2 ∧
        Module.finrank ℤ L ≤ 5 * 1 * (1 + 1) ^ 3 ∧
        (∀ (p e : ℕ), ∀ F ∈ L,
          (∀ T ∈ sturmBox 1, (F 0).coeff T = 0 → True) →
          (∀ T ∈ sturmBox 1, ((p : ℤ) ^ e) ∣ (F 0).coeff T) →
          ((p : ℤ) ^ e) ∣ (F 0).coeff (HalfIntSym2Pos.mk 2 0 2 (by norm_num))) := by
  let T0 : HalfIntSym2Pos := 0
  let T1 : HalfIntSym2Pos := HalfIntSym2Pos.klingenDiag 1
  let T2 : HalfIntSym2Pos := HalfIntSym2Pos.mk 2 0 2 (by norm_num)
  let T3 : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
  let F1 : SturmSiegelVecQExp ℤ 1 :=
    sturmSiegelDeltaVec ℤ 1 T0 0 + sturmSiegelDeltaVec ℤ 1 T2 0
  let F2 : SturmSiegelVecQExp ℤ 1 :=
    sturmSiegelDeltaVec ℤ 1 T1 0 + (3 : ℤ) • sturmSiegelDeltaVec ℤ 1 T3 0
  let L : Submodule ℤ (SturmSiegelVecQExp ℤ 1) := Submodule.span ℤ {F1, F2}
  have hT0_mem : T0 ∈ sturmBox 1 := sturmSiegel_mem_sturmBox.mpr (by simp [T0])
  have hT1_mem : T1 ∈ sturmBox 1 := sturmSiegel_mem_sturmBox.mpr (by simp [T1])
  have h01 : T0 ≠ T1 := fun h ↦ by
    have := congrArg HalfIntSym2Pos.n h; simp [T0, T1] at this
  have h02 : T0 ≠ T2 := fun h ↦ by
    have := congrArg HalfIntSym2Pos.n h; simp [T0, T2] at this
  have h03 : T0 ≠ T3 := fun h ↦ by
    have := congrArg HalfIntSym2Pos.n h; simp [T0, T3] at this
  have h12 : T1 ≠ T2 := fun h ↦ by
    have := congrArg HalfIntSym2Pos.n h; simp [T1, T2] at this
  have h13 : T1 ≠ T3 := fun h ↦ by
    have := congrArg HalfIntSym2Pos.m h; simp [T1, T3] at this
  let Φ : (Fin 2 → ℤ) →ₗ[ℤ] L :=
    { toFun := fun v ↦ ⟨v 0 • F1 + v 1 • F2,
        L.add_mem (L.smul_mem (v 0) (Submodule.subset_span (by simp)))
          (L.smul_mem (v 1) (Submodule.subset_span (by simp)))⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        change (u 0 + v 0) • F1 + (u 1 + v 1) • F2 = (u 0 • F1 + u 1 • F2) + (v 0 • F1 + v 1 • F2)
        simp only [add_smul]; abel
      map_smul' := fun c v ↦ by
        apply Subtype.ext
        change (c * v 0) • F1 + (c * v 1) • F2 = c • (v 0 • F1 + v 1 • F2)
        simp only [smul_add, mul_smul] }
  have hcoeff0 : ∀ v : Fin 2 → ℤ, ((Φ v).1 0).coeff T0 = v 0 := fun v ↦ by
    change (v 0 • F1 0 + v 1 • F2 0).coeff T0 = v 0
    simp only [F1, F2, Pi.add_apply, Pi.smul_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
      sturmSiegel_deltaVec_coeff, and_self, h01, h02, h03, and_false, ↓reduceIte]
    ring
  have hcoeff1 : ∀ v : Fin 2 → ℤ, ((Φ v).1 0).coeff T1 = v 1 := fun v ↦ by
    change (v 0 • F1 0 + v 1 • F2 0).coeff T1 = v 1
    simp only [F1, F2, Pi.add_apply, Pi.smul_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
      sturmSiegel_deltaVec_coeff, and_self, h01.symm, h12, h13, and_false, ↓reduceIte]
    ring
  have hbij : Function.Bijective Φ := by
    constructor
    · intro u v huv
      have h0 : u 0 = v 0 := by
        rw [← hcoeff0 u, ← hcoeff0 v, huv]
      have h1 : u 1 = v 1 := by
        rw [← hcoeff1 u, ← hcoeff1 v, huv]
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · rintro ⟨x, hx⟩
      rw [Submodule.mem_span_pair] at hx
      rcases hx with ⟨a, b, rfl⟩
      exact ⟨![a, b], Subtype.ext rfl⟩
  let eL : (Fin 2 → ℤ) ≃ₗ[ℤ] L := LinearEquiv.ofBijective Φ hbij
  let s : (sturmBox 1 → Fin 1 → ℤ) →ₗ[ℤ] L :=
    { toFun := fun g ↦ Φ ![g ⟨T0, hT0_mem⟩ 0, g ⟨T1, hT1_mem⟩ 0]
      map_add' := fun g₁ g₂ ↦ by
        have hvec : ![g₁ ⟨T0, hT0_mem⟩ 0 + g₂ ⟨T0, hT0_mem⟩ 0,
            g₁ ⟨T1, hT1_mem⟩ 0 + g₂ ⟨T1, hT1_mem⟩ 0] =
            ![g₁ ⟨T0, hT0_mem⟩ 0, g₁ ⟨T1, hT1_mem⟩ 0] +
            ![g₂ ⟨T0, hT0_mem⟩ 0, g₂ ⟨T1, hT1_mem⟩ 0] := by
          ext i; fin_cases i <;> rfl
        simp only [Pi.add_apply, hvec, map_add]
      map_smul' := fun c g ↦ by
        have hvec : ![c * g ⟨T0, hT0_mem⟩ 0, c * g ⟨T1, hT1_mem⟩ 0] =
            c • ![g ⟨T0, hT0_mem⟩ 0, g ⟨T1, hT1_mem⟩ 0] := by
          ext i; fin_cases i <;> rfl
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hvec, map_smul] }
  have hs : ∀ x : L, s (sturmSiegelVecTrunc ℤ 1 1 x.1) = x := by
    intro x
    obtain ⟨v, rfl⟩ := hbij.2 x
    apply eL.symm.injective
    dsimp only [s, LinearMap.coe_mk, AddHom.coe_mk, sturmSiegel_vecTrunc_apply]
    rw [hcoeff0 v, hcoeff1 v]
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [hv]
  have hsturm : ∀ F ∈ L, (∀ T ∈ sturmBox 1, ∀ i : Fin 1, (F i).coeff T = 0) → F = 0 := by
    intro F hF hzero
    have h1 := hs ⟨F, hF⟩
    have htr : sturmSiegelVecTrunc ℤ 1 1 F = 0 := by
      ext T i; exact hzero T.1 T.2 i
    rw [htr, map_zero] at h1
    exact congrArg Subtype.val h1.symm
  obtain ⟨hfin, hfree, hrank_le⟩ := sturmSiegel_pid_submodule_finite_free L hsturm
  have hrank_eq : Module.finrank ℤ L = 2 := by
    rw [← eL.finrank_eq, Module.finrank_fin_fun]
  refine ⟨L, hfin, hfree, hrank_eq, hrank_le, ?_⟩
  intro p e F hF _ hdiv
  have hcong := (sturmSiegel_congruence_of_split s hs (Ideal.span {((p : ℤ) ^ e)}) hF L.zero_mem
    fun T hT i ↦ by
      fin_cases i
      rw [Ideal.mem_span_singleton, Pi.zero_apply, SiegelQExp.coeff_zero, sub_zero]
      exact hdiv T hT).2.1 T2 0
  rw [Ideal.mem_span_singleton, Pi.zero_apply, SiegelQExp.coeff_zero, sub_zero] at hcong
  exact hcong

/-- Concrete zero-hypothesis cuspidal $\mathbb{Z}$-free lattice extraction at `B = 2`:
spanned by the two leading cuspidal Fourier modes `T_a = (1, 1, 1)` and `T_b = diagOne = (1, 0, 1)`
in `sturmSiegelPosDefBox 2`. -/
theorem sturmSiegel_ground_cusp_lattice_B2 :
    ∃ (L : Submodule ℤ (SturmSiegelVecQExp ℤ 1)),
      (∀ F ∈ L, SturmSiegelIsCuspidalVec F) ∧
        Module.Finite ℤ L ∧ Module.Free ℤ L ∧ Module.finrank ℤ L = 2 := by
  let Ta : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
  let Tb : HalfIntSym2Pos := HalfIntSym2Pos.diagOne
  have hTa_pos : Ta.IsPosDef := by
    rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos]; decide
  have hTb_pos : Tb.IsPosDef := HalfIntSym2Pos.isPosDef_diagOne
  have hab : Ta ≠ Tb := fun h ↦ by
    have := congrArg HalfIntSym2Pos.r h; norm_num [Ta, Tb] at this
  let Fa : SturmSiegelVecQExp ℤ 1 := sturmSiegelDeltaVec ℤ 1 Ta 0
  let Fb : SturmSiegelVecQExp ℤ 1 := sturmSiegelDeltaVec ℤ 1 Tb 0
  let L : Submodule ℤ (SturmSiegelVecQExp ℤ 1) := Submodule.span ℤ {Fa, Fb}
  have hcusp : ∀ F ∈ L, SturmSiegelIsCuspidalVec F := by
    intro F hF
    rw [Submodule.mem_span_pair] at hF
    rcases hF with ⟨a, b, rfl⟩
    intro i T hT
    fin_cases i
    have hneA : T ≠ Ta := fun h ↦ hT (h ▸ hTa_pos)
    have hneB : T ≠ Tb := fun h ↦ hT (h ▸ hTb_pos)
    simp only [Fa, Fb, Pi.add_apply, Pi.smul_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
      sturmSiegel_deltaVec_coeff, hneA, hneB, and_false, ↓reduceIte, mul_zero, add_zero]
  let Φ : (Fin 2 → ℤ) →ₗ[ℤ] L :=
    { toFun := fun v ↦ ⟨v 0 • Fa + v 1 • Fb,
        L.add_mem (L.smul_mem (v 0) (Submodule.subset_span (by simp)))
          (L.smul_mem (v 1) (Submodule.subset_span (by simp)))⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        change (u 0 + v 0) • Fa + (u 1 + v 1) • Fb = (u 0 • Fa + u 1 • Fb) + (v 0 • Fa + v 1 • Fb)
        simp only [add_smul]; abel
      map_smul' := fun c v ↦ by
        apply Subtype.ext
        change (c * v 0) • Fa + (c * v 1) • Fb = c • (v 0 • Fa + v 1 • Fb)
        simp only [smul_add, mul_smul] }
  have hca : ∀ v : Fin 2 → ℤ, ((Φ v).1 0).coeff Ta = v 0 := fun v ↦ by
    change (v 0 • Fa 0 + v 1 • Fb 0).coeff Ta = v 0
    simp only [Fa, Fb, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
      sturmSiegel_deltaVec_coeff, and_self, hab, and_false, ↓reduceIte, mul_one, mul_zero, add_zero]
  have hcb : ∀ v : Fin 2 → ℤ, ((Φ v).1 0).coeff Tb = v 1 := fun v ↦ by
    change (v 0 • Fa 0 + v 1 • Fb 0).coeff Tb = v 1
    simp only [Fa, Fb, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
      sturmSiegel_deltaVec_coeff, and_self, hab.symm, and_false, ↓reduceIte, mul_one, mul_zero,
      zero_add]
  have hbij : Function.Bijective Φ := by
    constructor
    · intro u v huv
      have h0 : u 0 = v 0 := by rw [← hca u, ← hca v, huv]
      have h1 : u 1 = v 1 := by rw [← hcb u, ← hcb v, huv]
      ext i; fin_cases i <;> assumption
    · rintro ⟨x, hx⟩
      rw [Submodule.mem_span_pair] at hx
      rcases hx with ⟨a, b, rfl⟩
      exact ⟨![a, b], Subtype.ext rfl⟩
  let eL : (Fin 2 → ℤ) ≃ₗ[ℤ] L := LinearEquiv.ofBijective Φ hbij
  have hsturm : ∀ F ∈ L, (∀ T ∈ sturmBox 2, ∀ i : Fin 1, (F i).coeff T = 0) → F = 0 := by
    intro F hF hzero
    obtain ⟨v, hv⟩ := hbij.2 ⟨F, hF⟩
    have hF_eq : (Φ v).1 = F := congrArg Subtype.val hv
    have hTa_mem : Ta ∈ sturmBox 2 := sturmSiegel_mem_sturmBox.mpr (by norm_num [Ta])
    have hTb_mem : Tb ∈ sturmBox 2 := sturmSiegel_mem_sturmBox.mpr (by norm_num [Tb])
    have hv0 : v 0 = 0 := by
      rw [← hca v, hF_eq]
      exact hzero Ta hTa_mem 0
    have hv1 : v 1 = 0 := by
      rw [← hcb v, hF_eq]
      exact hzero Tb hTb_mem 0
    have hvz : v = 0 := by ext i; fin_cases i <;> assumption
    rw [← hF_eq, hvz, map_zero]; rfl
  obtain ⟨hfin, hfree, -⟩ := sturmSiegel_pid_submodule_finite_free L hsturm
  exact ⟨L, hcusp, hfin, hfree, by rw [← eL.finrank_eq, Module.finrank_fin_fun]⟩

/-- **Sharpness of the Sturm Trace Bound (General Forms)**: for EVERY `B ≥ 1`, EVERY strictly
smaller radius `B' < B`, EVERY rank `d ≥ 1`, and EVERY nontrivial commutative ring `R`, there
exists a nonzero vector-valued $q$-expansion `F : SturmSiegelVecQExp R d` vanishing identically on
`sturmBox B'` yet detected on `sturmBox B` (`sturmSiegelVecTrunc R d B' F = 0` and
`sturmSiegelVecTrunc R d B F ≠ 0`). -/
theorem sturmSiegel_sharpness_general {R : Type*} [CommRing R] [Nontrivial R] {B B' d : ℕ}
    (hB' : B' < B) (hd : 1 ≤ d) :
    ∃ F : SturmSiegelVecQExp R d,
      F ≠ 0 ∧
        (∀ T ∈ sturmBox B', ∀ i : Fin d, (F i).coeff T = 0) ∧
        (∃ T ∈ sturmBox B, ∃ i : Fin d, (F i).coeff T ≠ 0) := by
  let T₀ : HalfIntSym2Pos := HalfIntSym2Pos.klingenDiag B
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨sturmSiegelDeltaVec R d T₀ i₀, ?_, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun E : SturmSiegelVecQExp R d ↦ (E i₀).coeff T₀) h0
    simp only [sturmSiegel_deltaVec_coeff, and_self, ↓reduceIte, Pi.zero_apply,
      SiegelQExp.coeff_zero] at hc
    exact one_ne_zero hc
  · intro T hT i
    rw [sturmSiegel_mem_sturmBox] at hT
    have hne : T ≠ T₀ := fun h ↦ by
      have hn : T.n = B := congrArg HalfIntSym2Pos.n h
      omega
    simp [hne]
  · refine ⟨T₀, sturmSiegel_mem_sturmBox.mpr (by simp [T₀]), i₀, ?_⟩
    simp

/-- **Sharpness of the Sturm Trace Bound (Strictly Positive-Definite Cuspidal Forms)**:
for EVERY `B ≥ 2`, EVERY strictly smaller radius `B' < B`, EVERY rank `d ≥ 1`, and EVERY nontrivial
commutative ring `R`, there exists a nonzero **cuspidal** vector-valued $q$-expansion `F` vanishing
identically on `sturmBox B'` yet detected on `sturmSiegelPosDefBox B` (at `T₀ = diag(B - 1, 1)`).
-/
theorem sturmSiegel_sharpness_cuspidal {R : Type*} [CommRing R] [Nontrivial R] {B B' d : ℕ}
    (hB : 2 ≤ B) (hB' : B' < B) (hd : 1 ≤ d) :
    ∃ F : SturmSiegelVecQExp R d,
      SturmSiegelIsCuspidalVec F ∧
        F ≠ 0 ∧
        (∀ T ∈ sturmBox B', ∀ i : Fin d, (F i).coeff T = 0) ∧
        (∃ T ∈ sturmSiegelPosDefBox B, ∃ i : Fin d, (F i).coeff T ≠ 0) := by
  let T₀ : HalfIntSym2Pos := HalfIntSym2Pos.mk (B - 1) 0 1 (by positivity)
  have hT₀_pos : T₀.IsPosDef := by
    rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos]
    have hcast : (T₀.disc4 : ℤ) = 4 * ((B - 1 : ℕ) : ℤ) * 1 - 0 ^ 2 := T₀.disc4_cast
    have hposZ : (0 : ℤ) < (T₀.disc4 : ℤ) := by
      rw [hcast]
      have h1 : (1 : ℤ) ≤ ((B - 1 : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ B - 1 by omega)
      linarith
    exact Int.natCast_pos.mp hposZ
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨sturmSiegelDeltaVec R d T₀ i₀, ?_, ?_, ?_, ?_⟩
  · intro i T hT
    have hne : T ≠ T₀ := fun h ↦ hT (h ▸ hT₀_pos)
    simp [hne]
  · intro h0
    have hc := congrArg (fun E : SturmSiegelVecQExp R d ↦ (E i₀).coeff T₀) h0
    simp only [sturmSiegel_deltaVec_coeff, and_self, ↓reduceIte, Pi.zero_apply,
      SiegelQExp.coeff_zero] at hc
    exact one_ne_zero hc
  · intro T hT i
    rw [sturmSiegel_mem_sturmBox] at hT
    have hne : T ≠ T₀ := fun h ↦ by
      have htr : T.n + T.m = B := by
        rw [h]; change (B - 1) + 1 = B; omega
      omega
    simp [hne]
  · refine ⟨T₀, sturmSiegel_mem_posDefBox.mpr ⟨hT₀_pos, by change (B - 1) + 1 ≤ B; omega⟩, i₀, ?_⟩
    simp

/-- **Sharpness of Mod-$\varpi$ Saturation in Sturm Congruence Detection**:
characteristic-$0$ Sturm injectivity on `L` alone does NOT imply global mod-$2$ congruence
detection without `SturmSiegelHasModSturm L B 2` (witnessed by `L = ℤ · (2 q^0 + q^{(2,0,2)})`).
-/
theorem sturmSiegel_sharpness_mod_saturation :
    ∃ (L : Submodule ℤ (SturmSiegelVecQExp ℤ 1)) (F : SturmSiegelVecQExp ℤ 1),
      (∀ H ∈ L, (∀ T ∈ sturmBox 1, ∀ i : Fin 1, (H i).coeff T = 0) → H = 0) ∧
        F ∈ L ∧
        (∀ T ∈ sturmBox 1, ∀ i : Fin 1, (2 : ℤ) ∣ (F i).coeff T) ∧
        F ∉ Ideal.span {(2 : ℤ)} • L := by
  let T0 : HalfIntSym2Pos := 0
  let T2 : HalfIntSym2Pos := HalfIntSym2Pos.mk 2 0 2 (by norm_num)
  have h02 : T0 ≠ T2 := fun h ↦ by
    have := congrArg HalfIntSym2Pos.n h; simp [T0, T2] at this
  let F0 : SturmSiegelVecQExp ℤ 1 :=
    (2 : ℤ) • sturmSiegelDeltaVec ℤ 1 T0 0 + sturmSiegelDeltaVec ℤ 1 T2 0
  let L : Submodule ℤ (SturmSiegelVecQExp ℤ 1) := Submodule.span ℤ {F0}
  refine ⟨L, F0, ?_, Submodule.subset_span rfl, ?_, ?_⟩
  · intro H hH hzero
    rw [Submodule.mem_span_singleton] at hH
    rcases hH with ⟨c, rfl⟩
    have hc := hzero T0 (sturmSiegel_mem_sturmBox.mpr (by simp [T0])) 0
    simp only [Pi.smul_apply, SiegelQExp.coeff_smul, Pi.add_apply, SiegelQExp.coeff_add,
      sturmSiegel_deltaVec_coeff, and_self, ↓reduceIte, h02, and_false, add_zero, F0] at hc
    have hc0 : c = 0 := by omega
    rw [hc0, zero_smul]
  · intro T hT i
    fin_cases i
    rw [sturmSiegel_mem_sturmBox] at hT
    have hne2 : T ≠ T2 := fun h ↦ by
      have hn : T.n = 2 := congrArg HalfIntSym2Pos.n h
      omega
    by_cases h0 : T = T0
    · subst h0
      simp only [F0, Pi.add_apply, Pi.smul_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
        sturmSiegel_deltaVec_coeff, h02, and_false, ↓reduceIte, add_zero]
      exact dvd_mul_right 2 _
    · simp only [F0, Pi.add_apply, Pi.smul_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul,
        sturmSiegel_deltaVec_coeff, h0, hne2, and_false, ↓reduceIte, mul_zero, add_zero, dvd_zero]
  · intro hmem
    obtain ⟨H, hH, hF0⟩ := (mem_span_singleton_smul_iff (2 : ℤ) L F0).mp hmem
    rw [Submodule.mem_span_singleton] at hH
    rcases hH with ⟨c, rfl⟩
    have hc := congrArg (fun E : SturmSiegelVecQExp ℤ 1 ↦ (E 0).coeff T2) hF0
    simp only [Pi.smul_apply, SiegelQExp.coeff_smul, Pi.add_apply, SiegelQExp.coeff_add,
      sturmSiegel_deltaVec_coeff, h02.symm, and_false, ↓reduceIte, mul_zero, zero_add,
      and_self, F0] at hc
    omega

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
