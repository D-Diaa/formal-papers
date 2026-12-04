/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.GreenCurrentHeight

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arakelov Arithmetic Intersection Pairing, Zariski's Lemma, and Faltings–Hriljac Heights
Textbook development of Arakelov intersection theory on arithmetic surfaces, Zariski's lemma on
degenerate special fibers, and the Faltings–Hriljac comparison between the Arakelov pairing and
the Néron–Tate canonical height (Arakelov 1974, Faltings 1984, Hriljac 1985, Bost 1999, Liu 2002),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Arithmetic divisor group and Arakelov intersection pairing** (`ArithmeticDivisor`,
   `ArakelovPairing`): biadditive symmetric pairing `⟨D̂₁, D̂₂⟩_Ar = ⟨D₁, D₂⟩_fin + ⟨g₁, g₂⟩_arch`,
   canonical bridge (`CanonicalArchDiv`, `ArakelovPairing.ofGreenKernel`) to admissible Green
   currents from `GreenCurrentHeight`, and principal-divisor invariance via the global product
   formula, including a complete proof of the Artin–Whaples product formula over `ℚ`.
2. **Zariski's lemma on degenerate fibers** (`DegenerateFiberForm`): exact weighted difference-of-
   squares identity, negative semidefiniteness `vᵀ A v ≤ 0`, exact 1-dimensional kernel `ℝ · m`
   via dual-graph connectivity, strict negative definiteness on complementary hyperplanes, and
   existence/uniqueness of normalized orthogonal vertical corrections via rank–nullity.
3. **Faltings–Hriljac height comparison** (`FiberedArakelovSurface`): fiberwise-orthogonal
   Arakelov lift `Φ(D̂)`, vertical-correction identity
   `-⟨Φ(D̂), Φ(D̂)⟩_Ar = -⟨D̂, D̂⟩_Ar + ∑_s w_s (Φ_sᵀ A_s Φ_s)`, invariance under vertical and
   principal shifts, quadraticity, parallelogram law, and Tate-limit identification
   `-⟨Φ(D̂), Φ(D̂)⟩_Ar = 2 ĥ_NT(D̂)`.
4. **Kodaira `I_n` (`Ã_{n-1}`) and `I_0^*` (`D̃_4`) realizations and sharp counterexamples**:
   uniform construction of `kodairaInFiber` for all `n ≥ 2` with closed discrete Green-function
   correction `-k(n-k)/n`, explicit closed `0`-binder evaluations at `I_2, I_3, I_4`, non-reduced
   `I_0^*`, an end-to-end `FourthRoot + ℚ + I_2` arithmetic surface, and four drop-one-hypothesis
   counterexamples (product formula, non-vertical divisor, omitted vertical correction, and
   disconnected fiber graph).
## References
* S. Yu. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Izv. Akad. Nauk SSSR
  Ser. Mat. **38** (1974), 1179–1192.
* G. Faltings, *Calculus on arithmetic surfaces*, Ann. of Math. **119** (1984), 387–424.
* P. Hriljac, *Heights and Arakelov's intersection theory*, Amer. J. Math. **107** (1985), 23–38.
* J.-B. Bost, *Potential theory and Lefschetz theorems for arithmetic surfaces*, Ann. Sci. ÉNS
  **32** (1999), 241–312.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press (2002), Ch. 9.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, GTM 201, Springer (2000).
-/

public noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight

/-! ### 1. Arithmetic Divisor Group, Arakelov Pairing, and Product-Formula Invariance -/

section ArithmeticDivisors
/-- An arithmetic divisor `D̂ = (D_fin, g_arch) ∈ Div_fin(X) × Green_arch(X)`. -/
@[ext]
structure ArithmeticDivisor (D G : Type*) where
  /-- The finite-place divisor component `D_fin`. -/
  finDiv : D
  /-- The archimedean Green-function/current component `g_arch`. -/
  archGreen : G

namespace ArithmeticDivisor
variable {D G : Type*}
instance [Zero D] [Zero G] : Zero (ArithmeticDivisor D G) := ⟨⟨0, 0⟩⟩
instance [Add D] [Add G] : Add (ArithmeticDivisor D G) :=
  ⟨fun x y => ⟨x.finDiv + y.finDiv, x.archGreen + y.archGreen⟩⟩
instance [Neg D] [Neg G] : Neg (ArithmeticDivisor D G) :=
  ⟨fun x => ⟨-x.finDiv, -x.archGreen⟩⟩
instance [Sub D] [Sub G] : Sub (ArithmeticDivisor D G) :=
  ⟨fun x y => ⟨x.finDiv - y.finDiv, x.archGreen - y.archGreen⟩⟩
instance [AddCommGroup D] [AddCommGroup G] : AddCommGroup (ArithmeticDivisor D G) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
/-- Projection `D̂ ↦ D_fin` as an additive homomorphism. -/
@[expose] def finDivHom [AddCommGroup D] [AddCommGroup G] : ArithmeticDivisor D G →+ D where
  toFun := finDiv; map_zero' := rfl; map_add' _ _ := rfl
/-- Projection `D̂ ↦ g_arch` as an additive homomorphism. -/
@[expose] def archGreenHom [AddCommGroup D] [AddCommGroup G] : ArithmeticDivisor D G →+ G where
  toFun := archGreen; map_zero' := rfl; map_add' _ _ := rfl
@[simp] theorem zero_finDiv [Zero D] [Zero G] : (0 : ArithmeticDivisor D G).finDiv = 0 := rfl
@[simp] theorem zero_archGreen [Zero D] [Zero G] :
    (0 : ArithmeticDivisor D G).archGreen = 0 := rfl
@[simp] theorem add_finDiv [Add D] [Add G] (x y : ArithmeticDivisor D G) :
    (x + y).finDiv = x.finDiv + y.finDiv := rfl
@[simp] theorem add_archGreen [Add D] [Add G] (x y : ArithmeticDivisor D G) :
    (x + y).archGreen = x.archGreen + y.archGreen := rfl
@[simp] theorem neg_finDiv [Neg D] [Neg G] (x : ArithmeticDivisor D G) :
    (-x).finDiv = -x.finDiv := rfl
@[simp] theorem neg_archGreen [Neg D] [Neg G] (x : ArithmeticDivisor D G) :
    (-x).archGreen = -x.archGreen := rfl
@[simp] theorem sub_finDiv [Sub D] [Sub G] (x y : ArithmeticDivisor D G) :
    (x - y).finDiv = x.finDiv - y.finDiv := rfl
@[simp] theorem sub_archGreen [Sub D] [Sub G] (x y : ArithmeticDivisor D G) :
    (x - y).archGreen = x.archGreen - y.archGreen := rfl
@[simp] theorem zsmul_finDiv [AddCommGroup D] [AddCommGroup G] (n : ℤ)
    (x : ArithmeticDivisor D G) : (n • x).finDiv = n • x.finDiv :=
  map_zsmul (finDivHom (D := D) (G := G)) n x
@[simp] theorem zsmul_archGreen [AddCommGroup D] [AddCommGroup G] (n : ℤ)
    (x : ArithmeticDivisor D G) : (n • x).archGreen = n • x.archGreen :=
  map_zsmul (archGreenHom (D := D) (G := G)) n x
/-- Purely finite arithmetic divisor `(D, 0)`. -/
@[expose] def ofFin [Zero G] (d : D) : ArithmeticDivisor D G := ⟨d, 0⟩
/-- Purely archimedean arithmetic divisor `(0, g)`. -/
@[expose] def ofArch [Zero D] (g : G) : ArithmeticDivisor D G := ⟨0, g⟩
@[simp] theorem ofFin_finDiv [Zero G] (d : D) : (ofFin (G := G) d).finDiv = d := rfl
@[simp] theorem ofFin_archGreen [Zero G] (d : D) : (ofFin (G := G) d).archGreen = 0 := rfl
@[simp] theorem ofArch_finDiv [Zero D] (g : G) : (ofArch (D := D) g).finDiv = 0 := rfl
@[simp] theorem ofArch_archGreen [Zero D] (g : G) : (ofArch (D := D) g).archGreen = g := rfl
end ArithmeticDivisor

/-- Symmetric biadditive Arakelov arithmetic intersection pairing on `ArithmeticDivisor D G`,
combining finite-place intersections `finPair` and archimedean Green pairings `archPair`. -/
structure ArakelovPairing (D G : Type*) [AddCommGroup D] [AddCommGroup G] where
  /-- Finite-place intersection pairing `deg_fin(D₁ · D₂)`. -/
  finPair : D →+ D →+ ℝ
  /-- Symmetry of the finite-place intersection pairing. -/
  finPair_symm : ∀ d₁ d₂, finPair d₁ d₂ = finPair d₂ d₁
  /-- Archimedean Green pairing `g_{D₁}(D₂)`. -/
  archPair : G →+ G →+ ℝ
  /-- Symmetry of the archimedean Green pairing. -/
  archPair_symm : ∀ g₁ g₂, archPair g₁ g₂ = archPair g₂ g₁
  /-- Generic-fiber degree homomorphism on finite divisors. -/
  genDeg : D →+ ℝ

namespace ArakelovPairing
variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]
/-- Arakelov arithmetic intersection pairing `⟨D̂₁, D̂₂⟩_Ar = finPair D₁ D₂ + archPair g₁ g₂`. -/
@[expose] def pair (P : ArakelovPairing D G) (x y : ArithmeticDivisor D G) : ℝ :=
  P.finPair x.finDiv y.finDiv + P.archPair x.archGreen y.archGreen
/-- Bilinear homomorphism packaging of `ArakelovPairing.pair`. -/
@[expose] def pairBilin (P : ArakelovPairing D G) :
    ArithmeticDivisor D G →+ ArithmeticDivisor D G →+ ℝ where
  toFun x :=
    { toFun := fun y => P.pair x y, map_zero' := by simp [pair]
      map_add' := fun y₁ y₂ => by
        simp only [pair, ArithmeticDivisor.add_finDiv, ArithmeticDivisor.add_archGreen, map_add]
        ring }
  map_zero' := by ext y; simp [pair]
  map_add' x₁ x₂ := by
    ext y; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, pair,
      ArithmeticDivisor.add_finDiv, ArithmeticDivisor.add_archGreen, map_add]; ring
theorem pair_comm (P : ArakelovPairing D G) (x y : ArithmeticDivisor D G) :
    P.pair x y = P.pair y x := by
  simp only [pair, P.finPair_symm x.finDiv y.finDiv, P.archPair_symm x.archGreen y.archGreen]
@[simp] theorem pair_zero_left (P : ArakelovPairing D G) (y : ArithmeticDivisor D G) :
    P.pair 0 y = 0 := by simp [pair]
@[simp] theorem pair_zero_right (P : ArakelovPairing D G) (x : ArithmeticDivisor D G) :
    P.pair x 0 = 0 := by simp [pair]
theorem pair_add_left (P : ArakelovPairing D G) (x₁ x₂ y : ArithmeticDivisor D G) :
    P.pair (x₁ + x₂) y = P.pair x₁ y + P.pair x₂ y := by
  simpa [pairBilin] using congrArg (fun f => f y) (map_add P.pairBilin x₁ x₂)
theorem pair_add_right (P : ArakelovPairing D G) (x y₁ y₂ : ArithmeticDivisor D G) :
    P.pair x (y₁ + y₂) = P.pair x y₁ + P.pair x y₂ := map_add (P.pairBilin x) y₁ y₂
theorem pair_neg_left (P : ArakelovPairing D G) (x y : ArithmeticDivisor D G) :
    P.pair (-x) y = -P.pair x y := by
  simpa [pairBilin] using congrArg (fun f => f y) (map_neg P.pairBilin x)
theorem pair_neg_right (P : ArakelovPairing D G) (x y : ArithmeticDivisor D G) :
    P.pair x (-y) = -P.pair x y := map_neg (P.pairBilin x) y
theorem pair_sub_left (P : ArakelovPairing D G) (x₁ x₂ y : ArithmeticDivisor D G) :
    P.pair (x₁ - x₂) y = P.pair x₁ y - P.pair x₂ y := by
  simpa [pairBilin] using congrArg (fun f => f y) (map_sub P.pairBilin x₁ x₂)
theorem pair_sub_right (P : ArakelovPairing D G) (x y₁ y₂ : ArithmeticDivisor D G) :
    P.pair x (y₁ - y₂) = P.pair x y₁ - P.pair x y₂ := map_sub (P.pairBilin x) y₁ y₂
theorem pair_zsmul_left (P : ArakelovPairing D G) (n : ℤ) (x y : ArithmeticDivisor D G) :
    P.pair (n • x) y = (n : ℝ) * P.pair x y := by
  simpa [pairBilin, zsmul_eq_mul] using congrArg (fun f => f y) (map_zsmul P.pairBilin n x)
theorem pair_zsmul_right (P : ArakelovPairing D G) (n : ℤ) (x y : ArithmeticDivisor D G) :
    P.pair x (n • y) = (n : ℝ) * P.pair x y := by
  simpa [pairBilin, zsmul_eq_mul] using map_zsmul (P.pairBilin x) n y
theorem pair_self_zsmul (P : ArakelovPairing D G) (n : ℤ) (x : ArithmeticDivisor D G) :
    P.pair (n • x) (n • x) = (n : ℝ) ^ 2 * P.pair x x := by
  rw [P.pair_zsmul_left, P.pair_zsmul_right]; ring
theorem pair_parallelogram (P : ArakelovPairing D G) (x y : ArithmeticDivisor D G) :
    P.pair (x + y) (x + y) + P.pair (x - y) (x - y) = 2 * P.pair x x + 2 * P.pair y y := by
  rw [P.pair_add_left, P.pair_add_right, P.pair_add_right,
    P.pair_sub_left, P.pair_sub_right, P.pair_sub_right, P.pair_comm y x]; ring
/-- Place-summed evaluation of a principal arithmetic divisor `P_f` paired against `D̂`:
`⟨P_f, D̂⟩_Ar = -(∑_{v ∈ S_fin} log |f|_v + ∑_{v ∈ S_arch} log |f|_v)`. -/
theorem principalDivisor_pair_eq_neg_sum_log {V_fin V_arch : Type*}
    (P : ArakelovPairing D G) (prinD target : ArithmeticDivisor D G)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch)
    (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hfin : P.finPair prinD.finDiv target.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen target.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v)) :
    P.pair prinD target =
      -(∑ v ∈ S_fin, Real.log (absFin v) + ∑ v ∈ S_arch, Real.log (absArch v)) := by
  rw [pair, hfin, harch, Finset.sum_neg_distrib, Finset.sum_neg_distrib]; ring
/-- Principal-divisor invariance under the additive product formula `∑_v log |f|_v = 0`. -/
theorem principalDivisor_pair_eq_zero_of_log_sum_zero {V_fin V_arch : Type*}
    (P : ArakelovPairing D G) (prinD target : ArithmeticDivisor D G)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch)
    (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hfin : P.finPair prinD.finDiv target.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen target.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : ∑ v ∈ S_fin, Real.log (absFin v) + ∑ v ∈ S_arch, Real.log (absArch v) = 0) :
    P.pair prinD target = 0 := by
  rw [P.principalDivisor_pair_eq_neg_sum_log prinD target S_fin S_arch absFin absArch hfin harch,
    hprod, neg_zero]
/-- Principal-divisor invariance under the multiplicative product formula `∏_v |f|_v = 1`. -/
theorem principalDivisor_pair_eq_zero_of_productFormula {V_fin V_arch : Type*}
    (P : ArakelovPairing D G) (prinD target : ArithmeticDivisor D G)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch)
    (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hfin : P.finPair prinD.finDiv target.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen target.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1) :
    P.pair prinD target = 0 := by
  have hlog_sum :
      ∑ v ∈ S_fin, Real.log (absFin v) + ∑ v ∈ S_arch, Real.log (absArch v) = 0 := by
    rw [← Real.log_prod (fun v hv => (hpos_fin v hv).ne'),
      ← Real.log_prod (fun v hv => (hpos_arch v hv).ne'),
      ← Real.log_mul (Finset.prod_pos hpos_fin).ne' (Finset.prod_pos hpos_arch).ne',
      hprod, Real.log_one]
  exact P.principalDivisor_pair_eq_zero_of_log_sum_zero prinD target S_fin S_arch
    absFin absArch hfin harch hlog_sum
/-- Principal-divisor invariance for a scalar/vertical principal divisor `div̂(a)` paired against
any arithmetic divisor `D̂` of generic degree `deg(D)` via the product formula. -/
theorem principalScalar_pair_eq_zero {V_fin V_arch : Type*}
    (P : ArakelovPairing D G) (prinD target : ArithmeticDivisor D G)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch)
    (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hfin : P.finPair prinD.finDiv target.finDiv =
      P.genDeg target.finDiv * ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen target.archGreen =
      P.genDeg target.finDiv * ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : ∑ v ∈ S_fin, Real.log (absFin v) + ∑ v ∈ S_arch, Real.log (absArch v) = 0) :
    P.pair prinD target = 0 := by
  rw [pair, hfin, harch, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  linear_combination -P.genDeg target.finDiv * hprod
end ArakelovPairing

/-! #### Artin–Whaples Product Formula over `ℚ` -/
/-- Exact `p`-adic valuation `v_p(q) = v_p(|num q|) - v_p(den q)` of a rational number `q`. -/
@[expose] def ratPadicVal (q : ℚ) (p : ℕ) : ℤ :=
  (q.num.natAbs.factorization p : ℤ) - (q.den.factorization p : ℤ)
/-- Normalized `p`-adic absolute value `|q|_p = p^{-v_p(q)}`. -/
@[expose] def ratPadicAbs (q : ℚ) (p : ℕ) : ℝ := (p : ℝ) ^ (-ratPadicVal q p)
private theorem real_log_nat_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.factorization.support ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ S, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
    have hnat : ∏ p ∈ S, p ^ (n.factorization p) = n := by
      rw [← Finset.prod_subset hS fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]]
      exact Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hnat
  have hne : ∀ p ∈ S, ((p : ℝ) ^ (n.factorization p)) ≠ 0 := fun p _ => by
    by_cases hp : n.factorization p = 0
    · simp [hp]
    · have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors
        (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hp)).pos
      positivity
  rw [← hprod, Real.log_prod hne]
  exact Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (n.factorization p)
/-- Artin–Whaples additive product formula over `ℚ`: `∑_{p ∈ S} log |q|_p + log |q|_∞ = 0`. -/
theorem rat_productFormula_log_sum_eq_zero {q : ℚ} (hq : q ≠ 0) {S : Finset ℕ}
    (hnum : q.num.natAbs.factorization.support ⊆ S)
    (hden : q.den.factorization.support ⊆ S) :
    (∑ p ∈ S, Real.log (ratPadicAbs q p)) + Real.log |(q : ℝ)| = 0 := by
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hq_abs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (a := (q.den : ℝ)) (Nat.cast_pos.mpr q.pos),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hlog_inf : Real.log |(q : ℝ)| =
      ∑ p ∈ S, (ratPadicVal q p : ℝ) * Real.log (p : ℝ) := by
    rw [hq_abs, Real.log_div (Nat.cast_ne_zero.mpr hnum_ne) (Nat.cast_ne_zero.mpr q.den_nz),
      real_log_nat_eq_sum_factorization hnum_ne hnum,
      real_log_nat_eq_sum_factorization q.den_nz hden, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [ratPadicVal, Int.cast_sub, Int.cast_natCast]; ring
  have hlog_fin : ∑ p ∈ S, Real.log (ratPadicAbs q p) =
      ∑ p ∈ S, -((ratPadicVal q p : ℝ) * Real.log (p : ℝ)) :=
    Finset.sum_congr rfl fun p _ => by rw [ratPadicAbs, Real.log_zpow, Int.cast_neg]; ring
  rw [hlog_fin, hlog_inf, Finset.sum_neg_distrib, neg_add_cancel]
/-- Multiplicative Artin–Whaples product formula over `ℚ`: `(∏_{p ∈ S} |q|_p) * |q|_∞ = 1`. -/
theorem rat_productFormula_prod_eq_one {q : ℚ} (hq : q ≠ 0) {S : Finset ℕ}
    (hSpos : ∀ p ∈ S, 0 < p) (hnum : q.num.natAbs.factorization.support ⊆ S)
    (hden : q.den.factorization.support ⊆ S) :
    (∏ p ∈ S, ratPadicAbs q p) * |(q : ℝ)| = 1 := by
  have hpos_p : ∀ p ∈ S, 0 < ratPadicAbs q p := fun p hp =>
    zpow_pos (Nat.cast_pos.mpr (hSpos p hp)) _
  have hpos_inf : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  rw [← Real.exp_log (mul_pos (Finset.prod_pos hpos_p) hpos_inf),
    Real.log_mul (Finset.prod_pos hpos_p).ne' hpos_inf.ne',
    Real.log_prod (fun p hp => (hpos_p p hp).ne'),
    rat_productFormula_log_sum_eq_zero hq hnum hden, Real.exp_zero]

/-! #### Bridge to Admissible Green Currents from `GreenCurrentHeight` -/
/-- Canonical archimedean Green component `(D_∞, c) ∈ (X →₀ ℤ) × ℝ`. -/
abbrev CanonicalArchDiv (X : Type*) := (X →₀ ℤ) × ℝ
/-- Symmetric biadditive archimedean pairing on `CanonicalArchDiv X` induced by an Arakelov Green
kernel `K`: `⟨(D₁, c₁), (D₂, c₂)⟩ = ⟨D₁, D₂⟩_K + c₁ deg(D₂) + c₂ deg(D₁)`. -/
@[expose] def ArakelovGreenKernel.canonicalArchPair {X : Type*} [MetricSpace X]
    (K : ArakelovGreenKernel X) : CanonicalArchDiv X →+ CanonicalArchDiv X →+ ℝ where
  toFun a :=
    { toFun := fun b =>
        K.divPairing a.1 b.1 + (divisorDegree a.1 : ℝ) * b.2 + (divisorDegree b.1 : ℝ) * a.2
      map_zero' := by simp
      map_add' := fun b₁ b₂ => by
        simp only [Prod.fst_add, Prod.snd_add, K.divPairing_add_right, divisorDegree_add,
          Int.cast_add]; ring }
  map_zero' := by ext b; simp
  map_add' a₁ a₂ := by
    ext b; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, Prod.fst_add,
      Prod.snd_add, K.divPairing_add_left, divisorDegree_add, Int.cast_add]; ring
theorem ArakelovGreenKernel.canonicalArchPair_symm {X : Type*} [MetricSpace X]
    (K : ArakelovGreenKernel X) (a b : CanonicalArchDiv X) :
    K.canonicalArchPair a b = K.canonicalArchPair b a := by
  simp only [ArakelovGreenKernel.canonicalArchPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    K.divPairing_comm a.1 b.1]; ring
/-- Compatibility with `GreenCurrentHeight.starPairing`: for any probability measure `μ` and
`μ`-admissible kernel `K`, `K.canonicalArchPair` coincides with `starPairing`. -/
theorem ArakelovGreenKernel.canonicalArchPair_eq_starPairing {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (K : ArakelovGreenKernel X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hK : IsAdmissibleKernel K μ) (a b : CanonicalArchDiv X) :
    K.canonicalArchPair a b =
      starPairing K μ
        (GreenCurrent.canonicalCurrent K μ a.1 a.2)
        (GreenCurrent.canonicalCurrent K μ b.1 b.2) := by
  rw [starPairing_eq_admissible hK _ _ (by simp)]
  simp only [ArakelovGreenKernel.canonicalArchPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    GreenCurrent.canonicalCurrent_divisor, GreenCurrent.canonicalCurrent_potential,
    GreenCurrent.canonicalCurrent_curvDensity, Pi.zero_apply, mul_zero, integral_zero, add_zero,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
/-- Construct an `ArakelovPairing` from a symmetric finite pairing and `ArakelovGreenKernel`. -/
@[expose] def ArakelovPairing.ofGreenKernel {D X : Type*} [AddCommGroup D] [MetricSpace X]
    (finPair : D →+ D →+ ℝ) (hfin : ∀ d₁ d₂, finPair d₁ d₂ = finPair d₂ d₁)
    (genDeg : D →+ ℝ) (K : ArakelovGreenKernel X) :
    ArakelovPairing D (CanonicalArchDiv X) where
  finPair := finPair; finPair_symm := hfin
  archPair := K.canonicalArchPair; archPair_symm := K.canonicalArchPair_symm; genDeg := genDeg
end ArithmeticDivisors

/-! ### 2. Zariski's Lemma and Vertical-Divisor Negative Semidefiniteness -/

section ZariskiLemma
/-- Dual intersection graph of a real matrix `A`: distinct `i ≠ j` with `A i j > 0, A j i > 0`. -/
@[expose] def fiberDualGraph {I : Type*} (A : Matrix I I ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ 0 < A i j ∧ 0 < A j i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
/-- Intersection form of a connected degenerate fiber `F = ∑_{i ∈ I} m_i C_i`. -/
structure DegenerateFiberForm (I : Type*) [Fintype I] [DecidableEq I] where
  /-- Reference/identity component `C_0` of the special fiber. -/
  baseComp : I
  /-- Positive multiplicities `m_i > 0` of the irreducible components in the full fiber `F`. -/
  mult : I → ℝ
  /-- Positivity of every component multiplicity. -/
  mult_pos : ∀ i, 0 < mult i
  /-- Symmetric component intersection matrix `A_{ij} = (C_i · C_j)`. -/
  mat : Matrix I I ℝ
  /-- Symmetry of the intersection matrix. -/
  mat_symm : ∀ i j, mat i j = mat j i
  /-- Nonnegativity of off-diagonal intersection multiplicities. -/
  offdiag_nonneg : ∀ i j, i ≠ j → 0 ≤ mat i j
  /-- Full-fiber vanishing `(C_i · F) = ∑_j A_{ij} m_j = 0`. -/
  fiber_null : ∀ i, ∑ j, mat i j * mult j = 0
  /-- Connectivity of the fiber's dual intersection graph. -/
  dualGraph_connected : (fiberDualGraph mat).Connected

namespace DegenerateFiberForm
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Bilinear intersection pairing `B(u, v) = uᵀ A v`. -/
@[expose] def bilinear (F : DegenerateFiberForm I) (u v : I → ℝ) : ℝ :=
  dotProduct u (F.mat.mulVec v)
/-- Quadratic self-intersection form `Q(v) = vᵀ A v`. -/
@[expose] def quadForm (F : DegenerateFiberForm I) (v : I → ℝ) : ℝ := F.bilinear v v
/-- Fiber-weighted total degree `∑_i m_i b_i` of an incidence vector `b : I → ℝ`. -/
@[expose] def fiberDeg (F : DegenerateFiberForm I) (b : I → ℝ) : ℝ := dotProduct F.mult b
theorem quadForm_eq_bilinear (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.quadForm v = F.bilinear v v := rfl
theorem bilinear_eq_sum (F : DegenerateFiberForm I) (u v : I → ℝ) :
    F.bilinear u v = ∑ i, ∑ j, u i * F.mat i j * v j := by
  simp only [bilinear, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem bilinear_symm (F : DegenerateFiberForm I) (u v : I → ℝ) :
    F.bilinear u v = F.bilinear v u := by
  rw [F.bilinear_eq_sum, F.bilinear_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [F.mat_symm i j]; ring
@[simp] theorem mulVec_mult (F : DegenerateFiberForm I) : F.mat.mulVec F.mult = 0 := by
  funext i; exact F.fiber_null i
@[simp] theorem bilinear_mult_right (F : DegenerateFiberForm I) (u : I → ℝ) :
    F.bilinear u F.mult = 0 := by simp [bilinear]
@[simp] theorem bilinear_mult_left (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.bilinear F.mult v = 0 := by rw [F.bilinear_symm, F.bilinear_mult_right]
@[simp] theorem bilinear_zero_left (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.bilinear 0 v = 0 := by simp [bilinear]
@[simp] theorem bilinear_zero_right (F : DegenerateFiberForm I) (u : I → ℝ) :
    F.bilinear u 0 = 0 := by simp [bilinear]
theorem bilinear_add_left (F : DegenerateFiberForm I) (u₁ u₂ v : I → ℝ) :
    F.bilinear (u₁ + u₂) v = F.bilinear u₁ v + F.bilinear u₂ v := by simp [bilinear, add_dotProduct]
theorem bilinear_add_right (F : DegenerateFiberForm I) (u v₁ v₂ : I → ℝ) :
    F.bilinear u (v₁ + v₂) = F.bilinear u v₁ + F.bilinear u v₂ := by
  simp [bilinear, Matrix.mulVec_add, dotProduct_add]
theorem bilinear_neg_left (F : DegenerateFiberForm I) (u v : I → ℝ) :
    F.bilinear (-u) v = -F.bilinear u v := by simp [bilinear]
theorem bilinear_neg_right (F : DegenerateFiberForm I) (u v : I → ℝ) :
    F.bilinear u (-v) = -F.bilinear u v := by simp [bilinear, Matrix.mulVec_neg]
theorem bilinear_smul_left (F : DegenerateFiberForm I) (c : ℝ) (u v : I → ℝ) :
    F.bilinear (c • u) v = c * F.bilinear u v := by simp [bilinear, smul_dotProduct]
theorem bilinear_smul_right (F : DegenerateFiberForm I) (c : ℝ) (u v : I → ℝ) :
    F.bilinear u (c • v) = c * F.bilinear u v := by
  simp [bilinear, Matrix.mulVec_smul, dotProduct_smul]
theorem fiberDeg_mulVec (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.fiberDeg (F.mat.mulVec v) = 0 := F.bilinear_mult_left v
theorem fiberDeg_zero (F : DegenerateFiberForm I) : F.fiberDeg 0 = 0 := by simp [fiberDeg]
theorem fiberDeg_add (F : DegenerateFiberForm I) (b₁ b₂ : I → ℝ) :
    F.fiberDeg (b₁ + b₂) = F.fiberDeg b₁ + F.fiberDeg b₂ := by simp [fiberDeg, dotProduct_add]
theorem fiberDeg_neg (F : DegenerateFiberForm I) (b : I → ℝ) :
    F.fiberDeg (-b) = -F.fiberDeg b := by simp [fiberDeg]
theorem fiberDeg_smul (F : DegenerateFiberForm I) (c : ℝ) (b : I → ℝ) :
    F.fiberDeg (c • b) = c * F.fiberDeg b := by simp [fiberDeg, dotProduct_smul]
/-- **Zariski's exact weighted difference-of-squares identity**:
`vᵀ A v = -(1/2) ∑_{i, j} m_i m_j A_{ij} (v_i / m_i - v_j / m_j)²`. -/
theorem zariski_quadForm_eq (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.quadForm v = -(1 / 2 : ℝ) *
      ∑ i, ∑ j, F.mult i * F.mult j * F.mat i j * (v i / F.mult i - v j / F.mult j) ^ 2 := by
  have hexpand : ∀ i j : I,
      F.mult i * F.mult j * F.mat i j * (v i / F.mult i - v j / F.mult j) ^ 2 =
        (v i ^ 2 / F.mult i) * (F.mat i j * F.mult j) +
        (v j ^ 2 / F.mult j) * (F.mat j i * F.mult i) - 2 * (v i * F.mat i j * v j) := fun i j => by
    rw [F.mat_symm j i]; field_simp [(F.mult_pos i).ne', (F.mult_pos j).ne']; ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, (v i ^ 2 / F.mult i) * (F.mat i j * F.mult j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, F.fiber_null i, mul_zero]
  have h2 : ∑ i, ∑ j, (v j ^ 2 / F.mult j) * (F.mat j i * F.mult i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, F.fiber_null j, mul_zero]
  have h3 : ∑ i, ∑ j, 2 * (v i * F.mat i j * v j) = 2 * F.quadForm v := by
    rw [quadForm, F.bilinear_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [h1, h2, h3]; ring
private theorem zariski_term_nonneg (F : DegenerateFiberForm I) (v : I → ℝ) (i j : I) :
    0 ≤ F.mult i * F.mult j * F.mat i j * (v i / F.mult i - v j / F.mult j) ^ 2 := by
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (mul_nonneg (mul_nonneg (F.mult_pos i).le (F.mult_pos j).le)
      (F.offdiag_nonneg i j hij)) (sq_nonneg _)
/-- **Zariski's lemma (negative semidefiniteness)**: `vᵀ A v ≤ 0` for every vertical divisor `v`. -/
theorem zariski_quadForm_nonpos (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.quadForm v ≤ 0 := by
  rw [F.zariski_quadForm_eq]
  have hsum : 0 ≤ ∑ i, ∑ j,
      F.mult i * F.mult j * F.mat i j * (v i / F.mult i - v j / F.mult j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => F.zariski_term_nonneg v i j
  linarith
private theorem walk_ratio_eq {F : DegenerateFiberForm I} {v : I → ℝ}
    (hadj : ∀ i j, (fiberDualGraph F.mat).Adj i j → v i / F.mult i = v j / F.mult j) :
    ∀ {a b : I}, (fiberDualGraph F.mat).Walk a b → v a / F.mult a = v b / F.mult b
  | _, _, .nil => rfl
  | _, _, .cons h p => (hadj _ _ h).trans (walk_ratio_eq hadj p)
/-- **Zariski's lemma (exact kernel characterization)**: `vᵀ A v = 0` iff `v = c • m`. -/
theorem zariski_quadForm_eq_zero_iff (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.quadForm v = 0 ↔ ∃ c : ℝ, v = c • F.mult := by
  constructor
  · intro hv
    rw [F.zariski_quadForm_eq] at hv
    have hsum : ∑ i, ∑ j,
        F.mult i * F.mult j * F.mat i j * (v i / F.mult i - v j / F.mult j) ^ 2 = 0 := by linarith
    have hzero : ∀ i j : I,
        F.mult i * F.mult j * F.mat i j * (v i / F.mult i - v j / F.mult j) ^ 2 = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => F.zariski_term_nonneg v i j).mp hsum
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => F.zariski_term_nonneg v i k).mp
        (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hadj : ∀ i j : I, (fiberDualGraph F.mat).Adj i j → v i / F.mult i = v j / F.mult j := by
      intro i j hij
      have hpos : 0 < F.mult i * F.mult j * F.mat i j :=
        mul_pos (mul_pos (F.mult_pos i) (F.mult_pos j)) hij.2.1
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i j)).resolve_left hpos.ne'))
    refine ⟨v F.baseComp / F.mult F.baseComp, ?_⟩
    funext i
    have hratio : v F.baseComp / F.mult F.baseComp = v i / F.mult i :=
      (F.dualGraph_connected F.baseComp i).elim fun p => walk_ratio_eq hadj p
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hratio, div_mul_cancel₀ _ (F.mult_pos i).ne']
  · rintro ⟨c, rfl⟩; rw [quadForm, F.bilinear_smul_left, F.bilinear_mult_left, mul_zero]
/-- Exact linear-algebraic kernel characterization: `A v = 0 ↔ ∃ c, v = c • m`. -/
theorem zariski_mulVec_eq_zero_iff (F : DegenerateFiberForm I) (v : I → ℝ) :
    F.mat.mulVec v = 0 ↔ ∃ c : ℝ, v = c • F.mult :=
  ⟨fun hv => (F.zariski_quadForm_eq_zero_iff v).mp (by simp [quadForm, bilinear, hv]),
   fun ⟨c, hc⟩ => by rw [hc, Matrix.mulVec_smul, F.mulVec_mult, smul_zero]⟩
/-- Strict negative definiteness away from scalar multiples of the full fiber `F`. -/
theorem zariski_quadForm_neg_of_not_mem_span (F : DegenerateFiberForm I) {v : I → ℝ}
    (hv : ∀ c : ℝ, v ≠ c • F.mult) : F.quadForm v < 0 :=
  lt_of_le_of_ne (F.zariski_quadForm_nonpos v) fun h0 => by
    rcases (F.zariski_quadForm_eq_zero_iff v).mp h0 with ⟨c, hc⟩; exact hv c hc
/-- Strict negative definiteness on the hyperplane `{v | v C_0 = 0}` normalized at `baseComp`. -/
theorem zariski_quadForm_neg_of_baseComp_zero (F : DegenerateFiberForm I) {v : I → ℝ}
    (h0 : v F.baseComp = 0) (hne : v ≠ 0) : F.quadForm v < 0 :=
  F.zariski_quadForm_neg_of_not_mem_span fun c hc => by
    have hcm : c * F.mult F.baseComp = 0 := by
      simpa [hc, Pi.smul_apply, smul_eq_mul] using h0.symm
    exact hne (by simp [hc, (mul_eq_zero.mp hcm).resolve_right (F.mult_pos F.baseComp).ne'])
/-- Strict negative definiteness on the fiber-orthogonal hyperplane `{v | ∑ m_i v_i = 0}`. -/
theorem zariski_quadForm_neg_of_fiberDeg_zero (F : DegenerateFiberForm I) {v : I → ℝ}
    (hdeg : F.fiberDeg v = 0) (hne : v ≠ 0) : F.quadForm v < 0 :=
  F.zariski_quadForm_neg_of_not_mem_span fun c hc => by
    have hsum_pos : 0 < ∑ i : I, F.mult i * F.mult i :=
      Finset.sum_pos (fun i _ => mul_pos (F.mult_pos i) (F.mult_pos i))
        ⟨F.baseComp, Finset.mem_univ _⟩
    have hc_mul : c * ∑ i : I, F.mult i * F.mult i = 0 := by
      simpa [fiberDeg, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm] using
        (hc ▸ hdeg : F.fiberDeg (c • F.mult) = 0)
    exact hne (by simp [hc, (mul_eq_zero.mp hc_mul).resolve_right hsum_pos.ne'])
/-- Linear map `b ↦ ∑_i m_i b_i` computing the fiber-weighted degree. -/
@[expose] def fiberDegLin (F : DegenerateFiberForm I) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun := F.fiberDeg; map_add' := F.fiberDeg_add; map_smul' c b := by simp [F.fiberDeg_smul]
/-- **Rank–nullity image characterization**: `range (A.mulVecLin) = {b | ∑_i m_i b_i = 0}`. -/
theorem range_mulVecLin_eq_ker_fiberDegLin (F : DegenerateFiberForm I) :
    LinearMap.range F.mat.mulVecLin = LinearMap.ker F.fiberDegLin := by
  have hle : LinearMap.range F.mat.mulVecLin ≤ LinearMap.ker F.fiberDegLin := by
    rintro _ ⟨v, rfl⟩; exact F.fiberDeg_mulVec v
  have hmult_ne : F.mult ≠ 0 := fun h => (F.mult_pos F.baseComp).ne' (congrFun h F.baseComp)
  have hker : LinearMap.ker F.mat.mulVecLin = Submodule.span ℝ {F.mult} := by
    ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton,
      F.zariski_mulVec_eq_zero_iff]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker F.mat.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hmult_ne]
  have hsurj : Function.Surjective F.fiberDegLin := fun r =>
    ⟨(r / F.mult F.baseComp) • Pi.single F.baseComp (1 : ℝ), by
      simp only [fiberDegLin, LinearMap.coe_mk, AddHom.coe_mk, fiberDeg, dotProduct, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; field_simp [(F.mult_pos F.baseComp).ne']⟩
  have hdim_range_deg : Module.finrank ℝ (LinearMap.range F.fiberDegLin) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker F.mat.mulVecLin
  have hrn2 := LinearMap.finrank_range_add_finrank_ker F.fiberDegLin
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
/-- **Existence and uniqueness of normalized orthogonal vertical correction**: for `fiberDeg b = 0`,
there is a unique `v : I → ℝ` with `A v = -b` and `v C_0 = 0`. -/
theorem existsUnique_verticalCorrection (F : DegenerateFiberForm I) {b : I → ℝ}
    (hdeg : F.fiberDeg b = 0) : ∃! v : I → ℝ, F.mat.mulVec v = -b ∧ v F.baseComp = 0 := by
  have hmem : -b ∈ LinearMap.range F.mat.mulVecLin := by
    rw [F.range_mulVecLin_eq_ker_fiberDegLin]; change F.fiberDeg (-b) = 0
    rw [F.fiberDeg_neg, hdeg, neg_zero]
  rcases hmem with ⟨u, hu⟩
  let c : ℝ := u F.baseComp / F.mult F.baseComp
  refine ⟨u - c • F.mult, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, F.mulVec_mult, smul_zero, sub_zero]; exact hu
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c,
      div_mul_cancel₀ _ (F.mult_pos F.baseComp).ne', sub_self]
  · rintro w ⟨hw, hw0⟩
    have hdiff : F.mat.mulVec (w - (u - c • F.mult)) = 0 := by
      rw [Matrix.mulVec_sub, hw, Matrix.mulVec_sub, Matrix.mulVec_smul, F.mulVec_mult,
        smul_zero, sub_zero]; exact sub_eq_zero.mpr hu.symm
    rcases (F.zariski_mulVec_eq_zero_iff _).mp hdiff with ⟨t, ht⟩
    have ht0 : t * F.mult F.baseComp = 0 := by
      have hbc := congrFun ht F.baseComp
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw0, c,
        div_mul_cancel₀ _ (F.mult_pos F.baseComp).ne', sub_self] at hbc; exact hbc.symm
    exact sub_eq_zero.mp (by simpa [(mul_eq_zero.mp ht0).resolve_right (F.mult_pos _).ne'] using ht)
/-- Canonical `baseComp`-normalized orthogonal vertical correction `Φ_F(b)`. -/
@[expose] def verticalCorrection (F : DegenerateFiberForm I) (b : I → ℝ) : I → ℝ := by
  classical
  exact if h : F.fiberDeg b = 0 then (F.existsUnique_verticalCorrection h).choose else 0
theorem mulVec_verticalCorrection (F : DegenerateFiberForm I) {b : I → ℝ}
    (hdeg : F.fiberDeg b = 0) : F.mat.mulVec (F.verticalCorrection b) = -b := by
  classical
  simpa [verticalCorrection, hdeg] using (F.existsUnique_verticalCorrection hdeg).choose_spec.1.1
theorem verticalCorrection_baseComp (F : DegenerateFiberForm I) (b : I → ℝ) :
    F.verticalCorrection b F.baseComp = 0 := by
  classical
  by_cases hdeg : F.fiberDeg b = 0
  · simpa [verticalCorrection, hdeg] using (F.existsUnique_verticalCorrection hdeg).choose_spec.1.2
  · simp [verticalCorrection, hdeg]
theorem verticalCorrection_eq_of_spec (F : DegenerateFiberForm I) {b v : I → ℝ}
    (hdeg : F.fiberDeg b = 0) (hmul : F.mat.mulVec v = -b) (hbc : v F.baseComp = 0) :
    F.verticalCorrection b = v := by
  classical
  simpa [verticalCorrection, hdeg] using
    ((F.existsUnique_verticalCorrection hdeg).choose_spec.2 v ⟨hmul, hbc⟩).symm
@[simp] theorem verticalCorrection_zero (F : DegenerateFiberForm I) :
    F.verticalCorrection 0 = 0 := F.verticalCorrection_eq_of_spec F.fiberDeg_zero (by simp) rfl
theorem verticalCorrection_add (F : DegenerateFiberForm I) {b₁ b₂ : I → ℝ}
    (h₁ : F.fiberDeg b₁ = 0) (h₂ : F.fiberDeg b₂ = 0) :
    F.verticalCorrection (b₁ + b₂) = F.verticalCorrection b₁ + F.verticalCorrection b₂ :=
  F.verticalCorrection_eq_of_spec (by rw [F.fiberDeg_add, h₁, h₂, add_zero])
    (by rw [Matrix.mulVec_add, F.mulVec_verticalCorrection h₁, F.mulVec_verticalCorrection h₂,
      neg_add]) (by simp [F.verticalCorrection_baseComp])
theorem verticalCorrection_neg (F : DegenerateFiberForm I) {b : I → ℝ} (h : F.fiberDeg b = 0) :
    F.verticalCorrection (-b) = -F.verticalCorrection b :=
  F.verticalCorrection_eq_of_spec (by rw [F.fiberDeg_neg, h, neg_zero])
    (by rw [Matrix.mulVec_neg, F.mulVec_verticalCorrection h])
    (by simp [F.verticalCorrection_baseComp])
theorem verticalCorrection_smul (F : DegenerateFiberForm I) (c : ℝ) {b : I → ℝ}
    (h : F.fiberDeg b = 0) : F.verticalCorrection (c • b) = c • F.verticalCorrection b :=
  F.verticalCorrection_eq_of_spec (by rw [F.fiberDeg_smul, h, mul_zero])
    (by rw [Matrix.mulVec_smul, F.mulVec_verticalCorrection h, smul_neg])
    (by simp [F.verticalCorrection_baseComp])
theorem bilinear_eq_of_mulVec_eq (F : DegenerateFiberForm I) {v₁ v₂ : I → ℝ}
    (h : F.mat.mulVec v₁ = F.mat.mulVec v₂) (w : I → ℝ) : F.bilinear v₁ w = F.bilinear v₂ w := by
  rw [F.bilinear_symm v₁ w, F.bilinear_symm v₂ w, bilinear, bilinear, h]
theorem quadForm_verticalCorrection_nonpos (F : DegenerateFiberForm I) (b : I → ℝ) :
    F.quadForm (F.verticalCorrection b) ≤ 0 := F.zariski_quadForm_nonpos _
theorem quadForm_verticalCorrection_neg_of_ne_zero (F : DegenerateFiberForm I) {b : I → ℝ}
    (hdeg : F.fiberDeg b = 0) (hne : b ≠ 0) : F.quadForm (F.verticalCorrection b) < 0 :=
  F.zariski_quadForm_neg_of_baseComp_zero (F.verticalCorrection_baseComp b) fun hv0 => by
    have hmul := F.mulVec_verticalCorrection hdeg
    rw [hv0, Matrix.mulVec_zero] at hmul; exact hne (neg_eq_zero.mp hmul.symm)
end DegenerateFiberForm

end ZariskiLemma

/-! ### 3. Faltings–Hriljac Height Comparison and Néron–Tate Canonical Height -/

section FaltingsHriljac
/-- Arithmetic surface with base Arakelov pairing and weighted degenerate bad fibers. -/
structure FiberedArakelovSurface (D G S : Type*) [AddCommGroup D] [AddCommGroup G] [Fintype S] where
  /-- Base Arakelov pairing on horizontal arithmetic divisors. -/
  pairing : ArakelovPairing D G
  /-- Positive place weight `w_s = log N(p_s) > 0` at each bad place `s ∈ S`. -/
  placeWeight : S → ℝ
  /-- Positivity of every bad-place weight. -/
  placeWeight_pos : ∀ s, 0 < placeWeight s
  /-- Irreducible component index type for the fiber over `s`. -/
  Comp : S → Type
  /-- Finiteness of each special fiber's component set. -/
  compFintype : ∀ s, Fintype (Comp s)
  /-- Decidable equality on each special fiber's component set. -/
  compDecEq : ∀ s, DecidableEq (Comp s)
  /-- Degenerate fiber intersection form at each bad place `s`. -/
  fiber : ∀ s, @DegenerateFiberForm (Comp s) (compFintype s) (compDecEq s)
  /-- Local intersection multiplicity `D ↦ (D · C_{s,i})` with special fiber components. -/
  incidence : ∀ s, D →+ (Comp s → ℝ)
  /-- Fiber-degree compatibility: `∑_i m_{s,i} (D · C_{s,i}) = deg(D_η)`. -/
  fiberDeg_incidence : ∀ s d,
    @DegenerateFiberForm.fiberDeg (Comp s) (compFintype s) (compDecEq s) (fiber s)
      (incidence s d) = pairing.genDeg d
attribute [instance] FiberedArakelovSurface.compFintype FiberedArakelovSurface.compDecEq
/-- Full arithmetic divisor `D̂ + V` on a fibered arithmetic surface `X`. -/
@[ext]
structure FiberedDivisor {D G S : Type*} [AddCommGroup D] [AddCommGroup G] [Fintype S]
    (X : FiberedArakelovSurface D G S) where
  /-- Horizontal arithmetic divisor component `D̂`. -/
  horiz : ArithmeticDivisor D G
  /-- Vertical divisor coefficients over each bad place `s ∈ S`. -/
  vert : ∀ s : S, X.Comp s → ℝ

namespace FiberedDivisor
variable {D G S : Type*} [AddCommGroup D] [AddCommGroup G] [Fintype S]
variable {X : FiberedArakelovSurface D G S}
instance : Zero (FiberedDivisor X) := ⟨⟨0, fun _ => 0⟩⟩
instance : Add (FiberedDivisor X) :=
  ⟨fun x y => ⟨x.horiz + y.horiz, fun s => x.vert s + y.vert s⟩⟩
instance : Neg (FiberedDivisor X) := ⟨fun x => ⟨-x.horiz, fun s => -x.vert s⟩⟩
instance : Sub (FiberedDivisor X) :=
  ⟨fun x y => ⟨x.horiz - y.horiz, fun s => x.vert s - y.vert s⟩⟩
instance : AddCommGroup (FiberedDivisor X) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := by ext : 1; exacts [add_assoc _ _ _, funext fun _ => add_assoc _ _ _]
  zero_add a := by ext : 1; exacts [zero_add _, funext fun _ => zero_add _]
  add_zero a := by ext : 1; exacts [add_zero _, funext fun _ => add_zero _]
  neg_add_cancel a := by ext : 1; exacts [neg_add_cancel _, funext fun _ => neg_add_cancel _]
  add_comm a b := by ext : 1; exacts [add_comm _ _, funext fun _ => add_comm _ _]
  sub_eq_add_neg a b := by ext : 1; exacts [sub_eq_add_neg _ _, funext fun _ => sub_eq_add_neg _ _]
/-- Projection `D̂ + V ↦ D̂` as an additive homomorphism. -/
@[expose] def horizHom : FiberedDivisor X →+ ArithmeticDivisor D G where
  toFun := horiz; map_zero' := rfl; map_add' _ _ := rfl
/-- Projection `D̂ + V ↦ V_s` at place `s` as an additive homomorphism. -/
@[expose] def vertHom (s : S) : FiberedDivisor X →+ (X.Comp s → ℝ) where
  toFun x := x.vert s; map_zero' := rfl; map_add' _ _ := rfl
@[simp] theorem zero_horiz : (0 : FiberedDivisor X).horiz = 0 := rfl
@[simp] theorem zero_vert (s : S) : (0 : FiberedDivisor X).vert s = 0 := rfl
@[simp] theorem add_horiz (x y : FiberedDivisor X) : (x + y).horiz = x.horiz + y.horiz := rfl
@[simp] theorem add_vert (x y : FiberedDivisor X) (s : S) :
    (x + y).vert s = x.vert s + y.vert s := rfl
@[simp] theorem neg_horiz (x : FiberedDivisor X) : (-x).horiz = -x.horiz := rfl
@[simp] theorem neg_vert (x : FiberedDivisor X) (s : S) : (-x).vert s = -x.vert s := rfl
@[simp] theorem sub_horiz (x y : FiberedDivisor X) : (x - y).horiz = x.horiz - y.horiz := rfl
@[simp] theorem sub_vert (x y : FiberedDivisor X) (s : S) :
    (x - y).vert s = x.vert s - y.vert s := rfl
@[simp] theorem zsmul_horiz (n : ℤ) (x : FiberedDivisor X) : (n • x).horiz = n • x.horiz :=
  map_zsmul (horizHom (X := X)) n x
@[simp] theorem zsmul_vert (n : ℤ) (x : FiberedDivisor X) (s : S) :
    (n • x).vert s = n • x.vert s := map_zsmul (vertHom (X := X) s) n x
/-- Embed a horizontal arithmetic divisor with zero vertical correction. -/
@[expose] def ofHoriz (x : ArithmeticDivisor D G) : FiberedDivisor X := ⟨x, fun _ => 0⟩
/-- Embed a purely vertical divisor supported in the bad fibers. -/
@[expose] def ofVert (v : ∀ s : S, X.Comp s → ℝ) : FiberedDivisor X := ⟨0, v⟩
@[simp] theorem ofHoriz_horiz (x : ArithmeticDivisor D G) : (ofHoriz (X := X) x).horiz = x := rfl
@[simp] theorem ofHoriz_vert (x : ArithmeticDivisor D G) (s : S) :
    (ofHoriz (X := X) x).vert s = 0 := rfl
@[simp] theorem ofVert_horiz (v : ∀ s : S, X.Comp s → ℝ) : (ofVert (X := X) v).horiz = 0 := rfl
@[simp] theorem ofVert_vert (v : ∀ s : S, X.Comp s → ℝ) (s : S) :
    (ofVert (X := X) v).vert s = v s := rfl
end FiberedDivisor

namespace FiberedArakelovSurface
variable {D G S : Type*} [AddCommGroup D] [AddCommGroup G] [Fintype S]
/-- Local weighted fiber intersection contribution `(D₁ · V₂,s) + (D₂ · V₁,s) + V₁,sᵀ A_s V₂,s`. -/
@[expose] def fiberTerm (X : FiberedArakelovSurface D G S) (s : S) (x y : FiberedDivisor X) : ℝ :=
  dotProduct (X.incidence s x.horiz.finDiv) (y.vert s) +
    dotProduct (X.incidence s y.horiz.finDiv) (x.vert s) +
    (X.fiber s).bilinear (x.vert s) (y.vert s)
/-- Full Arakelov intersection pairing on `FiberedDivisor X`:
`⟨D̂₁ + V₁, D̂₂ + V₂⟩_Ar = ⟨D̂₁, D̂₂⟩_Ar + ∑_s w_s [(D₁ · V₂,s) + (D₂ · V₁,s) + V₁,sᵀ A_s V₂,s]`. -/
@[expose] def fullPair (X : FiberedArakelovSurface D G S) (x y : FiberedDivisor X) : ℝ :=
  X.pairing.pair x.horiz y.horiz + ∑ s : S, X.placeWeight s * fiberTerm X s x y
theorem fullPair_comm (X : FiberedArakelovSurface D G S) (x y : FiberedDivisor X) :
    X.fullPair x y = X.fullPair y x := by
  unfold fullPair fiberTerm; rw [X.pairing.pair_comm x.horiz y.horiz]; congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [(X.fiber s).bilinear_symm]; ring
@[simp] theorem fullPair_ofHoriz (X : FiberedArakelovSurface D G S)
    (x y : ArithmeticDivisor D G) :
    X.fullPair (FiberedDivisor.ofHoriz x) (FiberedDivisor.ofHoriz y) = X.pairing.pair x y := by
  simp [fullPair, fiberTerm]
theorem fullPair_ofVert (X : FiberedArakelovSurface D G S) (v w : ∀ s : S, X.Comp s → ℝ) :
    X.fullPair (FiberedDivisor.ofVert v) (FiberedDivisor.ofVert w) =
      ∑ s : S, X.placeWeight s * (X.fiber s).bilinear (v s) (w s) := by simp [fullPair, fiberTerm]
theorem fullPair_add_left (X : FiberedArakelovSurface D G S) (x₁ x₂ y : FiberedDivisor X) :
    X.fullPair (x₁ + x₂) y = X.fullPair x₁ y + X.fullPair x₂ y := by
  unfold fullPair
  have hsum : ∑ s : S, X.placeWeight s * fiberTerm X s (x₁ + x₂) y =
      (∑ s : S, X.placeWeight s * fiberTerm X s x₁ y) +
        (∑ s : S, X.placeWeight s * fiberTerm X s x₂ y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      simp only [fiberTerm, FiberedDivisor.add_horiz, ArithmeticDivisor.add_finDiv,
        FiberedDivisor.add_vert, map_add, add_dotProduct, dotProduct_add,
        (X.fiber s).bilinear_add_left]; ring
  rw [hsum, FiberedDivisor.add_horiz, X.pairing.pair_add_left]; ring
theorem fullPair_add_right (X : FiberedArakelovSurface D G S) (x y₁ y₂ : FiberedDivisor X) :
    X.fullPair x (y₁ + y₂) = X.fullPair x y₁ + X.fullPair x y₂ := by
  rw [X.fullPair_comm, X.fullPair_add_left, X.fullPair_comm y₁ x, X.fullPair_comm y₂ x]
theorem fullPair_neg_left (X : FiberedArakelovSurface D G S) (x y : FiberedDivisor X) :
    X.fullPair (-x) y = -X.fullPair x y := by
  unfold fullPair
  have hsum : ∑ s : S, X.placeWeight s * fiberTerm X s (-x) y =
      -(∑ s : S, X.placeWeight s * fiberTerm X s x y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      simp only [fiberTerm, FiberedDivisor.neg_horiz, ArithmeticDivisor.neg_finDiv,
        FiberedDivisor.neg_vert, map_neg, neg_dotProduct, dotProduct_neg,
        (X.fiber s).bilinear_neg_left]; ring
  rw [hsum, FiberedDivisor.neg_horiz, X.pairing.pair_neg_left]; ring
theorem fullPair_sub_left (X : FiberedArakelovSurface D G S) (x₁ x₂ y : FiberedDivisor X) :
    X.fullPair (x₁ - x₂) y = X.fullPair x₁ y - X.fullPair x₂ y := by
  rw [sub_eq_add_neg, X.fullPair_add_left, X.fullPair_neg_left, sub_eq_add_neg]
theorem fullPair_sub_right (X : FiberedArakelovSurface D G S) (x y₁ y₂ : FiberedDivisor X) :
    X.fullPair x (y₁ - y₂) = X.fullPair x y₁ - X.fullPair x y₂ := by
  rw [X.fullPair_comm, X.fullPair_sub_left, X.fullPair_comm y₁ x, X.fullPair_comm y₂ x]
/-- Bilinear homomorphism packaging of `FiberedArakelovSurface.fullPair`. -/
@[expose] def fullPairBilin (X : FiberedArakelovSurface D G S) :
    FiberedDivisor X →+ FiberedDivisor X →+ ℝ where
  toFun x := { toFun := fun y => X.fullPair x y, map_zero' := by simp [fullPair, fiberTerm],
               map_add' := X.fullPair_add_right x }
  map_zero' := by ext y; simp [fullPair, fiberTerm]
  map_add' x₁ x₂ := by ext y; exact X.fullPair_add_left x₁ x₂ y
theorem fullPair_zsmul_left (X : FiberedArakelovSurface D G S) (n : ℤ)
    (x y : FiberedDivisor X) : X.fullPair (n • x) y = (n : ℝ) * X.fullPair x y := by
  simpa [fullPairBilin, zsmul_eq_mul] using congrArg (fun f => f y) (map_zsmul X.fullPairBilin n x)
theorem fullPair_zsmul_right (X : FiberedArakelovSurface D G S) (n : ℤ)
    (x y : FiberedDivisor X) : X.fullPair x (n • y) = (n : ℝ) * X.fullPair x y := by
  simpa [fullPairBilin, zsmul_eq_mul] using map_zsmul (X.fullPairBilin x) n y
/-- **Global vertical negative semidefiniteness**: `⟨V, V⟩_Ar ≤ 0` for every vertical divisor. -/
theorem fullPair_ofVert_self_nonpos (X : FiberedArakelovSurface D G S)
    (v : ∀ s : S, X.Comp s → ℝ) :
    X.fullPair (FiberedDivisor.ofVert v) (FiberedDivisor.ofVert v) ≤ 0 := by
  rw [X.fullPair_ofVert]
  exact Finset.sum_nonpos fun s _ =>
    mul_nonpos_of_nonneg_of_nonpos (X.placeWeight_pos s).le ((X.fiber s).zariski_quadForm_nonpos _)
/-- Exact kernel of the vertical Arakelov form: `⟨V, V⟩_Ar = 0 ↔ ∀ s, ∃ c, V_s = c • F_s`. -/
theorem fullPair_ofVert_self_eq_zero_iff (X : FiberedArakelovSurface D G S)
    (v : ∀ s : S, X.Comp s → ℝ) :
    X.fullPair (FiberedDivisor.ofVert v) (FiberedDivisor.ofVert v) = 0 ↔
      ∀ s : S, ∃ c : ℝ, v s = c • (X.fiber s).mult := by
  rw [X.fullPair_ofVert]; simp_rw [← DegenerateFiberForm.quadForm_eq_bilinear]
  have hnonpos : ∀ s ∈ (Finset.univ : Finset S),
      X.placeWeight s * (X.fiber s).quadForm (v s) ≤ 0 := fun s _ =>
    mul_nonpos_of_nonneg_of_nonpos (X.placeWeight_pos s).le ((X.fiber s).zariski_quadForm_nonpos _)
  constructor
  · intro h0 s
    have hs : X.placeWeight s * (X.fiber s).quadForm (v s) = 0 := by
      have hneg : ∑ t : S, -(X.placeWeight t * (X.fiber t).quadForm (v t)) = 0 := by
        rw [Finset.sum_neg_distrib, h0, neg_zero]
      exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
        neg_nonneg.mpr (hnonpos t ht)).mp hneg s (Finset.mem_univ s))
    exact ((X.fiber s).zariski_quadForm_eq_zero_iff (v s)).mp
      ((mul_eq_zero.mp hs).resolve_left (X.placeWeight_pos s).ne')
  · intro hall
    exact Finset.sum_eq_zero fun s _ => by
      rw [((X.fiber s).zariski_quadForm_eq_zero_iff (v s)).mpr (hall s), mul_zero]
/-- Canonical fiberwise-orthogonal Arakelov lift `Φ(D̂) = D̂ + ∑_s Φ_s(D)`. -/
@[expose] def orthoLift (X : FiberedArakelovSurface D G S)
    (x : ArithmeticDivisor D G) : FiberedDivisor X where
  horiz := x; vert s := (X.fiber s).verticalCorrection (X.incidence s x.finDiv)
/-- **Fiber orthogonality**: for degree-`0` `D̂`, `⟨Φ(D̂), V⟩_Ar = 0` for every vertical `V`. -/
theorem fullPair_orthoLift_ofVert (X : FiberedArakelovSurface D G S)
    {x : ArithmeticDivisor D G} (hdeg : X.pairing.genDeg x.finDiv = 0)
    (v : ∀ s : S, X.Comp s → ℝ) : X.fullPair (X.orthoLift x) (FiberedDivisor.ofVert v) = 0 := by
  simp only [fullPair, fiberTerm, orthoLift, FiberedDivisor.ofVert_horiz,
    FiberedDivisor.ofVert_vert, X.pairing.pair_zero_right, zero_add,
    ArithmeticDivisor.zero_finDiv, map_zero, zero_dotProduct, add_zero]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [(X.fiber s).bilinear_symm, DegenerateFiberForm.bilinear,
    (X.fiber s).mulVec_verticalCorrection (by rw [X.fiberDeg_incidence, hdeg]), dotProduct_neg,
    dotProduct_comm (v s), add_neg_cancel, mul_zero]
/-- **Faltings–Hriljac bilinear vertical-correction identity**:
`⟨Φ(D̂₁), Φ(D̂₂)⟩_Ar = ⟨D̂₁, D̂₂⟩_Ar - ∑_s w_s · B_s(Φ_s(D₁), Φ_s(D₂))`. -/
theorem fullPair_orthoLift_eq (X : FiberedArakelovSurface D G S)
    {x y : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0)
    (hy : X.pairing.genDeg y.finDiv = 0) :
    X.fullPair (X.orthoLift x) (X.orthoLift y) =
      X.pairing.pair x y - ∑ s : S, X.placeWeight s * (X.fiber s).bilinear
        ((X.fiber s).verticalCorrection (X.incidence s x.finDiv))
        ((X.fiber s).verticalCorrection (X.incidence s y.finDiv)) := by
  unfold fullPair orthoLift
  have hterm : ∀ s : S, fiberTerm X s (X.orthoLift x) (X.orthoLift y) =
      -(X.fiber s).bilinear ((X.fiber s).verticalCorrection (X.incidence s x.finDiv))
        ((X.fiber s).verticalCorrection (X.incidence s y.finDiv)) := fun s => by
    unfold fiberTerm orthoLift
    set cx := (X.fiber s).verticalCorrection (X.incidence s x.finDiv)
    set cy := (X.fiber s).verticalCorrection (X.incidence s y.finDiv)
    have h1 : dotProduct (X.incidence s x.finDiv) cy = -(X.fiber s).bilinear cx cy := by
      rw [(X.fiber s).bilinear_symm, DegenerateFiberForm.bilinear,
        (X.fiber s).mulVec_verticalCorrection (by rw [X.fiberDeg_incidence, hx]),
        dotProduct_neg, neg_neg, dotProduct_comm]
    have h2 : dotProduct (X.incidence s y.finDiv) cx = -(X.fiber s).bilinear cx cy := by
      rw [DegenerateFiberForm.bilinear,
        (X.fiber s).mulVec_verticalCorrection (by rw [X.fiberDeg_incidence, hy]),
        dotProduct_neg, neg_neg, dotProduct_comm]
    rw [h1, h2]; ring
  have hsum : ∑ s : S, X.placeWeight s * fiberTerm X s (X.orthoLift x) (X.orthoLift y) =
      -(∑ s : S, X.placeWeight s * (X.fiber s).bilinear
        ((X.fiber s).verticalCorrection (X.incidence s x.finDiv))
        ((X.fiber s).verticalCorrection (X.incidence s y.finDiv))) := by
    simp only [hterm, mul_neg, Finset.sum_neg_distrib]
  change X.pairing.pair x y +
      ∑ s : S, X.placeWeight s * fiberTerm X s (X.orthoLift x) (X.orthoLift y) = _
  rw [hsum, sub_eq_add_neg]
/-- **Arakelov–Faltings–Hriljac height functional** `h_FH(D̂) = -(1/2) ⟨Φ(D̂), Φ(D̂)⟩_Ar`. -/
@[expose] def faltingsHeight (X : FiberedArakelovSurface D G S)
    (x : ArithmeticDivisor D G) : ℝ :=
  -(1 / 2 : ℝ) * X.fullPair (X.orthoLift x) (X.orthoLift x)
/-- Exact negated self-intersection formula:
`-⟨Φ(D̂), Φ(D̂)⟩_Ar = -⟨D̂, D̂⟩_Ar + ∑_s w_s · Q_s(Φ_s(D))`. -/
theorem neg_fullPair_orthoLift_self_eq (X : FiberedArakelovSurface D G S)
    {x : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0) :
    -X.fullPair (X.orthoLift x) (X.orthoLift x) =
      -X.pairing.pair x x +
        ∑ s : S, X.placeWeight s *
          (X.fiber s).quadForm ((X.fiber s).verticalCorrection (X.incidence s x.finDiv)) := by
  rw [X.fullPair_orthoLift_eq hx hx]; simp_rw [← DegenerateFiberForm.quadForm_eq_bilinear]; ring
theorem neg_fullPair_orthoLift_self_le_uncorrected (X : FiberedArakelovSurface D G S)
    {x : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0) :
    -X.fullPair (X.orthoLift x) (X.orthoLift x) ≤ -X.pairing.pair x x := by
  rw [X.neg_fullPair_orthoLift_self_eq hx]
  have hsum : ∑ s : S, X.placeWeight s *
      (X.fiber s).quadForm ((X.fiber s).verticalCorrection (X.incidence s x.finDiv)) ≤ 0 :=
    Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (X.placeWeight_pos s).le
      ((X.fiber s).quadForm_verticalCorrection_nonpos _)
  linarith
theorem orthoLift_add (X : FiberedArakelovSurface D G S)
    {x y : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0)
    (hy : X.pairing.genDeg y.finDiv = 0) : X.orthoLift (x + y) = X.orthoLift x + X.orthoLift y := by
  ext : 1; · rfl
  · funext s; simp only [orthoLift, ArithmeticDivisor.add_finDiv, map_add]
    exact (X.fiber s).verticalCorrection_add (by rw [X.fiberDeg_incidence, hx])
      (by rw [X.fiberDeg_incidence, hy])
theorem orthoLift_neg (X : FiberedArakelovSurface D G S)
    {x : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0) :
    X.orthoLift (-x) = -X.orthoLift x := by
  ext : 1; · rfl
  · funext s; simp only [orthoLift, ArithmeticDivisor.neg_finDiv, map_neg]
    exact (X.fiber s).verticalCorrection_neg (by rw [X.fiberDeg_incidence, hx])
theorem orthoLift_sub (X : FiberedArakelovSurface D G S)
    {x y : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0)
    (hy : X.pairing.genDeg y.finDiv = 0) : X.orthoLift (x - y) = X.orthoLift x - X.orthoLift y := by
  rw [sub_eq_add_neg, X.orthoLift_add hx (by simp [hy]), X.orthoLift_neg hy, sub_eq_add_neg]
theorem orthoLift_zsmul (X : FiberedArakelovSurface D G S) (n : ℤ)
    {x : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0) :
    X.orthoLift (n • x) = n • X.orthoLift x := by
  ext : 1; · simp [orthoLift]
  · funext s
    change (X.fiber s).verticalCorrection (X.incidence s (n • x).finDiv) =
      (n • X.orthoLift x).vert s
    rw [ArithmeticDivisor.zsmul_finDiv, map_zsmul, FiberedDivisor.zsmul_vert]
    have hsm : n • X.incidence s x.finDiv = (n : ℝ) • X.incidence s x.finDiv := by
      funext j; simp [zsmul_eq_mul]
    rw [hsm, (X.fiber s).verticalCorrection_smul (n : ℝ) (by rw [X.fiberDeg_incidence, hx])]
    funext j; simp [orthoLift, zsmul_eq_mul]
/-- Exact quadraticity of the Faltings–Hriljac height on degree-`0` divisors. -/
theorem faltingsHeight_zsmul (X : FiberedArakelovSurface D G S) (n : ℤ)
    {x : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0) :
    X.faltingsHeight (n • x) = (n : ℝ) ^ 2 * X.faltingsHeight x := by
  rw [faltingsHeight, faltingsHeight, X.orthoLift_zsmul n hx,
    X.fullPair_zsmul_left, X.fullPair_zsmul_right]; ring
/-- Exact parallelogram law for the Faltings–Hriljac height on degree-`0` divisors. -/
theorem faltingsHeight_parallelogram (X : FiberedArakelovSurface D G S)
    {x y : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0)
    (hy : X.pairing.genDeg y.finDiv = 0) :
    X.faltingsHeight (x + y) + X.faltingsHeight (x - y) =
      2 * X.faltingsHeight x + 2 * X.faltingsHeight y := by
  simp only [faltingsHeight, X.orthoLift_add hx hy, X.orthoLift_sub hx hy,
    X.fullPair_add_left, X.fullPair_add_right, X.fullPair_sub_left, X.fullPair_sub_right,
    X.fullPair_comm (X.orthoLift y) (X.orthoLift x)]; ring
/-- Invariance of `faltingsHeight` under adding a principal/null arithmetic divisor `p`. -/
theorem faltingsHeight_add_principal (X : FiberedArakelovSurface D G S)
    {x p : ArithmeticDivisor D G} (hx : X.pairing.genDeg x.finDiv = 0)
    (hp : X.pairing.genDeg p.finDiv = 0)
    (hnull : ∀ y : ArithmeticDivisor D G, X.pairing.genDeg y.finDiv = 0 →
      X.fullPair (X.orthoLift p) (X.orthoLift y) = 0) :
    X.faltingsHeight (x + p) = X.faltingsHeight x := by
  rw [faltingsHeight, faltingsHeight, X.orthoLift_add hx hp, X.fullPair_add_left,
    X.fullPair_add_right, X.fullPair_add_right, X.fullPair_comm (X.orthoLift x) (X.orthoLift p),
    hnull x hx, hnull p hp]; ring
/-- **Faltings–Hriljac Tate-limit height comparison theorem**: for `m ≥ 2`, representatives
`rep k ~ m^k • D̂` modulo principal divisors, and any Weil height `hWeil` within `B` of
`faltingsHeight X`, `lim_{k → ∞} hWeil(rep k) / m^(2k) = -(1/2) ⟨Φ(D̂), Φ(D̂)⟩_Ar`, i.e.,
`2 ĥ_NT(D̂) = -⟨Φ(D̂), Φ(D̂)⟩_Ar`. -/
theorem faltings_hriljac_tate_limit (X : FiberedArakelovSurface D G S)
    (m : ℕ) (hm : 2 ≤ m) (x : ArithmeticDivisor D G) (hx : X.pairing.genDeg x.finDiv = 0)
    (rep : ℕ → ArithmeticDivisor D G) (hrep_deg : ∀ k, X.pairing.genDeg (rep k).finDiv = 0)
    (hrep_lin : ∀ k, ∀ y : ArithmeticDivisor D G, X.pairing.genDeg y.finDiv = 0 →
      X.fullPair (X.orthoLift (rep k - ((m ^ k : ℕ) : ℤ) • x)) (X.orthoLift y) = 0)
    (hWeil : ArithmeticDivisor D G → ℝ) (B : ℝ)
    (hbound : ∀ e : ArithmeticDivisor D G, X.pairing.genDeg e.finDiv = 0 →
      |hWeil e - X.faltingsHeight e| ≤ B) :
    Tendsto (fun k : ℕ => hWeil (rep k) / ((m : ℝ) ^ 2) ^ k) atTop
      (𝓝 (-(1 / 2 : ℝ) * X.fullPair (X.orthoLift x) (X.orthoLift x))) := by
  have hm_gt : (1 : ℝ) < (m : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hrep_fh : ∀ k : ℕ, X.faltingsHeight (rep k) =
      ((m : ℝ) ^ 2) ^ k * X.faltingsHeight x := fun k => by
    have hmul_deg : X.pairing.genDeg ((((m ^ k : ℕ) : ℤ) • x).finDiv) = 0 := by simp [hx]
    have hdiff_deg : X.pairing.genDeg (rep k - ((m ^ k : ℕ) : ℤ) • x).finDiv = 0 := by
      simp [hrep_deg k, hx]
    have hadd := X.faltingsHeight_add_principal hmul_deg hdiff_deg (hrep_lin k)
    rw [add_sub_cancel] at hadd
    rw [hadd, X.faltingsHeight_zsmul ((m ^ k : ℕ) : ℤ) hx]; push_cast
    rw [← pow_mul, mul_comm k 2, pow_mul]
  have hinv_tend : Tendsto (fun k : ℕ => B * (((m : ℝ) ^ 2)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hm_pos.le)
      (inv_lt_one_of_one_lt₀ hm_gt)).const_mul B
  refine tendsto_sub_nhds_zero_iff.mp
    (squeeze_zero_norm' (Eventually.of_forall fun k => ?_) hinv_tend)
  have hpow_pos : (0 : ℝ) < ((m : ℝ) ^ 2) ^ k := pow_pos hm_pos k
  rw [Real.norm_eq_abs]; change |hWeil (rep k) / ((m : ℝ) ^ 2) ^ k - X.faltingsHeight x| ≤ _
  rw [show hWeil (rep k) / ((m : ℝ) ^ 2) ^ k - X.faltingsHeight x =
      (hWeil (rep k) - X.faltingsHeight (rep k)) / ((m : ℝ) ^ 2) ^ k by
    rw [hrep_fh k]; field_simp [hpow_pos.ne'], abs_div, abs_of_pos hpow_pos, div_eq_mul_inv,
    ← inv_pow]
  exact mul_le_mul_of_nonneg_right (hbound (rep k) (hrep_deg k))
    (pow_nonneg (inv_nonneg.mpr hm_pos.le) k)
/-- Uniqueness corollary: any quadratic canonical height `hNT` boundedly close to
`faltingsHeight X` satisfies `2 * hNT D̂ = -⟨Φ(D̂), Φ(D̂)⟩_Ar` identically. -/
theorem two_mul_canonicalHeight_eq_neg_fullPair_orthoLift (X : FiberedArakelovSurface D G S)
    (hNT : ArithmeticDivisor D G → ℝ) (B : ℝ)
    (hquad : ∀ (k : ℕ) (x : ArithmeticDivisor D G), X.pairing.genDeg x.finDiv = 0 →
      hNT (((2 ^ k : ℕ) : ℤ) • x) = ((2 : ℝ) ^ 2) ^ k * hNT x)
    (hbound : ∀ e : ArithmeticDivisor D G, X.pairing.genDeg e.finDiv = 0 →
      |hNT e - X.faltingsHeight e| ≤ B)
    (x : ArithmeticDivisor D G) (hx : X.pairing.genDeg x.finDiv = 0) :
    2 * hNT x = -X.fullPair (X.orthoLift x) (X.orthoLift x) := by
  have htend := X.faltings_hriljac_tate_limit 2 le_rfl x hx
    (fun k => ((2 ^ k : ℕ) : ℤ) • x) (fun k => by simp [hx])
    (fun k y _ => by simp [orthoLift, fullPair, fiberTerm]) hNT B hbound
  have hconst : (fun k : ℕ => hNT (((2 ^ k : ℕ) : ℤ) • x) / (((2 : ℕ) : ℝ) ^ 2) ^ k) =
      fun _ => hNT x := funext fun k => by
    rw [hquad k x hx, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  rw [hconst] at htend; linarith [tendsto_nhds_unique tendsto_const_nhds htend]
end FiberedArakelovSurface

end FaltingsHriljac

/-! ### 4. Kodaira `I_n` and `I_0^*` Fibers, Closed Realizations, and Sharp Counterexamples -/

section ConcreteRealizations
/-- Unified intersection matrix of a Kodaira `I_n` (affine `Ã_{n-1}`) singular fiber (`n ≥ 2`). -/
@[expose] def kodairaInMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (-2 : ℝ) else 0) +
    (if j.val = (i.val + 1) % n then 1 else 0) +
    (if i.val = (j.val + 1) % n then 1 else 0)
theorem kodairaInMat_symm (n : ℕ) (i j : Fin n) : kodairaInMat n i j = kodairaInMat n j i := by
  simp only [kodairaInMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij; simp only [hij, hji, ↓reduceIte]; ring
theorem kodairaInMat_offdiag_nonneg (n : ℕ) {i j : Fin n} (h : i ≠ j) :
    0 ≤ kodairaInMat n i j := by
  simp only [kodairaInMat, Matrix.of_apply, h, ↓reduceIte, zero_add]; split_ifs <;> norm_num
private def finNext (n : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private def finPrev (n : ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split_ifs <;> omega⟩
private theorem finNext_val_iff (n : ℕ) (i j : Fin n) :
    j.val = (i.val + 1) % n ↔ j = finNext n i :=
  ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
private theorem finPrev_val_iff (n : ℕ) (i j : Fin n) :
    i.val = (j.val + 1) % n ↔ j = finPrev n i := by
  constructor
  · intro h; apply Fin.ext; simp only [finPrev]
    split_ifs with hi0
    · rw [hi0] at h
      have hge := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero h.symm)
      omega
    · have hlt : j.val + 1 < n := by
        by_contra hge; rw [show j.val + 1 = n by omega, Nat.mod_self] at h; exact hi0 h
      rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rintro rfl; simp only [finPrev]
    split_ifs with hi0
    · rw [hi0, Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt), Nat.mod_self]
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), Nat.mod_eq_of_lt i.isLt]
theorem kodairaInMat_row_sum (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, kodairaInMat n i j * (1 : ℝ) = 0 := by
  simp only [mul_one, kodairaInMat, Matrix.of_apply, Finset.sum_add_distrib]
  simp_rw [finPrev_val_iff n i, finNext_val_iff n i]; simp; norm_num
theorem kodairaIn_dualGraph_connected (n : ℕ) (hn : 2 ≤ n) :
    (fiberDualGraph (kodairaInMat n)).Connected := by
  have hstep : ∀ i : Fin n, (fiberDualGraph (kodairaInMat n)).Adj i (finNext n i) := fun i => by
    have hne : i ≠ finNext n i := fun h => by
      have hv : i.val = (i.val + 1) % n := congrArg Fin.val h
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; omega
    have hpos : 0 < kodairaInMat n i (finNext n i) := by
      have h1 : (finNext n i).val = (i.val + 1) % n := rfl
      simp only [kodairaInMat, Matrix.of_apply, hne, h1, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
    exact ⟨hne, hpos, by rw [kodairaInMat_symm]; exact hpos⟩
  have hreach0 : ∀ k : ℕ, (hk : k < n) →
      (fiberDualGraph (kodairaInMat n)).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have heq : finNext n ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      exact (ih (Nat.lt_of_succ_lt hk)).trans (heq ▸ (hstep ⟨k, Nat.lt_of_succ_lt hk⟩).reachable)
  exact @SimpleGraph.Connected.mk _ _ (fun a b => (hreach0 a.val a.isLt).symm.trans
    (hreach0 b.val b.isLt)) ⟨⟨0, by omega⟩⟩
/-- Kodaira `I_n` (affine `Ã_{n-1}`) degenerate fiber intersection form for every `n ≥ 2`. -/
@[expose] def kodairaInFiber (n : ℕ) (hn : 2 ≤ n) : DegenerateFiberForm (Fin n) where
  baseComp := ⟨0, by omega⟩; mult _ := 1; mult_pos _ := one_pos
  mat := kodairaInMat n; mat_symm := kodairaInMat_symm n
  offdiag_nonneg _ _ h := kodairaInMat_offdiag_nonneg n h
  fiber_null := kodairaInMat_row_sum n; dualGraph_connected := kodairaIn_dualGraph_connected n hn
/-- Piecewise-linear real Green profile `x ↦ (n - k) x / n` (`x ≤ k`) and `k (n - x) / n`
(`x > k`), vanishing at both `x = 0` and `x = n`. -/
@[expose] def kodairaProfile (n k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (k : ℝ) then ((n : ℝ) - (k : ℝ)) * x / (n : ℝ)
  else (k : ℝ) * ((n : ℝ) - x) / (n : ℝ)
/-- Closed discrete Green-function vertical correction on a Kodaira `I_n` fiber for `e_k - e_0`. -/
@[expose] def kodairaInCorrection (n : ℕ) (k j : Fin n) : ℝ :=
  kodairaProfile n k.val (j.val : ℝ)
private theorem kodairaProfile_laplacian {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {i : ℕ} (hi : i < n) :
    kodairaProfile n k (if i + 1 < n then (i + 1 : ℕ) else 0) +
      kodairaProfile n k (if i = 0 then (n - 1 : ℕ) else (i - 1 : ℕ)) -
      2 * kodairaProfile n k i =
      (if i = 0 then (1 : ℝ) else 0) - (if i = k then (1 : ℝ) else 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : ∀ m : ℕ, kodairaProfile n 0 (m : ℝ) = 0 := fun m => by
      unfold kodairaProfile; split_ifs with h
      · have hm : (m : ℝ) = 0 := le_antisymm (by simpa using h) (Nat.cast_nonneg m); simp [hm]
      · simp
    have h1 : kodairaProfile n 0 (if i + 1 < n then ((i + 1 : ℕ) : ℝ) else 0) = 0 := by
      by_cases hlt : i + 1 < n
      · simp only [hlt, ↓reduceIte]; exact h0 (i + 1)
      · simp only [hlt, ↓reduceIte]; simpa using h0 0
    have h2 : kodairaProfile n 0 (if i = 0 then ((n - 1 : ℕ) : ℝ) else ((i - 1 : ℕ) : ℝ)) = 0 := by
      split_ifs <;> exact h0 _
    rw [h1, h2, h0 i]; ring
  · have hnext : kodairaProfile n k (if i + 1 < n then (i + 1 : ℕ) else 0) =
        kodairaProfile n k ((i : ℝ) + 1) := by
      split_ifs with hlt
      · push_cast; rfl
      · have hreal : (i : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show i + 1 = n by omega)
        have hkn : ¬ ((n : ℝ) ≤ (k : ℝ)) := by exact_mod_cast not_le.mpr hk
        rw [hreal]; unfold kodairaProfile; simp [hkn]
    rw [hnext]
    by_cases hi0 : i = 0
    · subst hi0
      have h0k : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have h0ne : (0 : ℕ) ≠ k := Ne.symm hk0
      have hprev : kodairaProfile n k (n - 1 : ℕ) = (k : ℝ) / (n : ℝ) := by
        unfold kodairaProfile
        by_cases hkn : n - 1 ≤ k
        · have hle : ((n - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
          simp only [hle, ↓reduceIte]
          rw [show k = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          field_simp [hn_pos.ne']; ring
        · have hgt : ¬ (((n - 1 : ℕ) : ℝ) ≤ (k : ℝ)) := by exact_mod_cast hkn
          simp only [hgt, ↓reduceIte]
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          field_simp [hn_pos.ne']; ring
      simp only [↓reduceIte, h0ne, Nat.cast_zero, zero_add, hprev, sub_zero]
      unfold kodairaProfile; simp only [h1k, h0k, ↓reduceIte, mul_zero, zero_div, mul_one]
      field_simp [hn_pos.ne']; ring
    · simp only [hi0, ↓reduceIte, zero_sub, Nat.cast_sub (Nat.pos_of_ne_zero hi0), Nat.cast_one]
      unfold kodairaProfile
      by_cases hik : i = k
      · subst hik
        have h1 : ¬ ((i : ℝ) + 1 ≤ (i : ℝ)) := by linarith
        have h2 : (i : ℝ) - 1 ≤ (i : ℝ) := by linarith
        simp only [h1, h2, le_rfl, ↓reduceIte]; field_simp [hn_pos.ne']; ring
      · simp only [hik, ↓reduceIte, neg_zero]
        by_cases hilt : i < k
        · have h1 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show i + 1 ≤ k by omega)
          have h2 : (i : ℝ) - 1 ≤ (k : ℝ) := by linarith
          have h3 : (i : ℝ) ≤ (k : ℝ) := by linarith
          simp only [h1, h2, h3, ↓reduceIte]; field_simp [hn_pos.ne']; ring
        · have higt : k < i := by omega
          have h3 : ¬ ((i : ℝ) ≤ (k : ℝ)) := by exact_mod_cast not_le.mpr higt
          have h1 : ¬ ((i : ℝ) + 1 ≤ (k : ℝ)) := by
            have : (k : ℝ) < (i : ℝ) := by exact_mod_cast higt
            linarith
          by_cases h2 : i - 1 ≤ k
          · have h2r : (i : ℝ) - 1 ≤ (k : ℝ) := by
              have : ((i - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
              rwa [Nat.cast_sub (Nat.pos_of_ne_zero hi0), Nat.cast_one] at this
            simp only [h1, h2r, h3, ↓reduceIte]
            rw [show (i : ℝ) = (k : ℝ) + 1 by exact_mod_cast (show i = k + 1 by omega)]
            field_simp [hn_pos.ne']; ring
          · have h2r : ¬ ((i : ℝ) - 1 ≤ (k : ℝ)) := by
              have : ¬ (((i - 1 : ℕ) : ℝ) ≤ (k : ℝ)) := by exact_mod_cast h2
              rwa [Nat.cast_sub (Nat.pos_of_ne_zero hi0), Nat.cast_one] at this
            simp only [h1, h2r, h3, ↓reduceIte]; field_simp [hn_pos.ne']; ring
theorem kodairaInCorrection_mulVec (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    (kodairaInFiber n hn).mat.mulVec (kodairaInCorrection n k) =
      -(Pi.single k (1 : ℝ) - Pi.single ⟨0, by omega⟩ (1 : ℝ)) := by
  funext i; change (kodairaInMat n).mulVec (kodairaInCorrection n k) i = _
  have hmul : (kodairaInMat n).mulVec (kodairaInCorrection n k) i =
      kodairaInCorrection n k (finNext n i) + kodairaInCorrection n k (finPrev n i) -
        2 * kodairaInCorrection n k i := by
    simp only [Matrix.mulVec, dotProduct, kodairaInMat, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib]
    simp_rw [finPrev_val_iff n i, finNext_val_iff n i]; simp; ring
  have hnext_val : (finNext n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
    simp only [finNext]; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show i.val + 1 = n by omega, Nat.mod_self]
  rw [hmul]; simp only [kodairaInCorrection, hnext_val, finPrev]
  rw [show ((if i.val + 1 < n then i.val + 1 else 0 : ℕ) : ℝ) =
      if i.val + 1 < n then ((i.val + 1 : ℕ) : ℝ) else 0 by split_ifs <;> simp,
    show ((if i.val = 0 then n - 1 else i.val - 1 : ℕ) : ℝ) =
      if i.val = 0 then ((n - 1 : ℕ) : ℝ) else ((i.val - 1 : ℕ) : ℝ) by split_ifs <;> simp,
    kodairaProfile_laplacian hn k.isLt i.isLt]
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> ring
/-- Exact vertical correction and quadratic self-intersection `-k(n - k)/n` on `I_n` (`n ≥ 2`). -/
theorem kodairaIn_verticalCorrection_and_quadForm (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    let F := kodairaInFiber n hn; let b : Fin n → ℝ := Pi.single k 1 - Pi.single F.baseComp 1
    F.verticalCorrection b = kodairaInCorrection n k ∧
      F.quadForm (F.verticalCorrection b) = -((k.val : ℝ) * ((n : ℝ) - (k.val : ℝ)) / (n : ℝ)) := by
  dsimp only
  have hcorr : (kodairaInFiber n hn).verticalCorrection
      (Pi.single k 1 - Pi.single (kodairaInFiber n hn).baseComp 1) = kodairaInCorrection n k :=
    (kodairaInFiber n hn).verticalCorrection_eq_of_spec
      (by simp [DegenerateFiberForm.fiberDeg, kodairaInFiber, dotProduct])
      (kodairaInCorrection_mulVec n hn k)
      (by simp [kodairaInCorrection, kodairaProfile, kodairaInFiber])
  refine ⟨hcorr, ?_⟩
  rw [hcorr, DegenerateFiberForm.quadForm, DegenerateFiberForm.bilinear,
    kodairaInCorrection_mulVec n hn k, dotProduct_neg, dotProduct_sub]
  simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, kodairaInCorrection, kodairaProfile, le_rfl, Nat.cast_zero,
    Nat.cast_nonneg]; ring
/-- Realization 1 (closed `0`-binder): Kodaira `I_2` (`Ã_1`) fiber, kernel, correction `-1/2`. -/
theorem kodairaI2_zariski_and_correction :
    let F := kodairaInFiber 2 le_rfl; let b : Fin 2 → ℝ := Pi.single 1 1 - Pi.single 0 1
    F.mat 0 0 = -2 ∧ F.mat 0 1 = 2 ∧ (∀ v : Fin 2 → ℝ, F.quadForm v ≤ 0) ∧
      (∀ v : Fin 2 → ℝ, F.quadForm v = 0 ↔ ∃ c : ℝ, v = c • F.mult) ∧
      F.verticalCorrection b = ![0, 1 / 2] ∧
      F.quadForm (F.verticalCorrection b) = -(1 / 2 : ℝ) := by
  dsimp only; obtain ⟨hc, hq⟩ := kodairaIn_verticalCorrection_and_quadForm 2 le_rfl 1
  change (kodairaInFiber 2 le_rfl).verticalCorrection (Pi.single 1 1 - Pi.single 0 1) = _ at hc
  change (kodairaInFiber 2 le_rfl).quadForm
      ((kodairaInFiber 2 le_rfl).verticalCorrection (Pi.single 1 1 - Pi.single 0 1)) = _ at hq
  refine ⟨by norm_num [kodairaInFiber, kodairaInMat], by norm_num [kodairaInFiber, kodairaInMat],
    (kodairaInFiber 2 le_rfl).zariski_quadForm_nonpos,
    (kodairaInFiber 2 le_rfl).zariski_quadForm_eq_zero_iff, ?_, by rw [hq]; norm_num⟩
  rw [hc]; funext j; fin_cases j <;> norm_num [kodairaInCorrection, kodairaProfile]
/-- Realization 2 (closed `0`-binder): Kodaira `I_3` (`Ã_2`) fiber and correction `-2/3`. -/
theorem kodairaI3_zariski_and_correction :
    let F := kodairaInFiber 3 (by decide); let b : Fin 3 → ℝ := Pi.single 1 1 - Pi.single 0 1
    (∀ v : Fin 3 → ℝ, F.quadForm v ≤ 0) ∧
      (∀ v : Fin 3 → ℝ, F.quadForm v = 0 ↔ ∃ c : ℝ, v = c • F.mult) ∧
      F.verticalCorrection b = ![0, 2 / 3, 1 / 3] ∧
      F.quadForm (F.verticalCorrection b) = -(2 / 3 : ℝ) := by
  dsimp only; obtain ⟨hc, hq⟩ := kodairaIn_verticalCorrection_and_quadForm 3 (by decide) 1
  change (kodairaInFiber 3 (by decide)).verticalCorrection
      (Pi.single 1 1 - Pi.single 0 1) = _ at hc
  change (kodairaInFiber 3 (by decide)).quadForm
      ((kodairaInFiber 3 (by decide)).verticalCorrection (Pi.single 1 1 - Pi.single 0 1)) = _ at hq
  refine ⟨(kodairaInFiber 3 (by decide)).zariski_quadForm_nonpos,
    (kodairaInFiber 3 (by decide)).zariski_quadForm_eq_zero_iff, ?_, by rw [hq]; norm_num⟩
  rw [hc]; funext j; fin_cases j <;> norm_num [kodairaInCorrection, kodairaProfile]
/-- Realization 3 (closed `0`-binder): Kodaira `I_4` (`Ã_3`) fiber, corrections `-3/4` and `-1`. -/
theorem kodairaI4_zariski_and_correction :
    let F := kodairaInFiber 4 (by decide)
    let b₁ : Fin 4 → ℝ := Pi.single 1 1 - Pi.single 0 1
    let b₂ : Fin 4 → ℝ := Pi.single 2 1 - Pi.single 0 1
    (∀ v : Fin 4 → ℝ, F.quadForm v ≤ 0) ∧
      (∀ v : Fin 4 → ℝ, F.quadForm v = 0 ↔ ∃ c : ℝ, v = c • F.mult) ∧
      F.quadForm (F.verticalCorrection b₁) = -(3 / 4 : ℝ) ∧
      F.quadForm (F.verticalCorrection b₂) = -1 := by
  dsimp only
  obtain ⟨_, hq1⟩ := kodairaIn_verticalCorrection_and_quadForm 4 (by decide) 1
  obtain ⟨_, hq2⟩ := kodairaIn_verticalCorrection_and_quadForm 4 (by decide) 2
  change (kodairaInFiber 4 (by decide)).quadForm
      ((kodairaInFiber 4 (by decide)).verticalCorrection (Pi.single 1 1 - Pi.single 0 1)) = _ at hq1
  change (kodairaInFiber 4 (by decide)).quadForm
      ((kodairaInFiber 4 (by decide)).verticalCorrection (Pi.single 2 1 - Pi.single 0 1)) = _ at hq2
  exact ⟨(kodairaInFiber 4 (by decide)).zariski_quadForm_nonpos,
    (kodairaInFiber 4 (by decide)).zariski_quadForm_eq_zero_iff,
    by rw [hq1]; norm_num, by rw [hq2]; norm_num⟩
/-- Intersection matrix of a non-reduced Kodaira `I_0^*` (affine `D̃_4`) singular fiber. -/
@[expose] def kodairaI0StarMat : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => if i = j then -2 else if i = 0 ∨ j = 0 then 1 else 0
/-- Kodaira `I_0^*` (`D̃_4`) non-reduced singular fiber with multiplicities `(2, 1, 1, 1, 1)`. -/
@[expose] def kodairaI0StarFiber : DegenerateFiberForm (Fin 5) where
  baseComp := 0; mult := ![2, 1, 1, 1, 1]; mult_pos i := by fin_cases i <;> norm_num
  mat := kodairaI0StarMat
  mat_symm i j := by fin_cases i <;> fin_cases j <;> norm_num [kodairaI0StarMat]
  offdiag_nonneg i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl h) <;> norm_num [kodairaI0StarMat]
  fiber_null i := by fin_cases i <;> simp [Fin.sum_univ_five, kodairaI0StarMat]; norm_num
  dualGraph_connected := by
    have h0 : ∀ j : Fin 5, (fiberDualGraph kodairaI0StarMat).Reachable 0 j := fun j => by
      fin_cases j
      · exact SimpleGraph.Reachable.refl 0
      all_goals exact SimpleGraph.Adj.reachable ⟨by decide, by norm_num [kodairaI0StarMat],
        by norm_num [kodairaI0StarMat]⟩
    exact ⟨fun a b => (h0 a).symm.trans (h0 b)⟩
/-- Realization 4 (closed `0`-binder): Zariski's lemma on the non-reduced `I_0^*` (`D̃_4`) fiber
with non-uniform kernel `ℝ · (2, 1, 1, 1, 1)` and exact vertical correction `-1`. -/
theorem kodairaI0Star_zariski_and_correction :
    let F := kodairaI0StarFiber
    let b : Fin 5 → ℝ := Pi.single 2 1 - Pi.single 1 1
    (∀ v : Fin 5 → ℝ, F.quadForm v ≤ 0) ∧
      (∀ v : Fin 5 → ℝ, F.quadForm v = 0 ↔ ∃ c : ℝ, v = c • ![2, 1, 1, 1, 1]) ∧
      F.verticalCorrection b = ![0, -(1 / 2 : ℝ), 1 / 2, 0, 0] ∧
      F.quadForm (F.verticalCorrection b) = -1 := by
  dsimp only
  have hdeg : kodairaI0StarFiber.fiberDeg (Pi.single 2 1 - Pi.single 1 1) = 0 := by
    simp [DegenerateFiberForm.fiberDeg, kodairaI0StarFiber, dotProduct, Fin.sum_univ_five]
  have hmul : kodairaI0StarFiber.mat.mulVec ![0, -(1 / 2 : ℝ), 1 / 2, 0, 0] =
      -(Pi.single 2 (1 : ℝ) - Pi.single 1 (1 : ℝ)) := by
    funext i; fin_cases i <;>
      simp [kodairaI0StarFiber, kodairaI0StarMat, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have hcorr : kodairaI0StarFiber.verticalCorrection (Pi.single 2 1 - Pi.single 1 1) =
      ![0, -(1 / 2 : ℝ), 1 / 2, 0, 0] :=
    kodairaI0StarFiber.verticalCorrection_eq_of_spec hdeg hmul rfl
  refine ⟨kodairaI0StarFiber.zariski_quadForm_nonpos,
    kodairaI0StarFiber.zariski_quadForm_eq_zero_iff, hcorr, ?_⟩
  rw [hcorr, DegenerateFiberForm.quadForm, DegenerateFiberForm.bilinear, hmul]
  simp [dotProduct, Fin.sum_univ_five]; norm_num
/-- Concrete `I_2`-fibered arithmetic surface over `Spec ℤ` combining `fourthRootGreenKernel` from
`GreenCurrentHeight` with a bad `I_2` fiber over `p = 2`. -/
@[expose] def fourthRootI2Surface :
    FiberedArakelovSurface (ℤ × ℤ × ℤ) (CanonicalArchDiv FourthRoot) Unit where
  pairing := ArakelovPairing.ofGreenKernel
    { toFun := fun d₁ =>
        { toFun := fun d₂ =>
            ((d₁.1 : ℝ) * (d₂.1 : ℝ) + (d₁.2.1 : ℝ) * (d₂.2.1 : ℝ)) * Real.log 2 +
              (d₁.2.2 : ℝ) * (d₂.2.2 : ℝ) * Real.log 3
          map_zero' := by simp
          map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
      map_zero' := by ext b; simp
      map_add' := fun a b => by
        ext c; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
          Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
    (fun d₁ d₂ => by simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]; ring)
    { toFun := fun d => (d.1 : ℝ) + (d.2.1 : ℝ), map_zero' := by simp
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
    fourthRootGreenKernel
  placeWeight _ := Real.log 2; placeWeight_pos _ := Real.log_pos one_lt_two
  Comp _ := Fin 2; compFintype _ := inferInstance; compDecEq _ := inferInstance
  fiber _ := kodairaInFiber 2 le_rfl
  incidence _ :=
    { toFun := fun d => ![(d.1 : ℝ), (d.2.1 : ℝ)]
      map_zero' := by funext i; fin_cases i <;> simp
      map_add' := fun a b => by funext i; fin_cases i <;> simp }
  fiberDeg_incidence _ d := by
    simp [DegenerateFiberForm.fiberDeg, kodairaInFiber, dotProduct, Fin.sum_univ_two,
      ArakelovPairing.ofGreenKernel]
/-- Realization 5 (closed `0`-binder): end-to-end arithmetic surface evaluation combining the
Artin–Whaples product formula at `q = 2 / 3`, `fourthRootGreenKernel`, and the `I_2` correction. -/
theorem fourthRootI2Surface_productFormula_and_height_eval :
    let q : ℚ := 2 / 3
    let S : Finset ℕ := {2, 3}
    let D0 : ArithmeticDivisor (ℤ × ℤ × ℤ) (CanonicalArchDiv FourthRoot) :=
      ⟨(-1, 1, 0),
        (Finsupp.single (fourthRootEquiv 0) 1 - Finsupp.single (fourthRootEquiv 2) 1, 0)⟩
    let Pq : ArithmeticDivisor (ℤ × ℤ × ℤ) (CanonicalArchDiv FourthRoot) :=
      ⟨(1, 0, -1), (0, -Real.log |(q : ℝ)|)⟩
    let T1 : ArithmeticDivisor (ℤ × ℤ × ℤ) (CanonicalArchDiv FourthRoot) :=
      ⟨(1, 0, 1), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
    ((∑ p ∈ S, Real.log (ratPadicAbs q p)) + Real.log |(q : ℝ)| = 0) ∧
      fourthRootI2Surface.pairing.pair Pq T1 = 0 ∧
      fourthRootI2Surface.pairing.pair D0 D0 = (10 / 3 : ℝ) * Real.log 2 ∧
      -fourthRootI2Surface.fullPair (fourthRootI2Surface.orthoLift D0)
          (fourthRootI2Surface.orthoLift D0) = -(23 / 6 : ℝ) * Real.log 2 := by
  dsimp only
  set d0 : FourthRoot →₀ ℤ :=
    Finsupp.single (fourthRootEquiv 0) 1 - Finsupp.single (fourthRootEquiv 2) 1
  have hpf := rat_productFormula_log_sum_eq_zero (q := 2 / 3) (S := {2, 3}) (by norm_num)
    (by rw [show ((2 / 3 : ℚ)).num.natAbs = 2 by norm_num, Nat.Prime.factorization Nat.prime_two,
      Finsupp.support_single _ one_ne_zero]; simp)
    (by rw [show ((2 / 3 : ℚ)).den = 3 by norm_num, Nat.Prime.factorization Nat.prime_three,
      Finsupp.support_single _ one_ne_zero]; simp)
  have hlog23 : Real.log |(((2 / 3 : ℚ) : ℝ))| = Real.log 2 - Real.log 3 := by
    rw [show (((2 / 3 : ℚ) : ℝ)) = (2 : ℝ) / 3 by norm_num, abs_of_pos (by norm_num),
      Real.log_div two_pos.ne' three_pos.ne']
  have hpair_pq : fourthRootI2Surface.pairing.pair
      ⟨(1, 0, -1), (0, -Real.log |(((2 / 3 : ℚ) : ℝ))|)⟩
      ⟨(1, 0, 1), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩ = 0 := by
    simp only [ArakelovPairing.pair, fourthRootI2Surface, ArakelovPairing.ofGreenKernel,
      ArakelovGreenKernel.canonicalArchPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_one,
      Int.cast_zero, Int.cast_neg, zero_mul, add_zero, one_mul,
      ArakelovGreenKernel.divPairing_zero_left, divisorDegree_zero, divisorDegree_single, hlog23]
    ring
  have h02 : fourthRootGreenKernel.eval (fourthRootEquiv 0) (fourthRootEquiv 2) =
      -(2 / 3 : ℝ) * Real.log 2 := by
    have hsp := (fourthRoot_starPairing_eval).2.1
    rw [starPairing_eq_admissible isAdmissibleKernel_fourthRoot _ _ (by simp)] at hsp
    simpa [ArakelovGreenKernel.divPairing_single_single] using hsp
  have h20 : fourthRootGreenKernel.eval (fourthRootEquiv 2) (fourthRootEquiv 0) =
      -(2 / 3 : ℝ) * Real.log 2 := by rw [fourthRootGreenKernel.eval_symm, h02]
  have harch_D0 : fourthRootGreenKernel.divPairing d0 d0 = (4 / 3 : ℝ) * Real.log 2 := by
    simp only [d0, sub_eq_add_neg, fourthRootGreenKernel.divPairing_add_left,
      fourthRootGreenKernel.divPairing_add_right,
      ← neg_one_zsmul (Finsupp.single (fourthRootEquiv 2) (1 : ℤ)),
      fourthRootGreenKernel.divPairing_zsmul_left, fourthRootGreenKernel.divPairing_zsmul_right,
      fourthRootGreenKernel.divPairing_single_single, fourthRootGreenKernel.eval_self, h02, h20]
    norm_num; ring
  have hpair_D0 : fourthRootI2Surface.pairing.pair ⟨(-1, 1, 0), (d0, 0)⟩
      ⟨(-1, 1, 0), (d0, 0)⟩ = (10 / 3 : ℝ) * Real.log 2 := by
    simp only [ArakelovPairing.pair, fourthRootI2Surface, ArakelovPairing.ofGreenKernel,
      ArakelovGreenKernel.canonicalArchPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      harch_D0, mul_zero, add_zero, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  have hneg := fourthRootI2Surface.neg_fullPair_orthoLift_self_eq (x := ⟨(-1, 1, 0), (d0, 0)⟩)
    (by simp [fourthRootI2Surface, ArakelovPairing.ofGreenKernel])
  have hinc : (fourthRootI2Surface.incidence () (-1, 1, 0) : Fin 2 → ℝ) =
      Pi.single (1 : Fin 2) (1 : ℝ) - Pi.single (0 : Fin 2) (1 : ℝ) := funext fun i => by
    change ![((-1 : ℤ) : ℝ), ((1 : ℤ) : ℝ)] i =
      (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) i - (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) i
    fin_cases i <;> simp
  have hq_eq : (fourthRootI2Surface.fiber ()).quadForm
      ((fourthRootI2Surface.fiber ()).verticalCorrection
        (fourthRootI2Surface.incidence () (-1, 1, 0))) = -(1 / 2 : ℝ) := by
    change (kodairaInFiber 2 le_rfl).quadForm ((kodairaInFiber 2 le_rfl).verticalCorrection
      (fourthRootI2Surface.incidence () (-1, 1, 0) : Fin 2 → ℝ)) = -(1 / 2 : ℝ)
    rw [hinc]; exact (kodairaI2_zariski_and_correction).2.2.2.2.2
  refine ⟨hpf, hpair_pq, hpair_D0, by
    rw [hneg, hpair_D0, Fintype.sum_unique, hq_eq]
    change -((10 / 3 : ℝ) * Real.log 2) + Real.log 2 * -(1 / 2 : ℝ) = _; ring⟩

/-! #### Sharp Drop-One-Hypothesis Counterexamples -/
/-- Counterexample 1 (dropping the product formula breaks principal-divisor invariance): when
`∑ log |f|_v = log 2 ≠ 0`, the arithmetic pairing with the principal divisor is `-log 2 ≠ 0`. -/
theorem noProductFormula_breaks_principalDivisor_invariance :
    let P := fourthRootI2Surface.pairing
    let prinD : ArithmeticDivisor (ℤ × ℤ × ℤ) (CanonicalArchDiv FourthRoot) :=
      ⟨(0, 0, 0), (0, -Real.log 2)⟩
    let target : ArithmeticDivisor (ℤ × ℤ × ℤ) (CanonicalArchDiv FourthRoot) :=
      ⟨(1, 0, 0), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
    P.finPair prinD.finDiv target.finDiv = -Real.log 1 ∧
      P.archPair prinD.archGreen target.archGreen = -Real.log 2 ∧
      Real.log 1 + Real.log 2 ≠ 0 ∧
      P.pair prinD target = -Real.log 2 ∧ P.pair prinD target ≠ 0 := by
  dsimp only; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfin : fourthRootI2Surface.pairing.finPair (0, 0, 0) (1, 0, 0) = -Real.log 1 := by
    simp [fourthRootI2Surface, ArakelovPairing.ofGreenKernel]
  have harch : fourthRootI2Surface.pairing.archPair (0, -Real.log 2)
      (Finsupp.single (fourthRootEquiv 0) 1, 0) = -Real.log 2 := by
    simp [fourthRootI2Surface, ArakelovPairing.ofGreenKernel, ArakelovGreenKernel.canonicalArchPair]
  exact ⟨hfin, harch, by simp [hlog2.ne'],
    by rw [ArakelovPairing.pair, hfin, harch, Real.log_one]; ring,
    by rw [ArakelovPairing.pair, hfin, harch, Real.log_one]; linarith⟩
/-- Counterexample 2 (dropping verticality breaks negative semidefiniteness): while every vertical
divisor on `fourthRootI2Surface` satisfies `⟨V, V⟩_Ar ≤ 0`, an explicit horizontal divisor `Ĥ`
satisfies `⟨Ĥ, Ĥ⟩_Ar > 0`. -/
theorem nonVertical_divisor_breaks_negative_semidefiniteness :
    (∀ v : ∀ s : Unit, fourthRootI2Surface.Comp s → ℝ,
      fourthRootI2Surface.fullPair (FiberedDivisor.ofVert v) (FiberedDivisor.ofVert v) ≤ 0) ∧
      ∃ H : FiberedDivisor fourthRootI2Surface, 0 < fourthRootI2Surface.fullPair H H := by
  refine ⟨fourthRootI2Surface.fullPair_ofVert_self_nonpos,
    FiberedDivisor.ofHoriz ⟨(1, 0, 0), (0, 0)⟩, ?_⟩
  rw [fourthRootI2Surface.fullPair_ofHoriz]
  simp only [ArakelovPairing.pair, fourthRootI2Surface, ArakelovPairing.ofGreenKernel,
    ArakelovGreenKernel.canonicalArchPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_one,
    Int.cast_zero, one_mul, zero_mul, add_zero, ArakelovGreenKernel.divPairing_zero_left,
    divisorDegree_zero]
  exact Real.log_pos one_lt_two
/-- Counterexample 3 (omitting vertical correction breaks Faltings–Hriljac equality): on
`fourthRootI2Surface`, `-⟨D̄, D̄⟩_Ar` exceeds `-⟨Φ(D̄), Φ(D̄)⟩_Ar` by `(1/2) log 2 > 0`. -/
theorem omitting_verticalCorrection_breaks_faltings_hriljac :
    let D0 : ArithmeticDivisor (ℤ × ℤ × ℤ) (CanonicalArchDiv FourthRoot) :=
      ⟨(-1, 1, 0),
        (Finsupp.single (fourthRootEquiv 0) 1 - Finsupp.single (fourthRootEquiv 2) 1, 0)⟩
    fourthRootI2Surface.pairing.genDeg D0.finDiv = 0 ∧
      (-fourthRootI2Surface.pairing.pair D0 D0) -
          (-fourthRootI2Surface.fullPair (fourthRootI2Surface.orthoLift D0)
            (fourthRootI2Surface.orthoLift D0)) = (1 / 2 : ℝ) * Real.log 2 ∧
      -fourthRootI2Surface.pairing.pair D0 D0 ≠
        -fourthRootI2Surface.fullPair (fourthRootI2Surface.orthoLift D0)
          (fourthRootI2Surface.orthoLift D0) := by
  dsimp only; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, _, hpair, hfull⟩ := fourthRootI2Surface_productFormula_and_height_eval
  exact ⟨by simp [fourthRootI2Surface, ArakelovPairing.ofGreenKernel],
    by rw [hpair, hfull]; ring, by rw [hpair, hfull]; linarith⟩
/-- Block-diagonal disconnected intersection matrix `diag(I_2, I_2)` on `Fin 4`. -/
@[expose] def disconnectedI2PairMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i.val / 2 = j.val / 2 then (if i = j then -2 else 2) else 0
/-- Counterexample 4 (dropping dual-graph connectivity breaks 1-dimensionality of the Zariski
kernel): `diag(I_2, I_2)` satisfies symmetry, off-diagonal nonnegativity, `A · 1 = 0`, and
negative semidefiniteness, yet `v = (1, 1, -1, -1)` lies in the kernel outside `ℝ · (1,1,1,1)`. -/
theorem disconnectedFiber_kernel_not_one_dimensional :
    let A := disconnectedI2PairMat
    let m : Fin 4 → ℝ := fun _ => 1
    let v : Fin 4 → ℝ := ![1, 1, -1, -1]
    (∀ i j, A i j = A j i) ∧ (∀ i j, i ≠ j → 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j * m j = 0) ∧
      (∀ w : Fin 4 → ℝ, dotProduct w (A.mulVec w) ≤ 0) ∧ ¬ (fiberDualGraph A).Connected ∧
      A.mulVec v = 0 ∧ dotProduct v (A.mulVec v) = 0 ∧ ∀ c : ℝ, v ≠ c • m := by
  dsimp only
  have hsymm : ∀ i j : Fin 4, disconnectedI2PairMat i j = disconnectedI2PairMat j i := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [disconnectedI2PairMat]
  have hoff : ∀ i j : Fin 4, i ≠ j → 0 ≤ disconnectedI2PairMat i j := fun i j h => by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl h) <;> norm_num [disconnectedI2PairMat]
  have hnull : ∀ i : Fin 4, ∑ j : Fin 4, disconnectedI2PairMat i j * 1 = 0 := fun i => by
    fin_cases i <;> simp [Fin.sum_univ_four, disconnectedI2PairMat]
  have hnsd : ∀ w : Fin 4 → ℝ, dotProduct w (disconnectedI2PairMat.mulVec w) ≤ 0 := fun w => by
    have hq : dotProduct w (disconnectedI2PairMat.mulVec w) =
        -2 * (w 0 - w 1) ^ 2 - 2 * (w 2 - w 3) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, disconnectedI2PairMat]; ring
    rw [hq]; nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 2 - w 3)]
  have hdisc : ¬ (fiberDualGraph disconnectedI2PairMat).Connected := fun hc => by
    have hinv : ∀ {a b : Fin 4}, (fiberDualGraph disconnectedI2PairMat).Walk a b →
        a.val / 2 = b.val / 2 := by
      intro a b p; induction p with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        have huv : u.val / 2 = v.val / 2 := by
          have hpos := hadj.2.1
          fin_cases u <;> fin_cases v <;> simp [disconnectedI2PairMat] at hpos ⊢
        exact huv.trans ih
    have h02 : (0 : Fin 4).val / 2 = (2 : Fin 4).val / 2 := (hc 0 2).elim fun p => hinv p
    norm_num at h02
  have hmulv : disconnectedI2PairMat.mulVec ![1, 1, -1, -1] = 0 := by
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, disconnectedI2PairMat]
  refine ⟨hsymm, hoff, hnull, hnsd, hdisc, hmulv, by simp [hmulv], fun c hc => ?_⟩
  have h0 := congrFun hc 0; have h2 := congrFun hc 2; simp at h0 h2; linarith
end ConcreteRealizations

end PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
