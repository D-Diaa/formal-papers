module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoForms
public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalSeries
public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalWitness
public import PaperLib.NumberTheory.ClassFieldHecke.JacobiPolarCount
public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root

import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoAction
import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoIntegral
import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoTrace
import PaperLib.NumberTheory.ClassFieldHecke.ExtremalBounds
import PaperLib.NumberTheory.ClassFieldHecke.ExtremalCompute
import PaperLib.NumberTheory.ModularForms.JacobiForms.ExtremalObstructions
import PaperLib.NumberTheory.ClassFieldHecke.ExtremalSecondMoment
import PaperLib.NumberTheory.ClassFieldHecke.RademacherFaber
import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiEquiv
import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiStructure
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Bruinier–Ono Partition Traces, Rademacher Faber Series, and Extremal Weak Jacobi Forms

Pure-proofs under standard Lean axioms of the unified theorem
`TauCeti.bruinierOno_rademacher_and_weakJacobi`, its
foundational definitions and witnesses (re-exported via `public import` from
`BruinierOnoForms`, `JacobiPolarCount`, `WeakJacobiForm`, `ExtremalSeries`, and `ExtremalWitness`),
Witten extremal modular partition functions `extremalPartitionFn`, and bundled consequences under
standard Lean axioms
`TauCeti.bruinierOno_rademacher_jacobi_corollaries`:
1. **Bruinier–Ono algebraic partition trace formula**: level-$6$ Bruinier–Ono forms on
   `BinaryQuadraticForm ℤ` and `Gamma0 6`, algebraic integrality of $(24n - 1)\,\mathcal{P}(\tau_Q)$
   (`BruinierOnoIntegral`), and the finite trace formula $\sum \mathcal{P}(\tau_Q) = (24n - 1) p(n)$
   (`BruinierOnoTrace`).
2. **Rademacher Faber series & Witten extremal partition functions**: weight-$0$ $I_1$
   Kloosterman–Bessel expansion for `ModularForm.jFaberPoly` (`RademacherFaber`) and Witten
   extremal partition functions `extremalPartitionFn`.
3. **Eichler–Zagier / Skoruppa–Zagier weak Jacobi structure**: finrank `weakJacobiDimNat m`
   (`WeakJacobiEquiv`), exact polar count $P(m) = P_{\mathrm{orb}}(m)$ (`JacobiPolarCount`), and
   injectivity of Fourier coefficients on `jacobiPolarIndexSet m` (`WeakJacobiStructure`).
4. **GGKMO extremal elliptic genus classification**: existence for
   $m \in \{1, 2, 3, 4, 5, 7, 8, 11, 13\}$ (`ExtremalWitness`) and complete refutation for all other
   $m \ge 1$ (`ExtremalObstructions`, `ExtremalCompute`, `ExtremalBounds`, `ExtremalSecondMoment`).

## Main declarations

- `TauCeti.IsBruinierOnoForm`, `TauCeti.BruinierOnoClassSet`, `TauCeti.bruinierOnoG`,
  `TauCeti.bruinierOnoP`.
- `TauCeti.rademacherSubZeroTerm`, `TauCeti.extremalPolarPart`, `TauCeti.extremalPartitionFn`,
  `TauCeti.existsUnique_extremalPartitionFn`.
- `TauCeti.weakJacobiDimNat`, `TauCeti.maxSquareDivisor`, `TauCeti.jacobiPolarFormula`,
  `TauCeti.jacobiPolarIndexSet`, `TauCeti.IsWeakJacobiFormZero`, `TauCeti.weakJacobiSubmodule`,
  `TauCeti.HasExtremalEllipticGenus`, `TauCeti.jacobiPolarFormula_le_weakJacobiDimNat_iff`,
  `TauCeti.bruinierOno_rademacher_and_weakJacobi`,
  `TauCeti.bruinierOno_rademacher_jacobi_corollaries`.
-/

public section

open Filter Finset Polynomial Topology UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Rademacher Series for `jFaberPoly` & standard Lean axioms Witten Extremal Partition
Functions -/

section RademacherFaberExtremal

/-- Weight-$0$ Rademacher Kloosterman–Bessel summand for $[q^n]\,\Phi_d(j(\tau))$ at modulus
$c + 1$. -/
noncomputable def rademacherSubZeroTerm (d n c : ℕ) : ℂ :=
  ((2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
    (Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
    (Real.besselI 1 (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)

/-- Explicit formula for `TauCeti.rademacherSubZeroTerm`. -/
theorem rademacherSubZeroTerm_def (d n c : ℕ) :
    rademacherSubZeroTerm d n c = ((2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
      (Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
      (Real.besselI 1 (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ) := by
  rfl

@[simp, grind =] theorem rademacherSubZeroTerm_zero_left (n c : ℕ) :
    rademacherSubZeroTerm 0 n c = 0 := by simp [rademacherSubZeroTerm_def]

@[simp, grind =] theorem rademacherSubZeroTerm_zero_middle (d c : ℕ) :
    rademacherSubZeroTerm d 0 c = 0 := by simp [rademacherSubZeroTerm_def]

/-- Positive witness (under standard Lean axioms): `rademacherSubZeroTerm 1 1 0 = 2π I₁(4π) ≠ 0`.
-/
theorem rademacherSubZeroTerm_one_one_zero_ne_zero : rademacherSubZeroTerm 1 1 0 ≠ 0 := by
  rw [rademacherSubZeroTerm_def]
  have hk : Int.kloostermanSum (-(1 : ℤ)) (1 : ℤ) 1 = 1 := by rw [Int.kloostermanSum_eq_sum]; simp
  have hb : 0 < Real.besselI 1 (4 * Real.pi) := Real.besselI_pos (by norm_num) (by positivity)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_one, div_one, Real.sqrt_one, mul_one, Nat.zero_add, hk,
    show (4 * Real.pi * 1 : ℝ) = 4 * Real.pi by ring]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi) (Complex.ofReal_ne_zero.mpr hb.ne')

/-- Sharpness at $d = 0$ (under standard Lean axioms): $[q^0]\,\Phi_d(j(\tau))$ equals $1$ at $d =
0$ and $0$ for
$d \ge 1$. -/
theorem laurentQExpansion_jFaberPoly_coeff_zero (d : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun τ : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d))).coeff 0 =
      if d = 0 then 1 else 0 := by
  simpa using ModularForm.laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos d (n := 0) le_rfl

/-- Non-positive Fourier polynomial $q^{-k} + \sum_{m=1}^k (p(m) - p(m - 1)) q^{-(k - m)}$ of
Witten's extremal modular partition function $Z_k(\tau)$. -/
noncomputable def extremalPolarPart (k : ℕ) (τ : ℍ) : ℂ :=
  𝕢 (1 : ℝ) (τ : ℂ) ^ (-(k : ℤ)) + ∑ m ∈ Finset.Icc 1 k,
    ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) *
      𝕢 (1 : ℝ) (τ : ℂ) ^ (-((k - m : ℕ) : ℤ))

/-- Explicit definition of `TauCeti.extremalPolarPart`. -/
theorem extremalPolarPart_def (k : ℕ) (τ : ℍ) :
    extremalPolarPart k τ = 𝕢 (1 : ℝ) (τ : ℂ) ^ (-(k : ℤ)) + ∑ m ∈ Finset.Icc 1 k,
      ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) *
        𝕢 (1 : ℝ) (τ : ℂ) ^ (-((k - m : ℕ) : ℤ)) := by rfl

@[simp, grind =] theorem extremalPolarPart_zero (τ : ℍ) : extremalPolarPart 0 τ = 1 := by
  simp [extremalPolarPart_def]

@[simp, grind =] theorem extremalPolarPart_one (τ : ℍ) :
    extremalPolarPart 1 τ = (𝕢 (1 : ℝ) (τ : ℂ))⁻¹ := by simp [extremalPolarPart_def]

/-- Integer polynomial in $j$ defining Witten's $Z_k$ via `ModularForm.jFaberPoly`. -/
noncomputable def extremalPartitionPoly (k : ℕ) : ℤ[X] :=
  ModularForm.jFaberPoly k + ∑ m ∈ Finset.Icc 1 k,
    Polynomial.C ((Nat.card (Nat.Partition m) : ℤ) - (Nat.card (Nat.Partition (m - 1)) : ℤ)) *
      ModularForm.jFaberPoly (k - m)

/-- Explicit definition of `TauCeti.extremalPartitionPoly`. -/
theorem extremalPartitionPoly_def (k : ℕ) :
    extremalPartitionPoly k = ModularForm.jFaberPoly k + ∑ m ∈ Finset.Icc 1 k,
      Polynomial.C ((Nat.card (Nat.Partition m) : ℤ) - (Nat.card (Nat.Partition (m - 1)) : ℤ)) *
        ModularForm.jFaberPoly (k - m) := by rfl

@[simp, grind =] theorem extremalPartitionPoly_zero : extremalPartitionPoly 0 = 1 := by
  simp [extremalPartitionPoly_def]

@[simp, grind =] theorem extremalPartitionPoly_one : extremalPartitionPoly 1 = X - 744 := by
  simp [extremalPartitionPoly_def]

/-- Witten's extremal partition function $Z_k(\tau)$, defined under standard Lean axioms via
`extremalPartitionPoly k` at `TauCeti.ModularForm.j τ`. -/
noncomputable def extremalPartitionFn (k : ℕ) (τ : ℍ) : ℂ :=
  Polynomial.aeval (TauCeti.ModularForm.j τ) (extremalPartitionPoly k)

/-- Explicit definition of `TauCeti.extremalPartitionFn`. -/
theorem extremalPartitionFn_def (k : ℕ) (τ : ℍ) :
    extremalPartitionFn k τ =
      Polynomial.aeval (TauCeti.ModularForm.j τ) (extremalPartitionPoly k) := by rfl

/-- Expansion of `extremalPartitionFn k τ` in the modular Faber polynomial basis. -/
theorem extremalPartitionFn_eq_sum (k : ℕ) (τ : ℍ) :
    extremalPartitionFn k τ =
      Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly k) +
        ∑ m ∈ Finset.Icc 1 k,
          ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) *
            Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly (k - m)) := by
  simp [extremalPartitionFn_def, extremalPartitionPoly_def, map_add, map_sum, map_mul]

@[simp, grind =] theorem extremalPartitionFn_zero (τ : ℍ) : extremalPartitionFn 0 τ = 1 := by
  simp [extremalPartitionFn_def]

@[simp, grind =] theorem extremalPartitionFn_one (τ : ℍ) :
    extremalPartitionFn 1 τ = TauCeti.ModularForm.j τ - 744 := by
  simp [extremalPartitionFn_def, map_ofNat]

/-- Under standard Lean axioms, holomorphicity of `extremalPartitionFn k` on $\mathbb{H}$. -/
theorem mdifferentiable_extremalPartitionFn (k : ℕ) : MDiff (extremalPartitionFn k) :=
  Polynomial.mdifferentiable_aeval_j (extremalPartitionPoly k)

/-- standard Lean axioms $\mathrm{SL}_2(\mathbb{Z})$-invariance of `extremalPartitionFn k`. -/
theorem extremalPartitionFn_smul (k : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    extremalPartitionFn k (γ • τ) = extremalPartitionFn k τ := by simp [extremalPartitionFn_def]

private lemma tendsto_aeval_j_jFaberPoly_sub_qParam_zpow (d : ℕ) :
    Tendsto (fun τ : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d) -
        𝕢 (1 : ℝ) (τ : ℂ) ^ (-(d : ℤ))) atImInfty (𝓝 0) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · refine (ModularForm.tendsto_aeval_j_jFaberPoly_sub_exp_atImInfty
      (Nat.one_le_iff_ne_zero.mpr hd)).congr fun τ ↦ ?_
    congr 1; rw [zpow_neg, zpow_natCast, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring

/-- Under standard Lean axioms, asymptotics: `extremalPartitionFn k τ - extremalPolarPart k τ → 0`
at $i\infty$. -/
theorem tendsto_extremalPartitionFn_sub_polarPart_atImInfty (k : ℕ) :
    Tendsto (fun τ : ℍ ↦ extremalPartitionFn k τ - extremalPolarPart k τ) atImInfty (𝓝 0) := by
  have hsum : Tendsto (fun τ : ℍ ↦ ∑ m ∈ Finset.Icc 1 k,
      ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) *
        (Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly (k - m)) -
          𝕢 (1 : ℝ) (τ : ℂ) ^ (-((k - m : ℕ) : ℤ)))) atImInfty (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.Icc 1 k)]
    exact tendsto_finsetSum (Finset.Icc 1 k) fun m _ ↦ by
      simpa only [mul_zero] using (tendsto_aeval_j_jFaberPoly_sub_qParam_zpow (k - m)).const_mul _
  have htot := (tendsto_aeval_j_jFaberPoly_sub_qParam_zpow k).add hsum
  rw [add_zero] at htot; refine htot.congr fun τ ↦ ?_
  rw [extremalPartitionFn_eq_sum, extremalPolarPart_def, add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_sub _ _ _

/-- Under standard Lean axioms, uniqueness mod $\mathcal{O}(q)$ via
`levelOne_eq_of_tendsto_atImInfty`. -/
theorem eq_extremalPartitionFn_of_tendsto_atImInfty {k : ℕ} {F : ℍ → ℂ} (hF : MDiff F)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) = F τ)
    (hlim : Tendsto (fun τ : ℍ ↦ F τ - extremalPolarPart k τ) atImInfty (𝓝 0)) :
    F = extremalPartitionFn k := by
  ext τ
  have hdiff : Tendsto (fun z : ℍ ↦ F z - extremalPartitionFn k z) atImInfty (𝓝 0) := by
    simpa only [sub_zero, sub_sub_sub_cancel_right] using
      hlim.sub (tendsto_extremalPartitionFn_sub_polarPart_atImInfty k)
  exact sub_eq_zero.mp <| TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty
    (hF.sub (mdifferentiable_extremalPartitionFn k))
    (fun γ z ↦ by simp only [Pi.sub_apply, hinv, extremalPartitionFn_smul]) hdiff τ

/-- Under standard Lean axioms, existence and uniqueness of Witten's extremal modular partition
function $Z_k$. -/
theorem existsUnique_extremalPartitionFn (k : ℕ) :
    ∃! F : ℍ → ℂ, MDiff F ∧ (∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) = F τ) ∧
      Tendsto (fun τ : ℍ ↦ F τ - extremalPolarPart k τ) atImInfty (𝓝 0) :=
  ⟨extremalPartitionFn k, ⟨mdifferentiable_extremalPartitionFn k, extremalPartitionFn_smul k,
    tendsto_extremalPartitionFn_sub_polarPart_atImInfty k⟩,
    fun _ ⟨hF, hinv, hlim⟩ ↦ eq_extremalPartitionFn_of_tendsto_atImInfty hF hinv hlim⟩

private lemma sum_partition_diff_mul_eq (B : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M,
        ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) * B m =
      (Nat.card (Nat.Partition M) : ℂ) * B M - B 0 +
        ∑ j ∈ Finset.range M, (Nat.card (Nat.Partition j) : ℂ) * (B j - B (j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, ih, Finset.sum_range_succ]; ring

/-- standard Lean axioms Ono–Rolen telescoping identity for `extremalPartitionFn k τ` ($k \ge
1$). -/
theorem extremalPartitionFn_eq_telescoping {k : ℕ} (hk : 1 ≤ k) (τ : ℍ) :
    extremalPartitionFn k τ = (Nat.card (Nat.Partition k) : ℂ) +
      (Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly k) -
        Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly (k - 1))) +
      ∑ n ∈ Finset.Icc 1 (k - 1), (Nat.card (Nat.Partition n) : ℂ) *
        (Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly (k - n)) -
          Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly (k - n - 1))) := by
  let A : ℕ → ℂ := fun d ↦ Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d)
  have hsbp := sum_partition_diff_mul_eq (fun j ↦ A (k - j)) k
  have hcongr : ∑ j ∈ Finset.Icc 1 (k - 1), (Nat.card (Nat.Partition j) : ℂ) *
        (A (k - j) - A (k - (j + 1))) = ∑ n ∈ Finset.Icc 1 (k - 1),
        (Nat.card (Nat.Partition n) : ℂ) * (A (k - n) - A (k - n - 1)) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [Nat.sub_add_eq]
  rw [Nat.sub_self, Nat.sub_zero,
    show Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) by ext x; simp; omega,
    Finset.sum_insert (by simp), show Nat.card (Nat.Partition 0) = 1 from Nat.card_unique,
    Nat.cast_one, one_mul, Nat.sub_zero, hcongr, show A 0 = 1 by simp [A], mul_one] at hsbp
  rw [extremalPartitionFn_eq_sum]; change A k + _ = _; linear_combination hsbp

end RademacherFaberExtremal

/-! ### 2. Main Theorem and Bundled Corollaries -/

private theorem hasSum_aeval_j_jFaberPoly_sub_qParam_zpow {d : ℕ} (hd : 1 ≤ d) (τ : ℍ) :
    HasSum
      (fun n : ℕ ↦
        (UpperHalfPlane.laurentQExpansion 1
          (fun z : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j z)
            (ModularForm.jFaberPoly d))).coeff ((n + 1 : ℕ) : ℤ) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))
      (Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d) -
        𝕢 (1 : ℝ) (τ : ℂ) ^ (-(d : ℤ))) := by
  let faberFun : ℍ → ℂ := fun z ↦
    Polynomial.aeval (TauCeti.ModularForm.j z) (ModularForm.jFaberPoly d)
  let qInvPow : ℍ → ℂ := fun z ↦ (𝕢 (1 : ℝ) (z : ℂ) ^ d)⁻¹
  let g : ℍ → ℂ := fun z ↦ faberFun z - 𝕢 (1 : ℝ) (z : ℂ) ^ (-(d : ℤ))
  have hq_exp : ∀ z : ℍ,
      𝕢 (1 : ℝ) (z : ℂ) ^ (-(d : ℤ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (z : ℂ)) := fun z ↦ by
    rw [zpow_neg, zpow_natCast, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  have hg_per : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun z ↦ ?_
    have h1 : faberFun ((1 : ℝ) +ᵥ z) = faberFun z := by
      dsimp only [faberFun]
      rw [← UpperHalfPlane.modular_T_smul, TauCeti.ModularForm.j_smul_SL2Z]
    have h2 : 𝕢 (1 : ℝ) ((((1 : ℝ) +ᵥ z : ℍ) : ℂ)) ^ (-(d : ℤ)) =
        𝕢 (1 : ℝ) (z : ℂ) ^ (-(d : ℤ)) := by
      have hexp1 : Complex.exp (-(d : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
        simpa using Complex.exp_int_mul_two_pi_mul_I (-(d : ℤ))
      rw [hq_exp, hq_exp, UpperHalfPlane.coe_vadd, Complex.ofReal_one,
        show -2 * Real.pi * Complex.I * (d : ℂ) * (1 + (z : ℂ)) =
          -(d : ℂ) * (2 * Real.pi * Complex.I) +
            (-2 * Real.pi * Complex.I * (d : ℂ) * (z : ℂ)) by ring,
        Complex.exp_add, hexp1, one_mul]
    simp only [g, h1, h2]
  have hg_mdiff : MDiff g := by
    have hexp : MDiff fun z : ℍ ↦ 𝕢 (1 : ℝ) (z : ℂ) ^ (-(d : ℤ)) := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      refine DifferentiableOn.congr
        (f := fun z : ℂ ↦ Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * z))
        (by fun_prop) fun z hz ↦ ?_
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz, hq_exp]
    exact (Polynomial.mdifferentiable_aeval_j (ModularForm.jFaberPoly d)).sub hexp
  have hg_bdd : UpperHalfPlane.IsBoundedAtImInfty g :=
    (tendsto_aeval_j_jFaberPoly_sub_qParam_zpow d).isBigO_one ℝ
  have hcoeff : ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 g).coeff m =
      if m = 0 then 0 else (UpperHalfPlane.laurentQExpansion 1 faberFun).coeff (m : ℤ) := by
    intro m
    have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 g) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hg_per hg_mdiff hg_bdd
    have hg_eq : g = faberFun - qInvPow := by
      ext z; simp only [g, qInvPow, Pi.sub_apply, zpow_neg, zpow_natCast]
    have hq1 := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow 1 d
    have hq_mer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 qInvPow) 0 :=
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv hq1.meromorphicAt
    have hf_mer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 faberFun) 0 :=
      Polynomial.meromorphicAt_cuspFunction_aeval_j (ModularForm.jFaberPoly d)
    have hq_laurent : UpperHalfPlane.laurentQExpansion 1 qInvPow =
        HahnSeries.single (-(d : ℤ)) 1 := by
      rw [show qInvPow = (fun z : ℍ ↦ 𝕢 (1 : ℝ) (z : ℂ) ^ d)⁻¹ from rfl,
        TauCeti.UpperHalfPlane.laurentQExpansion_inv hq1.meromorphicAt,
        TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hq1,
        TauCeti.UpperHalfPlane.qExpansion_qParam_pow one_pos d,
        HahnSeries.ofPowerSeries_X_pow]
      exact inv_eq_of_mul_eq_one_right (by simp [HahnSeries.single_mul_single])
    have hlaur : UpperHalfPlane.laurentQExpansion 1 g =
        ((UpperHalfPlane.qExpansion 1 g : PowerSeries ℂ) : LaurentSeries ℂ) :=
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han
    have hc := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff (m : ℤ)) hlaur
    rw [PowerSeries.coeff_coe, Int.natAbs_natCast,
      ite_eq_right (not_lt.mpr (Int.natCast_nonneg m))] at hc
    rw [hg_eq, TauCeti.UpperHalfPlane.laurentQExpansion_sub hf_mer hq_mer,
      HahnSeries.coeff_sub, hq_laurent, HahnSeries.coeff_single, ← hg_eq] at hc
    have hne : (m : ℤ) ≠ -(d : ℤ) := by omega
    rw [ite_eq_right hne, sub_zero] at hc
    rw [← hc]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte, Nat.cast_zero]
      have h0 := laurentQExpansion_jFaberPoly_coeff_zero d
      have hd0 : d ≠ 0 := by omega
      simpa [faberFun, hd0] using h0
    · simp [hm0]
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos hg_per hg_mdiff hg_bdd τ
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, smul_eq_mul, hcoeff 0, ↓reduceIte, zero_mul, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  simp only [hcoeff (n + 1), Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rfl

private theorem hasExtremalEllipticGenus_iff_mem_ggkmo {m : ℕ} (hm : 1 ≤ m) :
    HasExtremalEllipticGenus m ↔ m ∈ ggkmoExtremalIndices := by
  refine ⟨fun hEG ↦ ?_, hasExtremalEllipticGenus_of_mem_ggkmo⟩
  obtain ⟨φ_fn, c, hφ, hc, hext⟩ := hEG
  let φ : weakJacobiSubmodule m := ⟨φ_fn, (mem_weakJacobiSubmodule_iff).mpr hφ⟩
  have hext' : PaperLib.JacobiForm.IsExtremalWeakJacobiForm φ :=
    (PaperLib.JacobiForm.isExtremalWeakJacobiForm_iff φ).mpr fun n l h1 h2 h3 ↦ by
      rw [weakJacobiCoeffMap_eq φ hc]
      exact hext n l h1 h2 h3
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    rcases Nat.even_or_odd k with hkeven | hkodd
    · have hkcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ 8 ≤ k := by
        obtain ⟨t, rfl⟩ := hkeven; omega
      rcases hkcases with rfl | rfl | rfl | hk8
      · decide
      · decide
      · exfalso
        have hobs :=
          PaperLib.JacobiForm.extremal_level3_div_obstruction (r := 4) (by decide) φ hext'
        exact svSeriesP3_coeff_eight_ne hobs
      · exfalso
        have hobs := PaperLib.JacobiForm.extremal_even_obstruction hk1 φ hext'
        exact extremal_even_check2_ne hkeven hk8 hobs
    · by_cases hk3 : 3 ≤ k
      · exfalso
        have hobs := PaperLib.JacobiForm.extremal_even_mod2_obstruction hkodd φ hext'
        exact PaperLib.svSeriesP1_coeff_ne_of_odd hkodd hk3 hobs
      · have hk_eq : k = 1 := by obtain ⟨t, rfl⟩ := hkodd; omega
        subst hk_eq; decide
  · have hobs := PaperLib.JacobiForm.extremal_odd_obstruction φ hext'
    have hmem : 2 * k + 1 ∈ ({1, 3, 5, 7, 11, 13, 19, 31, 41} : Finset ℕ) := by
      by_contra hnot
      exact svSeriesPodd_coeff_ne hnot hobs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · exfalso
      have hk9 : k = 9 := by omega
      subst hk9
      exact svSeriesP31_coeff_twelve_ne
        (PaperLib.JacobiForm.extremal_level3_mod1_obstruction (r := 6) φ hext')
    · exfalso
      have hk15 : k = 15 := by omega
      subst hk15
      exact svSeriesP31_coeff_twenty_ne
        (PaperLib.JacobiForm.extremal_level3_mod1_obstruction (r := 10) φ hext')
    · exfalso
      have hk20 : k = 20 := by omega
      subst hk20
      have h4 := PaperLib.JacobiForm.extremal_level4_mod1_obstruction (r := 10) φ hext'
      norm_num at h4
      exact svSeriesP40_P4h_m41_ne h4

/-- **Bruinier–Ono partition trace, Rademacher Faber series, Eichler–Zagier / Skoruppa–Zagier
weak Jacobi structure, & GGKMO extremal elliptic genus classification** (Rademacher 1938;
Eichler–Zagier 1985; Skoruppa–Zagier 1988; GGKMO 2008; Bruinier–Ono 2013):
1. For $n \ge 1$, `BruinierOnoClassSet n` is finite of cardinality
   `#(TauCeti.reducedForms (24 * n - 1))`, $Q \mapsto \mathcal{P}(\tau_Q)$ descends to
   `BruinierOnoClassSet n` with algebraic-integer values after scaling by $24n - 1$, and its trace
   equals $(24n - 1)\,p(n)$.
2. For $d, n \ge 1$, the weight-$0$ $I_1$ Kloosterman–Bessel partial sums converge to
   $[q^n]\,(\Phi_d(j(\tau)) - q^{-d})$.
3. For $m \ge 1$, $J_{0,m}^{\mathrm{wk}}$ has dimension `weakJacobiDimNat m`,
   $P(m) = P_{\mathrm{orb}}(m)$, and the Fourier coefficient map restricts injectively to
   `jacobiPolarIndexSet m`.
4. For $m \ge 1$, an extremal $\mathcal{N} = (2, 2)$ elliptic genus exists iff
   $m \in \{1, 2, 3, 4, 5, 7, 8, 11, 13\}$. -/
theorem bruinierOno_rademacher_and_weakJacobi :
    (∀ {n : ℕ} (hn : 1 ≤ n),
      Finite (BruinierOnoClassSet n) ∧
        Nat.card (BruinierOnoClassSet n) = #(reducedForms (24 * n - 1)) ∧
        ∃ evalClass : BruinierOnoClassSet n → ℂ,
          (∀ Q : BruinierOnoForm n, evalClass ⟦Q⟧ = bruinierOnoP (Q.2.root hn)) ∧
          (∀ q : BruinierOnoClassSet n, IsIntegral ℤ (((24 * n - 1 : ℕ) : ℂ) * evalClass q)) ∧
          (∑ᶠ q : BruinierOnoClassSet n, evalClass q) =
            ((24 * n - 1 : ℕ) : ℂ) * (Nat.card (Nat.Partition n) : ℂ)) ∧
    (∃ r : ℕ → ℕ → ℂ,
      (∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
        Tendsto (fun C : ℕ ↦ ∑ c ∈ Finset.range C, rademacherSubZeroTerm d n c)
          atTop (𝓝 (r d n))) ∧
      ∀ {d : ℕ}, 1 ≤ d → ∀ τ : ℍ,
        HasSum (fun n : ℕ ↦ r d (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))
          (Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d) -
            𝕢 (1 : ℝ) (τ : ℂ) ^ (-(d : ℤ)))) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      FiniteDimensional ℂ (weakJacobiSubmodule m) ∧
      Module.finrank ℂ (weakJacobiSubmodule m) = weakJacobiDimNat m ∧
      jacobiPolarFormula m = (jacobiPolarOrbitCount m : ℚ) ∧
      ∃ coeffMap : weakJacobiSubmodule m →ₗ[ℂ] (ℕ → ℤ → ℂ),
        (∀ φ : weakJacobiSubmodule m, IsWeakJacobiExpansion φ.1 (coeffMap φ)) ∧
        ∀ φ : weakJacobiSubmodule m,
          (∀ p ∈ jacobiPolarIndexSet m, coeffMap φ p.1 p.2 = 0) → φ = 0) ∧
    (∀ {m : ℕ}, 1 ≤ m → (HasExtremalEllipticGenus m ↔ m ∈ ggkmoExtremalIndices)) := by
  refine ⟨fun {_} hn ↦ ?_, ?_, fun {m} hm ↦ ?_, fun {_} hm ↦ ?_⟩
  · exact ⟨finite_bruinierOnoClassSet hn, nat_card_bruinierOnoClassSet hn,
      bruinierOnoPClass hn, bruinierOnoPClass_mk hn, isIntegral_bruinierOnoPClass hn,
      bruinierOnoPClass_tsum_eq hn⟩
  · refine ⟨fun d n ↦ (UpperHalfPlane.laurentQExpansion 1
        (fun τ : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j τ)
          (ModularForm.jFaberPoly d))).coeff (n : ℤ),
      fun {d n} hd hn ↦ (hasSum_rademacherSubZero_jFaberPoly d n hd hn).tendsto_sum_nat,
      fun {_} hd τ ↦ hasSum_aeval_j_jFaberPoly_sub_qParam_zpow hd τ⟩
  · exact ⟨weakJacobiSubmodule_finiteDimensional m,
      finrank_weakJacobiSubmodule_eq_weakJacobiDimNat m, jacobiPolarFormula_eq_orbitCount hm,
      weakJacobiCoeffMap m, isWeakJacobiExpansion_weakJacobiCoeffMap,
      weakJacobiSubmodule_eq_zero_of_polar_vanish hm⟩
  · exact hasExtremalEllipticGenus_iff_mem_ggkmo hm

/-- Bundled consequences of `bruinierOno_rademacher_and_weakJacobi`:
1. Normalized Bruinier–Ono partition formula: $p(n)$ equals the trace divided by $24n - 1$.
2. Rademacher's classical $I_1$ Kloosterman–Bessel expansion for $j(\tau) - 744$.
3. Rademacher Kloosterman–Bessel expansion of $Z_k(\tau) - Z_k^{\mathrm{polar}}(\tau)$ ($k \ge 1$).
4. Linear-algebraic existence of extremal elliptic genera whenever $P(m) \le J(m)$.
5. Existence of extremal $\mathcal{N} = (2, 2)$ elliptic genera for all $1 \le m \le 4$.
6. Non-existence of an extremal $\mathcal{N} = (2, 2)$ elliptic genus at index $m = 6$.
7. Non-existence of extremal $\mathcal{N} = (2, 2)$ elliptic genera for all $m \ge 14$.
8. Finiteness of positive indices $m \ge 1$ admitting an extremal elliptic genus.
9. Exact count: $9$ positive indices $m \ge 1$ admit an extremal elliptic genus. -/
theorem bruinierOno_rademacher_jacobi_corollaries :
    (∀ {n : ℕ} (hn : 1 ≤ n),
      ∃ evalClass : BruinierOnoClassSet n → ℂ,
        (∀ Q : BruinierOnoForm n, evalClass ⟦Q⟧ = bruinierOnoP (Q.2.root hn)) ∧
        (Nat.card (Nat.Partition n) : ℂ) =
          (∑ᶠ q : BruinierOnoClassSet n, evalClass q) / ((24 * n - 1 : ℕ) : ℂ)) ∧
    (∃ r : ℕ → ℂ,
      (∀ {n : ℕ}, 1 ≤ n →
        Tendsto (fun C : ℕ ↦ ∑ c ∈ Finset.range C, rademacherSubZeroTerm 1 n c)
          atTop (𝓝 (r n))) ∧
      ∀ τ : ℍ, HasSum (fun n : ℕ ↦ r (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))
        (TauCeti.ModularForm.j τ - 744 - (𝕢 (1 : ℝ) (τ : ℂ))⁻¹)) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      ∃ r : ℕ → ℕ → ℂ,
        (∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
          Tendsto (fun C : ℕ ↦ ∑ c ∈ Finset.range C, rademacherSubZeroTerm d n c)
            atTop (𝓝 (r d n))) ∧
        ∀ τ : ℍ, HasSum
          (fun n : ℕ ↦ (r k (n + 1) + ∑ m ∈ Finset.Icc 1 (k - 1),
              ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) *
                r (k - m) (n + 1)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))
          (extremalPartitionFn k τ - extremalPolarPart k τ)) ∧
    (∀ {m : ℕ}, 1 ≤ m → jacobiPolarFormula m ≤ (weakJacobiDimNat m : ℚ) →
      HasExtremalEllipticGenus m) ∧
    (∀ {m : ℕ}, 1 ≤ m → m ≤ 4 → HasExtremalEllipticGenus m) ∧
    (¬ HasExtremalEllipticGenus 6) ∧
    (∀ {m : ℕ}, 14 ≤ m → ¬ HasExtremalEllipticGenus m) ∧
    {m : ℕ | 1 ≤ m ∧ HasExtremalEllipticGenus m}.Finite ∧
    {m : ℕ | 1 ≤ m ∧ HasExtremalEllipticGenus m}.ncard = 9 := by
  have h1 : ∀ {n : ℕ} (hn : 1 ≤ n),
      ∃ evalClass : BruinierOnoClassSet n → ℂ,
        (∀ Q : BruinierOnoForm n, evalClass ⟦Q⟧ = bruinierOnoP (Q.2.root hn)) ∧
        (Nat.card (Nat.Partition n) : ℂ) =
          (∑ᶠ q : BruinierOnoClassSet n, evalClass q) / ((24 * n - 1 : ℕ) : ℂ) := by
    intro n hn
    obtain ⟨_, _, evalClass, heval, _, htr⟩ := bruinierOno_rademacher_and_weakJacobi.1 hn
    exact ⟨evalClass, heval, by rw [htr, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]⟩
  have h2 : ∃ r : ℕ → ℂ,
      (∀ {n : ℕ}, 1 ≤ n →
        Tendsto (fun C : ℕ ↦ ∑ c ∈ Finset.range C, rademacherSubZeroTerm 1 n c)
          atTop (𝓝 (r n))) ∧
      ∀ τ : ℍ, HasSum (fun n : ℕ ↦ r (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))
        (TauCeti.ModularForm.j τ - 744 - (𝕢 (1 : ℝ) (τ : ℂ))⁻¹) := by
    obtain ⟨r, hlim, hsum⟩ := bruinierOno_rademacher_and_weakJacobi.2.1
    exact ⟨r 1, fun hn ↦ hlim le_rfl hn, fun τ ↦ by
      simpa only [ModularForm.jFaberPoly_one, map_sub, Polynomial.aeval_X, map_ofNat,
        Nat.cast_one, zpow_neg_one] using hsum (d := 1) le_rfl τ⟩
  have h3 : ∀ {k : ℕ}, 1 ≤ k →
      ∃ r : ℕ → ℕ → ℂ,
        (∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
          Tendsto (fun C : ℕ ↦ ∑ c ∈ Finset.range C, rademacherSubZeroTerm d n c)
            atTop (𝓝 (r d n))) ∧
        ∀ τ : ℍ, HasSum
          (fun n : ℕ ↦ (r k (n + 1) + ∑ m ∈ Finset.Icc 1 (k - 1),
              ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) *
                r (k - m) (n + 1)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1))
          (extremalPartitionFn k τ - extremalPolarPart k τ) := by
    intro k hk
    obtain ⟨r, hlim, hsum⟩ := bruinierOno_rademacher_and_weakJacobi.2.1
    refine ⟨r, hlim, fun τ ↦ ?_⟩
    have hdiff : extremalPartitionFn k τ - extremalPolarPart k τ =
        (Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly k) -
          𝕢 (1 : ℝ) (τ : ℂ) ^ (-(k : ℤ))) + ∑ m ∈ Finset.Icc 1 (k - 1),
            ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ)) *
              (Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly (k - m)) -
                𝕢 (1 : ℝ) (τ : ℂ) ^ (-((k - m : ℕ) : ℤ))) := by
      rw [extremalPartitionFn_eq_sum, extremalPolarPart_def, add_sub_add_comm,
        ← Finset.sum_sub_distrib,
        show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
          ext x; simp only [mem_Icc, mem_insert]; omega,
        Finset.sum_insert (by simp only [mem_Icc]; omega)]
      simp only [Nat.sub_self, ModularForm.jFaberPoly_zero, map_one, Nat.cast_zero, neg_zero,
        zpow_zero, sub_self, zero_add]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ (mul_sub _ _ _).symm
    rw [hdiff]
    have hsum_m := hasSum_sum (s := Finset.Icc 1 (k - 1)) fun m hm ↦
      (hsum (d := k - m) (by rw [mem_Icc] at hm; omega) τ).mul_left
        ((Nat.card (Nat.Partition m) : ℂ) - (Nat.card (Nat.Partition (m - 1)) : ℂ))
    refine ((hsum hk τ).add hsum_m).congr_fun fun n ↦ by
      simp only [add_mul, Finset.sum_mul, mul_assoc]
  have h4 : ∀ {m : ℕ}, 1 ≤ m → jacobiPolarFormula m ≤ (weakJacobiDimNat m : ℚ) →
      HasExtremalEllipticGenus m := by
    intro m hm hle
    obtain ⟨hfin, hdim, hPol, coeffMap, hcoeff, hinj_zero⟩ :=
      bruinierOno_rademacher_and_weakJacobi.2.2.1 hm
    have : FiniteDimensional ℂ (weakJacobiSubmodule m) := hfin
    let polarProj : weakJacobiSubmodule m →ₗ[ℂ] (jacobiPolarIndexSet m → ℂ) :=
      { toFun := fun φ p ↦ coeffMap φ p.1.1 p.1.2
        map_add' := fun x y ↦ by ext p; simp only [map_add, Pi.add_apply]
        map_smul' := fun a x ↦ by ext p; simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
    have hinj : Function.Injective polarProj := LinearMap.ker_eq_bot.mp <|
      eq_bot_iff.mpr fun φ hker ↦ hinj_zero φ fun p hp ↦ congrFun hker ⟨p, hp⟩
    have hcard_le : Fintype.card (jacobiPolarIndexSet m) ≤
        Module.finrank ℂ (weakJacobiSubmodule m) := by
      rw [Fintype.card_coe, card_jacobiPolarIndexSet, hdim]
      exact_mod_cast
        (show (jacobiPolarOrbitCount m : ℚ) ≤ (weakJacobiDimNat m : ℚ) by rwa [← hPol])
    have hdim_eq : Module.finrank ℂ (weakJacobiSubmodule m) =
        Module.finrank ℂ (jacobiPolarIndexSet m → ℂ) := by
      have := LinearMap.finrank_le_finrank_of_injective hinj
      have := Module.finrank_fintype_fun_eq_card ℂ (η := jacobiPolarIndexSet m); omega
    obtain ⟨φ, hφ⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj)
      fun p ↦ (superVirasoroVacuumCoeff m p.1.1 p.1.2 : ℂ)
    exact ⟨φ.1, coeffMap φ, (mem_weakJacobiSubmodule_iff).mp φ.2, hcoeff φ,
      fun n l hlm hl1 hpol ↦
      congrFun hφ ⟨(n, l), (mem_jacobiPolarIndexSet_iff hm).mpr ⟨hlm, hl1, hpol⟩⟩⟩
  have h5 : ∀ {m : ℕ}, 1 ≤ m → m ≤ 4 → HasExtremalEllipticGenus m := by
    intro m hm1 hm4
    refine h4 hm1 ?_
    rw [jacobiPolarFormula_le_weakJacobiDimNat_iff hm1]; interval_cases m <;> decide
  have h6 : ¬ HasExtremalEllipticGenus 6 := by
    rw [bruinierOno_rademacher_and_weakJacobi.2.2.2 (by decide)]; decide
  have h7 : ∀ {m : ℕ}, 14 ≤ m → ¬ HasExtremalEllipticGenus m := by
    intro m hm
    rw [bruinierOno_rademacher_and_weakJacobi.2.2.2 (by omega)]
    exact fun hmem ↦ by linarith [(by decide : ∀ x ∈ ggkmoExtremalIndices, x ≤ 13) m hmem]
  have h8 : {m : ℕ | 1 ≤ m ∧ HasExtremalEllipticGenus m}.Finite :=
    ggkmoExtremalIndices.finite_toSet.subset fun _ ⟨hm1, hEG⟩ ↦
      Finset.mem_coe.mpr ((bruinierOno_rademacher_and_weakJacobi.2.2.2 hm1).mp hEG)
  have h9 : {m : ℕ | 1 ≤ m ∧ HasExtremalEllipticGenus m}.ncard = 9 := by
    have heq : {m : ℕ | 1 ≤ m ∧ HasExtremalEllipticGenus m} = (ggkmoExtremalIndices : Set ℕ) := by
      ext m; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
      refine ⟨fun ⟨hm1, hEG⟩ ↦ (bruinierOno_rademacher_and_weakJacobi.2.2.2 hm1).mp hEG,
        fun hmem ↦ ?_⟩
      have hm1 : 1 ≤ m := (by decide : ∀ x ∈ ggkmoExtremalIndices, 1 ≤ x) m hmem
      exact ⟨hm1, (bruinierOno_rademacher_and_weakJacobi.2.2.2 hm1).mpr hmem⟩
    rw [heq, Set.ncard_coe_finset, card_ggkmoExtremalIndices]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end TauCeti
end
