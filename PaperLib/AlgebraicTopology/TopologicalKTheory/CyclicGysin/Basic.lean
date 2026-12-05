module

public import PaperLib.Algebra.Homology.TwoTermKunneth
public import PaperLib.RingTheory.FormalGroup.MultiplicativeSeries
public import PaperLib.RingTheory.Localization.PrimeInt
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Connective $K$-Theory Gysin Resolutions of Cyclic $p$-Groups: Core Modules and Künneth Bridge

Reusable algebraic infrastructure for the two-term connective complex $K$-theory Gysin resolutions
of $B\mathbb{Z}_{p^n}$ over $ku_* = R_0[v]$ (`Polynomial R₀`, Bott element `Polynomial.X`):

1. Free module $F = \bigoplus_{i \ge 1} ku_* \alpha_i$, shifts `rawShift`/`vShift`, and polynomial
   actions `polyOpR`/`polyOp` with injectivity criteria.
2. Gysin differential $\partial_n$, cyclic module `kuCyclic`, quotient shifts/polynomial actions,
   truncated unit inversion `truncInvPoly`, and Eisenstein $p$-power inversion at $n = 2$.
3. Tensor module `kuTensor`, bracket generators `[a, b]`, differential `tensorDiff`, Smith
   morphisms `smithMap`, cokernel/`Tor₁` Künneth bridge, annihilators, and `kuSmash`.
4. Unconditional $p$-power torsion bounds over any `CommRing R₀`: $p^{n+k} e_{b,n} = 0$.

Dual polynomial annihilation criteria and finite homogeneous degree-$N$ cardinalities live in
`PaperLib.AlgebraicTopology.TopologicalKTheory.CyclicGysin.DualCriterion`.

## Main declarations

`PaperLib.AlgebraicTopology.CyclicGysin.kuCoeff`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuFree`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuGen`,
`PaperLib.AlgebraicTopology.CyclicGysin.rawShift`,
`PaperLib.AlgebraicTopology.CyclicGysin.vShift`,
`PaperLib.AlgebraicTopology.CyclicGysin.polyOpR`,
`PaperLib.AlgebraicTopology.CyclicGysin.polyOp`,
`PaperLib.AlgebraicTopology.CyclicGysin.polyOpR_injective`,
`PaperLib.AlgebraicTopology.CyclicGysin.polyOp_injective`,
`PaperLib.AlgebraicTopology.CyclicGysin.gysinDiff`,
`PaperLib.AlgebraicTopology.CyclicGysin.gysinDiff_kuGen`,
`PaperLib.AlgebraicTopology.CyclicGysin.gysinDiff_injective`,
`PaperLib.AlgebraicTopology.CyclicGysin.gysinDiff_injective_atPrime`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuCyclic`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuCyclicGen`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuToral`,
`PaperLib.AlgebraicTopology.CyclicGysin.rawShiftQuot`,
`PaperLib.AlgebraicTopology.CyclicGysin.vShiftQuot`,
`PaperLib.AlgebraicTopology.CyclicGysin.polyOpQuotR`,
`PaperLib.AlgebraicTopology.CyclicGysin.polyOpQuot`,
`PaperLib.AlgebraicTopology.CyclicGysin.gysinDiff_quot_eq_zero`,
`PaperLib.AlgebraicTopology.CyclicGysin.shiftedBinomPoly_quot_eq_zero_of_le`,
`PaperLib.AlgebraicTopology.CyclicGysin.cyclotomic_prod_quot_eq_zero`,
`PaperLib.AlgebraicTopology.CyclicGysin.gysin_relation_kuCyclic`,
`PaperLib.AlgebraicTopology.CyclicGysin.truncInvPoly`,
`PaperLib.AlgebraicTopology.CyclicGysin.prime_smul_shiftedCyclo_one_eq_neg_truncInv`,
`PaperLib.AlgebraicTopology.CyclicGysin.prime_pow_smul_shiftedCyclo_one_eq`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuTensor`,
`PaperLib.AlgebraicTopology.CyclicGysin.bracket`,
`PaperLib.AlgebraicTopology.CyclicGysin.tensorDiff`,
`PaperLib.AlgebraicTopology.CyclicGysin.tensorDiff_bracket`,
`PaperLib.AlgebraicTopology.CyclicGysin.vShiftLeft`,
`PaperLib.AlgebraicTopology.CyclicGysin.vShiftRight`,
`PaperLib.AlgebraicTopology.CyclicGysin.smithMap`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuTensorCokerEquiv`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuTensorKerIsoTorOne`,
`PaperLib.AlgebraicTopology.CyclicGysin.isZero_kuCyclic_tor_add_two`,
`PaperLib.AlgebraicTopology.CyclicGysin.mem_torsionOf_toral_iff`,
`PaperLib.AlgebraicTopology.CyclicGysin.torsionOf_toral_eq_coker`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuSmash`,
`PaperLib.AlgebraicTopology.CyclicGysin.kunnethInl`,
`PaperLib.AlgebraicTopology.CyclicGysin.kunnethShortComplex_shortExact`,
`PaperLib.AlgebraicTopology.CyclicGysin.torsionOf_kunnethInl_toral`,
`PaperLib.AlgebraicTopology.CyclicGysin.prime_pow_add_smul_kuCyclicGen_eq_zero`,
`PaperLib.AlgebraicTopology.CyclicGysin.prime_pow_smul_kuCyclicGen_eq_zero`,
`PaperLib.AlgebraicTopology.CyclicGysin.prime_pow_add_smul_bracket_eq_zero`.

## References

* M. F. Atiyah, *Characters and cohomology of finite groups*, Publ. Math. IHÉS **9** (1961),
  23--64, doi:10.1007/bf02698718.
* D. Quillen, *Elementary proofs of some results of cobordism theory using Steenrod operations*,
  Adv. Math. **7** (1971), 29--56, doi:10.1016/0001-8708(71)90041-7.
* J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
* R. R. Bruner and J. P. C. Greenlees, *Connective Real K-Theory of Finite Groups*,
  Mathematical Surveys and Monographs **169**, American Mathematical Society, 2010,
  doi:10.1090/surv/169.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicTopology.CyclicGysin

private lemma sum_range_eq_of_zero {M : Type*} [AddCommMonoid M] {f : ℕ → M} {a b : ℕ}
    (ha : ∀ t, a ≤ t → f t = 0) (hb : ∀ t, b ≤ t → f t = 0) :
    ∑ t ∈ Finset.range a, f t = ∑ t ∈ Finset.range b, f t := by
  rcases le_total a b with h | h
  · exact Finset.sum_subset (Finset.range_mono h) fun t _ ht ↦
      ha t (not_lt.mp (by simpa [Finset.mem_range] using ht))
  · exact (Finset.sum_subset (Finset.range_mono h) fun t _ ht ↦
      hb t (not_lt.mp (by simpa [Finset.mem_range] using ht))).symm

/-! ### Section 1: Coefficient ring, free module $F$, shift operators, and polynomial action -/
section FreeAndShifts

/-- Coefficient ring $ku_* = R_0[v]$ modeled directly as `Polynomial R₀`. -/
abbrev kuCoeff (R₀ : Type u) [CommRing R₀] := Polynomial R₀

/-- Free $ku_*$-module $F = \bigoplus_{i \ge 1} ku_* \alpha_i$ modeled as `ℕ →₀ kuCoeff R₀`. -/
abbrev kuFree (R₀ : Type u) [CommRing R₀] := ℕ →₀ kuCoeff R₀

variable (R₀ : Type u) [CommRing R₀]

/-- Canonical 1-based basis generator $\alpha_i \in F$ ($\alpha_0 = 0$, $\alpha_{i+1} = e_i$). -/
@[expose] noncomputable def kuGen (i : ℕ) : kuFree R₀ :=
  if i = 0 then 0 else Finsupp.single (i - 1) 1

theorem kuGen_def (i : ℕ) : kuGen R₀ i = if i = 0 then 0 else Finsupp.single (i - 1) 1 := rfl

@[simp] theorem kuGen_zero : kuGen R₀ 0 = 0 := by simp [kuGen]

@[simp] theorem kuGen_succ (i : ℕ) : kuGen R₀ (i + 1) = Finsupp.single i 1 := by simp [kuGen]

/-- Raw index shift $S_{\mathrm{raw}} \colon F \to F$ with `(rawShift R₀ x) k = x (k + 1)`. -/
@[expose] noncomputable def rawShift : kuFree R₀ →ₗ[kuCoeff R₀] kuFree R₀ where
  toFun x := x.comapDomain Nat.succ Nat.succ_injective.injOn
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp

@[simp] theorem rawShift_apply (x : kuFree R₀) (k : ℕ) : rawShift R₀ x k = x (k + 1) := rfl

@[simp] theorem rawShift_pow_apply (m : ℕ) (x : kuFree R₀) (k : ℕ) :
    (rawShift R₀ ^ m) x k = x (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, rawShift_apply, ih, add_assoc, add_comm 1 m]

@[simp] theorem rawShift_kuGen (i : ℕ) : rawShift R₀ (kuGen R₀ i) = kuGen R₀ (i - 1) := by
  refine Finsupp.ext fun k ↦ ?_; cases i with
  | zero => simp
  | succ i => cases i <;> simp [Finsupp.single_apply]

@[simp] theorem rawShift_pow_kuGen (k i : ℕ) :
    (rawShift R₀ ^ k) (kuGen R₀ i) = kuGen R₀ (i - k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, rawShift_kuGen, Nat.sub_sub]

/-- Bott-weighted shift $S = v \cdot S_{\mathrm{raw}} \colon F \to F$. -/
@[expose] noncomputable def vShift : kuFree R₀ →ₗ[kuCoeff R₀] kuFree R₀ :=
  (Polynomial.X : kuCoeff R₀) • rawShift R₀

theorem vShift_def : vShift R₀ = (Polynomial.X : kuCoeff R₀) • rawShift R₀ := rfl

@[simp] theorem vShift_apply (x : kuFree R₀) (k : ℕ) :
    vShift R₀ x k = Polynomial.X * x (k + 1) := rfl

theorem vShift_pow_eq (m : ℕ) :
    vShift R₀ ^ m = ((Polynomial.X : kuCoeff R₀) ^ m) • (rawShift R₀ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ ?_
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, vShift_def]
    simp [pow_succ', mul_assoc, mul_left_comm]

@[simp] theorem vShift_pow_apply (m : ℕ) (x : kuFree R₀) (k : ℕ) :
    (vShift R₀ ^ m) x k = Polynomial.X ^ m * x (k + m) := by rw [vShift_pow_eq]; simp

@[simp] theorem vShift_kuGen (i : ℕ) :
    vShift R₀ (kuGen R₀ i) = (Polynomial.X : kuCoeff R₀) • kuGen R₀ (i - 1) := by simp [vShift]

@[simp] theorem vShift_pow_kuGen (t i : ℕ) :
    (vShift R₀ ^ t) (kuGen R₀ i) = ((Polynomial.X : kuCoeff R₀) ^ t) • kuGen R₀ (i - t) := by
  rw [vShift_pow_eq, LinearMap.smul_apply, rawShift_pow_kuGen]

theorem vShift_pow_eq_zero_of_support_lt {x : kuFree R₀} {N : ℕ}
    (hx : ∀ k, N ≤ k → x k = 0) : (vShift R₀ ^ N) x = 0 := by
  ext k; simp [hx (k + N) (by omega)]

/-- Polynomial action on $F$ for $f \in R_0[X]$, evaluating at $S = v \cdot S_{\mathrm{raw}}$. -/
@[expose] noncomputable def polyOpR (f : Polynomial R₀) : kuFree R₀ →ₗ[kuCoeff R₀] kuFree R₀ :=
  Polynomial.aeval (vShift R₀) (f.map Polynomial.C)

/-- Polynomial action on $F$ for $f \in \mathbb{Z}[X]$, evaluating at $S$. -/
@[expose] noncomputable def polyOp (f : Polynomial ℤ) : kuFree R₀ →ₗ[kuCoeff R₀] kuFree R₀ :=
  polyOpR R₀ (f.map (Int.castRingHom R₀))

theorem polyOpR_def (f : Polynomial R₀) :
    polyOpR R₀ f = Polynomial.aeval (vShift R₀) (f.map Polynomial.C) := rfl

theorem polyOp_eq_polyOpR (f : Polynomial ℤ) :
    polyOp R₀ f = polyOpR R₀ (f.map (Int.castRingHom R₀)) := rfl

theorem polyOp_eq_aeval (f : Polynomial ℤ) : polyOp R₀ f = Polynomial.aeval (vShift R₀) f := by
  rw [polyOp, polyOpR, Polynomial.map_map]; induction f using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    exact LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by
      simp [Polynomial.aeval_monomial, Polynomial.map_monomial]

@[simp] theorem polyOpR_zero : polyOpR R₀ 0 = 0 := by simp [polyOpR]

@[simp] theorem polyOpR_one : polyOpR R₀ 1 = 1 := by simp [polyOpR]

@[simp] theorem polyOpR_X : polyOpR R₀ Polynomial.X = vShift R₀ := by simp [polyOpR]

theorem polyOpR_add (f g : Polynomial R₀) : polyOpR R₀ (f + g) = polyOpR R₀ f + polyOpR R₀ g := by
  simp [polyOpR]

theorem polyOpR_sub (f g : Polynomial R₀) : polyOpR R₀ (f - g) = polyOpR R₀ f - polyOpR R₀ g := by
  simp [polyOpR]

theorem polyOpR_mul (f g : Polynomial R₀) :
    polyOpR R₀ (f * g) = (polyOpR R₀ f).comp (polyOpR R₀ g) := by
  simp [polyOpR, Module.End.mul_eq_comp]

theorem polyOpR_pow (f : Polynomial R₀) (k : ℕ) : polyOpR R₀ (f ^ k) = polyOpR R₀ f ^ k := by
  simp [polyOpR]

theorem polyOpR_apply (f : Polynomial R₀) (x : kuFree R₀) (k : ℕ) :
    polyOpR R₀ f x k = ∑ t ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (f.coeff t) * Polynomial.X ^ t * x (k + t) := by
  conv_lhs => rw [f.as_sum_range]
  rw [polyOpR, Polynomial.map_sum, map_sum, LinearMap.sum_apply, Finset.sum_apply']
  exact Finset.sum_congr rfl fun t _ ↦ by
    simp [Polynomial.map_monomial, Polynomial.aeval_monomial, Module.algebraMap_end_apply,
      mul_assoc]

theorem polyOpR_comm_rawShift (f : Polynomial R₀) :
    (polyOpR R₀ f).comp (rawShift R₀) = (rawShift R₀).comp (polyOpR R₀ f) :=
  LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ by simp [polyOpR_apply, add_right_comm]

@[simp] theorem polyOp_zero : polyOp R₀ 0 = 0 := by simp [polyOp]

@[simp] theorem polyOp_one : polyOp R₀ 1 = 1 := by simp [polyOp]

@[simp] theorem polyOp_X : polyOp R₀ Polynomial.X = vShift R₀ := by simp [polyOp]

theorem polyOp_add (f g : Polynomial ℤ) : polyOp R₀ (f + g) = polyOp R₀ f + polyOp R₀ g := by
  simp [polyOp, polyOpR_add]

theorem polyOp_mul (f g : Polynomial ℤ) : polyOp R₀ (f * g) = (polyOp R₀ f).comp (polyOp R₀ g) := by
  simp [polyOp, polyOpR_mul]

theorem polyOp_comm (f g : Polynomial ℤ) :
    (polyOp R₀ f).comp (polyOp R₀ g) = (polyOp R₀ g).comp (polyOp R₀ f) := by
  rw [← polyOp_mul, ← polyOp_mul, mul_comm]

theorem polyOp_comm_rawShift (f : Polynomial ℤ) :
    (polyOp R₀ f).comp (rawShift R₀) = (rawShift R₀).comp (polyOp R₀ f) :=
  polyOpR_comm_rawShift R₀ _

theorem polyOp_kuGen_range_deg (f : Polynomial ℤ) (i : ℕ) :
    polyOp R₀ f (kuGen R₀ i) = ∑ t ∈ Finset.range (f.natDegree + 1),
      (f.coeff t : kuCoeff R₀) • (((Polynomial.X : kuCoeff R₀) ^ t) • kuGen R₀ (i - t)) := by
  rw [polyOp_eq_aeval]; conv_lhs => rw [f.as_sum_range]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.ext fun _ ↦ by
    simp [Polynomial.aeval_monomial, zsmul_eq_mul, smul_eq_mul, mul_left_comm]

theorem polyOp_kuGen (f : Polynomial ℤ) (i : ℕ) :
    polyOp R₀ f (kuGen R₀ i) = ∑ t ∈ Finset.range i,
      (f.coeff t : kuCoeff R₀) • (((Polynomial.X : kuCoeff R₀) ^ t) • kuGen R₀ (i - t)) :=
  (polyOp_kuGen_range_deg R₀ f i).trans <| sum_range_eq_of_zero
    (fun t ht ↦ by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero,
      zero_smul])
    (fun t ht ↦ by rw [Nat.sub_eq_zero_of_le ht, kuGen_zero, smul_zero, smul_zero])

/-- If $f(0) \in R_0$ is a non-zero-divisor, then `polyOpR R₀ f` is injective on $F$. -/
theorem polyOpR_injective {f : Polynomial R₀} (h0 : f.coeff 0 ∈ nonZeroDivisors R₀) :
    Function.Injective (polyOpR R₀ f) := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hne
  have hsupp : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  set m := x.support.max' hsupp
  have hval : polyOpR R₀ f x m = 0 := by rw [hx]; rfl
  rw [polyOpR_apply, Finset.sum_eq_single 0] at hval
  · simp only [pow_zero, mul_one, add_zero] at hval
    apply Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp); ext d
    have hd : f.coeff 0 * (x m).coeff d = 0 := by
      simpa [Polynomial.coeff_C_mul] using congrArg (fun p ↦ p.coeff d) hval
    exact (mem_nonZeroDivisors_iff_right.mp h0) _ (mul_comm ((x m).coeff d) (f.coeff 0) ▸ hd)
  · intro t _ ht0
    have hnot : m + t ∉ x.support := fun hm ↦ (not_lt.mpr (Finset.le_max' _ _ hm)) (by omega)
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- If $(f(0) : R_0)$ is a non-zero-divisor, then `polyOp R₀ f` is injective on $F$. -/
theorem polyOp_injective {f : Polynomial ℤ}
    (h0 : ((f.coeff 0 : ℤ) : R₀) ∈ nonZeroDivisors R₀) :
    Function.Injective (polyOp R₀ f) :=
  polyOpR_injective R₀ (by simpa [Polynomial.coeff_map] using h0)

end FreeAndShifts

/-! ### Section 2: Gysin differential $\partial_n$, cyclic $ku$-homology, and truncated inversion -/
section GysinAndCyclic

variable (R₀ : Type u) [CommRing R₀]

/-- The Gysin differential $\partial_n = B_{p,n}(S) \colon F \to F$. -/
@[expose] noncomputable def gysinDiff (p n : ℕ) : kuFree R₀ →ₗ[kuCoeff R₀] kuFree R₀ :=
  polyOp R₀ (Polynomial.shiftedBinomPoly p n)

theorem gysinDiff_def (p n : ℕ) :
    gysinDiff R₀ p n = polyOp R₀ (Polynomial.shiftedBinomPoly p n) := rfl

theorem gysinDiff_kuGen (p n i : ℕ) :
    gysinDiff R₀ p n (kuGen R₀ i) = ∑ t ∈ Finset.range (p ^ n),
      (((p ^ n).choose (t + 1) : ℕ) : kuCoeff R₀) •
        (((Polynomial.X : kuCoeff R₀) ^ t) • kuGen R₀ (i - t)) := by
  rw [gysinDiff_def, polyOp_kuGen_range_deg]; simp_rw [Polynomial.coeff_shiftedBinomPoly,
    Int.cast_natCast]
  exact sum_range_eq_of_zero
    (fun t ht ↦ by
      have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (p := Polynomial.shiftedBinomPoly p n)
        (n := t) (by omega)
      rw [Polynomial.coeff_shiftedBinomPoly] at hc
      rw [show (p ^ n).choose (t + 1) = 0 by exact_mod_cast hc, Nat.cast_zero, zero_smul])
    (fun t ht ↦ by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul])

theorem gysinDiff_injective [IsDomain R₀] [CharZero R₀] {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    Function.Injective (gysinDiff R₀ p n) := by
  apply polyOp_injective
  rw [Polynomial.coeff_zero_shiftedBinomPoly, mem_nonZeroDivisors_iff_ne_zero]
  exact_mod_cast pow_ne_zero n hp

theorem gysinDiff_injective_atPrime {p : ℕ} [hp : Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (n : ℕ) :
    Function.Injective (gysinDiff R₀ p n) := by
  have _ : IsDomain R₀ := IsLocalization.AtPrime.isDomain_of_int_span_prime (p := p) R₀
  have _ : CharZero R₀ := ⟨fun a b hab ↦ by
    have h1 : ((a : ℤ) : R₀) = ((b : ℤ) : R₀) := by exact_mod_cast hab
    exact_mod_cast IsLocalization.AtPrime.intCast_injective (p := p) R₀ h1⟩
  exact gysinDiff_injective R₀ hp.out.ne_zero n

/-- Cyclic connective $K$-theory module $ku_*(B\mathbb{Z}_{p^n}) = F / \mathrm{im}(\partial_n)$. -/
abbrev kuCyclic (p n : ℕ) := kuFree R₀ ⧸ LinearMap.range (gysinDiff R₀ p n)

/-- Canonical generator $e_{i,n} \in ku_*(B\mathbb{Z}_{p^n})$. -/
@[expose] noncomputable def kuCyclicGen (p n i : ℕ) : kuCyclic R₀ p n :=
  Submodule.Quotient.mk (kuGen R₀ i)

theorem kuCyclicGen_def (p n i : ℕ) :
    kuCyclicGen R₀ p n i = Submodule.Quotient.mk (kuGen R₀ i) := rfl

@[simp] theorem kuCyclicGen_zero (p n : ℕ) : kuCyclicGen R₀ p n 0 = 0 := by simp [kuCyclicGen]

/-- The bottom toral class $e_{1,n} \in ku_*(B\mathbb{Z}_{p^n})$. -/
@[expose] noncomputable def kuToral (p n : ℕ) : kuCyclic R₀ p n := kuCyclicGen R₀ p n 1

theorem kuToral_def (p n : ℕ) : kuToral R₀ p n = kuCyclicGen R₀ p n 1 := rfl

/-- Raw shift operator induced on $ku_*(B\mathbb{Z}_{p^n})$. -/
@[expose] noncomputable def rawShiftQuot (p n : ℕ) :
    kuCyclic R₀ p n →ₗ[kuCoeff R₀] kuCyclic R₀ p n :=
  Submodule.mapQ _ _ (rawShift R₀) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨rawShift R₀ x,
      LinearMap.congr_fun (polyOp_comm_rawShift R₀ (Polynomial.shiftedBinomPoly p n)) x⟩)

@[simp] theorem rawShiftQuot_mk (p n : ℕ) (x : kuFree R₀) :
    rawShiftQuot R₀ p n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (rawShift R₀ x) := rfl

@[simp] theorem rawShiftQuot_pow_mk (p n k : ℕ) (x : kuFree R₀) :
    (rawShiftQuot R₀ p n ^ k) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((rawShift R₀ ^ k) x) := by
  induction k with | zero => rfl | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, rawShiftQuot_mk]

@[simp] theorem rawShiftQuot_kuCyclicGen (p n i : ℕ) :
    rawShiftQuot R₀ p n (kuCyclicGen R₀ p n i) = kuCyclicGen R₀ p n (i - 1) := by simp [kuCyclicGen]

@[simp] theorem rawShiftQuot_pow_kuCyclicGen (p n k i : ℕ) :
    (rawShiftQuot R₀ p n ^ k) (kuCyclicGen R₀ p n i) = kuCyclicGen R₀ p n (i - k) := by
  simp [kuCyclicGen]

/-- Bott-weighted shift operator $S = v \cdot S_{\mathrm{raw}}$ on $ku_*(B\mathbb{Z}_{p^n})$. -/
@[expose] noncomputable def vShiftQuot (p n : ℕ) :
    kuCyclic R₀ p n →ₗ[kuCoeff R₀] kuCyclic R₀ p n :=
  (Polynomial.X : kuCoeff R₀) • rawShiftQuot R₀ p n

@[simp] theorem vShiftQuot_mk (p n : ℕ) (x : kuFree R₀) :
    vShiftQuot R₀ p n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (vShift R₀ x) := rfl

@[simp] theorem vShiftQuot_pow_mk (p n k : ℕ) (x : kuFree R₀) :
    (vShiftQuot R₀ p n ^ k) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((vShift R₀ ^ k) x) := by
  induction k with | zero => rfl | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, vShiftQuot_mk]

@[simp] theorem vShiftQuot_kuCyclicGen (p n i : ℕ) :
    vShiftQuot R₀ p n (kuCyclicGen R₀ p n i) =
      (Polynomial.X : kuCoeff R₀) • kuCyclicGen R₀ p n (i - 1) := by simp [vShiftQuot]

@[simp] theorem vShiftQuot_pow_kuCyclicGen (p n t i : ℕ) :
    (vShiftQuot R₀ p n ^ t) (kuCyclicGen R₀ p n i) =
      ((Polynomial.X : kuCoeff R₀) ^ t) • kuCyclicGen R₀ p n (i - t) := by
  rw [kuCyclicGen_def, vShiftQuot_pow_mk, vShift_pow_kuGen]; rfl

/-- Polynomial action of $f \in R_0[X]$ on $ku_*(B\mathbb{Z}_{p^n})$. -/
@[expose] noncomputable def polyOpQuotR (p n : ℕ) (f : Polynomial R₀) :
    kuCyclic R₀ p n →ₗ[kuCoeff R₀] kuCyclic R₀ p n :=
  Polynomial.aeval (vShiftQuot R₀ p n) (f.map Polynomial.C)

/-- Polynomial action of $f \in \mathbb{Z}[X]$ on $ku_*(B\mathbb{Z}_{p^n})$. -/
@[expose] noncomputable def polyOpQuot (p n : ℕ) (f : Polynomial ℤ) :
    kuCyclic R₀ p n →ₗ[kuCoeff R₀] kuCyclic R₀ p n :=
  polyOpQuotR R₀ p n (f.map (Int.castRingHom R₀))

@[simp] theorem polyOpQuotR_mk (p n : ℕ) (f : Polynomial R₀) (x : kuFree R₀) :
    polyOpQuotR R₀ p n f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (polyOpR R₀ f x) := by
  induction f using Polynomial.induction_on' with
  | add _ _ hg hh =>
    simp only [polyOpQuotR, polyOpR, Polynomial.map_add, map_add, LinearMap.add_apply] at hg hh ⊢
    rw [hg, hh]; rfl
  | monomial _ _ =>
    simp [polyOpQuotR, polyOpR, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Module.algebraMap_end_apply]

@[simp] theorem polyOpQuot_mk (p n : ℕ) (f : Polynomial ℤ) (x : kuFree R₀) :
    polyOpQuot R₀ p n f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (polyOp R₀ f x) :=
  polyOpQuotR_mk R₀ p n _ x

@[simp] theorem polyOpQuotR_one (p n : ℕ) : polyOpQuotR R₀ p n 1 = 1 := by simp [polyOpQuotR]

@[simp] theorem polyOpQuotR_X (p n : ℕ) : polyOpQuotR R₀ p n Polynomial.X = vShiftQuot R₀ p n := by
  simp [polyOpQuotR]

theorem polyOpQuotR_add (p n : ℕ) (f g : Polynomial R₀) :
    polyOpQuotR R₀ p n (f + g) = polyOpQuotR R₀ p n f + polyOpQuotR R₀ p n g := by
  simp [polyOpQuotR]

theorem polyOpQuotR_mul (p n : ℕ) (f g : Polynomial R₀) :
    polyOpQuotR R₀ p n (f * g) = (polyOpQuotR R₀ p n f).comp (polyOpQuotR R₀ p n g) := by
  simp [polyOpQuotR, Module.End.mul_eq_comp]

theorem polyOpQuotR_pow (p n : ℕ) (f : Polynomial R₀) (k : ℕ) :
    polyOpQuotR R₀ p n (f ^ k) = polyOpQuotR R₀ p n f ^ k := by simp [polyOpQuotR]

theorem polyOpQuot_mul (p n : ℕ) (f g : Polynomial ℤ) :
    polyOpQuot R₀ p n (f * g) = (polyOpQuot R₀ p n f).comp (polyOpQuot R₀ p n g) := by
  simp [polyOpQuot, polyOpQuotR_mul]

theorem polyOpQuot_comm (p n : ℕ) (f g : Polynomial ℤ) :
    (polyOpQuot R₀ p n f).comp (polyOpQuot R₀ p n g) =
      (polyOpQuot R₀ p n g).comp (polyOpQuot R₀ p n f) := by
  rw [← polyOpQuot_mul, ← polyOpQuot_mul, mul_comm]

theorem gysinDiff_quot_eq_zero (p n : ℕ) :
    polyOpQuot R₀ p n (Polynomial.shiftedBinomPoly p n) = 0 := by
  refine LinearMap.ext fun x ↦ ?_; induction x using Submodule.Quotient.induction_on with
  | _ y => rw [polyOpQuot_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨y, rfl⟩

theorem shiftedBinomPoly_quot_eq_zero_of_le (p : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    polyOpQuot R₀ p n (Polynomial.shiftedBinomPoly p m) = 0 := by
  obtain ⟨_, hq⟩ := Polynomial.shiftedBinomPoly_dvd_of_le p hnm
  rw [hq, polyOpQuot_mul, gysinDiff_quot_eq_zero, LinearMap.zero_comp]

theorem cyclotomic_prod_quot_eq_zero (p : ℕ) :
    (polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 1)).comp
      (polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 2)) = 0 := by
  rw [← polyOpQuot_mul, ← Polynomial.shiftedBinomPoly_two_eq, gysinDiff_quot_eq_zero]

theorem gysin_relation_kuCyclic (p n j : ℕ) :
    ∑ t ∈ Finset.range (p ^ n),
      (((p ^ n).choose (t + 1) : ℕ) : kuCoeff R₀) •
        (((Polynomial.X : kuCoeff R₀) ^ t) • kuCyclicGen R₀ p n (j - t)) = 0 := by
  have h := LinearMap.congr_fun (gysinDiff_quot_eq_zero R₀ p n) (kuCyclicGen R₀ p n j)
  rw [kuCyclicGen_def, polyOpQuot_mk, LinearMap.zero_apply] at h
  change (LinearMap.range (gysinDiff R₀ p n)).mkQ (gysinDiff R₀ p n (kuGen R₀ j)) = 0 at h
  rw [gysinDiff_kuGen, map_sum] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by simp only [map_smul]; rfl).trans h

/-- Explicit finite truncated inverse polynomial for $U \in R_0[X]$ with unit constant term. -/
@[expose] noncomputable def truncInvPoly (U : Polynomial R₀) (N : ℕ) : Polynomial R₀ :=
  Polynomial.C (Ring.inverse (U.coeff 0)) *
    ∑ k ∈ Finset.range N, (1 - Polynomial.C (Ring.inverse (U.coeff 0)) * U) ^ k

theorem truncInvPoly_def (U : Polynomial R₀) (N : ℕ) :
    truncInvPoly R₀ U N = Polynomial.C (Ring.inverse (U.coeff 0)) *
      ∑ k ∈ Finset.range N, (1 - Polynomial.C (Ring.inverse (U.coeff 0)) * U) ^ k := rfl

theorem mul_truncInvPoly_eq_one_sub (U : Polynomial R₀) (N : ℕ) :
    U * truncInvPoly R₀ U N = 1 - (1 - Polynomial.C (Ring.inverse (U.coeff 0)) * U) ^ N := by
  set r : Polynomial R₀ := 1 - Polynomial.C (Ring.inverse (U.coeff 0)) * U
  have hg : (r - 1) * ∑ k ∈ Finset.range N, r ^ k = r ^ N - 1 := by rw [mul_comm, geom_sum_mul]
  have h1r : 1 - r = U * Polynomial.C (Ring.inverse (U.coeff 0)) := by simp [r, mul_comm]
  rw [truncInvPoly_def, ← mul_assoc, ← h1r]; linear_combination -hg

theorem X_pow_dvd_one_sub_mul_truncInvPoly {U : Polynomial R₀} (hu : IsUnit (U.coeff 0)) (N : ℕ) :
    Polynomial.X ^ N ∣ (1 - U * truncInvPoly R₀ U N) := by
  rw [mul_truncInvPoly_eq_one_sub, sub_sub_cancel]; refine pow_dvd_pow_of_dvd ?_ N
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
    Polynomial.coeff_C_mul, mul_comm, Ring.mul_inverse_cancel _ hu, sub_self]

theorem coeff_mul_truncInvPoly_zero {U : Polynomial R₀} (hu : IsUnit (U.coeff 0))
    {N : ℕ} (hN : 1 ≤ N) : (U * truncInvPoly R₀ U N).coeff 0 = 1 := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_one_sub_mul_truncInvPoly R₀ hu N
  have h0 : (1 - U * truncInvPoly R₀ U N).coeff 0 = 0 := by
    rw [hQ, Polynomial.coeff_X_pow_mul']; simp [show ¬ N ≤ 0 by omega]
  rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero, sub_eq_zero] at h0; exact h0.symm

theorem coeff_mul_truncInvPoly_of_lt {U : Polynomial R₀} (hu : IsUnit (U.coeff 0))
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) : (U * truncInvPoly R₀ U N).coeff k = 0 := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_one_sub_mul_truncInvPoly R₀ hu N
  have hk : (1 - U * truncInvPoly R₀ U N).coeff k = 0 := by
    rw [hQ, Polynomial.coeff_X_pow_mul']; simp [show ¬ N ≤ k by omega]
  rw [Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_sub, neg_eq_zero] at hk; exact hk

private lemma aeval_truncInv_left {M : Type*} [AddCommGroup M] [Module (kuCoeff R₀) M]
    (S : M →ₗ[kuCoeff R₀] M) {U : Polynomial R₀} (hu : IsUnit (U.coeff 0)) {N : ℕ}
    {x : M} (hx : (S ^ N) x = 0) :
    Polynomial.aeval S ((truncInvPoly R₀ U N).map Polynomial.C)
      (Polynomial.aeval S (U.map Polynomial.C) x) = x := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_one_sub_mul_truncInvPoly R₀ hu N
  have h : Polynomial.aeval S ((1 - truncInvPoly R₀ U N * U).map Polynomial.C) x = 0 := by
    rw [mul_comm, hQ, mul_comm, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_X, mul_apply_eq_comp, hx, map_zero]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_sub, map_one, map_mul,
    LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp, sub_eq_zero] at h
  exact h.symm

theorem polyOpR_truncInvPoly_left {U : Polynomial R₀} (hu : IsUnit (U.coeff 0)) {N : ℕ}
    {x : kuFree R₀} (hx : (vShift R₀ ^ N) x = 0) :
    polyOpR R₀ (truncInvPoly R₀ U N) (polyOpR R₀ U x) = x :=
  aeval_truncInv_left R₀ (vShift R₀) hu hx

theorem polyOpQuotR_truncInvPoly_left {p n N : ℕ} {U : Polynomial R₀} (hu : IsUnit (U.coeff 0))
    {x : kuCyclic R₀ p n} (hx : (vShiftQuot R₀ p n ^ N) x = 0) :
    polyOpQuotR R₀ p n (truncInvPoly R₀ U N) (polyOpQuotR R₀ p n U x) = x :=
  aeval_truncInv_left R₀ (vShiftQuot R₀ p n) hu hx

private lemma vShiftQuot_pow_comm_polyOpQuotR {p n k : ℕ} (f : Polynomial R₀) :
    (vShiftQuot R₀ p n ^ k).comp (polyOpQuotR R₀ p n f) =
      (polyOpQuotR R₀ p n f).comp (vShiftQuot R₀ p n ^ k) := by
  rw [← polyOpQuotR_X, ← polyOpQuotR_pow, ← polyOpQuotR_mul, ← polyOpQuotR_mul, mul_comm]

/-- Eisenstein $p$-inversion on $ku_*(B\mathbb{Z}_{p^2})$ for elements killed by $S^N$. -/
theorem prime_smul_shiftedCyclo_one_eq_neg_truncInv {p N : ℕ} (hp : p.Prime)
    {x : kuCyclic R₀ p 2} (hx : (vShiftQuot R₀ p 2 ^ N) x = 0) :
    let W₂ : Polynomial R₀ := (Polynomial.shiftedCycloRestPoly p 2).map (Int.castRingHom R₀)
    ((p : ℕ) : kuCoeff R₀) • polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 1) x =
      -(polyOpQuotR R₀ p 2 (truncInvPoly R₀ W₂ N)
        ((vShiftQuot R₀ p 2 ^ (p * (p - 1)))
          (polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 1) x))) := by
  intro W₂; set y := polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 1) x
  have hy_nil : (vShiftQuot R₀ p 2 ^ N) y = 0 := by
    simpa [y, polyOpQuot, hx] using LinearMap.congr_fun
      (vShiftQuot_pow_comm_polyOpQuotR R₀ (p := p) (n := 2) (k := N)
        ((Polynomial.shiftedCycloPoly p 1).map (Int.castRingHom R₀))) x
  have hW₂ : IsUnit (W₂.coeff 0) := by
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_shiftedCycloRestPoly hp (by decide), map_one]
    exact isUnit_one
  have hprod : polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 2) y = 0 := by
    have h0 := LinearMap.congr_fun (cyclotomic_prod_quot_eq_zero R₀ p) x
    rw [polyOpQuot_comm] at h0; simpa [y] using h0
  have heis := Polynomial.shiftedCycloPoly_eq_prime_mul_rest_add_X_pow hp (m := 2) (by decide)
  simp only [show 2 - 1 = 1 by decide, pow_one] at heis
  rw [heis, polyOpQuot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_natCast, Polynomial.map_X, polyOpQuotR_add, polyOpQuotR_mul, polyOpQuotR_pow,
    polyOpQuotR_X, LinearMap.add_apply, LinearMap.comp_apply] at hprod
  have hmapP : polyOpQuotR R₀ p 2 (p : Polynomial R₀) = ((p : ℕ) : kuCoeff R₀) • LinearMap.id :=
    LinearMap.ext fun _ ↦ by simp [polyOpQuotR, Nat.cast_smul_eq_nsmul]
  rw [hmapP, LinearMap.smul_apply, LinearMap.id_apply, ← map_smul, add_eq_zero_iff_eq_neg] at hprod
  have hpy_nil : (vShiftQuot R₀ p 2 ^ N) (((p : ℕ) : kuCoeff R₀) • y) = 0 := by
    rw [map_smul, hy_nil, smul_zero]
  rw [← polyOpQuotR_truncInvPoly_left R₀ hW₂ hpy_nil, hprod, map_neg]

/-- $m$-fold iterated Eisenstein inversion on $ku_*(B\mathbb{Z}_{p^2})$. -/
theorem prime_pow_smul_shiftedCyclo_one_eq {p N : ℕ} (hp : p.Prime)
    {x : kuCyclic R₀ p 2} (hx : (vShiftQuot R₀ p 2 ^ N) x = 0) (m : ℕ) :
    let W₂ : Polynomial R₀ := (Polynomial.shiftedCycloRestPoly p 2).map (Int.castRingHom R₀)
    ((p : kuCoeff R₀) ^ m) • polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 1) x =
      (-1 : kuCoeff R₀) ^ m •
        (polyOpQuotR R₀ p 2 (truncInvPoly R₀ W₂ N ^ m)
          ((vShiftQuot R₀ p 2 ^ (m * (p * (p - 1))))
            (polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 1) x))) := by
  intro W₂; set y := polyOpQuot R₀ p 2 (Polynomial.shiftedCycloPoly p 1) x
  induction m with
  | zero => simp [y]
  | succ m ih =>
    have hstep := prime_smul_shiftedCyclo_one_eq_neg_truncInv R₀ hp hx; dsimp only at hstep
    rw [pow_succ', mul_smul, ih, smul_comm (p : kuCoeff R₀),
      ← map_smul (polyOpQuotR R₀ p 2 (truncInvPoly R₀ W₂ N ^ m)) (p : kuCoeff R₀),
      ← map_smul (vShiftQuot R₀ p 2 ^ (m * (p * (p - 1)))) (p : kuCoeff R₀), hstep]
    simp only [map_neg, smul_neg]
    have hcomm := LinearMap.congr_fun
      (vShiftQuot_pow_comm_polyOpQuotR R₀ (k := m * (p * (p - 1))) (truncInvPoly R₀ W₂ N))
      ((vShiftQuot R₀ p 2 ^ (p * (p - 1))) y)
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, ← LinearMap.comp_apply (polyOpQuotR R₀ p 2 (truncInvPoly R₀ W₂ N ^ m)),
      ← polyOpQuotR_mul, ← pow_succ,
      ← mul_apply_eq_comp (vShiftQuot R₀ p 2 ^ (m * (p * (p - 1)))),
      ← pow_add, show m * (p * (p - 1)) + p * (p - 1) = (m + 1) * (p * (p - 1)) by ring]
    rw [show ((-1 : kuCoeff R₀) ^ (m + 1)) = -((-1 : kuCoeff R₀) ^ m) by
      rw [pow_succ, mul_neg_one], neg_smul]

end GysinAndCyclic

/-! ### Section 3: Tensor module, bracket generators, Smith morphisms, and Künneth bridge -/
section TensorAndKunneth

variable (R₀ : Type u) [CommRing R₀]

/-- The tensor module $F \otimes_{ku_*} ku_*(B\mathbb{Z}_{p^n})$. -/
abbrev kuTensor (p n : ℕ) := kuFree R₀ ⊗[kuCoeff R₀] kuCyclic R₀ p n

/-- Bracket generator $[a, b] = \alpha_a \otimes e_{b,n}$. -/
@[expose] noncomputable def bracket (p n a b : ℕ) : kuTensor R₀ p n :=
  kuGen R₀ a ⊗ₜ[kuCoeff R₀] kuCyclicGen R₀ p n b

theorem bracket_def (p n a b : ℕ) :
    bracket R₀ p n a b = kuGen R₀ a ⊗ₜ[kuCoeff R₀] kuCyclicGen R₀ p n b := rfl

@[simp] theorem bracket_zero_left (p n b : ℕ) : bracket R₀ p n 0 b = 0 := by simp [bracket]

@[simp] theorem bracket_zero_right (p n a : ℕ) : bracket R₀ p n a 0 = 0 := by simp [bracket]

/-- The tensor differential $\partial_m \otimes \mathrm{id}$ on `kuTensor`. -/
@[expose] noncomputable def tensorDiff (p m n : ℕ) :
    kuTensor R₀ p n →ₗ[kuCoeff R₀] kuTensor R₀ p n :=
  (gysinDiff R₀ p m).rTensor (kuCyclic R₀ p n)

theorem tensorDiff_def (p m n : ℕ) :
    tensorDiff R₀ p m n = (gysinDiff R₀ p m).rTensor (kuCyclic R₀ p n) := rfl

theorem tensorDiff_bracket (p m n a b : ℕ) :
    tensorDiff R₀ p m n (bracket R₀ p n a b) = ∑ t ∈ Finset.range (p ^ m),
      (((p ^ m).choose (t + 1) : ℕ) : kuCoeff R₀) •
        (((Polynomial.X : kuCoeff R₀) ^ t) • bracket R₀ p n (a - t) b) := by
  rw [tensorDiff_def, bracket_def, LinearMap.rTensor_tmul, gysinDiff_kuGen, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', bracket_def]

/-- Left Bott-weighted shift $S_1 = S \otimes \mathrm{id}$. -/
@[expose] noncomputable def vShiftLeft (p n : ℕ) :
    kuTensor R₀ p n →ₗ[kuCoeff R₀] kuTensor R₀ p n := (vShift R₀).rTensor (kuCyclic R₀ p n)

/-- Right Bott-weighted shift $S_2 = \mathrm{id} \otimes S$. -/
@[expose] noncomputable def vShiftRight (p n : ℕ) :
    kuTensor R₀ p n →ₗ[kuCoeff R₀] kuTensor R₀ p n := (vShiftQuot R₀ p n).lTensor (kuFree R₀)

@[simp] theorem vShiftLeft_bracket (p n a b : ℕ) :
    vShiftLeft R₀ p n (bracket R₀ p n a b) =
      (Polynomial.X : kuCoeff R₀) • bracket R₀ p n (a - 1) b := by
  simp [vShiftLeft, bracket, TensorProduct.smul_tmul']

@[simp] theorem vShiftRight_bracket (p n a b : ℕ) :
    vShiftRight R₀ p n (bracket R₀ p n a b) =
      (Polynomial.X : kuCoeff R₀) • bracket R₀ p n a (b - 1) := by
  simp [vShiftRight, bracket, TensorProduct.tmul_smul]

theorem vShiftLeft_comm_vShiftRight (p n : ℕ) :
    (vShiftLeft R₀ p n).comp (vShiftRight R₀ p n) =
      (vShiftRight R₀ p n).comp (vShiftLeft R₀ p n) :=
  TensorProduct.ext' fun _ _ ↦ by simp [vShiftLeft, vShiftRight]

/-- Smith morphism $\phi_{i,j} = S_{\mathrm{raw}}^i \otimes S_{\mathrm{raw}}^j$. -/
@[expose] noncomputable def smithMap (p n i j : ℕ) :
    kuTensor R₀ p n →ₗ[kuCoeff R₀] kuTensor R₀ p n :=
  TensorProduct.map (rawShift R₀ ^ i) (rawShiftQuot R₀ p n ^ j)

theorem smithMap_def (p n i j : ℕ) :
    smithMap R₀ p n i j = TensorProduct.map (rawShift R₀ ^ i) (rawShiftQuot R₀ p n ^ j) := rfl

@[simp] theorem smithMap_bracket (p n i j a b : ℕ) :
    smithMap R₀ p n i j (bracket R₀ p n a b) = bracket R₀ p n (a - i) (b - j) := by
  simp [smithMap, bracket]

@[simp] theorem smithMap_zero_zero (p n : ℕ) : smithMap R₀ p n 0 0 = LinearMap.id :=
  TensorProduct.ext' fun _ _ ↦ by simp [smithMap]

theorem smithMap_comp_tensorDiff (p m n i j : ℕ) :
    (smithMap R₀ p n i j).comp (tensorDiff R₀ p m n) =
      (tensorDiff R₀ p m n).comp (smithMap R₀ p n i j) := by
  apply TensorProduct.ext'; intro x y
  simp only [LinearMap.comp_apply, tensorDiff_def, LinearMap.rTensor_tmul, smithMap_def,
    TensorProduct.map_tmul]
  congr 1; induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact (LinearMap.congr_fun
      (polyOp_comm_rawShift R₀ (Polynomial.shiftedBinomPoly p m)) ((rawShift R₀ ^ i) x)).symm

theorem smithMap_comp_smithMap (p n i₁ j₁ i₂ j₂ : ℕ) :
    (smithMap R₀ p n i₁ j₁).comp (smithMap R₀ p n i₂ j₂) =
      smithMap R₀ p n (i₁ + i₂) (j₁ + j₂) :=
  TensorProduct.ext' fun _ _ ↦ by simp [smithMap, pow_add]

/-- Cokernel identification via `LinearMap.rTensorCokerEquiv`. -/
noncomputable def kuTensorCokerEquiv (p m n : ℕ) :
    (kuTensor R₀ p n ⧸ LinearMap.range (tensorDiff R₀ p m n)) ≃ₗ[kuCoeff R₀]
      kuCyclic R₀ p m ⊗[kuCoeff R₀] kuCyclic R₀ p n :=
  (gysinDiff R₀ p m).rTensorCokerEquiv (kuCyclic R₀ p n)

/-- Categorical $\mathrm{Tor}_1$ identification with $\ker(\partial_m \otimes \mathrm{id})$. -/
noncomputable def kuTensorKerIsoTorOne (p m n : ℕ) (hd : Function.Injective (gysinDiff R₀ p m)) :
    ((CategoryTheory.Tor (ModuleCat.{u} (kuCoeff R₀)) 1).obj
        (ModuleCat.of (kuCoeff R₀) (kuCyclic R₀ p n))).obj
      (ModuleCat.of (kuCoeff R₀) (kuCyclic R₀ p m)) ≅
      ModuleCat.of (kuCoeff R₀) (LinearMap.ker (tensorDiff R₀ p m n)) :=
  (gysinDiff R₀ p m).torOneIsoKerRTensor hd (kuCyclic R₀ p n)

theorem isZero_kuCyclic_tor_add_two (p m n k : ℕ) (hd : Function.Injective (gysinDiff R₀ p m)) :
    Limits.IsZero (((CategoryTheory.Tor (ModuleCat.{u} (kuCoeff R₀)) (k + 2)).obj
        (ModuleCat.of (kuCoeff R₀) (kuCyclic R₀ p n))).obj
      (ModuleCat.of (kuCoeff R₀) (kuCyclic R₀ p m))) :=
  (gysinDiff R₀ p m).isZero_tor_add_two hd (kuCyclic R₀ p n) k

theorem mem_torsionOf_toral_iff (p m n : ℕ) (c : kuCoeff R₀) :
    c ∈ Ideal.torsionOf (kuCoeff R₀) (kuCyclic R₀ p m ⊗[kuCoeff R₀] kuCyclic R₀ p n)
        (kuToral R₀ p m ⊗ₜ[kuCoeff R₀] kuToral R₀ p n) ↔
      c • bracket R₀ p n 1 1 ∈ LinearMap.range (tensorDiff R₀ p m n) :=
  (gysinDiff R₀ p m).mem_torsionOf_quotient_tmul_iff (kuCyclic R₀ p n)
    (kuGen R₀ 1) (kuToral R₀ p n) c

theorem torsionOf_toral_eq_coker (p m n : ℕ) :
    Ideal.torsionOf (kuCoeff R₀) (kuCyclic R₀ p m ⊗[kuCoeff R₀] kuCyclic R₀ p n)
        (kuToral R₀ p m ⊗ₜ[kuCoeff R₀] kuToral R₀ p n) =
      Ideal.torsionOf (kuCoeff R₀)
        (kuTensor R₀ p n ⧸ LinearMap.range (tensorDiff R₀ p m n))
        (Submodule.Quotient.mk (bracket R₀ p n 1 1)) := by
  ext c; rw [mem_torsionOf_toral_iff, Ideal.mem_torsionOf_quotient_mk_iff]

/-- Split Künneth smash module modeling $ku_*(B\mathbb{Z}_{p^m} \wedge B\mathbb{Z}_{p^n})$. -/
abbrev kuSmash (p m n : ℕ) :=
  (kuCyclic R₀ p m ⊗[kuCoeff R₀] kuCyclic R₀ p n) × LinearMap.ker (tensorDiff R₀ p m n)

/-- Canonical split Künneth inclusion into `kuSmash`. -/
noncomputable def kunnethInl (p m n : ℕ) :
    (kuCyclic R₀ p m ⊗[kuCoeff R₀] kuCyclic R₀ p n) →ₗ[kuCoeff R₀] kuSmash R₀ p m n :=
  (gysinDiff R₀ p m).splitKunnethInl (kuCyclic R₀ p n)

theorem kunnethShortComplex_shortExact (p m n : ℕ) :
    ((gysinDiff R₀ p m).splitKunnethShortComplex (kuCyclic R₀ p n)).ShortExact :=
  (gysinDiff R₀ p m).splitKunnethShortComplex_shortExact (kuCyclic R₀ p n)

theorem torsionOf_kunnethInl_toral (p m n : ℕ) :
    Ideal.torsionOf (kuCoeff R₀) (kuSmash R₀ p m n)
        (kunnethInl R₀ p m n (kuToral R₀ p m ⊗ₜ[kuCoeff R₀] kuToral R₀ p n)) =
      Ideal.torsionOf (kuCoeff R₀) (kuCyclic R₀ p m ⊗[kuCoeff R₀] kuCyclic R₀ p n)
        (kuToral R₀ p m ⊗ₜ[kuCoeff R₀] kuToral R₀ p n) :=
  (gysinDiff R₀ p m).torsionOf_splitKunnethInl (kuCyclic R₀ p n)
    (kuToral R₀ p m ⊗ₜ[kuCoeff R₀] kuToral R₀ p n)

end TensorAndKunneth

/-! ### Section 4: Unconditional $p$-power torsion bounds -/
section TorsionBounds

variable (R₀ : Type u) [CommRing R₀]

private lemma mul_sub_one_le_pow_sub_one {p : ℕ} (hp : 1 ≤ p) :
    ∀ r : ℕ, r * (p - 1) ≤ p ^ r - 1
  | 0 => by simp
  | r + 1 => by
    have ih := mul_sub_one_le_pow_sub_one hp r
    have h3 : p * (p ^ r - 1) + (p - 1) = p ^ (r + 1) - 1 := by
      zify [hp, Nat.one_le_pow r p hp, Nat.one_le_pow (r + 1) p hp]; rw [pow_succ']; ring
    have h2 : p ^ r - 1 ≤ p * (p ^ r - 1) := Nat.le_mul_of_pos_left _ hp
    rw [Nat.add_mul, one_mul]; omega

/-- For prime $p$ and $b \le (k + 1)(p - 1)$, $p^{n+k} e_{b,n} = 0$ over any `CommRing R₀`. -/
theorem prime_pow_add_smul_kuCyclicGen_eq_zero {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ k b : ℕ, b ≤ (k + 1) * (p - 1) →
      ((p ^ (n + k) : ℕ) : kuCoeff R₀) • kuCyclicGen R₀ p n b = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro b; induction b using Nat.strong_induction_on with
    | _ b ihb =>
      intro hb; by_cases hb0 : b = 0
      · rw [hb0, kuCyclicGen_zero, smul_zero]
      have hrel := gysin_relation_kuCyclic R₀ p n b
      have hpos : 0 < p ^ n := pow_pos hp.pos n
      rw [show p ^ n = (p ^ n - 1) + 1 by omega, Finset.sum_range_succ'] at hrel
      simp only [Nat.zero_add, Nat.choose_one_right, pow_zero, one_smul, Nat.sub_zero,
        show p ^ n - 1 + 1 = p ^ n by omega] at hrel
      rw [show ((p ^ (n + k) : ℕ) : kuCoeff R₀) =
          ((p ^ k : ℕ) : kuCoeff R₀) * ((p ^ n : ℕ) : kuCoeff R₀) by
        rw [pow_add, mul_comm, Nat.cast_mul], mul_smul, eq_neg_of_add_eq_zero_right hrel,
        smul_neg, Finset.smul_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht; by_cases hbt : b ≤ t + 1
      · rw [Nat.sub_eq_zero_of_le hbt, kuCyclicGen_zero, smul_zero, smul_zero, smul_zero]
      push Not at hbt; set j := t + 2; set r := padicValNat p j
      have hj1 : 1 ≤ j := by omega
      have hjn : j ≤ p ^ n := by omega
      have hrn : r ≤ n := Nat.padicValNat_le_of_le_prime_pow hp hj1 hjn
      rw [← smul_assoc, smul_eq_mul,
        IsLocalization.AtPrime.natCast_choose_prime_pow_eq (kuCoeff R₀) hp hj1 hjn]
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [show ((p ^ k : ℕ) : kuCoeff R₀) * ((IsLocalization.AtPrime.chooseUnit p n j :
            kuCoeff R₀) * (p : kuCoeff R₀) ^ (n - r)) =
            (IsLocalization.AtPrime.chooseUnit p n j : kuCoeff R₀) *
              ((p ^ (n + k) : ℕ) : kuCoeff R₀) by
          rw [hr0, Nat.sub_zero, Nat.cast_pow, Nat.cast_pow, pow_add]; ring,
          mul_smul, smul_comm ((p ^ (n + k) : ℕ) : kuCoeff R₀),
          ihb (b - (t + 1)) (by omega) (by omega), smul_zero, smul_zero]
      · have hj_ge : p ^ r ≤ j := Nat.le_of_dvd (by omega) <| by
          rw [show r = multiplicity p j from Nat.padicValNat_def]; exact pow_multiplicity_dvd p j
        have hstep : r * (p - 1) ≤ t + 1 := by
          have := mul_sub_one_le_pow_sub_one hp.pos r; omega
        have _hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
        have hrk : r ≤ k := by
          by_contra hgt; push Not at hgt
          have h1 : (k + 1) * (p - 1) ≤ r * (p - 1) := Nat.mul_le_mul_right (p - 1) hgt
          omega
        have hbt_le : b - (t + 1) ≤ (k - r + 1) * (p - 1) := by
          have : (k - r + 1) * (p - 1) + r * (p - 1) = (k + 1) * (p - 1) := by
            rw [← Nat.add_mul, show k - r + 1 + r = k + 1 by omega]
          omega
        rw [show ((p ^ k : ℕ) : kuCoeff R₀) * ((IsLocalization.AtPrime.chooseUnit p n j :
            kuCoeff R₀) * (p : kuCoeff R₀) ^ (n - r)) =
            (IsLocalization.AtPrime.chooseUnit p n j : kuCoeff R₀) *
              ((p ^ (n + (k - r)) : ℕ) : kuCoeff R₀) by
          rw [Nat.cast_pow, Nat.cast_pow, show n + (k - r) = k + (n - r) by omega, pow_add]; ring,
          mul_smul, smul_comm ((p ^ (n + (k - r)) : ℕ) : kuCoeff R₀),
          ihk (k - r) (by omega) (b - (t + 1)) hbt_le, smul_zero, smul_zero]

theorem prime_pow_smul_kuCyclicGen_eq_zero {p : ℕ} (hp : p.Prime) (n b : ℕ) (hb : b ≤ p - 1) :
    ((p ^ n : ℕ) : kuCoeff R₀) • kuCyclicGen R₀ p n b = 0 := by
  simpa using prime_pow_add_smul_kuCyclicGen_eq_zero R₀ hp n 0 b (by simpa using hb)

theorem prime_pow_add_smul_bracket_eq_zero {p : ℕ} (hp : p.Prime) (n k a b : ℕ)
    (hb : b ≤ (k + 1) * (p - 1)) :
    ((p ^ (n + k) : ℕ) : kuCoeff R₀) • bracket R₀ p n a b = 0 := by
  rw [bracket_def, ← TensorProduct.tmul_smul,
    prime_pow_add_smul_kuCyclicGen_eq_zero R₀ hp n k b hb, TensorProduct.tmul_zero]


end TorsionBounds

end PaperLib.AlgebraicTopology.CyclicGysin
