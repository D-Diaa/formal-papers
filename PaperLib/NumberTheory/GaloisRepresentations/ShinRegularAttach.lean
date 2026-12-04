module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Tactic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Algebraic Models for Polarized Galois Representations and Regular Weights

Algebraic and combinatorial abstractions motivated by Shin (2011) on $n$-dimensional
weight-$(n - 1)$ polarized Galois representations attached to regular algebraic
conjugate-self-dual cuspidal automorphic representations of $\mathrm{GL}_n(\mathbb{A}_E)$
over a CM field $E$.

This module does not formalize Shimura varieties, étale cohomology, automorphic forms, or
Chebotarev density. Instead, it formalizes the surrounding algebraic and combinatorial
structures:
* `RegularHodgeWeight`: integer weight pairs $(a, a^c) \in \mathbb{Z}^n \times \mathbb{Z}^n$,
  dominance, conjugate-self-duality, and strict Hodge–Tate shifts;
* `MiddleCohomologyCut`: graded matrix/multiplicity decompositions, alternating power traces,
  middle-degree concentration, and Newton power-sum characteristic polynomial recovery;
* `PolarizedGaloisRep`: matrix representations $G \to \mathrm{GL}_n(K)$ with an automorphism,
  scalar character, and invertible pairing matrix $J \in \mathrm{GL}_n(K)$ satisfying
  weight-$(n - 1)$ polarized duality;
* `FrobeniusSatakeMatch`: weight-$(n - 1)$ norm purity bounds, local Euler factor nonvanishing,
  and CM prime ideal norm identities;
* concrete rank-$2$ and rank-$3$ realizations and sharpness counterexamples.

## References

* S. W. Shin (2011), *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173**, 1645–1741, Theorem 1.2.
* M. Harris and R. Taylor (2001), *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies, vol. 151, Princeton University Press.
* L. Clozel (1991), *Représentations galoisiennes associées aux représentations automorphes
  autoduales de $\mathrm{GL}(n)$*, Publ. Math. Inst. Hautes Études Sci. **73**, 97–145.
* R. E. Kottwitz (1992), *Points on some Shimura varieties over finite fields*,
  J. Amer. Math. Soc. **5**, 373–444, Section 19.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.ShinRegularAttach

open Finset Polynomial
open scoped Matrix NumberField

/-! ### 1. Regular algebraic coherent weights and Hodge–Tate shifts -/

section CoherentWeights

/-- Unconstrained integer weight pair $(a, a^c) \in \mathbb{Z}^n \times \mathbb{Z}^n$; dominance
and conjugate-self-duality are imposed via `IsDominantWeight` and `IsConjSelfDualWeight`. -/
structure RegularHodgeWeight (n : ℕ) where
  /-- Highest-weight coordinates $a = (a_0, \dots, a_{n - 1}) \in \mathbb{Z}^n$ at $\tau$. -/
  weight : Fin n → ℤ
  /-- Highest-weight coordinates $a^c \in \mathbb{Z}^n$ at $\tau \circ c$. -/
  conjWeight : Fin n → ℤ
/-- Componentwise extensionality for `RegularHodgeWeight`. -/
@[scoped ext] theorem regularHodgeWeight_ext {n : ℕ} {W₁ W₂ : RegularHodgeWeight n}
    (hw : W₁.weight = W₂.weight) (hc : W₁.conjWeight = W₂.conjWeight) : W₁ = W₂ := by
  cases W₁
  cases W₂
  congr
/-- Canonical descending-staircase basepoint $a_i = -i$, $a^c_i = n - 1 - i$. -/
scoped instance instInhabitedRegularHodgeWeight {n : ℕ} : Inhabited (RegularHodgeWeight n) :=
  ⟨{ weight := fun i ↦ -(i.1 : ℤ), conjWeight := fun i ↦ (n : ℤ) - 1 - (i.1 : ℤ) }⟩
/-- Strict Hodge–Tate weight $\mathrm{ht}_i(a) = a_i + (n - 1 - i)$ at $\tau$. -/
def hodgeTateShift {n : ℕ} (W : RegularHodgeWeight n) (i : Fin n) : ℤ :=
  W.weight i + ((n : ℤ) - 1 - (i.1 : ℤ))
/-- Strict Hodge–Tate weight $\mathrm{ht}_i(a^c) = a^c_i + (n - 1 - i)$ at $\tau \circ c$. -/
def conjHodgeTateShift {n : ℕ} (W : RegularHodgeWeight n) (i : Fin n) : ℤ :=
  W.conjWeight i + ((n : ℤ) - 1 - (i.1 : ℤ))
/-- Contragredient-conjugate involution $(a, a^c) \mapsto (-a^c_{n - 1 - i}, -a_{n - 1 - i})$. -/
def dualHodgeWeight {n : ℕ} (W : RegularHodgeWeight n) : RegularHodgeWeight n :=
  { weight := fun i ↦ -W.conjWeight (Fin.rev i), conjWeight := fun i ↦ -W.weight (Fin.rev i) }
/-- Conjugate-symmetric character twist shifting `weight` by $+m$ and `conjWeight` by $-m$. -/
def tateTwistWeight {n : ℕ} (W : RegularHodgeWeight n) (m : ℤ) : RegularHodgeWeight n :=
  { weight := fun i ↦ W.weight i + m, conjWeight := fun i ↦ W.conjWeight i - m }
/-- Dominance condition $a_0 \ge \dots \ge a_{n - 1}$ and $a^c_0 \ge \dots \ge a^c_{n - 1}$. -/
def IsDominantWeight {n : ℕ} (W : RegularHodgeWeight n) : Prop :=
  (∀ i j : Fin n, i ≤ j → W.weight j ≤ W.weight i) ∧
    ∀ i j : Fin n, i ≤ j → W.conjWeight j ≤ W.conjWeight i
/-- Conjugate-self-duality symmetry $a^c_i + a_{n - 1 - i} = 0$ across `Fin.rev i`. -/
def IsConjSelfDualWeight {n : ℕ} (W : RegularHodgeWeight n) : Prop :=
  ∀ i : Fin n, W.conjWeight i + W.weight (Fin.rev i) = 0
/-- Simp evaluation of `hodgeTateShift` on an explicit constructor. -/
@[scoped simp] theorem hodgeTateShift_mk {n : ℕ} (a b : Fin n → ℤ) (i : Fin n) :
    hodgeTateShift ⟨a, b⟩ i = a i + ((n : ℤ) - 1 - (i.1 : ℤ)) := rfl
/-- Simp evaluation of `conjHodgeTateShift` on an explicit constructor. -/
@[scoped simp] theorem conjHodgeTateShift_mk {n : ℕ} (a b : Fin n → ℤ) (i : Fin n) :
    conjHodgeTateShift ⟨a, b⟩ i = b i + ((n : ℤ) - 1 - (i.1 : ℤ)) := rfl
/-- Applying `dualHodgeWeight` twice recovers the original `RegularHodgeWeight`. -/
@[scoped simp] theorem dualHodgeWeight_involutive {n : ℕ} (W : RegularHodgeWeight n) :
    dualHodgeWeight (dualHodgeWeight W) = W :=
  regularHodgeWeight_ext (funext fun i ↦ by simp [dualHodgeWeight])
    (funext fun i ↦ by simp [dualHodgeWeight])
/-- Twisting a `RegularHodgeWeight` by $m = 0$ acts as the identity. -/
@[scoped simp] theorem tateTwistWeight_zero {n : ℕ} (W : RegularHodgeWeight n) :
    tateTwistWeight W 0 = W := regularHodgeWeight_ext (funext fun i ↦ by simp [tateTwistWeight])
    (funext fun i ↦ by simp [tateTwistWeight])
/-- Guarded natural-subtraction shift formula and reversed-index identity under $1 \le n$. -/
theorem hodgeTateShift_eq_nat_sub {n : ℕ} (hn : 1 ≤ n) (W : RegularHodgeWeight n) (i : Fin n) :
    hodgeTateShift W i = W.weight i + (((n - 1 : ℕ) : ℤ) - (i.1 : ℤ)) ∧
      (Fin.rev i).1 = n - 1 - i.1 := by
  refine ⟨Int.ofNat_sub hn ▸ rfl, ?_⟩
  rw [Fin.val_rev]
  have hi : i.1 < n := i.isLt
  omega
/-- Step gap $\mathrm{ht}_j(W) + (j - i) \le \mathrm{ht}_i(W)$ and unit gap for $i < j$. -/
theorem hodgeTateShift_step_gap {n : ℕ} {W : RegularHodgeWeight n}
    (hdom : IsDominantWeight W) {i j : Fin n} (hij : i < j) :
    hodgeTateShift W j + ((j.1 : ℤ) - (i.1 : ℤ)) ≤ hodgeTateShift W i ∧
      hodgeTateShift W j + 1 ≤ hodgeTateShift W i := by
  have hle : W.weight j ≤ W.weight i := hdom.1 i j (le_of_lt hij)
  have hij_nat : i.1 < j.1 := hij
  unfold hodgeTateShift
  omega
/-- Dominance of $W$ implies `StrictAnti (hodgeTateShift W)` and `Function.Injective`. -/
theorem strictAnti_hodgeTateShift {n : ℕ} {W : RegularHodgeWeight n} (hdom : IsDominantWeight W) :
    StrictAnti (hodgeTateShift W) ∧ Function.Injective (hodgeTateShift W) := by
  have hsa : StrictAnti (hodgeTateShift W) := fun _ _ hij ↦ by
    have hgap := (hodgeTateShift_step_gap hdom hij).2
    omega
  exact ⟨hsa, hsa.injective⟩
/-- Fixed-point characterization `IsConjSelfDualWeight W ↔ dualHodgeWeight W = W`. -/
theorem isConjSelfDual_iff_dual_eq {n : ℕ} (W : RegularHodgeWeight n) :
    IsConjSelfDualWeight W ↔ dualHodgeWeight W = W := by
  refine ⟨fun hcsd ↦ regularHodgeWeight_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_),
    fun heq i ↦ ?_⟩
  · have hi := hcsd (Fin.rev i)
    rw [Fin.rev_rev] at hi
    dsimp [dualHodgeWeight]
    linarith
  · have hi := hcsd i
    dsimp [dualHodgeWeight]
    linarith
  · have hc := congrFun (congrArg RegularHodgeWeight.conjWeight heq) i
    dsimp [dualHodgeWeight] at hc
    linarith
/-- Dual Hodge–Tate sum $n - 1$ and total Hodge–Tate sum $n(n - 1)$ across $\tau, \tau c$. -/
theorem conjHodgeTateShift_add_and_sum {n : ℕ} {W : RegularHodgeWeight n}
    (hcsd : IsConjSelfDualWeight W) :
    (∀ i : Fin n, conjHodgeTateShift W i + hodgeTateShift W (Fin.rev i) = (n : ℤ) - 1) ∧
      ∑ i : Fin n, (conjHodgeTateShift W i + hodgeTateShift W i) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hpair : ∀ i : Fin n, conjHodgeTateShift W i + hodgeTateShift W (Fin.rev i) = (n : ℤ) - 1 :=
    fun i ↦ by
      have hzero := hcsd i
      have hrev : ((Fin.rev i).1 : ℤ) = (n : ℤ) - 1 - (i.1 : ℤ) := by
        rw [Fin.val_rev]
        have hi : i.1 < n := i.isLt
        omega
      unfold conjHodgeTateShift hodgeTateShift
      rw [hrev]
      linarith
  refine ⟨hpair, ?_⟩
  have hsum_rev : ∑ i : Fin n, hodgeTateShift W i = ∑ i : Fin n, hodgeTateShift W (Fin.rev i) :=
    (Equiv.sum_comp Fin.revPerm (fun i ↦ hodgeTateShift W i)).symm
  rw [sum_add_distrib, hsum_rev, ← sum_add_distrib]
  simp only [hpair, sum_const, card_univ, Fintype.card_fin]
  ring
/-- Conjugate-symmetric Tate twists preserve `IsDominantWeight` and `IsConjSelfDualWeight`. -/
theorem isDominant_and_csd_tateTwist {n : ℕ} {W : RegularHodgeWeight n}
    (hdom : IsDominantWeight W) (hcsd : IsConjSelfDualWeight W) (m : ℤ) :
    IsDominantWeight (tateTwistWeight W m) ∧ IsConjSelfDualWeight (tateTwistWeight W m) := by
  refine ⟨⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
  · have h1 := hdom.1 i j hij
    dsimp [tateTwistWeight]
    linarith
  · have h2 := hdom.2 i j hij
    dsimp [tateTwistWeight]
    linarith
  · have hi := hcsd i
    dsimp [tateTwistWeight]
    linarith

end CoherentWeights

/-! ### 2. Graded Frobenius-trace model and Newton power-sum recovery -/

section MiddleCohomology

/-- Algebraic model of a graded Frobenius-trace decomposition storing degree multiplicities and
$n \times n$ matrix blocks. -/
structure MiddleCohomologyCut (n : ℕ) (K : Type*) where
  /-- Automorphic Hecke eigenspace multiplicity $m_k(\Pi^f)$ in degree $k$. -/
  degMult : Fin (2 * n) → ℕ
  /-- Normalized $n \times n$ Frobenius operator on a single Galois copy in degree $k$. -/
  degFrob : Fin (2 * n) → Matrix (Fin n) (Fin n) K
/-- Componentwise extensionality for `MiddleCohomologyCut`. -/
@[scoped ext] theorem middleCohomologyCut_ext {n : ℕ} {K : Type*} {C₁ C₂ : MiddleCohomologyCut n K}
    (hm : C₁.degMult = C₂.degMult) (hf : C₁.degFrob = C₂.degFrob) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
/-- Non-constant graded basepoint with multiplicity $k + 1$ and concentrated diagonal entry. -/
scoped instance instInhabitedMiddleCohomologyCut {n : ℕ} {K : Type*} [Zero K] [One K] :
    Inhabited (MiddleCohomologyCut n K) :=
  ⟨{ degMult := fun k ↦ k.1 + 1
     degFrob := fun k ↦ Matrix.diagonal (fun i ↦ if i.1 = k.1 then (1 : K) else (0 : K)) }⟩
/-- Guarded middle cohomology degree index $n - 1 \in \mathrm{Fin}(2n)$ under $1 \le n$. -/
def middleCohIndex (n : ℕ) (hn : 1 ≤ n) : Fin (2 * n) := ⟨n - 1, by omega⟩
/-- Middle-degree Frobenius matrix $A_{n - 1} \in M_n(K)$ of `MiddleCohomologyCut`. -/
def middleFrobMatrix {n : ℕ} {K : Type*} (hn : 1 ≤ n) (C : MiddleCohomologyCut n K) :
    Matrix (Fin n) (Fin n) K := C.degFrob (middleCohIndex n hn)
/-- Middle-degree automorphic multiplicity $m_{n - 1}(\Pi^f)$ of `MiddleCohomologyCut`. -/
def middleMultiplicity {n : ℕ} {K : Type*} (hn : 1 ≤ n) (C : MiddleCohomologyCut n K) : ℕ :=
  C.degMult (middleCohIndex n hn)
/-- Alternating virtual power trace $\sum_{k = 0}^{2n - 1} (-1)^k m_k \mathrm{Tr}(A_k^j)$. -/
def lefschetzPowerTrace {n : ℕ} {K : Type*} [CommRing K]
    (C : MiddleCohomologyCut n K) (j : ℕ) : K :=
  ∑ k : Fin (2 * n), (-1 : K) ^ k.1 * (C.degMult k : K) * ((C.degFrob k) ^ j).trace
/-- Sign-rectified middle trace $(-1)^{n - 1} \mathrm{lefschetzPowerTrace}(C, j)$ ($1 \le n$). -/
def signedMiddleTrace {n : ℕ} {K : Type*} [CommRing K]
    (hn : 1 ≤ n) (C : MiddleCohomologyCut n K) (j : ℕ) : K :=
  (-1 : K) ^ (middleCohIndex n hn).1 * lefschetzPowerTrace C j
/-- Concentration in middle degree $n - 1$: $m_{n - 1} \ge 1$ and $m_k = 0$ for all
$k \ne n - 1$. -/
def IsMiddleConcentrated {n : ℕ} {K : Type*} (hn : 1 ≤ n) (C : MiddleCohomologyCut n K) : Prop :=
  1 ≤ middleMultiplicity hn C ∧ ∀ k : Fin (2 * n), k ≠ middleCohIndex n hn → C.degMult k = 0
/-- Underlying natural index of `middleCohIndex n hn` is `n - 1`. -/
@[scoped simp] theorem middleCohIndex_val (n : ℕ) (hn : 1 ≤ n) :
    (middleCohIndex n hn).1 = n - 1 := rfl
/-- For $n \ge 2$, `middleCohIndex` satisfies $1 \le n - 1$ and $(n - 1) + (n - 1) = 2n - 2$. -/
theorem shimura_middleDeg_identities {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ (middleCohIndex n (by omega : 1 ≤ n)).1 ∧
      (middleCohIndex n (by omega : 1 ≤ n)).1 + (middleCohIndex n (by omega : 1 ≤ n)).1 =
        2 * n - 2 := by
  rw [middleCohIndex_val]
  omega
/-- Concentration collapses `lefschetzPowerTrace` and rectifies `signedMiddleTrace`. -/
theorem signedMiddleTrace_eq_mult_trace {n : ℕ} {K : Type*} [CommRing K]
    {hn : 1 ≤ n} {C : MiddleCohomologyCut n K} (hconc : IsMiddleConcentrated hn C) (j : ℕ) :
    lefschetzPowerTrace C j = (-1 : K) ^ (n - 1) * (middleMultiplicity hn C : K) *
          ((middleFrobMatrix hn C) ^ j).trace ∧ signedMiddleTrace hn C j =
        (middleMultiplicity hn C : K) * ((middleFrobMatrix hn C) ^ j).trace := by
  have hlef : lefschetzPowerTrace C j = (-1 : K) ^ (n - 1) * (middleMultiplicity hn C : K) *
        ((middleFrobMatrix hn C) ^ j).trace := by
    unfold lefschetzPowerTrace middleMultiplicity middleFrobMatrix
    rw [Finset.sum_eq_single (middleCohIndex n hn)]
    · rw [middleCohIndex_val]
    · intro k _ hk
      rw [hconc.2 k hk, Nat.cast_zero, mul_zero, zero_mul]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  refine ⟨hlef, ?_⟩
  unfold signedMiddleTrace
  rw [middleCohIndex_val, hlef]
  have hsign : (-1 : K) ^ (n - 1) * (-1 : K) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul]
    simp
  calc (-1 : K) ^ (n - 1) * ((-1 : K) ^ (n - 1) * (middleMultiplicity hn C : K) *
          ((middleFrobMatrix hn C) ^ j).trace)
      = ((-1 : K) ^ (n - 1) * (-1 : K) ^ (n - 1)) *
          ((middleMultiplicity hn C : K) * ((middleFrobMatrix hn C) ^ j).trace) := by ring
    _ = (middleMultiplicity hn C : K) * ((middleFrobMatrix hn C) ^ j).trace := by
          rw [hsign, one_mul]
/-- Dividing `signedMiddleTrace` by $m_{n - 1}(\Pi^f) \ge 1$ isolates $\mathrm{Tr}(A_{n-1}^j)$. -/
theorem middleFrob_trace_eq_div {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {hn : 1 ≤ n} {C : MiddleCohomologyCut n K} (hconc : IsMiddleConcentrated hn C) (j : ℕ) :
    ((middleFrobMatrix hn C) ^ j).trace =
      signedMiddleTrace hn C j / (middleMultiplicity hn C : K) := by
  have hm_ne : (middleMultiplicity hn C : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hconc.1)
  rw [(signedMiddleTrace_eq_mult_trace hconc j).2, mul_div_cancel_left₀ _ hm_ne]
/-- **Newton Characteristic Polynomial Recovery**: matching the sign-rectified power traces
for $1 \le j \le n$ uniquely determines both $\det(I_n - X A_{n-1})$ and
$\det(X I_n - A_{n - 1})$. -/
theorem charpoly_middleFrob_newton {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {hn : 1 ≤ n} {C : MiddleCohomologyCut n K} (hconc : IsMiddleConcentrated hn C) {α : Fin n → K}
    (htr : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      signedMiddleTrace hn C j = (middleMultiplicity hn C : K) * ∑ i : Fin n, (α i) ^ j) :
    (middleFrobMatrix hn C).charpolyRev = ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X) ∧
      (middleFrobMatrix hn C).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := by
  have hm_ne : (middleMultiplicity hn C : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hconc.1)
  have hpow : ∀ j : ℕ, 0 < j → j ≤ Fintype.card (Fin n) →
      ((middleFrobMatrix hn C) ^ j).trace = ((Matrix.diagonal α) ^ j).trace := by
    intro j hj0 hjn
    rw [Fintype.card_fin] at hjn
    have heq_mul : (middleMultiplicity hn C : K) * ((middleFrobMatrix hn C) ^ j).trace =
        (middleMultiplicity hn C : K) * ∑ i : Fin n, (α i) ^ j := by
      rw [← (signedMiddleTrace_eq_mult_trace hconc j).2, htr j hj0 hjn]
    rw [mul_left_cancel₀ hm_ne heq_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp [Pi.pow_apply]
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin n) := rfl
  have hcp := Matrix.charpoly_eq_of_trace_pow_eq hcard hpow
  refine ⟨?_, ?_⟩
  · rw [(Matrix.charpolyRev_eq_charpolyRev_iff hcard).mpr hcp, Matrix.charpolyRev_diagonal]
  · rw [hcp, Matrix.charpoly_diagonal]

end MiddleCohomology

/-! ### 3. Algebraic polarized representations in $\mathrm{GL}_n(K)$ -/

section PolarizedRepresentations

/-- Algebraic data for a polarized $n$-dimensional representation $r : G \to \mathrm{GL}_n(K)$:
a group automorphism $\sigma \mapsto \sigma^c$ of $G$, a scalar character $\chi : G \to K^\times$,
and an invertible pairing matrix $J \in \mathrm{GL}_n(K)$. -/
structure PolarizedGaloisRep (n : ℕ) (G K : Type*) [Group G] [CommRing K] where
  /-- Underlying matrix-valued representation $r : G \to \mathrm{GL}_n(K)$. -/
  rep : G →* Matrix.GeneralLinearGroup (Fin n) K
  /-- Group automorphism $\sigma \mapsto \sigma^c$ on $G$ (modeling complex conjugation). -/
  conjInv : G ≃* G
  /-- Scalar character $\chi : G \to K^\times$ (modeling the cyclotomic character). -/
  cycChar : G →* Kˣ
  /-- Invertible pairing matrix $J \in \mathrm{GL}_n(K)$. -/
  pairing : Matrix.GeneralLinearGroup (Fin n) K
/-- Componentwise extensionality for `PolarizedGaloisRep`. -/
@[scoped ext] theorem polarizedGaloisRep_ext {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    {P₁ P₂ : PolarizedGaloisRep n G K} (hr : P₁.rep = P₂.rep) (hc : P₁.conjInv = P₂.conjInv)
    (hχ : P₁.cycChar = P₂.cycChar) (hp : P₁.pairing = P₂.pairing) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr
/-- Identity-homomorphism basepoint on `PolarizedGaloisRep n G K` in $\mathrm{GL}_n(K)$. -/
scoped instance instInhabitedPolarizedGaloisRep {n : ℕ} {G K : Type*} [Group G] [CommRing K] :
    Inhabited (PolarizedGaloisRep n G K) :=
  ⟨{ rep := 1, conjInv := MulEquiv.refl G, cycChar := 1, pairing := 1 }⟩
/-- Contragredient homomorphism $A \mapsto (A^{-1})^T$ on `Matrix.GeneralLinearGroup (Fin n) K`. -/
def glContragredientHom {n : ℕ} {K : Type*} [CommRing K] :
    Matrix.GeneralLinearGroup (Fin n) K →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun A :=
    { val := (A⁻¹).valᵀ, inv := A.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  map_one' := Units.ext Matrix.transpose_one
  map_mul' A B := Units.ext (by
    change ((A * B)⁻¹).valᵀ = (A⁻¹).valᵀ * (B⁻¹).valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])
/-- Central scalar embedding $u \mapsto u \cdot I_n$ of $K^\times$ into $\mathrm{GL}_n(K)$. -/
def glScalarHom {n : ℕ} {K : Type*} [CommRing K] : Kˣ →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun u :=
    { val := (u : K) • (1 : Matrix (Fin n) (Fin n) K)
      inv := ((u⁻¹ : Kˣ) : K) • (1 : Matrix (Fin n) (Fin n) K)
      val_inv := by
        rw [smul_mul_smul_comm, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      inv_val := by
        rw [smul_mul_smul_comm, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }
  map_one' := Units.ext (one_smul K (1 : Matrix (Fin n) (Fin n) K))
  map_mul' u v := Units.ext (by
    change ((u * v : Kˣ) : K) • (1 : Matrix (Fin n) (Fin n) K) =
      ((u : K) • (1 : Matrix (Fin n) (Fin n) K)) * ((v : K) • (1 : Matrix (Fin n) (Fin n) K))
    rw [Units.val_mul, smul_mul_smul_comm, mul_one, mul_smul])
/-- Underlying matrix of `glContragredientHom A` is `(A⁻¹).valᵀ`. -/
@[scoped simp] theorem glContragredientHom_val {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix.GeneralLinearGroup (Fin n) K) : (glContragredientHom A).val = (A⁻¹).valᵀ := rfl
/-- Underlying matrix of `glScalarHom u` is `(u : K) • 1`. -/
@[scoped simp] theorem glScalarHom_val {n : ℕ} {K : Type*} [CommRing K] (u : Kˣ) :
    (glScalarHom (n := n) u).val = (u : K) • (1 : Matrix (Fin n) (Fin n) K) := rfl
/-- Applying `glContragredientHom` twice is the identity on $\mathrm{GL}_n(K)$. -/
@[scoped simp] theorem glContragredient_involutive {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix.GeneralLinearGroup (Fin n) K) :
    glContragredientHom (glContragredientHom A) = A := by
  apply Units.ext
  have hm : (glContragredientHom A).val * A.valᵀ = 1 := by
    rw [glContragredientHom_val, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hinv : ((glContragredientHom A)⁻¹).val = A.valᵀ := by
    calc ((glContragredientHom A)⁻¹).val
        = ((glContragredientHom A)⁻¹).val * ((glContragredientHom A).val * A.valᵀ) := by
            rw [hm, Matrix.mul_one]
      _ = A.valᵀ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [glContragredientHom_val, hinv, Matrix.transpose_transpose]
/-- Complex-conjugate Galois representation $r^c(\sigma) = r(\sigma^c)$ in $\mathrm{GL}_n(K)$. -/
def conjGaloisHom {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    (P : PolarizedGaloisRep n G K) : G →* Matrix.GeneralLinearGroup (Fin n) K :=
  P.rep.comp P.conjInv.toMonoidHom
/-- Twisted contragredient $\sigma \mapsto \chi(\sigma)^{1 - n} (r(\sigma)^{-1})^T$. -/
def twistedDualHom {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    (P : PolarizedGaloisRep n G K) : G →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun σ := glScalarHom (P.cycChar σ ^ (1 - (n : ℤ))) * glContragredientHom (P.rep σ)
  map_one' := by simp
  map_mul' σ τ := Units.ext (by
    simp only [Units.val_mul, glScalarHom_val, map_mul, mul_zpow, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul])
/-- Tensor twist of `PolarizedGaloisRep` by a character $\psi : G \to K^\times$. -/
def twistPolarizedRep {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    (P : PolarizedGaloisRep n G K) (ψ : G →* Kˣ) : PolarizedGaloisRep n G K where
  rep :=
    { toFun := fun σ ↦ glScalarHom (ψ σ) * P.rep σ, map_one' := (by simp)
      map_mul' := fun σ τ ↦ Units.ext (by
        simp only [Units.val_mul, glScalarHom_val, map_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul]) }
  conjInv := P.conjInv
  cycChar := P.cycChar
  pairing := P.pairing
/-- Contragredient sending $(r, \chi, J)$ to $(r^\vee, \chi^{-1}, J^{-T})$. -/
def dualPolarizedRep {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    (P : PolarizedGaloisRep n G K) : PolarizedGaloisRep n G K where
  rep := glContragredientHom.comp P.rep
  conjInv := P.conjInv
  cycChar :=
    { toFun := fun σ ↦ (P.cycChar σ)⁻¹, map_one' := (by simp)
      map_mul' := fun σ τ ↦ by rw [map_mul, mul_comm, mul_inv_rev] }
  pairing := glContragredientHom P.pairing
/-- Polarized conjugate-self-duality $r(\sigma^c)^T J r(\sigma) = \chi(\sigma)^{1 - n} J$. -/
def IsPolarizedGaloisRep {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    (P : PolarizedGaloisRep n G K) : Prop :=
  (∀ σ : G, P.conjInv (P.conjInv σ) = σ) ∧ (∀ σ : G, P.cycChar (P.conjInv σ) = P.cycChar σ) ∧
    ∀ σ : G, (P.rep (P.conjInv σ)).valᵀ * P.pairing.val * (P.rep σ).val =
      ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) • P.pairing.val
/-- Equivalence between $r(\sigma^c)^T J r(\sigma) = \chi_{\mathrm{cyc}}(\sigma)^{1 - n} J$ and
explicit $\mathrm{GL}_n(K)$ similarity $r^c(\sigma) = J^{-1} (r^\vee \otimes \chi^{1 - n})(\sigma)
J$. -/
theorem polarized_iff_gl_similarity {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    (P : PolarizedGaloisRep n G K) (hinv : ∀ σ : G, P.conjInv (P.conjInv σ) = σ)
    (hχ : ∀ σ : G, P.cycChar (P.conjInv σ) = P.cycChar σ) :
    (∀ σ : G, (P.rep (P.conjInv σ)).valᵀ * P.pairing.val * (P.rep σ).val =
        ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) • P.pairing.val) ↔
      ∀ σ : G, conjGaloisHom P σ = P.pairing⁻¹ * twistedDualHom P σ * P.pairing := by
  constructor
  · intro hpair σ
    have hτ := hpair (P.conjInv σ)
    rw [hinv σ, hχ σ] at hτ
    apply Units.ext
    have hmul : ((P.rep σ)⁻¹).valᵀ * ((P.rep σ).valᵀ * P.pairing.val * (P.rep (P.conjInv σ)).val) =
        P.pairing.val * (P.rep (P.conjInv σ)).val := by
      calc ((P.rep σ)⁻¹).valᵀ * ((P.rep σ).valᵀ * P.pairing.val * (P.rep (P.conjInv σ)).val)
          = (((P.rep σ)⁻¹).valᵀ * (P.rep σ).valᵀ) * P.pairing.val *
              (P.rep (P.conjInv σ)).val := by simp [Matrix.mul_assoc]
        _ = (((P.rep σ).val * ((P.rep σ)⁻¹).val)ᵀ) * P.pairing.val *
              (P.rep (P.conjInv σ)).val := by rw [← Matrix.transpose_mul]
        _ = P.pairing.val * (P.rep (P.conjInv σ)).val := by simp
    have hrhs : P.pairing.val * (P.rep (P.conjInv σ)).val =
        ((P.rep σ)⁻¹).valᵀ * (((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) • P.pairing.val) := by
      rw [← hmul, hτ]
    calc (conjGaloisHom P σ).val
        = (P.pairing⁻¹).val * (P.pairing.val * (P.rep (P.conjInv σ)).val) := by
            dsimp [conjGaloisHom]
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = (P.pairing⁻¹ * twistedDualHom P σ * P.pairing).val := by
            rw [hrhs]
            simp [twistedDualHom, Matrix.mul_assoc, -map_zpow]
  · intro hsim σ
    have hτ := congrArg Units.val (hsim (P.conjInv σ))
    dsimp [conjGaloisHom, twistedDualHom] at hτ
    rw [hinv σ, hχ σ] at hτ
    calc (P.rep (P.conjInv σ)).valᵀ * P.pairing.val * (P.rep σ).val
        = ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) •
            ((P.rep (P.conjInv σ)).valᵀ * (P.pairing.val * (P.pairing⁻¹).val) *
              (((P.rep (P.conjInv σ))⁻¹).valᵀ) * P.pairing.val) := by
            rw [hτ]
            simp [Matrix.mul_assoc]
      _ = ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) • P.pairing.val := by
            rw [Units.mul_inv, Matrix.mul_one, ← Matrix.transpose_mul, Units.inv_mul,
              Matrix.transpose_one, Matrix.one_mul]
/-- Matrix similarity, trace duality, and charpoly duality under `IsPolarizedGaloisRep P`. -/
theorem polarized_trace_and_charpoly_conj {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    {P : PolarizedGaloisRep n G K} (hpol : IsPolarizedGaloisRep P) (σ : G) :
    (P.rep (P.conjInv σ)).val = ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) •
          ((P.pairing⁻¹).val * ((P.rep σ)⁻¹).valᵀ * P.pairing.val) ∧
      (P.rep (P.conjInv σ)).val.trace =
        ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) * ((P.rep σ)⁻¹).val.trace ∧
      (P.rep (P.conjInv σ)).val.charpoly = (twistedDualHom P σ).val.charpoly := by
  have hval := congrArg Units.val ((polarized_iff_gl_similarity P hpol.1 hpol.2.1).mp hpol.2.2 σ)
  have hmat : (P.rep (P.conjInv σ)).val = ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) •
        ((P.pairing⁻¹).val * ((P.rep σ)⁻¹).valᵀ * P.pairing.val) := by
    simpa [conjGaloisHom, twistedDualHom, Matrix.mul_assoc, -map_zpow] using hval
  refine ⟨hmat, ?_, ?_⟩
  · rw [hmat, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      Matrix.trace_transpose]
  · dsimp [conjGaloisHom] at hval
    rw [hval, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
/-- Multiplicative-group and matrix determinant product identities $\det(r(\sigma^c))
\det(r(\sigma)) = \chi_{\mathrm{cyc}}(\sigma)^{-n(n - 1)}$. -/
theorem polarized_det_mul {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    {P : PolarizedGaloisRep n G K} (hpol : IsPolarizedGaloisRep P) (σ : G) :
    Matrix.GeneralLinearGroup.det (P.rep (P.conjInv σ)) * Matrix.GeneralLinearGroup.det (P.rep σ) =
      P.cycChar σ ^ (-(n : ℤ) * ((n : ℤ) - 1)) ∧
      (P.rep (P.conjInv σ)).val.det * (P.rep σ).val.det =
        ((P.cycChar σ ^ (-(n : ℤ) * ((n : ℤ) - 1)) : Kˣ) : K) := by
  have hu : Matrix.GeneralLinearGroup.det (P.rep (P.conjInv σ)) *
      Matrix.GeneralLinearGroup.det (P.rep σ) = P.cycChar σ ^ (-(n : ℤ) * ((n : ℤ) - 1)) := by
    apply Units.ext
    have hdet := congrArg Matrix.det (hpol.2.2 σ)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
      at hdet
    have hJ : IsUnit P.pairing.val.det := (Matrix.GeneralLinearGroup.det P.pairing).isUnit
    have rearr : ((P.rep (P.conjInv σ)).val.det * (P.rep σ).val.det) * P.pairing.val.det =
        (((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) ^ n) * P.pairing.val.det := by
      calc ((P.rep (P.conjInv σ)).val.det * (P.rep σ).val.det) * P.pairing.val.det
          = (P.rep (P.conjInv σ)).val.det * P.pairing.val.det * (P.rep σ).val.det := by ring
        _ = (((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) ^ n) * P.pairing.val.det := hdet
    change (P.rep (P.conjInv σ)).val.det * (P.rep σ).val.det =
      ((P.cycChar σ ^ (-(n : ℤ) * ((n : ℤ) - 1)) : Kˣ) : K)
    rw [hJ.mul_right_cancel rearr, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 2
    ring
  exact ⟨hu, congrArg Units.val hu⟩
/-- Poincaré $\varepsilon$-symmetry ($J^T = \varepsilon J$ with $\varepsilon^2 = 1$) reverses
$\sigma$ and $\sigma^c$ directly by transposition. -/
theorem polarized_poincare_sign_symm {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    {P : PolarizedGaloisRep n G K} (hpol : IsPolarizedGaloisRep P) {ε : K}
    (hJ : P.pairing.valᵀ = ε • P.pairing.val) (hε : ε ^ 2 = 1) (σ : G) :
    (P.rep σ).valᵀ * P.pairing.val * (P.rep (P.conjInv σ)).val =
      ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) • P.pairing.val := by
  have htr := congrArg Matrix.transpose (hpol.2.2 σ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, hJ] at htr
  have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ ε • M) htr
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hmul
  have hεc : ε * (((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) * ε) =
      ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) := by
    linear_combination ((P.cycChar σ ^ (1 - (n : ℤ)) : Kˣ) : K) * hε
  have hε1 : ε * ε = 1 := by linear_combination hε
  rw [hε1, one_smul, hεc] at hmul
  rwa [Matrix.mul_assoc]
/-- Conjugate-inverse character twists and `dualPolarizedRep` preserve `IsPolarizedGaloisRep`. -/
theorem isPolarized_twist_and_dual {n : ℕ} {G K : Type*} [Group G] [CommRing K]
    {P : PolarizedGaloisRep n G K} (hpol : IsPolarizedGaloisRep P)
    {ψ : G →* Kˣ} (hψ : ∀ σ : G, ψ (P.conjInv σ) * ψ σ = 1) :
    IsPolarizedGaloisRep (twistPolarizedRep P ψ) ∧ IsPolarizedGaloisRep (dualPolarizedRep P) := by
  refine ⟨⟨hpol.1, hpol.2.1, fun σ ↦ ?_⟩, ?_⟩
  · have hval : ((ψ (P.conjInv σ) : Kˣ) : K) * ((ψ σ : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, hψ σ, Units.val_one]
    dsimp [twistPolarizedRep]
    simp only [Matrix.one_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm ((ψ σ : Kˣ) : K) ((ψ (P.conjInv σ) : Kˣ) : K), hval, one_smul, hpol.2.2 σ]
  · have hχ_dual : ∀ σ : G, (dualPolarizedRep P).cycChar ((dualPolarizedRep P).conjInv σ) =
          (dualPolarizedRep P).cycChar σ := fun σ ↦ by
      dsimp [dualPolarizedRep]
      rw [hpol.2.1 σ]
    refine ⟨hpol.1, hχ_dual,
      (polarized_iff_gl_similarity (dualPolarizedRep P) hpol.1 hχ_dual).mpr fun σ ↦ ?_⟩
    have hcg := congrArg glContragredientHom
      ((polarized_iff_gl_similarity P hpol.1 hpol.2.1).mp hpol.2.2 σ)
    rw [map_mul, map_mul, map_inv] at hcg
    change glContragredientHom (conjGaloisHom P σ) = (glContragredientHom P.pairing)⁻¹ *
        (glScalarHom ((P.cycChar σ)⁻¹ ^ (1 - (n : ℤ))) *
          glContragredientHom (glContragredientHom (P.rep σ))) *
        glContragredientHom P.pairing
    rw [hcg]
    congr 2
    rw [glContragredient_involutive]
    dsimp [twistedDualHom]
    rw [map_mul, glContragredient_involutive]
    congr 1
    apply Units.ext
    rw [glContragredientHom_val, ← map_inv, glScalarHom_val, glScalarHom_val, inv_zpow,
      Matrix.transpose_smul, Matrix.transpose_one]

end PolarizedRepresentations

/-! ### 4. Ramanujan–Weil purity, Frobenius–Satake matching, and CM places -/

section RamanujanWeilPurity

/-- Algebraic pairing of a complex $n \times n$ matrix with candidate eigenvalues
$\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ and integers $q_w, \ell$. -/
structure FrobeniusSatakeMatch (n : ℕ) where
  /-- Positive integer $q_w$ modeling a residue field cardinality. -/
  placeNorm : ℕ
  /-- Integer $\ell$ modeling the coefficient prime. -/
  ellPrime : ℕ
  /-- Complex $n \times n$ matrix modeling a Frobenius operator. -/
  frobMat : Matrix (Fin n) (Fin n) ℂ
  /-- Candidate eigenvalues $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ (modeling Satake
  parameters). -/
  satake : Fin n → ℂ
/-- Componentwise extensionality for `FrobeniusSatakeMatch`. -/
@[scoped ext] theorem frobeniusSatakeMatch_ext {n : ℕ} {M₁ M₂ : FrobeniusSatakeMatch n}
    (hq : M₁.placeNorm = M₂.placeNorm) (hl : M₁.ellPrime = M₂.ellPrime)
    (hf : M₁.frobMat = M₂.frobMat) (hs : M₁.satake = M₂.satake) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
/-- Non-constant diagonal basepoint on `FrobeniusSatakeMatch n` at $q_w = 5, \ell = 3$. -/
scoped instance instInhabitedFrobeniusSatakeMatch {n : ℕ} : Inhabited (FrobeniusSatakeMatch n) :=
  ⟨{ placeNorm := 5, ellPrime := 3,
     frobMat := Matrix.diagonal (fun i : Fin n ↦ ((i.1 + 1 : ℕ) : ℂ)),
     satake := fun i : Fin n ↦ ((i.1 + 1 : ℕ) : ℂ) }⟩
/-- Pure weight-$(n - 1)$ archimedean Weil radius $q^{(n - 1) / 2} \in \mathbb{R}$. -/
noncomputable def weilWeightRadius (n q : ℕ) : ℝ := (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)
/-- Circle-normalized Satake parameter $\tilde{\alpha}_{w, i} = q_w^{-(n - 1)/2} \alpha_{w, i}$. -/
noncomputable def normalizedSatake {n : ℕ} (M : FrobeniusSatakeMatch n) (i : Fin n) : ℂ :=
  ((M.placeNorm : ℂ) ^ (-(((n : ℂ) - 1) / 2))) * M.satake i
/-- Inverse local Euler factor polynomial $\det(I_n - q_w^{-s} \iota(r(\mathrm{Frob}_w)))$. -/
noncomputable def localEulerDet {n : ℕ} (M : FrobeniusSatakeMatch n) (s : ℂ) : ℂ :=
  (1 - ((M.placeNorm : ℂ) ^ (-s)) • M.frobMat).det
/-- Ramanujan–Weil purity of weight $n - 1$: $1 \le n$, $2 \le q_w$, and $\|\alpha_{w, i}\| =
q_w^{(n - 1) / 2}$. -/
def IsWeilPureSatake {n : ℕ} (M : FrobeniusSatakeMatch n) : Prop :=
  1 ≤ n ∧ 2 ≤ M.placeNorm ∧ ∀ i : Fin n, ‖M.satake i‖ = weilWeightRadius n M.placeNorm
/-- Unramified local Langlands matching at $w \nmid \ell$: $\gcd(q_w, \ell) = 1$ and $\det(X I_n -
\iota(r(\mathrm{Frob}_w))) = \prod_{i = 0}^{n - 1} (X - \alpha_{w, i})$. -/
def MatchesLocalLanglands {n : ℕ} (M : FrobeniusSatakeMatch n) : Prop :=
  Nat.Coprime M.placeNorm M.ellPrime ∧
    M.frobMat.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (M.satake i))
/-- In rank $n = 1$ (weight $0$), `weilWeightRadius 1 q = 1`. -/
@[scoped simp] theorem weilWeightRadius_one_left (q : ℕ) : weilWeightRadius 1 q = 1 := by
  simp [weilWeightRadius]
/-- Positivity and squared identity $(q^{(n - 1)/2})^2 = q^{n - 1}$ for $2 \le q$. -/
theorem weilWeightRadius_pos_and_sq {n q : ℕ} (hq : 2 ≤ q) :
    0 < weilWeightRadius n q ∧ (weilWeightRadius n q) ^ 2 = (q : ℝ) ^ (n - 1) := by
  have hqpos : 0 < q := by omega
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  refine ⟨Real.rpow_pos_of_pos hqr _, ?_⟩
  unfold weilWeightRadius
  rw [← Real.rpow_natCast ((q : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) 2, ← Real.rpow_mul hqr.le]
  have hexp : (((n - 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]
/-- Squared norm identity $\|\alpha_{w, i}\|^2 = q_w^{n - 1}$, nonvanishing $\alpha_{w, i} \ne 0$,
and circle normalization $\|\tilde{\alpha}_{w, i}\| = 1$ under `IsWeilPureSatake M`. -/
theorem satake_norm_and_unit_circle {n : ℕ} {M : FrobeniusSatakeMatch n}
    (hpure : IsWeilPureSatake M) (i : Fin n) : ‖M.satake i‖ ^ 2 = (M.placeNorm : ℝ) ^ (n - 1) ∧
      M.satake i ≠ 0 ∧ ‖normalizedSatake M i‖ = 1 := by
  have hps := weilWeightRadius_pos_and_sq (n := n) hpure.2.1
  have hsq : ‖M.satake i‖ ^ 2 = (M.placeNorm : ℝ) ^ (n - 1) := hpure.2.2 i ▸ hps.2
  have hne : M.satake i ≠ 0 := norm_pos_iff.mp (hpure.2.2 i ▸ hps.1)
  refine ⟨hsq, hne, ?_⟩
  have hq2 := hpure.2.1
  have hqpos : 0 < M.placeNorm := by omega
  have hqr : (0 : ℝ) < (M.placeNorm : ℝ) := Nat.cast_pos.mpr hqpos
  unfold normalizedSatake
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hqpos, hpure.2.2 i]
  unfold weilWeightRadius
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    simpa using (Nat.cast_sub (R := ℝ) hpure.1).symm
  have hre : (-(((n : ℂ) - 1) / 2)).re = -(((n - 1 : ℕ) : ℝ) / 2) := by simp [hsub]
  rw [hre, ← Real.rpow_add hqr, neg_add_cancel, Real.rpow_zero]
/-- Reversed charpoly, trace, and determinant identities under `MatchesLocalLanglands M`. -/
theorem frobMat_charpolyRev_trace_det {n : ℕ} {M : FrobeniusSatakeMatch n}
    (hloc : MatchesLocalLanglands M) :
    M.frobMat.charpolyRev = ∏ i : Fin n, (1 - Polynomial.C (M.satake i) * Polynomial.X) ∧
      M.frobMat.trace = ∑ i : Fin n, M.satake i ∧ M.frobMat.det = ∏ i : Fin n, M.satake i := by
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin n) := rfl
  have hdiag : M.frobMat.charpoly = (Matrix.diagonal M.satake).charpoly := by
    rw [hloc.2, Matrix.charpoly_diagonal]
  have hrev_diag : M.frobMat.charpolyRev = (Matrix.diagonal M.satake).charpolyRev :=
    (Matrix.charpolyRev_eq_charpolyRev_iff hcard).mpr hdiag
  refine ⟨by rw [hrev_diag, Matrix.charpolyRev_diagonal], ?_, ?_⟩
  · simpa [Matrix.trace_diagonal] using
      Matrix.trace_pow_eq_of_charpolyRev_eq hrev_diag (j := 1) (by omega)
  · rw [Matrix.det_eq_sign_charpoly_coeff, hdiag, ← Matrix.det_eq_sign_charpoly_coeff,
      Matrix.det_diagonal]
/-- **Deligne–Weil Trace Bound and Determinant Purity**:
$\|\mathrm{Tr}(\iota(r(\mathrm{Frob}_w)))\| \le n q_w^{(n - 1) / 2}$,
$\|\det(\iota(r(\mathrm{Frob}_w)))\| = q_w^{n(n - 1) / 2}$, and squared determinant norm $q_w^{n(n
- 1)}$. -/
theorem deligne_weil_trace_and_det_norm {n : ℕ} {M : FrobeniusSatakeMatch n}
    (hpure : IsWeilPureSatake M) (hloc : MatchesLocalLanglands M) :
    ‖M.frobMat.trace‖ ≤ (n : ℝ) * weilWeightRadius n M.placeNorm ∧
      ‖M.frobMat.det‖ = (M.placeNorm : ℝ) ^ (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2) ∧
      ‖M.frobMat.det‖ ^ 2 = (M.placeNorm : ℝ) ^ (n * (n - 1)) := by
  have htd := frobMat_charpolyRev_trace_det hloc
  have htr : ‖M.frobMat.trace‖ ≤ (n : ℝ) * weilWeightRadius n M.placeNorm := by
    rw [htd.2.1]
    calc ‖∑ i : Fin n, M.satake i‖
        ≤ ∑ i : Fin n, ‖M.satake i‖ := norm_sum_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card • weilWeightRadius n M.placeNorm :=
            Finset.sum_le_card_nsmul Finset.univ (fun i : Fin n ↦ ‖M.satake i‖)
              (weilWeightRadius n M.placeNorm) (fun i _ ↦ (hpure.2.2 i).le)
      _ = (n : ℝ) * weilWeightRadius n M.placeNorm := by simp
  have hqnn : (0 : ℝ) ≤ (M.placeNorm : ℝ) := Nat.cast_nonneg' M.placeNorm
  have hnrm : ‖M.frobMat.det‖ = (M.placeNorm : ℝ) ^ (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2) := by
    rw [htd.2.2, norm_prod]
    have hprod : (∏ i : Fin n, ‖M.satake i‖) = (weilWeightRadius n M.placeNorm) ^ n := by
      simpa using Finset.prod_eq_pow_card (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n ↦ ‖M.satake i‖) (b := weilWeightRadius n M.placeNorm)
        (fun i _ ↦ hpure.2.2 i)
    rw [hprod]
    unfold weilWeightRadius
    rw [← Real.rpow_natCast ((M.placeNorm : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) n, ← Real.rpow_mul hqnn]
    congr 1
    ring
  refine ⟨htr, hnrm, ?_⟩
  rw [hnrm, ← Real.rpow_natCast ((M.placeNorm : ℝ) ^ (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2)) 2,
    ← Real.rpow_mul hqnn]
  have hexp : (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2) * ((2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_natCast]
/-- Invertibility lift of a pure Frobenius matrix `M.frobMat` into $\mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def frobGeneralLinear {n : ℕ} (M : FrobeniusSatakeMatch n)
    (hpure : IsWeilPureSatake M) (hloc : MatchesLocalLanglands M) :
    Matrix.GeneralLinearGroup (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero M.frobMat (by
    rw [(frobMat_charpolyRev_trace_det hloc).2.2]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (satake_norm_and_unit_circle hpure i).2.1)
/-- Factorization $\det(I_n - q_w^{-s} \iota(r(\mathrm{Frob}_w))) = \prod_{i = 0}^{n - 1} (1 -
\alpha_{w, i} q_w^{-s})$. -/
theorem localEulerDet_eq_prod {n : ℕ} {M : FrobeniusSatakeMatch n}
    (hloc : MatchesLocalLanglands M) (s : ℂ) :
    localEulerDet M s = ∏ i : Fin n, (1 - M.satake i * (M.placeNorm : ℂ) ^ (-s)) := by
  set z : ℂ := (M.placeNorm : ℂ) ^ (-s)
  have heval : M.frobMat.charpolyRev.eval z = localEulerDet M s := by
    unfold localEulerDet
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp [hij]
      ring
  rw [← heval, (frobMat_charpolyRev_trace_det hloc).1, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [z]
/-- Local Euler factor nonvanishing `localEulerDet M s ≠ 0` across both the purity half-plane
$\mathrm{Re}(s) > (n - 1) / 2$ and the convergence half-plane $\mathrm{Re}(s) > (n + 1) / 2$. -/
theorem localEulerDet_ne_zero_halfplanes {n : ℕ} {M : FrobeniusSatakeMatch n}
    (hpure : IsWeilPureSatake M) (hloc : MatchesLocalLanglands M) :
    (∀ s : ℂ, ((n - 1 : ℕ) : ℝ) / 2 < s.re → localEulerDet M s ≠ 0) ∧
      ∀ s : ℂ, ((n + 1 : ℕ) : ℝ) / 2 < s.re → localEulerDet M s ≠ 0 := by
  have hhalf : ∀ s : ℂ, ((n - 1 : ℕ) : ℝ) / 2 < s.re → localEulerDet M s ≠ 0 := fun s hs ↦ by
    rw [localEulerDet_eq_prod hloc s]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hq2 := hpure.2.1
    have hqpos : 0 < M.placeNorm := by omega
    have hq1 : (1 : ℝ) < (M.placeNorm : ℝ) := by exact_mod_cast hq2
    have hqr : (0 : ℝ) < (M.placeNorm : ℝ) := Nat.cast_pos.mpr hqpos
    have hlt : ‖M.satake i * (M.placeNorm : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, hpure.2.2 i, Complex.norm_natCast_cpow_of_pos hqpos, Complex.neg_re]
      unfold weilWeightRadius
      rw [← Real.rpow_add hqr]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    intro heq
    have h1 : M.satake i * (M.placeNorm : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  refine ⟨hhalf, fun s hs ↦ hhalf s ?_⟩
  have hle : ((n - 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_trans (Nat.sub_le n 1) (Nat.le_add_right n 1)
  linarith
/-- Image $w^c$ of an integral ideal $w \subseteq \mathcal{O}_E$ under canonical CM conjugation. -/
noncomputable def cmConjPrimeIdeal {E : Type*} [Field E] [NumberField E]
    [NumberField.IsCMField E] (w : Ideal (𝓞 E)) : Ideal (𝓞 E) :=
  w.map (NumberField.IsCMField.ringOfIntegersComplexConj E).toRingEquiv
/-- For a nonzero prime ideal $w \subseteq \mathcal{O}_E$ of a CM field $E$ and prime $\ell \notin
w$, one has $q_w \ge 2$, $q_{w^c} = q_w$, $\gcd(q_w, \ell) = 1$, and $\ell \nmid q_w$. -/
theorem cm_prime_norm_and_coprime_ell {E : Type*} [Field E] [NumberField E]
    [NumberField.IsCMField E] {w : Ideal (𝓞 E)} [w.IsPrime] (hw : w ≠ ⊥)
    (l : ℕ) [Fact l.Prime] (hlw : (l : 𝓞 E) ∉ w) :
    2 ≤ Ideal.absNorm w ∧ Ideal.absNorm (cmConjPrimeIdeal w) = Ideal.absNorm w ∧
      Nat.Coprime (Ideal.absNorm w) l ∧ ¬ l ∣ Ideal.absNorm w := by
  have h0 : Ideal.absNorm w ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hw
  have h1 : Ideal.absNorm w ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.IsPrime.ne_top ‹_›)
  have hmax : w.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hw
  have hcop : IsCoprime w (Ideal.span {(l : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have hweq : w = w ⊔ Ideal.span {(l : 𝓞 E)} := hmax.eq_of_le hne le_sup_left
    have hlmem : (l : 𝓞 E) ∈ w ⊔ Ideal.span {(l : 𝓞 E)} :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self (l : 𝓞 E))
    rw [← hweq] at hlmem
    exact hlw hlmem
  have hncop := Ideal.absNorm_coprime_of_isCoprime_span_natCast hcop
  exact ⟨by omega, Ideal.absNorm_map_of_ringEquiv
      (NumberField.IsCMField.ringOfIntegersComplexConj E).toRingEquiv w,
    hncop, (Fact.out : l.Prime).coprime_iff_not_dvd.mp hncop.symm⟩
/-- Cohomological Frobenius–Satake attachment from `middleFrobMatrix hn C`. -/
def attachFromMiddleCoh {n : ℕ} (hn : 1 ≤ n) (q l : ℕ)
    (C : MiddleCohomologyCut n ℂ) (α : Fin n → ℂ) : FrobeniusSatakeMatch n :=
  { placeNorm := q, ellPrime := l, frobMat := middleFrobMatrix hn C, satake := α }
/-- Combining middle-degree concentration with power-trace matching ($1 \le j \le n$) against pure
weight-$(n - 1)$ parameters $\alpha$ (with $\ell \nmid q$) yields `IsWeilPureSatake`,
`MatchesLocalLanglands`, and the trace bound $\le n q^{(n - 1)/2}$. -/
theorem shin_regular_attach_purity_match {n q l : ℕ} [Fact l.Prime]
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hndvd : ¬ l ∣ q)
    {C : MiddleCohomologyCut n ℂ} (hconc : IsMiddleConcentrated (by omega : 1 ≤ n) C)
    {α : Fin n → ℂ} (hpure_α : ∀ i : Fin n, ‖α i‖ = weilWeightRadius n q)
    (htr : ∀ j : ℕ, 1 ≤ j → j ≤ n → signedMiddleTrace (by omega : 1 ≤ n) C j =
        (middleMultiplicity (by omega : 1 ≤ n) C : ℂ) * ∑ i : Fin n, (α i) ^ j) :
    IsWeilPureSatake (attachFromMiddleCoh (by omega : 1 ≤ n) q l C α) ∧
      MatchesLocalLanglands (attachFromMiddleCoh (by omega : 1 ≤ n) q l C α) ∧
      ‖(attachFromMiddleCoh (by omega : 1 ≤ n) q l C α).frobMat.trace‖ ≤
        (n : ℝ) * weilWeightRadius n q := by
  have hl : l.Prime := Fact.out
  have hcop : Nat.Coprime q l := (hl.coprime_iff_not_dvd.mpr hndvd).symm
  have hn1 : 1 ≤ n := by omega
  have hpure : IsWeilPureSatake (attachFromMiddleCoh hn1 q l C α) := ⟨hn1, hq, hpure_α⟩
  have hloc : MatchesLocalLanglands (attachFromMiddleCoh hn1 q l C α) :=
    ⟨hcop, (charpoly_middleFrob_newton hconc htr).2⟩
  exact ⟨hpure, hloc, (deligne_weil_trace_and_det_norm hpure hloc).1⟩
/-- Under the hypotheses of `shin_regular_attach_purity_match` together with a dominant
conjugate-self-dual weight $W$, `localEulerDet` is nonzero for $\mathrm{Re}(s) > (n + 1)/2$,
`hodgeTateShift W` is injective, and the total weight sum is $n (n - 1)$. -/
theorem shin_regular_attach_euler_hodge {n q l : ℕ} [Fact l.Prime]
    (hn : 2 ≤ n) (hq : 2 ≤ q) (hndvd : ¬ l ∣ q)
    {W : RegularHodgeWeight n} (hdom : IsDominantWeight W) (hcsd : IsConjSelfDualWeight W)
    {C : MiddleCohomologyCut n ℂ} (hconc : IsMiddleConcentrated (by omega : 1 ≤ n) C)
    {α : Fin n → ℂ} (hpure_α : ∀ i : Fin n, ‖α i‖ = weilWeightRadius n q)
    (htr : ∀ j : ℕ, 1 ≤ j → j ≤ n → signedMiddleTrace (by omega : 1 ≤ n) C j =
        (middleMultiplicity (by omega : 1 ≤ n) C : ℂ) * ∑ i : Fin n, (α i) ^ j) :
    (∀ s : ℂ, ((n + 1 : ℕ) : ℝ) / 2 < s.re →
        localEulerDet (attachFromMiddleCoh (by omega : 1 ≤ n) q l C α) s ≠ 0) ∧
      Function.Injective (hodgeTateShift W) ∧
      ∑ i : Fin n, (conjHodgeTateShift W i + hodgeTateShift W i) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hmain := shin_regular_attach_purity_match hn hq hndvd hconc hpure_α htr
  exact ⟨(localEulerDet_ne_zero_halfplanes hmain.1 hmain.2.1).2,
    (strictAnti_hodgeTateShift hdom).2, (conjHodgeTateShift_add_and_sum hcsd).2⟩

end RamanujanWeilPurity

/-! ### 5. Concrete ground realizations in ranks $n = 2, 3$ -/

section GroundRealizations
/-- Entrywise equality helper for $2 \times 2$ matrices. -/
private theorem mat_fin_two_eq {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01]
  · fin_cases j
    exacts [h10, h11]
/-- Entrywise equality helper for $3 \times 3$ matrices. -/
private theorem mat_fin_three_eq {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01, h02]
  · fin_cases j
    exacts [h10, h11, h12]
  · fin_cases j
    exacts [h20, h21, h22]
/-- Rank-$2$ self-dual regular algebraic weight $a = a^c = (1, -1)$ with Hodge–Tate shifts $(2,
-1)$. -/
def weightRankTwoElliptic : RegularHodgeWeight 2 := { weight := ![1, -1], conjWeight := ![1, -1] }
/-- Rank-$3$ asymmetric conjugate-self-dual regular algebraic weight $a = (3, 0, -2)$, $a^c = (2,
0, -3)$. -/
def weightRankThreeAsym : RegularHodgeWeight 3 :=
  { weight := ![3, 0, -2], conjWeight := ![2, 0, -3] }
/-- Ground verification of shifts, twist, dominance, and duality on `weightRankTwoElliptic`. -/
theorem weightRankTwoElliptic_shifts : hodgeTateShift weightRankTwoElliptic 0 = 2 ∧
      conjHodgeTateShift (tateTwistWeight weightRankTwoElliptic 2) 1 = -3 ∧
      IsDominantWeight weightRankTwoElliptic ∧ IsConjSelfDualWeight weightRankTwoElliptic := by
  unfold IsDominantWeight IsConjSelfDualWeight hodgeTateShift conjHodgeTateShift tateTwistWeight
    weightRankTwoElliptic
  decide
/-- Ground verification of shifts $(5, 1, -2)$, $a \ne a^c$, and regularity in rank $3$. -/
theorem weightRankThreeAsym_shifts : hodgeTateShift weightRankThreeAsym = ![5, 1, -2] ∧
      weightRankThreeAsym.weight ≠ weightRankThreeAsym.conjWeight ∧
      IsDominantWeight weightRankThreeAsym ∧ IsConjSelfDualWeight weightRankThreeAsym := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    unfold hodgeTateShift weightRankThreeAsym
    fin_cases i
    exacts [by decide, by decide, by decide]
  · intro heq
    have h0 := congrFun heq 0
    unfold weightRankThreeAsym at h0
    exact absurd h0 (by decide)
  · unfold IsDominantWeight weightRankThreeAsym
    decide
  · unfold IsConjSelfDualWeight weightRankThreeAsym
    decide
/-- Rank-$2$ middle-concentrated cohomology cut at $q_w = 5$ with $m_1 = 2$ and Gaussian block. -/
def cohCutRankTwoFive : MiddleCohomologyCut 2 ℚ where
  degMult := ![0, 2, 0, 0]
  degFrob := fun k ↦ if k.1 = 1 then Matrix.of ![![2, -1], ![1, 2]]
    else Matrix.diagonal ![(k.1 : ℚ) + 1, (k.1 : ℚ) + 2]
/-- Rank-$3$ middle-concentrated cohomology cut at $q_w = 7$ with $m_2 = 1$ and Frobenius matrix
of eigenvalues $(7i, -7i, 7)$. -/
def cohCutRankThreeSeven : MiddleCohomologyCut 3 ℚ where
  degMult := ![0, 0, 1, 0, 0, 0]
  degFrob := fun k ↦ if k.1 = 2 then Matrix.of ![![0, -7, 0], ![7, 0, 0], ![0, 0, 7]]
    else Matrix.diagonal ![(k.1 : ℚ) + 1, (k.1 : ℚ) + 2, (k.1 : ℚ) + 3]
/-- Closed ground verification of raw Lefschetz trace $-8$, rectified trace $+8$, middle trace
$4$, and middle concentration for `cohCutRankTwoFive`. -/
theorem cohCutRankTwoFive_traces : lefschetzPowerTrace cohCutRankTwoFive 1 = -8 ∧
      signedMiddleTrace (by decide : 1 ≤ 2) cohCutRankTwoFive 1 = 8 ∧
      (middleFrobMatrix (by decide : 1 ≤ 2) cohCutRankTwoFive).trace = 4 ∧
      IsMiddleConcentrated (by decide : 1 ≤ 2) cohCutRankTwoFive := by
  have hconc : IsMiddleConcentrated (by decide : 1 ≤ 2) cohCutRankTwoFive := by
    unfold IsMiddleConcentrated middleMultiplicity middleCohIndex cohCutRankTwoFive
    decide
  have htr : (middleFrobMatrix (by decide : 1 ≤ 2) cohCutRankTwoFive).trace = 4 := by
    norm_num [middleFrobMatrix, middleCohIndex, cohCutRankTwoFive, Matrix.trace_fin_two]
  have hst := signedMiddleTrace_eq_mult_trace hconc 1
  have hlef : lefschetzPowerTrace cohCutRankTwoFive 1 = -8 := by
    rw [hst.1, pow_one, pow_one, htr]
    norm_num [middleMultiplicity, middleCohIndex, cohCutRankTwoFive]
  have hsig : signedMiddleTrace (by decide : 1 ≤ 2) cohCutRankTwoFive 1 = 8 := by
    rw [hst.2, pow_one, htr]
    norm_num [middleMultiplicity, middleCohIndex, cohCutRankTwoFive]
  exact ⟨hlef, hsig, htr, hconc⟩
/-- Closed ground verification of trace $7$, second-power trace $-49$, determinant $343 = 7^3$,
and middle concentration for `cohCutRankThreeSeven`. -/
theorem cohCutRankThreeSeven_traces : lefschetzPowerTrace cohCutRankThreeSeven 1 = 7 ∧
      signedMiddleTrace (by decide : 1 ≤ 3) cohCutRankThreeSeven 2 = -49 ∧
      (middleFrobMatrix (by decide : 1 ≤ 3) cohCutRankThreeSeven).det = 343 ∧
      IsMiddleConcentrated (by decide : 1 ≤ 3) cohCutRankThreeSeven := by
  have hconc : IsMiddleConcentrated (by decide : 1 ≤ 3) cohCutRankThreeSeven := by
    unfold IsMiddleConcentrated middleMultiplicity middleCohIndex cohCutRankThreeSeven
    decide
  have hA : middleFrobMatrix (by decide : 1 ≤ 3) cohCutRankThreeSeven =
      Matrix.of ![![(0 : ℚ), -7, 0], ![7, 0, 0], ![0, 0, 7]] := rfl
  have htr1 : ((middleFrobMatrix (by decide : 1 ≤ 3) cohCutRankThreeSeven) ^ 1).trace = 7 := by
    rw [pow_one, hA, Matrix.trace_fin_three]
    norm_num
  have htr2 : ((middleFrobMatrix (by decide : 1 ≤ 3) cohCutRankThreeSeven) ^ 2).trace = -49 := by
    rw [sq, hA, Matrix.trace_fin_three]
    norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  have hlef : lefschetzPowerTrace cohCutRankThreeSeven 1 = 7 := by
    rw [(signedMiddleTrace_eq_mult_trace hconc 1).1, htr1]
    norm_num [middleMultiplicity, middleCohIndex, cohCutRankThreeSeven]
  have hsig2 : signedMiddleTrace (by decide : 1 ≤ 3) cohCutRankThreeSeven 2 = -49 := by
    rw [(signedMiddleTrace_eq_mult_trace hconc 2).2, htr2]
    norm_num [middleMultiplicity, middleCohIndex, cohCutRankThreeSeven]
  have hdet : (middleFrobMatrix (by decide : 1 ≤ 3) cohCutRankThreeSeven).det = 343 := by
    rw [hA, Matrix.det_fin_three]
    norm_num
  exact ⟨hlef, hsig2, hdet, hconc⟩
/-- Concrete rank-$2$ `PolarizedGaloisRep` on `Multiplicative ℤ` with scalar factor $1 / 5$. -/
noncomputable def polarizedRepRankTwoFive : PolarizedGaloisRep 2 (Multiplicative ℤ) ℚ where
  rep := zpowersHom (Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![2, -1], ![1, 2]])
      (by norm_num [Matrix.det_fin_two]))
  conjInv := MulEquiv.refl (Multiplicative ℤ)
  cycChar := zpowersHom ℚˣ (Units.mk0 (1 / 5 : ℚ) (by norm_num))
  pairing := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![0, 1], ![-1, 0]])
    (by norm_num [Matrix.det_fin_two])
/-- Concrete rank-$3$ `PolarizedGaloisRep` on `Multiplicative ℤ` with scalar factor $1 / 7$. -/
noncomputable def polarizedRepRankThreeSeven : PolarizedGaloisRep 3 (Multiplicative ℤ) ℚ where
  rep := zpowersHom (Matrix.GeneralLinearGroup (Fin 3) ℚ) (Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of ![![-3, -11, 5], ![6, 8, -3], ![2, 5, 6]]) (by norm_num [Matrix.det_fin_three]))
  conjInv := MulEquiv.refl (Multiplicative ℤ)
  cycChar := zpowersHom ℚˣ (Units.mk0 (1 / 7 : ℚ) (by norm_num))
  pairing := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![1, 1, 0], ![1, 2, 0], ![0, 0, 1]]) (by norm_num [Matrix.det_fin_three])
/-- Integer-power propagation of $A^T J A = u \cdot J$ on `Multiplicative ℤ`. -/
private theorem zpowers_polarized_of_gen {n : ℕ}
    (A J : Matrix.GeneralLinearGroup (Fin n) ℚ) (u : ℚˣ)
    (hgen : A.valᵀ * J.val * A.val = (u : ℚ) • J.val) (σ : Multiplicative ℤ) :
    (zpowersHom (Matrix.GeneralLinearGroup (Fin n) ℚ) A σ).valᵀ * J.val *
        (zpowersHom (Matrix.GeneralLinearGroup (Fin n) ℚ) A σ).val =
      (((zpowersHom ℚˣ u σ) : ℚˣ) : ℚ) • J.val := by
  rw [zpowersHom_apply, zpowersHom_apply]
  have hinv_gen : (A⁻¹).valᵀ * J.val * (A⁻¹).val = ((u⁻¹ : ℚˣ) : ℚ) • J.val := by
    have h1 : (A⁻¹).valᵀ * (A.valᵀ * J.val * A.val) * (A⁻¹).val = J.val := by
      calc (A⁻¹).valᵀ * (A.valᵀ * J.val * A.val) * (A⁻¹).val
          = ((A⁻¹).valᵀ * A.valᵀ) * J.val * (A.val * (A⁻¹).val) := by simp [Matrix.mul_assoc]
        _ = ((A.val * (A⁻¹).val)ᵀ) * J.val * (A.val * (A⁻¹).val) := by rw [← Matrix.transpose_mul]
        _ = J.val := by simp
    rw [hgen] at h1
    calc (A⁻¹).valᵀ * J.val * (A⁻¹).val
        = ((u⁻¹ : ℚˣ) : ℚ) • ((u : ℚ) • ((A⁻¹).valᵀ * J.val * (A⁻¹).val)) := by
            rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((u⁻¹ : ℚˣ) : ℚ) • J.val := by
            simpa [Matrix.mul_smul, Matrix.smul_mul] using
              congrArg (fun M : Matrix (Fin n) (Fin n) ℚ ↦ ((u⁻¹ : ℚˣ) : ℚ) • M) h1
  induction σ.toAdd using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [zpow_add_one, zpow_add_one, Units.val_mul, Matrix.transpose_mul, Units.val_mul]
      calc (A.valᵀ * (A ^ (k : ℤ)).valᵀ) * J.val * ((A ^ (k : ℤ)).val * A.val)
          = A.valᵀ * ((A ^ (k : ℤ)).valᵀ * J.val * (A ^ (k : ℤ)).val) * A.val := by
              simp [Matrix.mul_assoc]
        _ = ((u ^ (k : ℤ) : ℚˣ) : ℚ) • (A.valᵀ * J.val * A.val) := by
              rw [ih]
              simp [Matrix.mul_assoc]
        _ = (((u ^ (k : ℤ) : ℚˣ) : ℚ) * (u : ℚ)) • J.val := by rw [hgen, smul_smul]
  | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, Units.val_mul,
        Matrix.transpose_mul, Units.val_mul]
      calc ((A⁻¹).valᵀ * (A ^ (-(k : ℤ))).valᵀ) * J.val * ((A ^ (-(k : ℤ))).val * (A⁻¹).val)
          = (A⁻¹).valᵀ * ((A ^ (-(k : ℤ))).valᵀ * J.val * (A ^ (-(k : ℤ))).val) * (A⁻¹).val := by
              simp [Matrix.mul_assoc]
        _ = ((u ^ (-(k : ℤ)) : ℚˣ) : ℚ) • ((A⁻¹).valᵀ * J.val * (A⁻¹).val) := by
              rw [ih]
              simp [Matrix.mul_assoc]
        _ = (((u ^ (-(k : ℤ)) : ℚˣ) : ℚ) * ((u⁻¹ : ℚˣ) : ℚ)) • J.val := by
              rw [hinv_gen, smul_smul]
/-- Ground verification of $\mathrm{Tr} = 4$, $\det = 5$, and polarization in rank $2$. -/
theorem polarizedRepRankTwoFive_polarized :
    (polarizedRepRankTwoFive.rep (Multiplicative.ofAdd 1)).val.trace = 4 ∧
      (polarizedRepRankTwoFive.rep (Multiplicative.ofAdd 1)).val.det = 5 ∧
      (twistedDualHom polarizedRepRankTwoFive (Multiplicative.ofAdd 1)).val.trace = 4 ∧
      IsPolarizedGaloisRep polarizedRepRankTwoFive := by
  have htr : (polarizedRepRankTwoFive.rep (Multiplicative.ofAdd 1)).val.trace = 4 := by
    norm_num [polarizedRepRankTwoFive, Matrix.trace_fin_two]
  have hdet : (polarizedRepRankTwoFive.rep (Multiplicative.ofAdd 1)).val.det = 5 := by
    norm_num [polarizedRepRankTwoFive, Matrix.det_fin_two]
  have hpol : IsPolarizedGaloisRep polarizedRepRankTwoFive := by
    refine ⟨fun σ ↦ MulEquiv.refl_apply σ, fun σ ↦ congrArg _ (MulEquiv.refl_apply σ), fun σ ↦ ?_⟩
    have hpow : polarizedRepRankTwoFive.cycChar σ ^ (1 - ((2 : ℕ) : ℤ)) =
        zpowersHom ℚˣ (Units.mk0 (5 : ℚ) (by norm_num)) σ := by
      dsimp [polarizedRepRankTwoFive]
      rw [← zpow_mul, mul_neg_one, zpow_neg, ← inv_zpow]
      congr 1
      ext
      norm_num
    rw [hpow]
    dsimp [polarizedRepRankTwoFive]
    refine zpowers_polarized_of_gen _ _ (Units.mk0 (5 : ℚ) (by norm_num)) ?_ σ
    exact mat_fin_two_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨htr, hdet, ?_, hpol⟩
  have hcp := (polarized_trace_and_charpoly_conj hpol (Multiplicative.ofAdd 1)).2.2
  rw [Matrix.trace_eq_neg_charpoly_coeff, ← hcp, ← Matrix.trace_eq_neg_charpoly_coeff]
  exact htr
/-- Ground verification of $\mathrm{Tr} = 11$, $\det = 343$, and polarization in rank $3$. -/
theorem polarizedRepRankThreeSeven_polarized :
    (polarizedRepRankThreeSeven.rep (Multiplicative.ofAdd 1)).val.trace = 11 ∧
      (polarizedRepRankThreeSeven.rep (Multiplicative.ofAdd 1)).val.det = 343 ∧
      IsPolarizedGaloisRep polarizedRepRankThreeSeven := by
  refine ⟨?_, ?_, ⟨fun σ ↦ MulEquiv.refl_apply σ, fun σ ↦ congrArg _ (MulEquiv.refl_apply σ),
    fun σ ↦ ?_⟩⟩
  · norm_num [polarizedRepRankThreeSeven, Matrix.trace_fin_three]
  · norm_num [polarizedRepRankThreeSeven, Matrix.det_fin_three]
  · have hpow : polarizedRepRankThreeSeven.cycChar σ ^ (1 - ((3 : ℕ) : ℤ)) =
        zpowersHom ℚˣ (Units.mk0 (49 : ℚ) (by norm_num)) σ := by
      dsimp [polarizedRepRankThreeSeven]
      rw [← zpow_mul, mul_comm _ (-2 : ℤ), zpow_mul]
      congr 1
      ext
      norm_num
    rw [hpow]
    dsimp [polarizedRepRankThreeSeven]
    refine zpowers_polarized_of_gen _ _ (Units.mk0 (49 : ℚ) (by norm_num)) ?_ σ
    exact mat_fin_three_eq (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_three])
/-- Rank-$2$ pure weight-$1$ Frobenius–Satake realization at $q_w = 5, \ell = 3$ ($2 \pm i$). -/
noncomputable def satakeMatchTwoFive : FrobeniusSatakeMatch 2 :=
  { placeNorm := 5, ellPrime := 3, frobMat := Matrix.of ![![2, -1], ![1, 2]],
    satake := ![2 + Complex.I, 2 - Complex.I] }
/-- Rank-$2$ pure weight-$1$ Frobenius–Satake realization at $q_w = 11, \ell = 5$ ($3 \pm
\sqrt{2}\,i$). -/
noncomputable def satakeMatchTwoEleven : FrobeniusSatakeMatch 2 :=
  { placeNorm := 11, ellPrime := 5, frobMat := Matrix.of ![![3, -2], ![1, 3]],
    satake := ![3 + (Real.sqrt 2 : ℂ) * Complex.I, 3 - (Real.sqrt 2 : ℂ) * Complex.I] }
/-- Rank-$3$ pure weight-$2$ Frobenius–Satake realization at $q_w = 5, \ell = 3$ ($(3 + 4i, 3 -
4i, 5)$). -/
noncomputable def satakeMatchThreeFive : FrobeniusSatakeMatch 3 :=
  { placeNorm := 5, ellPrime := 3, frobMat := Matrix.of ![![3, -4, 0], ![4, 3, 0], ![0, 0, 5]],
    satake := ![3 + 4 * Complex.I, 3 - 4 * Complex.I, 5] }
/-- Rank-$3$ pure weight-$2$ Frobenius–Satake match at $q_w = 7, \ell = 5$ ($(7i, -7i, 7)$). -/
noncomputable def satakeMatchThreeSeven : FrobeniusSatakeMatch 3 :=
  { placeNorm := 7, ellPrime := 5, frobMat := Matrix.of ![![0, -7, 0], ![7, 0, 0], ![0, 0, 7]],
    satake := ![7 * Complex.I, -7 * Complex.I, 7] }
/-- Norm helper for $a + b i$ with $a, b \in \mathbb{R}$ and $r \ge 0$. -/
private theorem norm_re_add_im_eq {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = r := by
  have hnsq : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = r ^ 2 := by
    rw [Complex.normSq_add_mul_I]
    exact hsq
  rw [Complex.normSq_eq_norm_sq] at hnsq
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I),
    sq_nonneg (‖(a : ℂ) + (b : ℂ) * Complex.I‖ - r)]
/-- Quadratic identity $(X - (a + b))(X - (a - b)) = X^2 - 2 a X + (a^2 - b^2)$. -/
private theorem quad_charpoly_factor (a b : ℂ) :
    (X - C (a + b)) * (X - C (a - b)) = X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2) := by
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring
/-- Ground verification of circle norm $1$, bound $4 \le 2\sqrt{5}$, and purity at $q_w = 5$. -/
theorem satakeMatchTwoFive_verified : ‖normalizedSatake satakeMatchTwoFive 0‖ = 1 ∧
      ‖satakeMatchTwoFive.frobMat.trace‖ ≤ 2 * Real.sqrt 5 ∧
      IsWeilPureSatake satakeMatchTwoFive ∧ MatchesLocalLanglands satakeMatchTwoFive := by
  have hrad : weilWeightRadius 2 5 = Real.sqrt 5 := by
    unfold weilWeightRadius
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hpure : IsWeilPureSatake satakeMatchTwoFive := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    change ‖satakeMatchTwoFive.satake i‖ = weilWeightRadius 2 5
    rw [hrad]
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · simpa [satakeMatchTwoFive] using
        norm_re_add_im_eq (a := 2) (b := 1) (Real.sqrt_nonneg 5) (by linarith)
    · simpa [satakeMatchTwoFive, sub_eq_add_neg] using
        norm_re_add_im_eq (a := 2) (b := -1) (Real.sqrt_nonneg 5) (by linarith)
  have hloc : MatchesLocalLanglands satakeMatchTwoFive := by
    refine ⟨by decide, ?_⟩
    dsimp [satakeMatchTwoFive]
    rw [Matrix.charpoly_fin_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.of_apply]
    rw [quad_charpoly_factor 2 Complex.I, Complex.I_sq]
    norm_num
  have hbound := (deligne_weil_trace_and_det_norm hpure hloc).1
  change ‖satakeMatchTwoFive.frobMat.trace‖ ≤ (2 : ℝ) * weilWeightRadius 2 5 at hbound
  rw [hrad] at hbound
  exact ⟨(satake_norm_and_unit_circle hpure 0).2.2, hbound, hpure, hloc⟩
/-- Ground evaluation of `frobGeneralLinear`, `localEulerDet`, and `attachFromMiddleCoh`. -/
theorem satakeMatchTwoFive_euler_gl :
    (frobGeneralLinear satakeMatchTwoFive satakeMatchTwoFive_verified.2.2.1
        satakeMatchTwoFive_verified.2.2.2).val.det = 5 ∧
      localEulerDet satakeMatchTwoFive 1 = 2 / 5 ∧ attachFromMiddleCoh (by decide : 1 ≤ 2) 5 3
        { degMult := ![0, 1, 0, 0],
          degFrob := fun k ↦ if k.1 = 1 then satakeMatchTwoFive.frobMat
            else Matrix.diagonal ![(k.1 : ℂ) + 1, (k.1 : ℂ) + 2] }
        satakeMatchTwoFive.satake = satakeMatchTwoFive := by
  refine ⟨?_, ?_, frobeniusSatakeMatch_ext rfl rfl rfl rfl⟩
  · change satakeMatchTwoFive.frobMat.det = 5
    norm_num [satakeMatchTwoFive, Matrix.det_fin_two]
  · rw [localEulerDet_eq_prod satakeMatchTwoFive_verified.2.2.2 1, Fin.prod_univ_two]
    dsimp [satakeMatchTwoFive]
    rw [Complex.cpow_neg_one]
    calc (1 - (2 + Complex.I) * (5 : ℂ)⁻¹) * (1 - (2 - Complex.I) * (5 : ℂ)⁻¹)
        = (25 - 20 + (4 - Complex.I ^ 2)) / 25 := by ring
      _ = 2 / 5 := by
            rw [Complex.I_sq]
            norm_num
/-- Ground verification of $|3 \pm \sqrt{2}\,i|^2 = 11$ and purity on `satakeMatchTwoEleven`. -/
theorem satakeMatchTwoEleven_verified : ‖satakeMatchTwoEleven.satake 0‖ ^ 2 = 11 ∧
      ‖satakeMatchTwoEleven.frobMat.trace‖ ≤ 2 * Real.sqrt 11 ∧
      IsWeilPureSatake satakeMatchTwoEleven ∧ MatchesLocalLanglands satakeMatchTwoEleven := by
  have hrad : weilWeightRadius 2 11 = Real.sqrt 11 := by
    unfold weilWeightRadius
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hpure : IsWeilPureSatake satakeMatchTwoEleven := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    change ‖satakeMatchTwoEleven.satake i‖ = weilWeightRadius 2 11
    rw [hrad]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h11 : (Real.sqrt 11) ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · simpa [satakeMatchTwoEleven] using
        norm_re_add_im_eq (a := 3) (b := Real.sqrt 2) (Real.sqrt_nonneg 11) (by linarith)
    · simpa [satakeMatchTwoEleven, sub_eq_add_neg] using
        norm_re_add_im_eq (a := 3) (b := -Real.sqrt 2) (Real.sqrt_nonneg 11) (by linarith)
  have hloc : MatchesLocalLanglands satakeMatchTwoEleven := by
    refine ⟨by decide, ?_⟩
    dsimp [satakeMatchTwoEleven]
    rw [Matrix.charpoly_fin_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.of_apply]
    have hsq2 : ((Real.sqrt 2 : ℂ) * Complex.I) ^ 2 = -2 := by
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]
      norm_num
    rw [quad_charpoly_factor 3 ((Real.sqrt 2 : ℂ) * Complex.I), hsq2]
    norm_num
  have hbound := (deligne_weil_trace_and_det_norm hpure hloc).1
  change ‖satakeMatchTwoEleven.frobMat.trace‖ ≤ (2 : ℝ) * weilWeightRadius 2 11 at hbound
  rw [hrad] at hbound
  have hsq0 : ‖satakeMatchTwoEleven.satake 0‖ ^ 2 = (11 : ℝ) ^ (2 - 1) :=
    (satake_norm_and_unit_circle hpure 0).1
  norm_num at hsq0
  exact ⟨hsq0, hbound, hpure, hloc⟩
/-- Ground verification of $|\alpha_i|^2 = 25$ and $\det = 125$ on `satakeMatchThreeFive`. -/
theorem satakeMatchThreeFive_verified : (∀ i : Fin 3, ‖satakeMatchThreeFive.satake i‖ ^ 2 = 25) ∧
      satakeMatchThreeFive.frobMat.det = 125 ∧
      IsWeilPureSatake satakeMatchThreeFive ∧ MatchesLocalLanglands satakeMatchThreeFive := by
  have hrad : weilWeightRadius 3 5 = 5 := by norm_num [weilWeightRadius]
  have hpure : IsWeilPureSatake satakeMatchThreeFive := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    change ‖satakeMatchThreeFive.satake i‖ = weilWeightRadius 3 5
    rw [hrad]
    fin_cases i
    · simpa [satakeMatchThreeFive] using
        norm_re_add_im_eq (a := 3) (b := 4) (by norm_num) (by norm_num)
    · simpa [satakeMatchThreeFive, sub_eq_add_neg] using
        norm_re_add_im_eq (a := 3) (b := -4) (by norm_num) (by norm_num)
    · dsimp [satakeMatchThreeFive]
      norm_num
  have hloc : MatchesLocalLanglands satakeMatchThreeFive := by
    refine ⟨by decide, ?_⟩
    dsimp [satakeMatchThreeFive]
    rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
    simp only [Matrix.charmatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.diagonal_apply, Fin.isValue]
    norm_num [ite_true, ite_false]
    have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination (C 4 : ℂ[X]) ^ 2 * (X - C 5) * hI2
  have hdet : satakeMatchThreeFive.frobMat.det = 125 := by
    norm_num [satakeMatchThreeFive, Matrix.det_fin_three]
  refine ⟨fun i ↦ ?_, hdet, hpure, hloc⟩
  have hsq : ‖satakeMatchThreeFive.satake i‖ ^ 2 = (5 : ℝ) ^ (3 - 1) :=
    (satake_norm_and_unit_circle hpure i).1
  norm_num at hsq
  exact hsq
/-- Ground verification of $|\alpha_i|^2 = 49$ and $\det = 343$ on `satakeMatchThreeSeven`. -/
theorem satakeMatchThreeSeven_verified : (∀ i : Fin 3, ‖satakeMatchThreeSeven.satake i‖ ^ 2 = 49) ∧
      satakeMatchThreeSeven.frobMat.det = 343 ∧
      IsWeilPureSatake satakeMatchThreeSeven ∧ MatchesLocalLanglands satakeMatchThreeSeven := by
  have hrad : weilWeightRadius 3 7 = 7 := by norm_num [weilWeightRadius]
  have hpure : IsWeilPureSatake satakeMatchThreeSeven := by
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    change ‖satakeMatchThreeSeven.satake i‖ = weilWeightRadius 3 7
    rw [hrad]
    fin_cases i
    exacts [by norm_num [satakeMatchThreeSeven], by norm_num [satakeMatchThreeSeven],
      by norm_num [satakeMatchThreeSeven]]
  have hloc : MatchesLocalLanglands satakeMatchThreeSeven := by
    refine ⟨by decide, ?_⟩
    dsimp [satakeMatchThreeSeven]
    rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
    simp only [Matrix.charmatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.diagonal_apply, Fin.isValue]
    norm_num [ite_true, ite_false]
    have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination (C 7 : ℂ[X]) ^ 2 * (X - C 7) * hI2
  have hdet : satakeMatchThreeSeven.frobMat.det = 343 := by
    norm_num [satakeMatchThreeSeven, Matrix.det_fin_three]
  refine ⟨fun i ↦ ?_, hdet, hpure, hloc⟩
  have hsq : ‖satakeMatchThreeSeven.satake i‖ ^ 2 = (7 : ℝ) ^ (3 - 1) :=
    (satake_norm_and_unit_circle hpure i).1
  norm_num at hsq
  exact hsq

end GroundRealizations

/-! ### 6. Sharpness obstructions -/

section SharpnessObstructions
/-- Dominant rank-$3$ conjugate-self-dual weight $a = (2, 2, -2)$ with colliding $a_0 = a_1 = 2$. -/
def collidingDomWeightThree : RegularHodgeWeight 3 :=
  { weight := ![2, 2, -2], conjWeight := ![2, -2, -2] }
/-- Strict Hodge–Tate gap, dominance, and duality on `collidingDomWeightThree`. -/
theorem collidingDomWeightThree_gap :
    hodgeTateShift collidingDomWeightThree 1 + 1 ≤ hodgeTateShift collidingDomWeightThree 0 ∧
      IsDominantWeight collidingDomWeightThree ∧ IsConjSelfDualWeight collidingDomWeightThree := by
  unfold IsDominantWeight IsConjSelfDualWeight hodgeTateShift collidingDomWeightThree
  decide
/-- **Sharpness Obstruction (i)**: omitting the $\rho$-shift $(n - 1 - i)$ destroys regularity on
`collidingDomWeightThree`, since $a_0 = a_1 = 2$ violates coordinate injectivity. -/
theorem collidingDomWeightThree_not_inj :
    collidingDomWeightThree.weight 0 = collidingDomWeightThree.weight 1 ∧
      ¬ Function.Injective collidingDomWeightThree.weight :=
  ⟨rfl, fun hinj ↦ absurd (hinj rfl : (0 : Fin 3) = 1) (by decide)⟩
/-- Non-conjugate-self-dual Galois representation sending the Frobenius generator to
$\begin{pmatrix} 3 & 1 \\ 0 & 2 \end{pmatrix}$ of determinant $6$ and trace $5$. -/
noncomputable def asymDetGaloisRepTwo : PolarizedGaloisRep 2 (Multiplicative ℤ) ℚ where
  rep := zpowersHom (Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![3, 1], ![0, 2]])
      (by norm_num [Matrix.det_fin_two]))
  conjInv := MulEquiv.refl (Multiplicative ℤ)
  cycChar := zpowersHom ℚˣ (Units.mk0 (1 / 5 : ℚ) (by norm_num))
  pairing := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![0, 1], ![-1, 0]])
    (by norm_num [Matrix.det_fin_two])
/-- Positive determinant ($\det = 6$) and trace ($\mathrm{Tr} = 5$) of `asymDetGaloisRepTwo`. -/
theorem asymDetGaloisRepTwo_invariants :
    (conjGaloisHom asymDetGaloisRepTwo (Multiplicative.ofAdd 1)).val.det = 6 ∧
      (conjGaloisHom asymDetGaloisRepTwo (Multiplicative.ofAdd 1)).val.trace = 5 := by
  exact ⟨by norm_num [conjGaloisHom, asymDetGaloisRepTwo, Matrix.det_fin_two],
    by norm_num [conjGaloisHom, asymDetGaloisRepTwo, Matrix.trace_fin_two]⟩
/-- **Sharpness Obstruction (ii)**: `asymDetGaloisRepTwo` fails determinant duality ($36 \ne 25$),
so no pairing matrix $J \in \mathrm{GL}_2(\mathbb{Q})$ can polarize it. -/
theorem asymDetGaloisRepTwo_unpolarizable :
    (conjGaloisHom asymDetGaloisRepTwo (Multiplicative.ofAdd 1)).val.det *
        (conjGaloisHom asymDetGaloisRepTwo (Multiplicative.ofAdd 1)).val.det ≠ 25 ∧
      ∀ J : Matrix.GeneralLinearGroup (Fin 2) ℚ,
        ¬ IsPolarizedGaloisRep { asymDetGaloisRepTwo with pairing := J } := by
  have hne : (conjGaloisHom asymDetGaloisRepTwo (Multiplicative.ofAdd 1)).val.det *
      (conjGaloisHom asymDetGaloisRepTwo (Multiplicative.ofAdd 1)).val.det ≠ 25 := by
    rw [asymDetGaloisRepTwo_invariants.1]
    norm_num
  refine ⟨hne, fun J hpol ↦ ?_⟩
  have hdet := (polarized_det_mul hpol (Multiplicative.ofAdd 1)).2
  have h6 : ({ asymDetGaloisRepTwo with pairing := J }.rep (Multiplicative.ofAdd 1)).val.det = 6 :=
    asymDetGaloisRepTwo_invariants.1
  have hconj : ({ asymDetGaloisRepTwo with pairing := J }.rep
      ({ asymDetGaloisRepTwo with pairing := J }.conjInv (Multiplicative.ofAdd 1))).val.det = 6 :=
    asymDetGaloisRepTwo_invariants.1
  have hχ : (({ asymDetGaloisRepTwo with pairing := J }.cycChar
      (Multiplicative.ofAdd 1) ^ (-((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 1)) : ℚˣ) : ℚ) = 25 := by
    have hu : { asymDetGaloisRepTwo with pairing := J }.cycChar (Multiplicative.ofAdd 1) =
        Units.mk0 (1 / 5 : ℚ) (by norm_num) := by simp [asymDetGaloisRepTwo]
    rw [hu, show (-((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 1)) = -(2 : ℕ) by norm_num,
      zpow_neg, zpow_natCast]
    norm_num
  rw [hconj, h6, hχ] at hdet
  norm_num at hdet
/-- Impure Eisenstein / CAP Frobenius–Satake match $(\alpha_0, \alpha_1) = (5, 1)$ at $q_w = 5$. -/
def eisensteinParamTwoFive : FrobeniusSatakeMatch 2 :=
  { placeNorm := 5, ellPrime := 3, frobMat := Matrix.of ![![5, 1], ![0, 1]], satake := ![5, 1] }
/-- Verification of $\det = 5$, $\mathrm{Tr} = 6$, and local match on `eisensteinParamTwoFive`. -/
theorem eisensteinParamTwoFive_det_trace :
    eisensteinParamTwoFive.frobMat.det = 5 ∧ eisensteinParamTwoFive.frobMat.trace = 6 ∧
      MatchesLocalLanglands eisensteinParamTwoFive := by
  have hloc : MatchesLocalLanglands eisensteinParamTwoFive := by
    refine ⟨by decide, ?_⟩
    dsimp [eisensteinParamTwoFive]
    rw [Matrix.charpoly_fin_two, Fin.prod_univ_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    have h51 : ((5 : ℂ) : ℂ) = 3 + 2 ∧ ((1 : ℂ) : ℂ) = 3 - 2 := ⟨by norm_num, by norm_num⟩
    rw [h51.1, h51.2, quad_charpoly_factor 3 2]
    norm_num
  have htd := frobMat_charpolyRev_trace_det hloc
  refine ⟨?_, ?_, hloc⟩
  · rw [htd.2.2, Fin.prod_univ_two]
    norm_num [eisensteinParamTwoFive]
  · rw [htd.2.1, Fin.sum_univ_two]
    norm_num [eisensteinParamTwoFive]
/-- **Sharpness Obstruction (iii)**: `eisensteinParamTwoFive` violates `IsWeilPureSatake`
($\|\alpha_0\| = 5 \ne \sqrt{5}$), breaks the Deligne–Weil bound ($6 > 2\sqrt{5}$), and vanishes
in `localEulerDet` at $s = 1 > 1 / 2$. -/
theorem eisensteinParamTwoFive_impure :
    ‖eisensteinParamTwoFive.satake 0‖ = 5 ∧ ¬ IsWeilPureSatake eisensteinParamTwoFive ∧
      (2 : ℝ) * weilWeightRadius 2 5 < ‖eisensteinParamTwoFive.frobMat.trace‖ ∧
      localEulerDet eisensteinParamTwoFive 1 = 0 := by
  have hn0 : ‖eisensteinParamTwoFive.satake 0‖ = 5 := by norm_num [eisensteinParamTwoFive]
  have himp : ¬ IsWeilPureSatake eisensteinParamTwoFive := fun hpure ↦ by
    have hsq := (satake_norm_and_unit_circle hpure 0).1
    rw [hn0] at hsq
    norm_num [eisensteinParamTwoFive] at hsq
  refine ⟨hn0, himp, ?_, ?_⟩
  · rw [eisensteinParamTwoFive_det_trace.2.1]
    have htr_norm : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [htr_norm]
    have hps := weilWeightRadius_pos_and_sq (n := 2) (q := 5) (by decide)
    have hsq5 : (weilWeightRadius 2 5) ^ 2 = 5 := by
      have h := hps.2
      norm_num at h
      exact h
    nlinarith [hps.1]
  · rw [localEulerDet_eq_prod eisensteinParamTwoFive_det_trace.2.2 1, Fin.prod_univ_two]
    dsimp [eisensteinParamTwoFive]
    rw [Complex.cpow_neg_one]
    norm_num
/-- Singular rank-$1$ bilinear pairing matrix $B = [[1, 2], [2, 4]] \in M_2(\mathbb{Q})$. -/
def singularPairingMatTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 2], ![2, 4]]
/-- Positive entry and vanishing-determinant evaluation for `singularPairingMatTwo`. -/
theorem singularPairingMatTwo_det :
    singularPairingMatTwo 0 1 = 2 ∧ singularPairingMatTwo.det = 0 :=
  ⟨rfl, by norm_num [singularPairingMatTwo, Matrix.det_fin_two]⟩
/-- **Sharpness Obstruction (iv)**: `singularPairingMatTwo` admits no lift into
$\mathrm{GL}_2(\mathbb{Q})$ and fails to enforce contragredient similarity ($A_1^T B A_2 = B$ with
$\det(A_1) = 2 \ne 1 / 3 = \det((A_2^{-1})^T)$). -/
theorem singularPairingMatTwo_non_sim :
    (¬ ∃ J : Matrix.GeneralLinearGroup (Fin 2) ℚ, J.val = singularPairingMatTwo) ∧
      ∃ A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) ℚ,
        A₁.valᵀ * singularPairingMatTwo * A₂.val = singularPairingMatTwo ∧
          A₁.val.det ≠ (glContragredientHom A₂).val.det ∧
          ¬ ∃ J : Matrix.GeneralLinearGroup (Fin 2) ℚ, A₁ = J⁻¹ * glContragredientHom A₂ * J := by
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJ⟩
    have hu : IsUnit singularPairingMatTwo.det := hJ ▸ (Matrix.GeneralLinearGroup.det J).isUnit
    rw [singularPairingMatTwo_det.2] at hu
    exact not_isUnit_zero hu
  · let A₁ : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![1, -2], ![0, 2]])
        (by norm_num [Matrix.det_fin_two])
    let A₂ : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![1, -4], ![0, 3]])
        (by norm_num [Matrix.det_fin_two])
    have hd1 : A₁.val.det = 2 := by norm_num [A₁, Matrix.det_fin_two]
    have hd2 : (glContragredientHom A₂).val.det = 1 / 3 := by
      rw [glContragredientHom_val, Matrix.det_transpose]
      have hmul : A₂.val.det * (A₂⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
      have hA2 : A₂.val.det = 3 := by norm_num [A₂, Matrix.det_fin_two]
      rw [hA2] at hmul
      linarith
    have hne : A₁.val.det ≠ (glContragredientHom A₂).val.det := hd1 ▸ hd2 ▸ by norm_num
    refine ⟨A₁, A₂, ?_, hne, ?_⟩
    · exact mat_fin_two_eq
        (by norm_num [A₁, A₂, singularPairingMatTwo, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [A₁, A₂, singularPairingMatTwo, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [A₁, A₂, singularPairingMatTwo, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [A₁, A₂, singularPairingMatTwo, Matrix.mul_apply, Fin.sum_univ_two])
    · rintro ⟨J, hJ⟩
      have hd := congrArg (fun X : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ X.val.det) hJ
      have hd_conj : (J⁻¹ * glContragredientHom A₂ * J).val.det =
          (glContragredientHom A₂).val.det := by
        rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
          ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_mul]
      rw [hd_conj, hd1, hd2] at hd
      norm_num at hd
/-- Unconcentrated rank-$2$ cohomology cut with Gaussian Frobenius in both $H^0$ and $H^1$. -/
def unconcentratedCutTwo : MiddleCohomologyCut 2 ℚ where
  degMult := ![1, 1, 0, 0]
  degFrob := fun k ↦ if k.1 ≤ 1 then Matrix.of ![![2, -1], ![1, 2]]
    else Matrix.diagonal ![(k.1 : ℚ) + 1, (k.1 : ℚ) + 2]
/-- **Sharpness Obstruction (v)**: without off-middle vanishing (`IsMiddleConcentrated`), the
alternating Lefschetz trace cancels to $0$ ($+4 - 4 = 0$) despite nonzero middle trace $4$. -/
theorem unconcentratedCutTwo_vanishes :
    (middleFrobMatrix (by decide : 1 ≤ 2) unconcentratedCutTwo).trace = 4 ∧
      lefschetzPowerTrace unconcentratedCutTwo 1 = 0 ∧
      ¬ IsMiddleConcentrated (by decide : 1 ≤ 2) unconcentratedCutTwo := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [middleFrobMatrix, middleCohIndex, unconcentratedCutTwo]
    norm_num [Matrix.trace_fin_two]
  · unfold lefschetzPowerTrace
    rw [Fin.sum_univ_four]
    norm_num [unconcentratedCutTwo, Matrix.trace_fin_two]
  · unfold IsMiddleConcentrated middleMultiplicity middleCohIndex unconcentratedCutTwo
    decide

end SharpnessObstructions

end NumberTheory.GaloisRepresentations.ShinRegularAttach
