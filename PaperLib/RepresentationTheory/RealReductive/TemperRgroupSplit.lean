module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Knapp-Zuckerman R-Group Decomposition and Tempered Packet Splitting for U(p, q)

Formalization of Part II, Theorem 14.2 of A. W. Knapp and G. J. Zuckerman (1982, *Ann. of Math.*
(2) 116, 457-501) and Chapter XIV, Theorem 14.91 of A. W. Knapp (1986, *Representation Theory of
Semisimple Groups: An Overview Based on Examples*, Princeton Mathematical Series 36).
-/

@[expose] public section
namespace RepresentationTheory.RealReductive.TemperRgroupSplit
/-! ### Section 1: Hyperoctahedral Real Weyl Group, Stabilizer, and Plancherel Reflections -/
section WeylAndPlancherel
private theorem zmodTwo_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
private theorem zmodTwo_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
/-- Sign action of `ZMod 2` on an additive group, fixing elements at `0` and negating at `1`. -/
def zmodSign {R : Type*} [Neg R] (ε : ZMod 2) (x : R) : R := if ε = 0 then x else -x
/-- Trivial `ZMod 2` sign acts as the identity. -/
@[scoped simp] theorem zmodSign_zero {R : Type*} [AddGroup R] (x : R) : zmodSign 0 x = x := rfl
/-- Nontrivial `ZMod 2` sign negates its argument. -/
@[scoped simp] theorem zmodSign_one {R : Type*} [AddGroup R] (x : R) : zmodSign 1 x = -x := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmodSign, h10]
/-- Every `ZMod 2` sign fixes `0`. -/
@[scoped simp] theorem zmodSign_at_zero {R : Type*} [AddGroup R] (ε : ZMod 2) :
    zmodSign ε (0 : R) = 0 :=
  (zmodTwo_eq_zero_or_one ε).elim (fun h => by simp [zmodSign, h]) (fun h => by simp [zmodSign, h])
/-- Additivity of `ZMod 2` signs translates into composition of sign involutions. -/
theorem zmodSign_add {R : Type*} [AddGroup R] (ε₁ ε₂ : ZMod 2) (x : R) :
    zmodSign (ε₁ + ε₂) x = zmodSign ε₁ (zmodSign ε₂ x) := by
  rcases zmodTwo_eq_zero_or_one ε₁ with rfl | rfl
  · exact (zmodTwo_eq_zero_or_one ε₂).elim (fun h => by simp [h]) (fun h => by simp [h])
  · rcases zmodTwo_eq_zero_or_one ε₂ with rfl | rfl
    · rfl
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zmodSign_zero, zmodSign_one, zmodSign_one, neg_neg]
/-- `zmodSign ε x` vanishes if and only if `x` vanishes. -/
theorem zmodSign_eq_zero_iff {R : Type*} [AddGroup R] (ε : ZMod 2) (x : R) :
    zmodSign ε x = 0 ↔ x = 0 :=
  (zmodTwo_eq_zero_or_one ε).elim (fun h => by simp [zmodSign, h]) (fun h => by simp [zmodSign, h])
/-- Over a characteristic-zero field, `zmodSign ε x = x` on nonzero `x` forces `ε = 0`. -/
theorem zmodSign_eq_self_iff {K : Type*} [Field K] [CharZero K] (ε : ZMod 2) {x : K}
    (hx : x ≠ 0) : zmodSign ε x = x ↔ ε = 0 := by
  refine ⟨fun heq => (zmodTwo_eq_zero_or_one ε).elim id fun h1 => ?_, fun h0 => by simp [h0]⟩
  rw [h1, zmodSign_one] at heq
  exact False.elim (mul_ne_zero (NeZero.ne (2 : K)) hx (by linear_combination -heq))
/-- Hyperoctahedral real Weyl group `(ZMod 2)^I ⋊ Perm I` acting on split hyperbolic planes. -/
structure SignedWeyl (I : Type*) where
  /-- Coordinate permutation across the split hyperbolic planes. -/
  perm : Equiv.Perm I
  /-- Coordinate sign-inversion indicator in `ZMod 2`. -/
  flip : I → ZMod 2
/-- Extensionality for `SignedWeyl`. -/
@[scoped ext] theorem SignedWeyl_ext {I : Type*} {w₁ w₂ : SignedWeyl I}
    (hp : w₁.perm = w₂.perm) (hf : w₁.flip = w₂.flip) : w₁ = w₂ := by
  rcases w₁ with ⟨_, _⟩
  rcases w₂ with ⟨_, _⟩
  congr
/-- Identity element of the hyperoctahedral Weyl group `SignedWeyl I`. -/
scoped instance instOneWeyl {I : Type*} : One (SignedWeyl I) := ⟨⟨1, 0⟩⟩
/-- Semidirect-product multiplication on `SignedWeyl I`. -/
scoped instance instMulWeyl {I : Type*} : Mul (SignedWeyl I) :=
  ⟨fun w₁ w₂ => ⟨w₁.perm * w₂.perm, fun i => w₁.flip i + w₂.flip (w₁.perm.symm i)⟩⟩
/-- Semidirect-product inversion on `SignedWeyl I`. -/
scoped instance instInvWeyl {I : Type*} : Inv (SignedWeyl I) :=
  ⟨fun w => ⟨w.perm.symm, fun i => w.flip (w.perm i)⟩⟩
/-- Group structure on the hyperoctahedral real Weyl group `SignedWeyl I`. -/
scoped instance instGroupWeyl {I : Type*} : Group (SignedWeyl I) where
  mul_assoc a b c := by
    exact SignedWeyl_ext (mul_assoc a.perm b.perm c.perm) (funext fun i =>
      add_assoc (a.flip i) (b.flip (a.perm.symm i)) (c.flip (b.perm.symm (a.perm.symm i))))
  one_mul a := by exact SignedWeyl_ext (one_mul a.perm) (funext fun i => zero_add (a.flip i))
  mul_one a := by exact SignedWeyl_ext (mul_one a.perm) (funext fun i => add_zero (a.flip i))
  inv_mul_cancel a := by
    exact SignedWeyl_ext (inv_mul_cancel a.perm)
      (funext fun i => zmodTwo_add_self (a.flip (a.perm i)))
/-- Canonical bijection between `SignedWeyl I` and `Equiv.Perm I × (I → ZMod 2)`. -/
def weylEquivProd (I : Type*) : SignedWeyl I ≃ Equiv.Perm I × (I → ZMod 2) :=
  ⟨fun w => (w.perm, w.flip), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
/-- Decidable equality on `SignedWeyl I` for finite decidable index types. -/
scoped instance instDecWeyl {I : Type*} [Fintype I] [DecidableEq I] :
    DecidableEq (SignedWeyl I) := Equiv.decidableEq (weylEquivProd I)
/-- Finite-type structure on `SignedWeyl I` of hyperoctahedral order `|I|! · 2^|I|`. -/
scoped instance instFinWeyl {I : Type*} [Fintype I] [DecidableEq I] : Fintype (SignedWeyl I) :=
  Fintype.ofEquiv (Equiv.Perm I × (I → ZMod 2)) (weylEquivProd I).symm
/-- Exact hyperoctahedral order formula `|SignedWeyl I| = |I|! · 2^|I|`. -/
theorem card_signedWeyl (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (SignedWeyl I) = Nat.factorial (Fintype.card I) * 2 ^ Fintype.card I := by
  rw [Fintype.card_congr (weylEquivProd I), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, ZMod.card]
/-- Action of `SignedWeyl I` on compact `ℂˣ`-character exponents `m : I → ℤ`. -/
def actChar {I : Type*} (w : SignedWeyl I) (m : I → ℤ) : I → ℤ := fun i => m (w.perm.symm i)
/-- Action of `SignedWeyl I` on split real frequencies `ν : I → K` by signed permutation. -/
def actFreq {I K : Type*} [AddGroup K] (w : SignedWeyl I) (ν : I → K) : I → K :=
  fun i => zmodSign (w.flip i) (ν (w.perm.symm i))
/-- Multiplicative compatibility of `actChar` and `actFreq` with `SignedWeyl I`. -/
theorem act_one_and_mul {I K : Type*} [AddGroup K] (w₁ w₂ : SignedWeyl I) (m : I → ℤ) (ν : I → K) :
    actChar (1 : SignedWeyl I) m = m ∧ actChar (w₁ * w₂) m = actChar w₁ (actChar w₂ m) ∧
      actFreq (1 : SignedWeyl I) ν = ν ∧ actFreq (w₁ * w₂) ν = actFreq w₁ (actFreq w₂ ν) :=
  ⟨rfl, rfl, funext fun i => zmodSign_zero (ν i), funext fun i =>
    zmodSign_add (w₁.flip i) (w₂.flip (w₁.perm.symm i)) (ν (w₂.perm.symm (w₁.perm.symm i)))⟩
/-- Parameter of a unitary cuspidal parabolic induction `Ind_{M A N}^{U(p, q)}(σ ⊗ e^{iν})`. -/
structure InducedParam (I K : Type*) where
  /-- Positive Hermitian signature `p` of `U(p, q)`. -/
  posSig : ℕ
  /-- Negative Hermitian signature `q` of `U(p, q)`. -/
  negSig : ℕ
  /-- Doubled regular Harish-Chandra weights `{2λ_a} ⊂ ℤ` of the elliptic discrete series `σ`. -/
  ellSet : Finset ℤ
  /-- Compact `ℂˣ`-character exponents `m : I → ℤ` (`z ↦ (z / |z|)^{m_i}`). -/
  charExp : I → ℤ
  /-- Continuous imaginary split frequencies `ν : I → K` (`z ↦ |z|^{i ν_i}`). -/
  splitFreq : I → K
/-- Extensionality for `InducedParam`. -/
@[scoped ext] theorem InducedParam_ext {I K : Type*} {P Q : InducedParam I K}
    (hp : P.posSig = Q.posSig) (hq : P.negSig = Q.negSig) (he : P.ellSet = Q.ellSet)
    (hc : P.charExp = Q.charExp) (hs : P.splitFreq = Q.splitFreq) : P = Q := by
  cases P
  cases Q
  congr
/-- Harish-Chandra elliptic parity congruence `m ≡ p + q - 1 (mod 2)` on `U(p, q)`. -/
def IsEllipticParity (p q : ℕ) (m : ℤ) : Prop := (m - ((p + q : ℤ) - 1)) % 2 = 0
/-- Harish-Chandra cuspidality conditions on `InducedParam I K` for `U(p, q)`. -/
def IsCuspidalParam {I K : Type*} [Fintype I] (P : InducedParam I K) : Prop :=
  1 ≤ P.posSig + P.negSig ∧ Fintype.card I ≤ min P.posSig P.negSig ∧
    P.ellSet.card + 2 * Fintype.card I = P.posSig + P.negSig ∧
    ∀ l ∈ P.ellSet, IsEllipticParity P.posSig P.negSig l
/-- Invariance of `IsEllipticParity` and anisotropic rank identity across `U(p₀, q₀)`. -/
theorem cuspidal_levi_ranks {I K : Type*} [Fintype I] (P : InducedParam I K) (p₀ q₀ : ℕ)
    (hp : p₀ + Fintype.card I = P.posSig) (hq : q₀ + Fintype.card I = P.negSig)
    (hP : IsCuspidalParam P) (m : ℤ) :
    P.ellSet.card = p₀ + q₀ ∧
      (IsEllipticParity p₀ q₀ m ↔ IsEllipticParity P.posSig P.negSig m) :=
  ⟨by have hcard := hP.2.2.1
      omega, by unfold IsEllipticParity
                omega⟩
private theorem weylStab_inv_mem {I K : Type*} [AddGroup K] (P : InducedParam I K)
    {w : SignedWeyl I}
    (hw : actChar w P.charExp = P.charExp ∧ actFreq w P.splitFreq = P.splitFreq) :
    actChar w⁻¹ P.charExp = P.charExp ∧ actFreq w⁻¹ P.splitFreq = P.splitFreq := by
  have hm := act_one_and_mul w⁻¹ w P.charExp P.splitFreq
  exact ⟨by rw [← hw.1, ← hm.2.1, inv_mul_cancel, hm.1, hw.1],
         by rw [← hw.2, ← hm.2.2.2, inv_mul_cancel, hm.2.2.1, hw.2]⟩
/-- Knapp-Stein Weyl stabilizer subgroup `W_σ(ν) ≤ SignedWeyl I` fixing `(charExp, splitFreq)`. -/
def weylStab {I K : Type*} [AddGroup K] (P : InducedParam I K) : Subgroup (SignedWeyl I) :=
  ⟨⟨⟨{ w : SignedWeyl I | actChar w P.charExp = P.charExp ∧ actFreq w P.splitFreq = P.splitFreq },
    fun {w₁ w₂} hw₁ hw₂ => by
      have hm := act_one_and_mul w₁ w₂ P.charExp P.splitFreq
      exact ⟨by rw [hm.2.1, hw₂.1, hw₁.1], by rw [hm.2.2.2, hw₂.2, hw₁.2]⟩⟩,
    ⟨rfl, (act_one_and_mul 1 1 P.charExp P.splitFreq).2.2.1⟩⟩,
    fun hw => by exact weylStab_inv_mem P hw⟩
/-- Membership characterization for `weylStab P`. -/
@[scoped simp] theorem mem_weylStab_iff {I K : Type*} [AddGroup K]
    (P : InducedParam I K) (w : SignedWeyl I) :
    w ∈ weylStab P ↔ actChar w P.charExp = P.charExp ∧ actFreq w P.splitFreq = P.splitFreq :=
  Iff.rfl
private theorem swap_mem_pair {I : Type*} [DecidableEq I] (i j x : I) :
    ((Equiv.swap i j).symm x = i ∨ (Equiv.swap i j).symm x = j) ↔ (x = i ∨ x = j) := by
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  by_cases h1 : x = i
  · simp [h1]
  · by_cases h2 : x = j
    · simp [h2]
    · simp [h1, h2]
/-- Restricted-root difference reflection `r⁻_{i, j}` swapping coordinates `i` and `j`. -/
def diffRefl {I : Type*} [DecidableEq I] (i j : I) : SignedWeyl I := ⟨Equiv.swap i j, 0⟩
/-- Restricted-root sum reflection `r⁺_{i, j}` swapping `i` and `j` with simultaneous sign flip. -/
def sumRefl {I : Type*} [DecidableEq I] (i j : I) : SignedWeyl I :=
  ⟨Equiv.swap i j, fun x => if x = i ∨ x = j then 1 else 0⟩
/-- Restricted-root single-coordinate sign reflection `s_i` flipping coordinate `i`. -/
def signRefl {I : Type*} [DecidableEq I] (i : I) : SignedWeyl I :=
  ⟨1, fun x => if x = i then 1 else 0⟩
/-- Every restricted-root reflection `diffRefl`, `sumRefl`, and `signRefl` is an involution. -/
theorem root_refls_sq_eq_one {I : Type*} [DecidableEq I] (i j : I) :
    diffRefl i j * diffRefl i j = 1 ∧ sumRefl i j * sumRefl i j = 1 ∧
      signRefl i * signRefl i = 1 := by
  refine ⟨SignedWeyl_ext (Equiv.swap_mul_self i j) (funext fun _ => zero_add 0), ?_,
    SignedWeyl_ext (mul_one 1) (funext fun x => zmodTwo_add_self (if x = i then 1 else 0))⟩
  apply SignedWeyl_ext (Equiv.swap_mul_self i j)
  ext x
  change (if x = i ∨ x = j then (1 : ZMod 2) else 0) +
    (if (Equiv.swap i j).symm x = i ∨ (Equiv.swap i j).symm x = j then 1 else 0) = 0
  simp only [swap_mem_pair i j x]
  exact zmodTwo_add_self _
/-- Plancherel density factor `(m_i - m_j)² + (ν_i - ν_j)²` along the root `e_i - e_j`. -/
def diffMuFactor {I K : Type*} [Field K] (P : InducedParam I K) (i j : I) : K :=
  ((P.charExp i - P.charExp j : ℤ) : K) ^ 2 + (P.splitFreq i - P.splitFreq j) ^ 2
/-- Plancherel density factor `(m_i - m_j)² + (ν_i + ν_j)²` along the root `e_i + e_j`. -/
def sumMuFactor {I K : Type*} [Field K] (P : InducedParam I K) (i j : I) : K :=
  ((P.charExp i - P.charExp j : ℤ) : K) ^ 2 + (P.splitFreq i + P.splitFreq j) ^ 2
/-- Short-root Gindikin-Karpelevic polynomial `∏_{l ∈ ell} ((m - l)² + ν²)`. -/
def shortMuPoly {K : Type*} [Field K] (ell : Finset ℤ) (m : ℤ) (ν : K) : K :=
  ∏ l ∈ ell, (((m - l : ℤ) : K) ^ 2 + ν ^ 2)
/-- Long-root hyperbolic Plancherel parity factor (`1` on elliptic parity, `ν²` otherwise). -/
def longMuFactor {K : Type*} [Field K] (p q : ℕ) (m : ℤ) (ν : K) : K :=
  if (m - ((p + q : ℤ) - 1)) % 2 = 0 then 1 else ν ^ 2
/-- Combined single-coordinate Plancherel factor `μ_i(σ, ν_i)` at split coordinate `i`. -/
def coordMuFactor {I K : Type*} [Field K] (P : InducedParam I K) (i : I) : K :=
  longMuFactor P.posSig P.negSig (P.charExp i) (P.splitFreq i) *
    shortMuPoly P.ellSet (P.charExp i) (P.splitFreq i)
/-- Generating set of restricted-root reflections in `weylStab P` with vanishing `μ`-factor. -/
def muZeroSet {I K : Type*} [DecidableEq I] [Field K] (P : InducedParam I K) :
    Set (SignedWeyl I) :=
  { w | w ∈ weylStab P ∧
    ((∃ i j : I, i ≠ j ∧ w = diffRefl i j ∧ diffMuFactor P i j = 0) ∨
     (∃ i j : I, i ≠ j ∧ w = sumRefl i j ∧ sumMuFactor P i j = 0) ∨
     (∃ i : I, w = signRefl i ∧ coordMuFactor P i = 0)) }
/-- Ambient subgroup generated by restricted-root reflections where `μ_α(σ, ν) = 0`. -/
def plancherelSub {I K : Type*} [DecidableEq I] [Field K] (P : InducedParam I K) :
    Subgroup (SignedWeyl I) := Subgroup.closure (muZeroSet P)
/-- `plancherelSub P` is contained in the Weyl stabilizer `weylStab P`. -/
theorem plancherelSub_le_stab {I K : Type*} [DecidableEq I] [Field K] (P : InducedParam I K) :
    plancherelSub P ≤ weylStab P := (Subgroup.closure_le (weylStab P)).mpr fun _ hw => hw.1
/-- Plancherel zero reflection subgroup `W'_σ(ν)` viewed inside `W_σ(ν) = weylStab P`. -/
def plancherelKer {I K : Type*} [DecidableEq I] [Field K] (P : InducedParam I K) :
    Subgroup (weylStab P) := (plancherelSub P).subgroupOf (weylStab P)
end WeylAndPlancherel
/-! ### Section 2: Parity-Gap Criterion and Knapp-Zuckerman Elementary Abelian 2-Group Theorem -/
section ParityGapAndRgroup
/-- Predicate identifying an active split coordinate `i` (`ν_i = 0`, elliptic parity, gap). -/
def IsActiveCoord {I K : Type*} [Field K] (P : InducedParam I K) (i : I) : Prop :=
  P.splitFreq i = 0 ∧ IsEllipticParity P.posSig P.negSig (P.charExp i) ∧ P.charExp i ∉ P.ellSet
/-- Parity-gap criterion at `ν_i = 0`: `coordMuFactor P i ≠ 0` iff `i` is active. -/
theorem coordMuFactor_ne_zero_iff {I K : Type*} [Field K] [CharZero K]
    (P : InducedParam I K) (i : I) (hν : P.splitFreq i = 0) :
    coordMuFactor P i ≠ 0 ↔
      IsEllipticParity P.posSig P.negSig (P.charExp i) ∧ P.charExp i ∉ P.ellSet := by
  unfold coordMuFactor longMuFactor shortMuPoly IsEllipticParity
  rw [hν, zero_pow (by decide : 2 ≠ 0)]
  refine ⟨fun hne => ⟨by by_contra hmod
                         exact left_ne_zero_of_mul hne (by simp [hmod]),
    fun hmem => right_ne_zero_of_mul hne (Finset.prod_eq_zero hmem (by simp))⟩, ?_⟩
  rintro ⟨hpar, hnot⟩
  simp only [hpar, ↓reduceIte, one_mul, Finset.prod_ne_zero_iff, add_zero]
  exact fun l hl => pow_ne_zero 2 (Int.cast_ne_zero.mpr fun h0 => hnot (sub_eq_zero.mp h0 ▸ hl))
/-- Characterization of `signRefl i ∈ weylStab P` with nonvanishing Plancherel factor. -/
theorem signRefl_active_iff {I K : Type*} [DecidableEq I] [Field K] [CharZero K]
    (P : InducedParam I K) (i : I) :
    (signRefl i ∈ weylStab P ∧ coordMuFactor P i ≠ 0) ↔ IsActiveCoord P i := by
  constructor
  · rintro ⟨hstab, hmu⟩
    have hfreq := congrFun hstab.2 i
    change zmodSign (if i = i then (1 : ZMod 2) else 0) (P.splitFreq i) = P.splitFreq i at hfreq
    simp only [↓reduceIte, zmodSign_one] at hfreq
    have hν : P.splitFreq i = 0 :=
      (mul_eq_zero.mp (by linear_combination -hfreq : (2 : K) * P.splitFreq i = 0)).resolve_left
        (NeZero.ne (2 : K))
    exact ⟨hν, (coordMuFactor_ne_zero_iff P i hν).mp hmu⟩
  · rintro ⟨hν, hpar, hgap⟩
    refine ⟨⟨rfl, funext fun x => ?_⟩, (coordMuFactor_ne_zero_iff P i hν).mpr ⟨hpar, hgap⟩⟩
    change zmodSign (if x = i then (1 : ZMod 2) else 0) (P.splitFreq x) = P.splitFreq x
    by_cases hxi : x = i
    · simp [hxi, hν]
    · simp [hxi]
/-- Finite set of active split coordinates `{i ∈ I | IsActiveCoord P i}`. -/
noncomputable def activeCoords {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) :
    Finset I := @Finset.filter I (IsActiveCoord P) (Classical.decPred _) Finset.univ
/-- Finite set of distinct active `ℂˣ`-character exponents `m_i ∈ ℤ` generating `R_σ(ν)`. -/
noncomputable def activeCuts {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) :
    Finset ℤ := (activeCoords P).image P.charExp
/-- Elementary abelian 2-rank `c = |activeCuts P|` of the Knapp-Stein R-group. -/
noncomputable def rgroupRank {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) : ℕ :=
  (activeCuts P).card
/-- Zero-frequency fiber `{i ∈ I | m_i = c ∧ ν_i = 0}` attached to an integer exponent `c`. -/
noncomputable def zeroFiber {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) (c : ℤ) :
    Finset I :=
  @Finset.filter I (fun i => P.charExp i = c ∧ P.splitFreq i = 0) (Classical.decPred _) Finset.univ
private theorem mem_zeroFiber_iff {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K)
    (c : ℤ) (i : I) : i ∈ zeroFiber P c ↔ P.charExp i = c ∧ P.splitFreq i = 0 := by simp [zeroFiber]
private theorem mem_activeCoords_iff {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K)
    (i : I) : i ∈ activeCoords P ↔ IsActiveCoord P i := by simp [activeCoords]
private theorem zeroFiber_perm_symm_mem {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K)
    {w : SignedWeyl I} (hw : w ∈ weylStab P) {c : ℤ} {i : I} (hi : i ∈ zeroFiber P c) :
    w.perm.symm i ∈ zeroFiber P c := by
  rw [mem_zeroFiber_iff] at hi ⊢
  have hm : P.charExp (w.perm.symm i) = P.charExp i := congrFun hw.1 i
  have hν : zmodSign (w.flip i) (P.splitFreq (w.perm.symm i)) = P.splitFreq i := congrFun hw.2 i
  rw [hi.1] at hm
  rw [hi.2, zmodSign_eq_zero_iff] at hν
  exact ⟨hm, hν⟩
/-- Fiber-parity group homomorphism `Φ : W_σ(ν) →* Multiplicative (activeCuts P → ZMod 2)`. -/
noncomputable def fiberParityHom {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) :
    weylStab P →* Multiplicative (↥(activeCuts P) → ZMod 2) where
  toFun w := Multiplicative.ofAdd (fun c => ∑ i ∈ zeroFiber P c.1, w.1.flip i)
  map_one' := Multiplicative.toAdd.injective (funext fun _ => Finset.sum_const_zero)
  map_mul' u v := by
    rw [← ofAdd_add]
    refine congrArg _ (funext fun c => ?_)
    change (∑ i ∈ zeroFiber P c.1, (u.1.flip i + v.1.flip (u.1.perm.symm i))) =
      (∑ i ∈ zeroFiber P c.1, u.1.flip i) + ∑ i ∈ zeroFiber P c.1, v.1.flip i
    rw [Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_bij (fun i _ => u.1.perm.symm i)
      (fun _ hi => zeroFiber_perm_symm_mem P u.2 hi)
      (fun _ _ _ _ heq => u.1.perm.symm.injective heq)
      (fun j hj => ⟨u.1.perm j, zeroFiber_perm_symm_mem P ((weylStab P).inv_mem u.2) hj, by simp⟩)
      (fun _ _ => rfl))
/-- Existence of a homomorphic section `(activeCuts P → ZMod 2) →* W_σ(ν)` splitting `Φ`. -/
theorem exists_rgroup_section {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) :
    ∃ s : Multiplicative (↥(activeCuts P) → ZMod 2) →* weylStab P,
      (fiberParityHom P).comp s = MonoidHom.id _ := by
  classical
  let s : Multiplicative (↥(activeCuts P) → ZMod 2) →* weylStab P :=
    { toFun := fun δ => ⟨⟨1, fun i => ∑ c : ↥(activeCuts P),
          if i = Classical.choose (Finset.mem_image.mp c.2) then δ.toAdd c else 0⟩, ⟨rfl, funext
        fun i => by
          change zmodSign (∑ c : ↥(activeCuts P),
              if i = Classical.choose (Finset.mem_image.mp c.2) then δ.toAdd c else 0)
            (P.splitFreq i) = P.splitFreq i
          by_cases hex : ∃ c : ↥(activeCuts P), i = Classical.choose (Finset.mem_image.mp c.2)
          · rcases hex with ⟨c, rfl⟩
            rw [((mem_activeCoords_iff P _).mp
              (Classical.choose_spec (Finset.mem_image.mp c.2)).1).1, zmodSign_at_zero]
          · rw [Finset.sum_eq_zero fun c _ => by simp [show i ≠ _ from fun h => hex ⟨c, h⟩],
              zmodSign_zero]⟩⟩
      map_one' := Subtype.ext (SignedWeyl_ext rfl (funext fun x => by
        change (∑ c : ↥(activeCuts P),
          if x = Classical.choose (Finset.mem_image.mp c.2) then (0 : ZMod 2) else 0) = 0
        simp))
      map_mul' := fun δ₁ δ₂ => Subtype.ext (SignedWeyl_ext (mul_one 1).symm (funext fun i => by
        change (∑ c : ↥(activeCuts P),
            if i = Classical.choose (Finset.mem_image.mp c.2) then (δ₁.toAdd c + δ₂.toAdd c)
              else 0) =
          (∑ c, if i = Classical.choose (Finset.mem_image.mp c.2) then δ₁.toAdd c else 0) +
            ∑ c, if i = Classical.choose (Finset.mem_image.mp c.2) then δ₂.toAdd c else 0
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          by_cases h : i = Classical.choose (Finset.mem_image.mp c.2)
          · simp [h]
          · simp [h])) }
  refine ⟨s, MonoidHom.ext fun δ => Multiplicative.toAdd.injective (funext fun c₀ => ?_)⟩
  change (∑ i ∈ zeroFiber P c₀.1, ∑ c : ↥(activeCuts P),
      if i = Classical.choose (Finset.mem_image.mp c.2) then δ.toAdd c else 0) = δ.toAdd c₀
  rw [Finset.sum_comm, Fintype.sum_eq_single c₀ (fun c hcne => Finset.sum_eq_zero fun i hi => by
    have hne : i ≠ Classical.choose (Finset.mem_image.mp c.2) := fun heq => hcne (Subtype.ext (by
      have hmem0 := (mem_zeroFiber_iff P c₀.1 i).mp hi
      rw [heq, (Classical.choose_spec (Finset.mem_image.mp c.2)).2] at hmem0
      exact hmem0.1))
    simp [hne])]
  have hspec0 := Classical.choose_spec (Finset.mem_image.mp c₀.2)
  have hin0 : Classical.choose (Finset.mem_image.mp c₀.2) ∈ zeroFiber P c₀.1 :=
    (mem_zeroFiber_iff P c₀.1 _).mpr ⟨hspec0.2, ((mem_activeCoords_iff P _).mp hspec0.1).1⟩
  rw [Finset.sum_ite_eq' (zeroFiber P c₀.1) _ (fun _ => δ.toAdd c₀)]
  simp [hin0]
/-- Surjectivity of `fiberParityHom P`. -/
theorem fiberParityHom_surj {I K : Type*} [Fintype I] [Field K]
    (P : InducedParam I K) : Function.Surjective (fiberParityHom P) := fun y => by
  rcases exists_rgroup_section P with ⟨s, hs⟩
  exact ⟨s y, congrFun (congrArg DFunLike.coe hs) y⟩
private theorem plancherelKer_le_ker {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    plancherelKer P ≤ (fiberParityHom P).ker := by
  intro w hw
  have hsub : ∀ g ∈ plancherelSub P, ∀ hstab : g ∈ weylStab P,
      fiberParityHom P ⟨g, hstab⟩ = 1 := by
    intro g hg
    refine Subgroup.closure_induction ?_ (fun _ => map_one (fiberParityHom P)) ?_ ?_ hg
    · intro x hx hstab
      apply Multiplicative.toAdd.injective
      ext c
      change (∑ k ∈ zeroFiber P c.1, x.flip k) = 0
      rcases hx.2 with ⟨i, j, hne, rfl, _⟩ | ⟨i, j, hne, rfl, _⟩ | ⟨i, rfl, hmu0⟩
      · simp [diffRefl]
      · have hci : P.charExp j = P.charExp i := by simpa [actChar, sumRefl] using congrFun hstab.1 i
        have hνi : -P.splitFreq j = P.splitFreq i := by
          simpa [actFreq, sumRefl] using congrFun hstab.2 i
        have hiff : i ∈ zeroFiber P c.1 ↔ j ∈ zeroFiber P c.1 := by
          simp only [mem_zeroFiber_iff]
          exact ⟨fun ⟨hm, h0⟩ => ⟨hci.trans hm, neg_eq_zero.mp (h0 ▸ hνi)⟩,
            fun ⟨hm, h0⟩ => ⟨hci.symm.trans hm, by rw [← hνi, h0, neg_zero]⟩⟩
        by_cases hi : i ∈ zeroFiber P c.1
        · have hj : j ∈ zeroFiber P c.1 := hiff.mp hi
          have hpair : (zeroFiber P c.1).filter (fun k => k = i ∨ k = j) = {i, j} := Finset.ext
            fun k => by
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h.elim (fun hk => hk ▸ hi) (fun hk => hk ▸ hj), h⟩⟩
          change (∑ k ∈ zeroFiber P c.1, if k = i ∨ k = j then (1 : ZMod 2) else 0) = 0
          rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]
          decide
        · have hj : j ∉ zeroFiber P c.1 := fun h => hi (hiff.mpr h)
          refine Finset.sum_eq_zero fun k hk => ?_
          have hnot : ¬ (k = i ∨ k = j) :=
            fun h => h.elim (fun r => hi (r ▸ hk)) (fun r => hj (r ▸ hk))
          change (if k = i ∨ k = j then (1 : ZMod 2) else 0) = 0
          simp [hnot]
      · refine Finset.sum_eq_zero fun k hk => ?_
        change (if k = i then (1 : ZMod 2) else 0) = 0
        have hki : k ≠ i := fun hki => by
          subst hki
          have hk0 := (mem_zeroFiber_iff P c.1 k).mp hk
          rcases Finset.mem_image.mp c.2 with ⟨a, ha, hac⟩
          have hact_a := (mem_activeCoords_iff P a).mp ha
          exact ((signRefl_active_iff P k).mpr
            ⟨hk0.2, hk0.1 ▸ hac ▸ hact_a.2.1, hk0.1 ▸ hac ▸ hact_a.2.2⟩).2 hmu0
        simp [hki]
    · intro x y hx hy ihx ihy _
      change fiberParityHom P (⟨x, plancherelSub_le_stab P hx⟩ *
        ⟨y, plancherelSub_le_stab P hy⟩) = 1
      rw [map_mul, ihx _, ihy _, mul_one]
    · intro x hx ihx _
      change fiberParityHom P (⟨x, plancherelSub_le_stab P hx⟩ : weylStab P)⁻¹ = 1
      rw [map_inv, ihx _, inv_one]
  exact hsub w.1 hw w.2
private theorem swap_eq_of_eq {I α : Type*} [DecidableEq I] {f : I → α} {i j : I}
    (h : f i = f j) (x : I) : f ((Equiv.swap i j).symm x) = f x := by
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  rcases eq_or_ne x i with rfl | h1
  · simp [h]
  · rcases eq_or_ne x j with rfl | h2
    · simp [h1, h]
    · simp [h1, h2]
private theorem diffRefl_mem_muZero {I K : Type*} [DecidableEq I] [Field K]
    (P : InducedParam I K) {i j : I} (hij : i ≠ j)
    (hm : P.charExp i = P.charExp j) (hν : P.splitFreq i = P.splitFreq j) :
    diffRefl i j ∈ muZeroSet P :=
  ⟨⟨funext (swap_eq_of_eq hm), funext fun x => (zmodSign_zero _).trans (swap_eq_of_eq hν x)⟩,
    Or.inl ⟨i, j, hij, rfl, by simp [diffMuFactor, hm, hν]⟩⟩
private theorem sumRefl_mem_muZero {I K : Type*} [DecidableEq I] [Field K]
    (P : InducedParam I K) {i j : I} (hij : i ≠ j)
    (hm : P.charExp i = P.charExp j) (hν : P.splitFreq i + P.splitFreq j = 0) :
    sumRefl i j ∈ muZeroSet P := by
  refine ⟨⟨funext (swap_eq_of_eq hm), funext fun x => ?_⟩,
    Or.inr (Or.inl ⟨i, j, hij, rfl, by simp [sumMuFactor, hm, hν]⟩)⟩
  change zmodSign (if x = i ∨ x = j then 1 else 0) (P.splitFreq ((Equiv.swap i j).symm x)) =
    P.splitFreq x
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  rcases eq_or_ne x i with rfl | h1
  · have hneg : -P.splitFreq j = P.splitFreq x := by linear_combination -hν
    simp [hneg]
  · rcases eq_or_ne x j with rfl | h2
    · have hneg : -P.splitFreq i = P.splitFreq x := by linear_combination -hν
      simp [h1, hneg]
    · simp [h1, h2]
private theorem elim_perm_to_plancherel {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] (P : InducedParam I K) : ∀ n : ℕ, ∀ w ∈ weylStab P,
      (Finset.univ.filter (fun i : I => w.perm i ≠ i)).card = n →
      ∃ g ∈ plancherelSub P, (g * w).perm = 1 := fun n => by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw hcard
    by_cases h0 : n = 0
    · subst h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [one_mul]
      exact Equiv.ext fun i => by
        by_contra hne
        exact hcard (Finset.mem_univ i) hne
    · rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i => w.perm i ≠ i)).card)
        with ⟨i₀, hi₀⟩
      have hmove : w.perm i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀).2
      let j₀ : I := w.perm i₀
      have hpinv : w.perm.symm j₀ = i₀ := w.perm.symm_apply_apply i₀
      have hm_eq : P.charExp i₀ = P.charExp j₀ := by simpa [actChar, hpinv] using congrFun hw.1 j₀
      have hν_eq : zmodSign (w.flip j₀) (P.splitFreq i₀) = P.splitFreq j₀ := by
        simpa [actFreq, hpinv] using congrFun hw.2 j₀
      have hr_ex : ∃ r ∈ muZeroSet P, r.perm = Equiv.swap i₀ j₀ := by
        rcases zmodTwo_eq_zero_or_one (w.flip j₀) with hf0 | hf1
        · rw [hf0, zmodSign_zero] at hν_eq
          exact ⟨diffRefl i₀ j₀, diffRefl_mem_muZero P hmove.symm hm_eq hν_eq, rfl⟩
        · rw [hf1, zmodSign_one] at hν_eq
          exact ⟨sumRefl i₀ j₀, sumRefl_mem_muZero P hmove.symm hm_eq
            (by linear_combination -hν_eq), rfl⟩
      rcases hr_ex with ⟨r, hr_mem, hr_perm⟩
      have hssub : Finset.univ.filter (fun i : I => (r * w).perm i ≠ i) ⊂
          Finset.univ.filter (fun i : I => w.perm i ≠ i) := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine fun hfix => hx ?_
          change (r.perm * w.perm) x = x
          rw [hr_perm, Equiv.Perm.mul_apply, hfix]
          exact Equiv.swap_apply_of_ne_of_ne (fun h => hmove (h ▸ hfix))
            (fun h => hmove.symm ((w.perm.injective (hfix.trans h)).symm.trans h)),
        fun heq => by
          have hin : i₀ ∈ Finset.univ.filter (fun i : I => (r * w).perm i ≠ i) := heq ▸ hi₀
          exact (Finset.mem_filter.mp hin).2 (by
            change (r.perm * w.perm) i₀ = i₀
            rw [hr_perm, Equiv.Perm.mul_apply, Equiv.swap_apply_right])⟩
      rcases ih _ (hcard ▸ Finset.card_lt_card hssub) (r * w)
        ((weylStab P).mul_mem hr_mem.1 hw) rfl with ⟨g', hg', hgp⟩
      exact ⟨g' * r, (plancherelSub P).mul_mem hg' (Subgroup.subset_closure hr_mem),
        by rw [mul_assoc, hgp]⟩
private theorem flip_support_lt {I : Type*} [Fintype I]
    {q w : SignedWeyl I} (hq1 : q.perm = 1) {i₀ : I} (hi₀ : w.flip i₀ ≠ 0)
    (hsub : ∀ x : I, w.flip x = 0 → q.flip x = 0) (hq0 : q.flip i₀ = w.flip i₀) :
    (Finset.univ.filter (fun i : I => (q * w).flip i ≠ 0)).card <
      (Finset.univ.filter (fun i : I => w.flip i ≠ 0)).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine fun hwx0 => hx ?_
      change q.flip x + w.flip (q.perm.symm x) = 0
      rw [hq1, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, hwx0, add_zero, hsub x hwx0],
    fun heq => by
      have hin : i₀ ∈ Finset.univ.filter (fun i : I => (q * w).flip i ≠ 0) :=
        heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
      exact (Finset.mem_filter.mp hin).2 (by
        change q.flip i₀ + w.flip (q.perm.symm i₀) = 0
        rw [hq1, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, hq0]
        exact zmodTwo_add_self _)⟩)
private theorem diag_ker_mem_plancherel {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) : ∀ m : ℕ, ∀ w : SignedWeyl I,
      ∀ hw : w ∈ weylStab P, w.perm = 1 → fiberParityHom P ⟨w, hw⟩ = 1 →
      (Finset.univ.filter (fun i : I => w.flip i ≠ 0)).card = m → w ∈ plancherelSub P := fun m => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro w hw hperm hker hcard
    by_cases hm0 : m = 0
    · subst hm0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      exact (SignedWeyl_ext hperm (funext fun i => by
        by_contra hne
        exact hcard (Finset.mem_univ i) hne) : w = 1) ▸ Subgroup.one_mem _
    · rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i => w.flip i ≠ 0)).card)
        with ⟨i₀, hi₀⟩
      have hflip0 : w.flip i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hflip1 : w.flip i₀ = 1 := (zmodTwo_eq_zero_or_one (w.flip i₀)).resolve_left hflip0
      have hν0 : P.splitFreq i₀ = 0 := by
        have h := congrFun hw.2 i₀
        change zmodSign (w.flip i₀) (P.splitFreq (w.perm.symm i₀)) = P.splitFreq i₀ at h
        rw [hperm, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, hflip1, zmodSign_one] at h
        have htwo : (2 : K) * P.splitFreq i₀ = 0 := by linear_combination -h
        exact (mul_eq_zero.mp htwo).resolve_left (NeZero.ne (2 : K))
      have hstep : ∀ q ∈ plancherelSub P, q.perm = 1 →
          (∀ x : I, w.flip x = 0 → q.flip x = 0) → q.flip i₀ = w.flip i₀ →
          w ∈ plancherelSub P := fun q hq_pl hq_perm hsub hq0 => by
        have hq_stab := plancherelSub_le_stab P hq_pl
        have hqw_stab := (weylStab P).mul_mem hq_stab hw
        have hqw_perm : (q * w).perm = 1 := by
          change q.perm * w.perm = 1
          rw [hq_perm, hperm, mul_one]
        have hqw_ker : fiberParityHom P ⟨q * w, hqw_stab⟩ = 1 := by
          change fiberParityHom P (⟨q, hq_stab⟩ * ⟨w, hw⟩) = 1
          rw [map_mul, plancherelKer_le_ker P hq_pl, hker, mul_one]
        rw [(inv_mul_cancel_left q w).symm]
        exact (plancherelSub P).mul_mem ((plancherelSub P).inv_mem hq_pl)
          (ih _ (hcard ▸ flip_support_lt hq_perm hflip0 hsub hq0)
            (q * w) hqw_stab hqw_perm hqw_ker rfl)
      by_cases hact : IsActiveCoord P i₀
      · let c₀ : ↥(activeCuts P) :=
          ⟨P.charExp i₀, Finset.mem_image_of_mem P.charExp ((mem_activeCoords_iff P i₀).mpr hact)⟩
        have hi0_fib : i₀ ∈ zeroFiber P c₀.1 := (mem_zeroFiber_iff P c₀.1 i₀).mpr ⟨rfl, hν0⟩
        have hsum0 : (∑ x ∈ zeroFiber P c₀.1, w.flip x) = 0 :=
          congrFun (congrArg Multiplicative.toAdd hker) c₀
        have hex_j : ∃ j₀ ∈ zeroFiber P c₀.1, j₀ ≠ i₀ ∧ w.flip j₀ ≠ 0 := by
          by_contra hall
          have hsingle : (∑ x ∈ zeroFiber P c₀.1, w.flip x) = w.flip i₀ :=
            Finset.sum_eq_single i₀ (fun x hx hne => by
              by_contra hfx
              exact hall ⟨x, hx, hne, hfx⟩) (fun hni => False.elim (hni hi0_fib))
          rw [hsingle, hflip1] at hsum0
          exact (by decide : (1 : ZMod 2) ≠ 0) hsum0
        rcases hex_j with ⟨j₀, hj0_fib, hji, hflip_j0⟩
        have hj0_spec := (mem_zeroFiber_iff P c₀.1 j₀).mp hj0_fib
        let p : SignedWeyl I := diffRefl i₀ j₀ * sumRefl i₀ j₀
        have hp_pl : p ∈ plancherelSub P := (plancherelSub P).mul_mem
          (Subgroup.subset_closure
            (diffRefl_mem_muZero P hji.symm hj0_spec.1.symm (hν0.trans hj0_spec.2.symm)))
          (Subgroup.subset_closure
            (sumRefl_mem_muZero P hji.symm hj0_spec.1.symm (by rw [hν0, hj0_spec.2, add_zero])))
        have hp_flip : ∀ x : I, p.flip x = if x = i₀ ∨ x = j₀ then 1 else 0 := fun x => by
          change (0 : ZMod 2) +
            (if (Equiv.swap i₀ j₀).symm x = i₀ ∨ (Equiv.swap i₀ j₀).symm x = j₀ then 1 else 0) = _
          simp only [swap_mem_pair i₀ j₀ x, zero_add]
        refine hstep p hp_pl (Equiv.swap_mul_self i₀ j₀) (fun x hwx0 => ?_)
          (by simp [hp_flip, hflip1])
        rw [hp_flip]
        by_cases hpair : x = i₀ ∨ x = j₀
        · exact hpair.elim (fun r => False.elim (hflip0 (r ▸ hwx0)))
            (fun r => False.elim (hflip_j0 (r ▸ hwx0)))
        · simp [hpair]
      · have hs_stab : signRefl i₀ ∈ weylStab P := ⟨rfl, funext fun x => by
          change zmodSign (if x = i₀ then (1 : ZMod 2) else 0) (P.splitFreq x) = P.splitFreq x
          by_cases hxi : x = i₀
          · simp [hxi, hν0]
          · simp [hxi]⟩
        have hs_mu0 : coordMuFactor P i₀ = 0 := by
          by_contra hne
          exact hact ((signRefl_active_iff P i₀).mp ⟨hs_stab, hne⟩)
        refine hstep (signRefl i₀)
          (Subgroup.subset_closure ⟨hs_stab, Or.inr (Or.inr ⟨i₀, rfl, hs_mu0⟩)⟩) rfl
          (fun x hwx0 => ?_) (by simp [signRefl, hflip1])
        change (if x = i₀ then (1 : ZMod 2) else 0) = 0
        simp [show x ≠ i₀ from fun h => hflip0 (h ▸ hwx0)]
/-- Exact identification `plancherelKer P = (fiberParityHom P).ker`. -/
theorem plancherelKer_eq_ker {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    plancherelKer P = (fiberParityHom P).ker := by
  apply le_antisymm (plancherelKer_le_ker P)
  intro w hw
  rcases elim_perm_to_plancherel P _ w.1 w.2 rfl with ⟨g, hg_pl, hg_perm⟩
  have hg_stab := plancherelSub_le_stab P hg_pl
  have hgw_stab := (weylStab P).mul_mem hg_stab w.2
  have hgw_ker : fiberParityHom P ⟨g * w.1, hgw_stab⟩ = 1 := by
    change fiberParityHom P (⟨g, hg_stab⟩ * w) = 1
    rw [map_mul, plancherelKer_le_ker P hg_pl, hw, mul_one]
  change w.1 ∈ plancherelSub P
  rw [(inv_mul_cancel_left g w.1).symm]
  exact (plancherelSub P).mul_mem ((plancherelSub P).inv_mem hg_pl)
    (diag_ker_mem_plancherel P _ (g * w.1) hgw_stab hg_perm hgw_ker rfl)
/-- Normality of `W'_σ(ν) = plancherelKer P` inside `W_σ(ν) = weylStab P`. -/
scoped instance instNormPlancherel {I K : Type*} [Finite I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    @Subgroup.Normal (weylStab P : Subgroup (SignedWeyl I)) _ (plancherelKer P) := by
  rw [@plancherelKer_eq_ker I K (Fintype.ofFinite I) _ _ _ P]
  infer_instance
/-- Knapp-Stein R-group quotient `R_σ(ν) = W_σ(ν) / W'_σ(ν)` of a cuspidal unitary induction. -/
def RgroupQuot {I K : Type*} [DecidableEq I] [Field K]
    (P : InducedParam I K) : Type _ := ↥(weylStab P) ⧸ plancherelKer P
/-- Group structure on the Knapp-Stein R-group quotient `RgroupQuot P`. -/
scoped instance instGroupRgroup {I K : Type*} [Finite I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    Group (RgroupQuot (P : InducedParam I K)) := QuotientGroup.Quotient.group (plancherelKer P)
/-- Knapp-Zuckerman Part II Theorem 14.2 multiplicative isomorphism for `R_σ(ν)`. -/
noncomputable def rgroupMulEquiv {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    RgroupQuot P ≃* Multiplicative (↥(activeCuts P) → ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (plancherelKer_eq_ker P)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (fiberParityHom P) (fiberParityHom_surj P))
/-- Additive elementary abelian 2-group equivalence `R_σ(ν) ≃ (activeCuts P → ZMod 2)`. -/
noncomputable def rgroupAddEquiv {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    RgroupQuot P ≃ (↥(activeCuts P) → ZMod 2) :=
  (rgroupMulEquiv P).toEquiv.trans Multiplicative.toAdd
/-- Finite-type structure on `RgroupQuot P` of order `2 ^ rgroupRank P`. -/
noncomputable scoped instance instFinRgroup {I K : Type*} [Finite I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    Fintype (RgroupQuot (P : InducedParam I K)) :=
  @Fintype.ofEquiv _ (↥(@activeCuts I K (Fintype.ofFinite I) _ P) → ZMod 2) inferInstance
    (@rgroupAddEquiv I K (Fintype.ofFinite I) _ _ _ P).symm
/-- Knapp-Zuckerman Part II Theorem 14.2: order `2 ^ c`, commutativity, and exponent `2`. -/
theorem rgroup_elem_abelian_two {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    Fintype.card (RgroupQuot P) = 2 ^ rgroupRank P ∧
      (∀ x y : RgroupQuot P, x * y = y * x) ∧
      (∀ x : RgroupQuot P, x ^ 2 = 1) ∧
      (∀ v : ↥(activeCuts P) → ZMod 2, v + v = 0) := by
  have hv : ∀ v : ↥(activeCuts P) → ZMod 2, v + v = 0 :=
    fun v => funext fun c => zmodTwo_add_self (v c)
  refine ⟨?_, fun x y => (rgroupMulEquiv P).injective ?_,
    fun x => (rgroupMulEquiv P).injective ?_, hv⟩
  · rw [Fintype.card_congr (rgroupAddEquiv P), Fintype.card_fun, ZMod.card, Fintype.card_coe]
    rfl
  · rw [map_mul, map_mul]
    exact Multiplicative.toAdd.injective (add_comm _ _)
  · rw [sq, map_mul, map_one]
    exact Multiplicative.toAdd.injective (hv _)
end ParityGapAndRgroup
/-! ### Section 3: Orthogonal Character Idempotents, Packet Splitting, and Commutant Algebra -/
section CharacterProjectors
/-- Symmetric `ZMod 2`-valued bilinear pairing `⟨χ, r⟩ = ∑_{c ∈ C} χ(c) r(c)`. -/
def charPair {C : Type*} [Fintype C] (χ r : C → ZMod 2) : ZMod 2 := ∑ c : C, χ c * r c
/-- Multiplicative `±1` character value `(-1)^{⟨χ, r⟩} ∈ K` of `C → ZMod 2`. -/
def charSign (K : Type*) [Ring K] {C : Type*} [Fintype C] (χ r : C → ZMod 2) : K :=
  if charPair χ r = 0 then 1 else -1
private theorem zmodUnit_add (K : Type*) [Ring K] (a b : ZMod 2) :
    (if a + b = 0 then (1 : K) else -1) =
      (if a = 0 then (1 : K) else -1) * (if b = 0 then (1 : K) else -1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl
  · exact (zmodTwo_eq_zero_or_one b).elim (fun hb => by simp [hb]) (fun hb => by simp [hb, hne])
  · exact (zmodTwo_eq_zero_or_one b).elim (fun hb => by simp [hb, hne])
      (fun hb => by simp [hb, h11, hne])
/-- Multiplicativity, symmetry, and involutivity laws for `charSign K`. -/
theorem charSign_mul_laws (K : Type*) [CommRing K] {C : Type*} [Fintype C]
    (χ₁ χ₂ r₁ r₂ : C → ZMod 2) :
    charSign K 0 r₁ = 1 ∧ charSign K χ₁ (r₁ + r₂) = charSign K χ₁ r₁ * charSign K χ₁ r₂ ∧
      charSign K (χ₁ + χ₂) r₁ = charSign K χ₁ r₁ * charSign K χ₂ r₁ ∧
      charSign K χ₁ r₁ * charSign K χ₁ r₁ = 1 := by
  refine ⟨by simp [charSign, charPair], ?_, ?_, ?_⟩
  · unfold charSign
    rw [show charPair χ₁ (r₁ + r₂) = charPair χ₁ r₁ + charPair χ₁ r₂ by
      simp only [charPair, Pi.add_apply, mul_add, Finset.sum_add_distrib], zmodUnit_add]
  · unfold charSign
    rw [show charPair (χ₁ + χ₂) r₁ = charPair χ₁ r₁ + charPair χ₂ r₁ by
      simp only [charPair, Pi.add_apply, add_mul, Finset.sum_add_distrib], zmodUnit_add]
  · unfold charSign
    by_cases h0 : charPair χ₁ r₁ = 0
    · simp [h0]
    · simp [h0]
/-- Character orthogonality `∑_r (-1)^{⟨χ, r⟩} = 2^|C| · δ_{χ, 0}` in characteristic zero. -/
theorem charSign_orthog_sum (K : Type*) [Field K] [CharZero K] {C : Type*}
    [Fintype C] [DecidableEq C] (χ : C → ZMod 2) :
    (∑ r : C → ZMod 2, charSign K χ r) = if χ = 0 then (2 : K) ^ Fintype.card C else 0 := by
  by_cases hχ : χ = 0
  · subst hχ
    have h0 : ∀ r : C → ZMod 2, charSign K 0 r = 1 := fun r => (charSign_mul_laws K 0 0 r 0).1
    simp only [↓reduceIte, h0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hχ, ↓reduceIte]
    have hex : ∃ c₀ : C, χ c₀ ≠ 0 := by
      by_contra hall
      exact hχ (funext fun c => Classical.not_not.mp fun hc => hall ⟨c, hc⟩)
    rcases hex with ⟨c₀, hc₀⟩
    let e₀ : C → ZMod 2 := fun c => if c = c₀ then 1 else 0
    have hpair_e0 : charPair χ e₀ = 1 := by
      unfold charPair
      rw [Fintype.sum_eq_single c₀ (fun c hne => by simp [e₀, hne])]
      simp [e₀, (zmodTwo_eq_zero_or_one (χ c₀)).resolve_left hc₀]
    have hsign_e0 : charSign K χ e₀ = -1 := by
      unfold charSign
      simp [hpair_e0, show (1 : ZMod 2) ≠ 0 by decide]
    have hbij : (∑ r : C → ZMod 2, charSign K χ r) = ∑ r : C → ZMod 2, charSign K χ (r + e₀) :=
      (Fintype.sum_equiv (Equiv.addRight e₀) (fun r => charSign K χ (r + e₀))
        (fun r => charSign K χ r) (fun _ => rfl)).symm
    have hneg : (∑ r : C → ZMod 2, charSign K χ (r + e₀)) = -(∑ r, charSign K χ r) := by
      have hstep : ∀ r : C → ZMod 2, charSign K χ (r + e₀) = -charSign K χ r := fun r => by
        rw [(charSign_mul_laws K χ 0 r e₀).2.1, hsign_e0, mul_neg_one]
      simp_rw [hstep, Finset.sum_neg_distrib]
    exact (mul_eq_zero.mp
      (by linear_combination hbij + hneg : (2 : K) * ∑ r, charSign K χ r = 0)).resolve_left
      (NeZero.ne (2 : K))
/-- Normalized Knapp-Stein character projector `(⅟ 2)^|C| • ∑_r (-1)^{⟨χ, r⟩} ρ(r)`. -/
def charProj (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) (χ : C → ZMod 2) : Module.End K V :=
  ((⅟(2 : K)) ^ Fintype.card C) • ∑ r : C → ZMod 2, charSign K χ r • ρ (Multiplicative.ofAdd r)
/-- Intertwining eigencharacter law `ρ(r) * e_χ = (-1)^{⟨χ, r⟩} e_χ = e_χ * ρ(r)`. -/
theorem comp_charProj_eq (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) (χ r : C → ZMod 2) :
    ρ (Multiplicative.ofAdd r) * charProj K ρ χ = charSign K χ r • charProj K ρ χ ∧
      charProj K ρ χ * ρ (Multiplicative.ofAdd r) = charSign K χ r • charProj K ρ χ := by
  have hL : ρ (Multiplicative.ofAdd r) * charProj K ρ χ = charSign K χ r • charProj K ρ χ := by
    unfold charProj
    rw [mul_smul_comm, smul_comm]
    refine congrArg _ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft r)
      (fun s => charSign K χ r • (charSign K χ s • ρ (Multiplicative.ofAdd s)))
      (fun s => ρ (Multiplicative.ofAdd r) * (charSign K χ s • ρ (Multiplicative.ofAdd s)))
      fun s => ?_).symm
    change charSign K χ r • (charSign K χ s • ρ (Multiplicative.ofAdd s)) =
      ρ (Multiplicative.ofAdd r) * (charSign K χ (r + s) • ρ (Multiplicative.ofAdd (r + s)))
    have hrs : r + (r + s) = s := funext fun c => by
      change r c + (r c + s c) = s c
      rw [← add_assoc, zmodTwo_add_self, zero_add]
    rw [mul_smul_comm, ← ρ.map_mul, ← ofAdd_add, hrs, smul_smul,
      (charSign_mul_laws K χ 0 r s).2.1]
  refine ⟨hL, ?_⟩
  rw [← hL]
  unfold charProj
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => by
    rw [smul_mul_assoc, mul_smul_comm, ← ρ.map_mul, ← ρ.map_mul, ← ofAdd_add, ← ofAdd_add,
      add_comm])
/-- Idempotence `e_χ * e_χ = e_χ` of every character projector. -/
theorem charProj_idem (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) (χ : C → ZMod 2) :
    charProj K ρ χ * charProj K ρ χ = charProj K ρ χ := by
  nth_rw 1 [charProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hsum_eq : (∑ r : C → ZMod 2,
      (charSign K χ r • ρ (Multiplicative.ofAdd r)) * charProj K ρ χ) =
      ∑ _ : C → ZMod 2, charProj K ρ χ := Finset.sum_congr rfl fun r _ => by
    rw [smul_mul_assoc, (comp_charProj_eq K ρ χ r).1, smul_smul,
      (charSign_mul_laws K χ 0 r 0).2.2.2, one_smul]
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow, Nat.cast_ofNat, smul_smul, ← mul_pow,
    invOf_mul_self, one_pow, one_smul]
/-- Pairwise orthogonality `e_χ * e_{χ'} = 0` for distinct characters `χ ≠ χ'`. -/
theorem charProj_orthog (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V)
    {χ χ' : C → ZMod 2} (hne : χ ≠ χ') : charProj K ρ χ * charProj K ρ χ' = 0 := by
  nth_rw 1 [charProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ r : C → ZMod 2,
      (charSign K χ r • ρ (Multiplicative.ofAdd r)) * charProj K ρ χ' =
        charSign K (χ + χ') r • charProj K ρ χ' := fun r => by
    rw [smul_mul_assoc, (comp_charProj_eq K ρ χ' r).1, smul_smul,
      ← (charSign_mul_laws K χ χ' r 0).2.2.1]
  simp_rw [hterm, ← Finset.sum_smul]
  have hne0 : χ + χ' ≠ 0 := fun h0 => hne (funext fun c => by
    have hc : χ c + χ' c = 0 := congrFun h0 c
    have hcc : χ' c + χ' c = 0 := zmodTwo_add_self (χ' c)
    linear_combination hc - hcc)
  rw [charSign_orthog_sum K (χ + χ')]
  simp only [hne0, ↓reduceIte, zero_smul, smul_zero]
/-- Complete resolution of the identity `∑_χ e_χ = LinearMap.id`. -/
theorem sum_charProj_eq_id (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) :
    (∑ χ : C → ZMod 2, charProj K ρ χ) = LinearMap.id := by
  unfold charProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hsym : ∀ r χ : C → ZMod 2, charSign K χ r = charSign K r χ := fun r χ =>
    congrArg (fun z => if z = 0 then (1 : K) else -1)
      (Finset.sum_congr rfl fun c _ => mul_comm (χ c) (r c))
  have hinner : ∀ r : C → ZMod 2,
      (∑ χ : C → ZMod 2, charSign K χ r • ρ (Multiplicative.ofAdd r)) =
        (if r = 0 then (2 : K) ^ Fintype.card C else 0) • ρ (Multiplicative.ofAdd r) := fun r => by
    simp_rw [hsym r, ← Finset.sum_smul, charSign_orthog_sum K r]
  simp_rw [hinner]
  rw [Fintype.sum_eq_single (0 : C → ZMod 2) (fun r hr => by simp [hr])]
  simp only [↓reduceIte, ofAdd_zero, ρ.map_one, smul_smul, ← mul_pow, invOf_mul_self,
    one_pow, one_smul]
  rfl
/-- Isotypic constituent submodule `V_χ = range(e_χ)` attached to `χ : C → ZMod 2`. -/
def eigenSub (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) (χ : C → ZMod 2) : Submodule K V :=
  LinearMap.range (charProj K ρ χ)
/-- Simultaneous eigenspace characterization `v ∈ V_χ ↔ ∀ r, ρ(r) v = (-1)^{⟨χ, r⟩} v`. -/
theorem mem_eigenSub_iff (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) (χ : C → ZMod 2) (v : V) :
    v ∈ eigenSub K ρ χ ↔
      ∀ r : C → ZMod 2, ρ (Multiplicative.ofAdd r) v = charSign K χ r • v := by
  constructor
  · rintro ⟨w, rfl⟩ r
    change (ρ (Multiplicative.ofAdd r) * charProj K ρ χ) w = charSign K χ r • charProj K ρ χ w
    rw [(comp_charProj_eq K ρ χ r).1, LinearMap.smul_apply]
  · intro heig
    refine ⟨v, ?_⟩
    unfold charProj
    have hsq : ∀ r : C → ZMod 2, charSign K χ r * charSign K χ r = 1 :=
      fun r => (charSign_mul_laws K χ 0 r 0).2.2.2
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, heig, smul_smul, hsq, one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow, Nat.cast_ofNat, smul_smul, ← mul_pow,
      invOf_mul_self, one_pow, one_smul]
/-- Direct-sum packet decomposition `V ≃ₗ[K] ∏_χ V_χ` into `2^|C|` character eigenspaces. -/
noncomputable def packetSplitEquiv (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) :
    V ≃ₗ[K] (∀ χ : C → ZMod 2, eigenSub K ρ χ) where
  toFun v χ := ⟨charProj K ρ χ v, LinearMap.mem_range_self _ v⟩
  map_add' u v := funext fun χ => Subtype.ext (map_add (charProj K ρ χ) u v)
  map_smul' k v := funext fun χ => Subtype.ext (map_smul (charProj K ρ χ) k v)
  invFun f := ∑ χ : C → ZMod 2, (f χ).1
  left_inv v := by
    change (∑ χ : C → ZMod 2, charProj K ρ χ v) = v
    rw [← LinearMap.sum_apply, sum_charProj_eq_id, LinearMap.id_apply]
  right_inv f := by
    ext χ₀
    change charProj K ρ χ₀ (∑ χ : C → ZMod 2, (f χ).1) = (f χ₀).1
    rw [map_sum, Fintype.sum_eq_single χ₀ (fun χ hne => by
      rcases (f χ).2 with ⟨w, hw⟩
      rw [← hw]
      change (charProj K ρ χ₀ * charProj K ρ χ) w = 0
      rw [charProj_orthog K ρ hne.symm, LinearMap.zero_apply])]
    rcases (f χ₀).2 with ⟨w, hw⟩
    rw [← hw]
    change (charProj K ρ χ₀ * charProj K ρ χ₀) w = charProj K ρ χ₀ w
    rw [charProj_idem]
/-- Disjointness of distinct constituent representations (`χ ≠ χ'`). -/
theorem equivariant_hom_zero (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) {χ χ' : C → ZMod 2} (hne : χ ≠ χ')
    (f : eigenSub K ρ χ →ₗ[K] eigenSub K ρ χ')
    (hint : ∀ (r : C → ZMod 2) (u : eigenSub K ρ χ),
      ρ (Multiplicative.ofAdd r) (f u).1 = charSign K χ r • (f u).1) : f = 0 := by
  have hex : ∃ c₀ : C, χ c₀ ≠ χ' c₀ := by
    by_contra hall
    exact hne (funext fun c => Classical.not_not.mp fun hc => hall ⟨c, hc⟩)
  rcases hex with ⟨c₀, hc₀⟩
  let e₀ : C → ZMod 2 := fun c => if c = c₀ then 1 else 0
  have hpair_eq : ∀ ψ : C → ZMod 2, charPair ψ e₀ = ψ c₀ := fun ψ => by
    unfold charPair
    rw [Fintype.sum_eq_single c₀ (fun c hc => by simp [e₀, hc])]
    simp [e₀]
  have hsign_neg : charSign K χ e₀ = -charSign K χ' e₀ := by
    unfold charSign
    rw [hpair_eq χ, hpair_eq χ']
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmodTwo_eq_zero_or_one (χ c₀) with h0 | h1
    · exact (zmodTwo_eq_zero_or_one (χ' c₀)).elim (fun h0' => False.elim (hc₀ (h0.trans h0'.symm)))
        (fun h1' => by simp [h0, h1', h10])
    · exact (zmodTwo_eq_zero_or_one (χ' c₀)).elim (fun h0' => by simp [h1, h0', h10])
        (fun h1' => False.elim (hc₀ (h1.trans h1'.symm)))
  refine LinearMap.ext fun u => Subtype.ext ?_
  change (f u).1 = 0
  have hboth := (hint e₀ u).symm.trans ((mem_eigenSub_iff K ρ χ' (f u).1).mp (f u).2 e₀)
  rw [hsign_neg, neg_smul] at hboth
  have htwo : ((2 : K) * charSign K χ' e₀) • (f u).1 = 0 := by
    have hsum : -(charSign K χ' e₀ • (f u).1) + charSign K χ' e₀ • (f u).1 = 0 := neg_add_cancel _
    rw [hboth, ← add_smul, ← two_mul] at hsum
    exact hsum
  have hs_ne : charSign K χ' e₀ ≠ 0 := fun h0 => one_ne_zero (by
    have h1 := (charSign_mul_laws K χ' 0 e₀ 0).2.2.2
    rw [h0, zero_mul] at h1
    exact h1.symm)
  rw [← inv_smul_smul₀ (mul_ne_zero (NeZero.ne (2 : K)) hs_ne) (f u).1, htwo, smul_zero]
/-- Regular `R`-group representation on `((C → ZMod 2) → K)` modeling the induced packet space. -/
def regularRep (C K : Type*) [Field K] :
    Multiplicative (C → ZMod 2) →* Module.End K ((C → ZMod 2) → K) where
  toFun r := ⟨⟨fun f x => f (x + r.toAdd), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' r₁ r₂ := LinearMap.ext fun f => funext fun x =>
    congrArg f (add_assoc x r₁.toAdd r₂.toAdd).symm
/-- Equivariant commutant subalgebra `{A ∈ End_K(V) | ∀ r, A ∘ ρ(r) = ρ(r) ∘ A}`. -/
def commSubalg (K : Type*) [Field K] {C V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) : Subalgebra K (Module.End K V) :=
  ⟨⟨⟨⟨{ A : Module.End K V | ∀ r : C → ZMod 2,
        A * ρ (Multiplicative.ofAdd r) = ρ (Multiplicative.ofAdd r) * A },
      fun {A B} hA hB r => by rw [mul_assoc, hB r, ← mul_assoc, hA r, mul_assoc]⟩,
    fun _ => by rw [one_mul, mul_one]⟩,
    fun {A B} hA hB r => by rw [add_mul, mul_add, hA r, hB r],
    fun _ => by rw [zero_mul, mul_zero]⟩,
    fun k r => Algebra.commutes k (ρ (Multiplicative.ofAdd r))⟩
/-- Every character projector `charProj K ρ χ` belongs to `commSubalg K ρ`. -/
theorem charProj_mem_comm (K : Type*) [Field K] [CharZero K] {C V : Type*}
    [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative (C → ZMod 2) →* Module.End K V) (χ : C → ZMod 2) :
    charProj K ρ χ ∈ commSubalg K ρ := fun r => by
  rw [(comp_charProj_eq K ρ χ r).1, (comp_charProj_eq K ρ χ r).2]
private theorem charProj_regular_apply (C K : Type*) [Fintype C] [DecidableEq C]
    [Field K] [CharZero K] (χ : C → ZMod 2) (f : (C → ZMod 2) → K) :
    charProj K (regularRep C K) χ f = (charProj K (regularRep C K) χ f 0) • charSign K χ := by
  ext x
  unfold charProj
  have hreg : ∀ r y : C → ZMod 2, regularRep C K (Multiplicative.ofAdd r) f y = f (y + r) :=
    fun _ _ => rfl
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, hreg, zero_add]
  have hbij : (∑ r : C → ZMod 2, charSign K χ r * f (x + r)) =
      ∑ y : C → ZMod 2, charSign K χ (x + y) * f (x + (x + y)) :=
    (Fintype.sum_equiv (Equiv.addLeft x) (fun y => charSign K χ (x + y) * f (x + (x + y)))
      (fun r => charSign K χ r * f (x + r)) (fun _ => rfl)).symm
  have hxx : ∀ y : C → ZMod 2, x + (x + y) = y := fun y => funext fun c => by
    change x c + (x c + y c) = y c
    rw [← add_assoc, zmodTwo_add_self, zero_add]
  have hsum : (∑ r : C → ZMod 2, charSign K χ r * f (x + r)) =
      charSign K χ x * ∑ y : C → ZMod 2, charSign K χ y * f y := by
    rw [hbij]
    simp_rw [hxx, fun y => (charSign_mul_laws K χ 0 x y).2.1, mul_assoc, ← Finset.mul_sum]
  change ((⅟(2 : K)) ^ Fintype.card C) * (∑ r : C → ZMod 2, charSign K χ r * f (x + r)) =
    (((⅟(2 : K)) ^ Fintype.card C) * (∑ y : C → ZMod 2, charSign K χ y * f y)) * charSign K χ x
  rw [hsum]
  ring
private theorem charProj_regular_self (C K : Type*) [Fintype C] [DecidableEq C]
    [Field K] [CharZero K] (χ : C → ZMod 2) :
    charProj K (regularRep C K) χ (charSign K χ) = charSign K χ := by
  rcases (mem_eigenSub_iff K (regularRep C K) χ (charSign K χ)).mpr (fun r => funext fun x => by
      change charSign K χ (x + r) = charSign K χ r * charSign K χ x
      rw [(charSign_mul_laws K χ 0 x r).2.1, mul_comm]) with ⟨g, hg⟩
  rw [← hg]
  change (charProj K (regularRep C K) χ * charProj K (regularRep C K) χ) g = _
  rw [charProj_idem]
/-- Multiplicity-one commutant algebra isomorphism `((C → ZMod 2) → K) ≃ₐ[K] commSubalg`. -/
noncomputable def commAlgEquiv (C K : Type*) [Fintype C] [DecidableEq C]
    [Field K] [CharZero K] : ((C → ZMod 2) → K) ≃ₐ[K] commSubalg K (regularRep C K) where
  toFun a := ⟨∑ χ : C → ZMod 2, a χ • charProj K (regularRep C K) χ,
    Subalgebra.sum_mem _ fun χ _ => Subalgebra.smul_mem _ (charProj_mem_comm K _ χ) (a χ)⟩
  invFun A χ := A.1 (charSign K χ) 0
  left_inv a := funext fun χ₀ => by
    change (∑ χ : C → ZMod 2, a χ • charProj K (regularRep C K) χ) (charSign K χ₀) 0 = a χ₀
    rw [LinearMap.sum_apply, Finset.sum_apply]
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single χ₀ (fun χ hne => by
      rw [← charProj_regular_self C K χ₀]
      change a χ * ((charProj K (regularRep C K) χ *
        charProj K (regularRep C K) χ₀) (charSign K χ₀) 0) = 0
      rw [charProj_orthog K _ hne, LinearMap.zero_apply, Pi.zero_apply, mul_zero]),
      charProj_regular_self C K χ₀, show charSign K χ₀ 0 = 1 by simp [charSign, charPair], mul_one]
  right_inv A := Subtype.ext (LinearMap.ext fun f => funext fun x => by
    have hf : f = ∑ χ : C → ZMod 2, (charProj K (regularRep C K) χ f 0) • charSign K χ := by
      nth_rw 1 [← LinearMap.id_apply (R := K) f, ← sum_charProj_eq_id K (regularRep C K),
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun χ _ => charProj_regular_apply C K χ f
    have hA_eig : ∀ χ : C → ZMod 2, A.1 (charSign K χ) = (A.1 (charSign K χ) 0) • charSign K χ :=
      fun χ => by
        have hc : A.1 * charProj K (regularRep C K) χ = charProj K (regularRep C K) χ * A.1 := by
          unfold charProj
          rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
          exact congrArg _ (Finset.sum_congr rfl fun r _ => by
            have hAr : A.1 * regularRep C K (Multiplicative.ofAdd r) =
                regularRep C K (Multiplicative.ofAdd r) * A.1 := A.2 r
            rw [mul_smul_comm, smul_mul_assoc, hAr])
        have hcomm : charProj K (regularRep C K) χ (A.1 (charSign K χ)) = A.1 (charSign K χ) := by
          change (charProj K (regularRep C K) χ * A.1) (charSign K χ) = A.1 (charSign K χ)
          rw [← hc]
          exact congrArg A.1 (charProj_regular_self C K χ)
        exact hcomm ▸ charProj_regular_apply C K χ (A.1 (charSign K χ))
    change (∑ χ : C → ZMod 2, (A.1 (charSign K χ) 0) • charProj K (regularRep C K) χ) f x = A.1 f x
    conv_rhs => rw [hf]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [LinearMap.smul_apply, map_smul, hA_eig χ]
    nth_rw 1 [charProj_regular_apply C K χ f]
    simp only [Pi.smul_apply, smul_eq_mul, show charSign K χ 0 = 1 by simp [charSign, charPair]]
    ring)
  map_mul' a b := Subtype.ext (by
    change (∑ χ : C → ZMod 2, (a χ * b χ) • charProj K (regularRep C K) χ) =
      (∑ χ : C → ZMod 2, a χ • charProj K (regularRep C K) χ) *
        (∑ χ' : C → ZMod 2, b χ' • charProj K (regularRep C K) χ')
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by
      rw [Finset.mul_sum, Fintype.sum_eq_single χ (fun χ' hne => by
        rw [smul_mul_assoc, mul_smul_comm, charProj_orthog K _ hne.symm, smul_zero, smul_zero]),
        smul_mul_assoc, mul_smul_comm, charProj_idem, smul_smul])
  map_add' a b := Subtype.ext (by
    change (∑ χ : C → ZMod 2, (a χ + b χ) • charProj K (regularRep C K) χ) = _ + _
    simp only [add_smul, Finset.sum_add_distrib])
  commutes' k := Subtype.ext (by
    change (∑ χ : C → ZMod 2, k • charProj K (regularRep C K) χ) =
      algebraMap K (Module.End K ((C → ZMod 2) → K)) k
    rw [← Finset.smul_sum, sum_charProj_eq_id]
    rfl)
/-- Canonical `K`-basis of `commSubalg K (regularRep C K)` formed by the `2^|C|` idempotents. -/
noncomputable def commIdemBasis (C K : Type*) [Fintype C] [DecidableEq C]
    [Field K] [CharZero K] : Module.Basis (C → ZMod 2) K (commSubalg K (regularRep C K)) :=
  (Pi.basisFun K (C → ZMod 2)).map (commAlgEquiv C K).toLinearEquiv
/-- Basis evaluation and cardinality identity `|C → ZMod 2| = 2^|C|` for `commIdemBasis`. -/
theorem commIdemBasis_spec (C K : Type*) [Fintype C] [DecidableEq C]
    [Field K] [CharZero K] (χ : C → ZMod 2) :
    (commIdemBasis C K χ).1 = charProj K (regularRep C K) χ ∧
      Fintype.card (C → ZMod 2) = 2 ^ Fintype.card C := by
  refine ⟨?_, by rw [Fintype.card_fun, ZMod.card]⟩
  rw [commIdemBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (∑ ψ : C → ZMod 2, (Pi.single χ (1 : K) : (C → ZMod 2) → K) ψ •
    charProj K (regularRep C K) ψ) = charProj K (regularRep C K) χ
  rw [Fintype.sum_eq_single χ (fun ψ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]),
    Pi.single_eq_same, one_smul]
end CharacterProjectors
/-! ### Section 4: Local Langlands Component-Group Matching and Pure Discrete-Series Dichotomy -/
section LanglandsAndDichotomy
/-- Multiplicity `∈ {0, 1}` of `m ∈ ℤ` in the elliptic discrete-series core `φ_σ`. -/
def ellMult {I K : Type*} (P : InducedParam I K) (m : ℤ) : ℕ := if m ∈ P.ellSet then 1 else 0
/-- Orthogonal split multiplicity `2 · |zeroFiber P m|` of an elliptic-parity exponent `m`. -/
noncomputable def splitMult {I K : Type*} [Fintype I] [Field K]
    (P : InducedParam I K) (m : ℤ) : ℕ :=
  @ite _ (IsEllipticParity P.posSig P.negSig m) (Classical.dec _) (2 * (zeroFiber P m).card) 0
/-- Total multiplicity of the conjugate-self-dual character `η_m` in `φ_P`. -/
noncomputable def weilIsoMult {I K : Type*} [Fintype I] [Field K]
    (P : InducedParam I K) (m : ℤ) : ℕ := ellMult P m + splitMult P m
/-- Full orthogonal component support `S_φ` of the conjugate-self-dual Weil parameter `φ_P`. -/
noncomputable def langlandsSet {I K : Type*} [Fintype I] [Field K]
    (P : InducedParam I K) : Finset ℤ := P.ellSet ∪ activeCuts P
/-- `langlandsSet P` equals the exact set of integer exponents `m` with `1 ≤ weilIsoMult P m`. -/
theorem mem_langlandsSet_iff {I K : Type*} [Fintype I] [Field K]
    (P : InducedParam I K) (m : ℤ) : m ∈ langlandsSet P ↔ 1 ≤ weilIsoMult P m := by
  unfold langlandsSet weilIsoMult ellMult
  rw [Finset.mem_union]
  by_cases hm : m ∈ P.ellSet
  · simp only [hm, true_or, ↓reduceIte, true_iff]
    exact Nat.le_add_right 1 _
  · simp only [hm, false_or, ↓reduceIte, zero_add]
    unfold splitMult
    by_cases hpar : IsEllipticParity P.posSig P.negSig m
    · simp only [hpar, ↓reduceIte]
      refine ⟨fun hact => ?_, fun hge => ?_⟩
      · rcases Finset.mem_image.mp hact with ⟨i, hi, rfl⟩
        have hpos : 0 < (zeroFiber P (P.charExp i)).card := Finset.card_pos.mpr
          ⟨i, (mem_zeroFiber_iff P _ i).mpr ⟨rfl, ((mem_activeCoords_iff P i).mp hi).1⟩⟩
        omega
      · rcases Finset.card_pos.mp (by omega : 0 < (zeroFiber P m).card) with ⟨i, hi⟩
        have hi0 := (mem_zeroFiber_iff P m i).mp hi
        exact Finset.mem_image.mpr ⟨i, (mem_activeCoords_iff P i).mpr
          ⟨hi0.2, hi0.1 ▸ hpar, hi0.1 ▸ hm⟩, hi0.1⟩
    · simp only [hpar, ↓reduceIte]
      refine ⟨fun hact => ?_, by omega⟩
      rcases Finset.mem_image.mp hact with ⟨i, hi, rfl⟩
      exact False.elim (hpar ((mem_activeCoords_iff P i).mp hi).2.1)
/-- Disjointness of Levi discrete-series support `P.ellSet` and `activeCuts P`. -/
theorem disjoint_ell_activeCuts {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) :
    Disjoint P.ellSet (activeCuts P) ∧ langlandsSet P \ P.ellSet = activeCuts P ∧
      (langlandsSet P).card = P.ellSet.card + rgroupRank P := by
  have hdisj : Disjoint P.ellSet (activeCuts P) := Finset.disjoint_left.mpr fun _ hm hact => by
    rcases Finset.mem_image.mp hact with ⟨i, hi, rfl⟩
    exact ((mem_activeCoords_iff P i).mp hi).2.2 hm
  exact ⟨hdisj, Finset.union_sdiff_cancel_left hdisj, Finset.card_union_of_disjoint hdisj⟩
/-- Relative local Langlands component-group matching `RgroupQuot P ≃* S_φ / S_{φ_σ}`. -/
noncomputable def relLanglandsEquiv {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    RgroupQuot P ≃* Multiplicative (↥(langlandsSet P \ P.ellSet) → ZMod 2) :=
  (rgroupMulEquiv P).trans
    ⟨⟨fun x => Multiplicative.ofAdd fun c => x.toAdd ⟨c.1, (disjoint_ell_activeCuts P).2.1 ▸ c.2⟩,
      fun y => Multiplicative.ofAdd fun c =>
        y.toAdd ⟨c.1, (disjoint_ell_activeCuts P).2.1.symm ▸ c.2⟩,
      fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
/-- Predicate characterizing pure elliptic discrete-series parameters (`k = |I| = 0`). -/
def IsPureDiscrete {I K : Type*} [Fintype I] (P : InducedParam I K) : Prop :=
  IsCuspidalParam P ∧ Fintype.card I = 0
/-- Predicate characterizing parabolically reducible tempered packets (`1 ≤ rgroupRank P`). -/
def IsPacketSplit {I K : Type*} [Fintype I] [Field K] (P : InducedParam I K) : Prop :=
  IsCuspidalParam P ∧ 1 ≤ rgroupRank P
/-- Pure discrete-series parameters (`k = 0`) have `|R_σ| = 1` and `|S_φ| = 2^{p + q}`. -/
theorem pure_discrete_trivial_rgroup {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) (hD : IsPureDiscrete P) :
    activeCuts P = ∅ ∧ rgroupRank P = 0 ∧ Fintype.card (RgroupQuot P) = 1 ∧
      (langlandsSet P).card = P.posSig + P.negSig := by
  have hempty : (Finset.univ : Finset I) = ∅ := Finset.card_eq_zero.mp hD.2
  have hcuts : activeCuts P = ∅ := by simp [activeCuts, activeCoords, hempty]
  have hrank : rgroupRank P = 0 := by simp [rgroupRank, hcuts]
  refine ⟨hcuts, hrank, by rw [(rgroup_elem_abelian_two P).1, hrank, pow_zero], ?_⟩
  rw [(disjoint_ell_activeCuts P).2.2, hrank, add_zero]
  have hcard := hD.1.2.2.1
  rw [hD.2] at hcard
  omega
/-- Tempered packet dichotomy: either `|R_σ(ν)| = 1` or `2 ≤ |R_σ(ν)|` with `|R_σ(ν)|` even. -/
theorem tempered_packet_dichotomy {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) :
    (rgroupRank P = 0 ∧ Fintype.card (RgroupQuot P) = 1) ∨
      (1 ≤ rgroupRank P ∧ 2 ≤ Fintype.card (RgroupQuot P) ∧
        Even (Fintype.card (RgroupQuot P))) := by
  by_cases h0 : rgroupRank P = 0
  · exact Or.inl ⟨h0, by rw [(rgroup_elem_abelian_two P).1, h0, pow_zero]⟩
  · rcases Nat.exists_eq_succ_of_ne_zero h0 with ⟨d, hd⟩
    refine Or.inr ⟨by omega, ?_, by rw [(rgroup_elem_abelian_two P).1, hd, pow_succ']
                                    exact even_two_mul (2 ^ d)⟩
    rw [(rgroup_elem_abelian_two P).1]
    exact (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
end LanglandsAndDichotomy
/-! ### Section 5: Ground Realizations, Explicit ℚ Matrix Eigenspaces, and Sharpness -/
section GroundAndSharpness
/-- Ground `SignedWeyl (Fin 2)` Coxeter element of `B_2` of order `4`. -/
def coxeterTwo : SignedWeyl (Fin 2) := ⟨Equiv.swap 0 1, ![1, 0]⟩
/-- Ground `SignedWeyl (Fin 3)` signed `3`-cycle in `B_3`. -/
def coxeterThree : SignedWeyl (Fin 3) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ![1, 0, 1]⟩
/-- Ground evaluation theorem exercising `coxeterTwo`, `coxeterThree`, and `weylEquivProd`. -/
theorem coxeter_ground_eval :
    (weylEquivProd (Fin 2) coxeterTwo).1 0 = 1 ∧ (coxeterTwo * coxeterTwo).flip 0 = 1 ∧
      (weylEquivProd (Fin 3) coxeterThree).1 0 = 1 ∧
      (weylEquivProd (Fin 3) coxeterThree).2 2 = 1 :=
  ⟨by decide, by change coxeterTwo.flip 0 + coxeterTwo.flip (coxeterTwo.perm.symm 0) = 1
                 decide, by decide, by decide⟩
/-- Pure elliptic discrete-series parameter on `U(2, 1)` (`p = 2, q = 1, k = 0, c = 0`). -/
def u21DiscParam : InducedParam ↥(∅ : Finset ℕ) ℚ :=
  ⟨2, 1, {-2, 0, 2}, fun x => (x.1 : ℤ), fun x => (x.1 : ℚ)⟩
/-- `U(1, 1)` principal-series parity-split parameter (`p = 1, q = 1, k = 1, m = 1, ν = 0`). -/
def u11SplitParam : InducedParam ↥({1} : Finset ℕ) ℚ :=
  ⟨1, 1, ∅, fun x => (x.1 : ℤ), fun x => (x.1 : ℚ) - 1⟩
/-- `U(2, 2)` two-plane split parameter (`p = 2, q = 2, k = 2, m = (1, 3), ν = 0, |R| = 4`). -/
def u22SplitParam : InducedParam (Fin 2) ℚ := ⟨2, 2, ∅, ![1, 3], 0⟩
/-- `U(3, 3)` three-plane split parameter (`p = 3, q = 3, k = 3, m = (-1, 1, 3), |R| = 8`). -/
def u33SplitParam : InducedParam (Fin 3) ℚ := ⟨3, 3, ∅, ![-1, 1, 3], 0⟩
/-- Ground elliptic-parity realization on `U(2, 1)` (`2 ≡ 2 + 1 - 1 (mod 2)`). -/
theorem u21_even_elliptic_parity : IsEllipticParity 2 1 2 := by
  unfold IsEllipticParity
  decide
/-- Ground Harish-Chandra cuspidality realization for `u11SplitParam`. -/
theorem u11SplitParam_cuspidal : IsCuspidalParam u11SplitParam :=
  ⟨by decide, by decide, by decide, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
/-- Ground active-coordinate realization on `U(1, 1)` at `(m_1, ν_1) = (1, 0)`. -/
theorem u11SplitParam_coord_active : IsActiveCoord u11SplitParam ⟨1, by decide⟩ :=
  ⟨by change (1 : ℚ) - 1 = 0
      norm_num, by unfold IsEllipticParity
                   decide, Finset.notMem_empty 1⟩
/-- Ground pure discrete-series realization on `U(2, 1)`. -/
theorem u21DiscParam_pure_discrete : IsPureDiscrete u21DiscParam :=
  ⟨⟨by decide, by decide, by decide, by unfold IsEllipticParity u21DiscParam
                                        decide⟩, rfl⟩
/-- Ground reducible packet-splitting realization on `U(2, 2)`. -/
theorem u22SplitParam_packet_split : IsPacketSplit u22SplitParam := by
  refine ⟨⟨by decide, by decide, by decide, fun _ h => False.elim (Finset.notMem_empty _ h)⟩, ?_⟩
  have h0 : (0 : Fin 2) ∈ activeCoords u22SplitParam := (mem_activeCoords_iff _ _).mpr
    ⟨rfl, by unfold IsEllipticParity u22SplitParam
             decide, Finset.notMem_empty _⟩
  exact Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨0, h0, rfl⟩⟩
private theorem forall_singleton_sub {a : ℕ} {Q : ↥({a} : Finset ℕ) → Prop}
    (h : Q ⟨a, Finset.mem_singleton_self a⟩) : ∀ u, Q u := fun ⟨x, hx⟩ =>
  Finset.mem_singleton.mp hx ▸ h
private theorem activeCuts_eq_image_univ {I : Type*} [Fintype I] (P : InducedParam I ℚ)
    (hact : ∀ i : I, IsActiveCoord P i) : activeCuts P = Finset.univ.image P.charExp := by
  have hc : activeCoords P = Finset.univ := Finset.ext fun i => by simp [mem_activeCoords_iff, hact]
  rw [activeCuts, hc]
/-- Ground R-group cardinalities `|R_σ(0)| = 1, 2, 4, 8` on `U(2,1), U(1,1), U(2,2), U(3,3)`. -/
theorem upq_packet_cards :
    Fintype.card (RgroupQuot u21DiscParam) = 1 ∧ Fintype.card (RgroupQuot u11SplitParam) = 2 ∧
      Fintype.card (RgroupQuot u22SplitParam) = 4 ∧
      Fintype.card (RgroupQuot u33SplitParam) = 8 := by
  refine ⟨(pure_discrete_trivial_rgroup u21DiscParam u21DiscParam_pure_discrete).2.2.1, ?_, ?_, ?_⟩
  · have hc : activeCuts u11SplitParam = {1} := by
      rw [activeCuts_eq_image_univ u11SplitParam (forall_singleton_sub u11SplitParam_coord_active)]
      decide
    rw [(rgroup_elem_abelian_two u11SplitParam).1, rgroupRank, hc]
    decide
  · have hc : activeCuts u22SplitParam = {1, 3} := by
      rw [activeCuts_eq_image_univ u22SplitParam fun i =>
        ⟨rfl, by revert i
                 unfold IsEllipticParity u22SplitParam
                 decide, Finset.notMem_empty _⟩]
      decide
    rw [(rgroup_elem_abelian_two u22SplitParam).1, rgroupRank, hc]
    decide
  · have hc : activeCuts u33SplitParam = {-1, 1, 3} := by
      rw [activeCuts_eq_image_univ u33SplitParam fun i =>
        ⟨rfl, by revert i
                 unfold IsEllipticParity u33SplitParam
                 decide, Finset.notMem_empty _⟩]
      decide
    rw [(rgroup_elem_abelian_two u33SplitParam).1, rgroupRank, hc]
    decide
/-- Ground evaluation theorem exercising Plancherel factors and `shortMuPoly` / `longMuFactor`. -/
theorem plancherel_factors_eval :
    diffMuFactor u22SplitParam 0 1 = 4 ∧ sumMuFactor u22SplitParam 0 1 = 4 ∧
      shortMuPoly ({-2, 2} : Finset ℤ) 4 (0 : ℚ) = 144 ∧
      longMuFactor 1 1 1 (0 : ℚ) = 1 := by
  refine ⟨by unfold diffMuFactor u22SplitParam
             norm_num,
    by unfold sumMuFactor u22SplitParam
       norm_num, ?_, by unfold longMuFactor
                        norm_num⟩
  unfold shortMuPoly
  rw [Finset.prod_pair (by decide : (-2 : ℤ) ≠ 2)]
  norm_num
/-- Concrete `2 × 2` permutation reflection matrix over `ℚ` realizing the `U(1, 1)` involution. -/
def u11SwapMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 0]]
private theorem u11SwapMat_sq : u11SwapMat * u11SwapMat = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [u11SwapMat, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [u11SwapMat, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [u11SwapMat, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [u11SwapMat, Matrix.mul_apply, Fin.sum_univ_two]
/-- Concrete `ℚ`-linear intertwining representation of `({1} → ZMod 2)` on `Fin 2 → ℚ`. -/
def u11MatRep : Multiplicative (↥({1} : Finset ℤ) → ZMod 2) →* Module.End ℚ (Fin 2 → ℚ) where
  toFun r := if r.toAdd ⟨1, by decide⟩ = 0 then 1 else Matrix.toLin' u11SwapMat
  map_one' := rfl
  map_mul' r₁ r₂ := by
    have hsq : Matrix.toLin' u11SwapMat * Matrix.toLin' u11SwapMat = 1 := by
      change (Matrix.toLin' u11SwapMat).comp (Matrix.toLin' u11SwapMat) = LinearMap.id
      rw [← Matrix.toLin'_mul, u11SwapMat_sq, Matrix.toLin'_one]
    change (if (r₁.toAdd ⟨1, by decide⟩ + r₂.toAdd ⟨1, by decide⟩) = 0 then 1
      else Matrix.toLin' u11SwapMat) =
      (if r₁.toAdd ⟨1, by decide⟩ = 0 then 1 else Matrix.toLin' u11SwapMat) *
        (if r₂.toAdd ⟨1, by decide⟩ = 0 then 1 else Matrix.toLin' u11SwapMat)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmodTwo_eq_zero_or_one (r₁.toAdd ⟨1, by decide⟩) with h1 | h1
    · exact (zmodTwo_eq_zero_or_one (r₂.toAdd ⟨1, by decide⟩)).elim (fun h2 => by simp [h1, h2])
        (fun h2 => by simp [h1, h2])
    · exact (zmodTwo_eq_zero_or_one (r₂.toAdd ⟨1, by decide⟩)).elim (fun h2 => by simp [h1, h2])
        (fun h2 => by simp [h1, h2, h11, h10, hsq])
/-- Explicit eigenspace evaluation of `charProj ℚ u11MatRep` on `![1, 0] : Fin 2 → ℚ`. -/
theorem u11MatRep_eigenspace_split :
    u11SwapMat * u11SwapMat = 1 ∧
      charProj ℚ u11MatRep 0 ![1, 0] = ![⅟(2 : ℚ), ⅟(2 : ℚ)] ∧
      charProj ℚ u11MatRep (fun x => (x.1 : ZMod 2)) ![1, 0] = ![⅟(2 : ℚ), -⅟(2 : ℚ)] ∧
      (packetSplitEquiv ℚ u11MatRep ![1, 0] 0).1 = ![⅟(2 : ℚ), ⅟(2 : ℚ)] := by
  have hcard : Fintype.card ↥({1} : Finset ℤ) = 1 := by decide
  let r₁ : ↥({1} : Finset ℤ) → ZMod 2 := fun x => (x.1 : ZMod 2)
  have huniv : (Finset.univ : Finset (↥({1} : Finset ℤ) → ZMod 2)) = {0, r₁} := Finset.ext
    fun r => by
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases zmodTwo_eq_zero_or_one (r ⟨1, by decide⟩) with h0 | h1
      · exact Or.inl (funext fun ⟨x, hx⟩ => by
          rcases Finset.mem_singleton.mp hx with rfl
          exact h0)
      · exact Or.inr (funext fun ⟨x, hx⟩ => by
          rcases Finset.mem_singleton.mp hx with rfl
          exact h1)
  have hne_char : (0 : ↥({1} : Finset ℤ) → ZMod 2) ≠ r₁ :=
    fun heq => (by decide : (0 : ZMod 2) ≠ 1) (congrFun heq ⟨1, by decide⟩)
  have hsw : Matrix.toLin' u11SwapMat ![1, 0] = ![0, 1] := by
    ext i
    fin_cases i
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u11SwapMat]
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u11SwapMat]
  have hu1 : u11MatRep (Multiplicative.ofAdd r₁) = Matrix.toLin' u11SwapMat := by
    change (if (1 : ZMod 2) = 0 then 1 else Matrix.toLin' u11SwapMat) = Matrix.toLin' u11SwapMat
    simp [show (1 : ZMod 2) ≠ 0 by decide]
  have hp0 : charProj ℚ u11MatRep 0 ![1, 0] = ![⅟(2 : ℚ), ⅟(2 : ℚ)] := by
    ext i
    unfold charProj
    rw [hcard, pow_one, LinearMap.smul_apply, LinearMap.sum_apply, huniv,
      Finset.sum_pair hne_char, LinearMap.smul_apply, LinearMap.smul_apply,
      show u11MatRep (Multiplicative.ofAdd 0) = 1 from rfl, hu1, hsw]
    fin_cases i
    · simp [charSign, charPair, invOf_eq_inv]
    · simp [charSign, charPair, invOf_eq_inv]
  have hp1 : charProj ℚ u11MatRep r₁ ![1, 0] = ![⅟(2 : ℚ), -⅟(2 : ℚ)] := by
    ext i
    unfold charProj
    rw [hcard, pow_one, LinearMap.smul_apply, LinearMap.sum_apply, huniv,
      Finset.sum_pair hne_char, LinearMap.smul_apply, LinearMap.smul_apply,
      show u11MatRep (Multiplicative.ofAdd 0) = 1 from rfl, hu1, hsw]
    have hpair0 : charPair r₁ 0 = 0 := by decide
    have hpair1 : charPair r₁ r₁ = 1 := by decide
    fin_cases i
    · simp [charSign, hpair0, hpair1, invOf_eq_inv]
    · simp [charSign, hpair0, hpair1, invOf_eq_inv]
  exact ⟨u11SwapMat_sq, hp0, hp1, hp0⟩
/-- Ground evaluation exercising `rgroupMulEquiv`, `rgroupAddEquiv`, `relLanglandsEquiv`,
and `commAlgEquiv`. -/
theorem ground_equiv_and_basis_eval :
    rgroupMulEquiv u11SplitParam 1 = 1 ∧ rgroupAddEquiv u11SplitParam 1 = 0 ∧
      relLanglandsEquiv u11SplitParam 1 = 1 ∧
      (commAlgEquiv ↥({1} : Finset ℤ) ℚ 1).1 = 1 :=
  ⟨map_one _, by change Multiplicative.toAdd (rgroupMulEquiv u11SplitParam 1) = 0
                 rw [map_one]
                 rfl, map_one _, congrArg Subtype.val (map_one (commAlgEquiv ↥({1} : Finset ℤ) ℚ))⟩
/-- Ground evaluation theorem exercising `charPair`, `ellMult`, `splitMult`, and `weilIsoMult`. -/
theorem pairing_and_langlands_mult_eval :
    charPair (![1, 0] : Fin 2 → ZMod 2) ![1, 1] = 1 ∧ ellMult u21DiscParam 2 = 1 ∧
      splitMult u22SplitParam 1 = 2 ∧ weilIsoMult u21DiscParam 2 = 1 := by
  refine ⟨by decide, by unfold ellMult u21DiscParam
                        decide, ?_, by unfold weilIsoMult ellMult splitMult u21DiscParam zeroFiber
                                       simp⟩
  unfold splitMult
  have hpar : IsEllipticParity u22SplitParam.posSig u22SplitParam.negSig 1 := by
    unfold IsEllipticParity u22SplitParam
    decide
  have hfib : zeroFiber u22SplitParam 1 = {0} := Finset.ext fun i => by
    rw [mem_zeroFiber_iff]
    fin_cases i
    · simp [u22SplitParam]
    · simp [u22SplitParam]
  simp [hpar, hfib]
/-- Sharpness (a): `U(1, 1)` parameter with regular nonzero split frequency `ν_1 = 2 ≠ 0`. -/
def u11RegParam : InducedParam ↥({1} : Finset ℕ) ℚ :=
  ⟨1, 1, ∅, fun x => (x.1 : ℤ), fun x => (x.1 : ℚ) + 1⟩
/-- Whenever every split frequency is nonzero (`∀ i, ν_i ≠ 0`), `|R_σ(ν)| = 1`. -/
theorem regular_freq_trivial_rgroup {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) (hreg : ∀ i : I, P.splitFreq i ≠ 0) :
    activeCuts P = ∅ ∧ rgroupRank P = 0 ∧ Fintype.card (RgroupQuot P) = 1 := by
  have hcP : activeCuts P = ∅ := Finset.ext fun m => by
    simp only [activeCuts, mem_activeCoords_iff, Finset.mem_image, Finset.notMem_empty, iff_false]
    exact fun ⟨j, hj, _⟩ => hreg j hj.1
  have hrP : rgroupRank P = 0 := by simp [rgroupRank, hcP]
  refine ⟨hcP, hrP, ?_⟩
  rw [(rgroup_elem_abelian_two P).1, hrP, pow_zero]
/-- Ground verification of Sharpness (a): `u11RegParam` collapses `|R_σ(ν)|` from `2` to `1`. -/
theorem sharpness_u11RegParam_card :
    activeCuts u11RegParam = ∅ ∧ Fintype.card (RgroupQuot u11RegParam) = 1 := by
  have h := regular_freq_trivial_rgroup u11RegParam
    (forall_singleton_sub (by change (1 : ℚ) + 1 ≠ 0
                              norm_num))
  exact ⟨h.1, h.2.2⟩
/-- Sharpness (b1): `U(1, 1)` spherical even-parity parameter (`m_1 = 2`, `ν_1 = 0`). -/
def u11EvenParam : InducedParam ↥({2} : Finset ℕ) ℚ :=
  ⟨1, 1, ∅, fun x => (x.1 : ℤ), fun x => (x.1 : ℚ) - 2⟩
/-- Sharpness (b2): `U(2, 1)` weight-collision parameter (`m_1 = 2 ∈ ellSet`, `ν_1 = 0`). -/
def u21CollideParam : InducedParam ↥({2} : Finset ℕ) ℚ :=
  ⟨2, 1, {2}, fun x => (x.1 : ℤ), fun x => (x.1 : ℚ) - 2⟩
private theorem inactive_zero_freq_trivial {I K : Type*} [Finite I] [DecidableEq I]
    [Field K] [CharZero K] (P : InducedParam I K) (hν : ∀ i : I, P.splitFreq i = 0)
    (hmu : ∀ i : I, coordMuFactor P i = 0) :
    (∀ i : I, signRefl i ∈ plancherelSub P) ∧ Fintype.card (RgroupQuot P) = 1 := by
  cases nonempty_fintype I
  have hstab : ∀ i : I, signRefl i ∈ weylStab P := fun i => ⟨rfl, funext fun x => by
    change zmodSign ((signRefl i).flip x) (P.splitFreq x) = P.splitFreq x
    rw [hν x, zmodSign_at_zero]⟩
  have hc : activeCuts P = ∅ := Finset.ext fun m => by
    simp only [activeCuts, mem_activeCoords_iff, Finset.mem_image, Finset.notMem_empty, iff_false]
    exact fun ⟨j, hj, _⟩ => ((signRefl_active_iff P j).mpr hj).2 (hmu j)
  refine ⟨fun i => Subgroup.subset_closure ⟨hstab i, Or.inr (Or.inr ⟨i, rfl, hmu i⟩)⟩, ?_⟩
  rw [(rgroup_elem_abelian_two P).1, rgroupRank, hc, Finset.card_empty, pow_zero]
/-- Sharpness (b): parity mismatch and weight collision both collapse `|R_σ(0)|` to `1`. -/
theorem sharpness_parity_and_collision :
    signRefl (⟨2, by decide⟩ : ↥({2} : Finset ℕ)) ∈ plancherelSub u11EvenParam ∧
      Fintype.card (RgroupQuot u11EvenParam) = 1 ∧
      signRefl (⟨2, by decide⟩ : ↥({2} : Finset ℕ)) ∈ plancherelSub u21CollideParam ∧
      Fintype.card (RgroupQuot u21CollideParam) = 1 := by
  have hev := inactive_zero_freq_trivial u11EvenParam
    (forall_singleton_sub (by change (2 : ℚ) - 2 = 0
                              norm_num))
    (forall_singleton_sub (by unfold coordMuFactor longMuFactor shortMuPoly u11EvenParam
                              norm_num))
  have hcol := inactive_zero_freq_trivial u21CollideParam
    (forall_singleton_sub (by change (2 : ℚ) - 2 = 0
                              norm_num))
    (forall_singleton_sub (by unfold coordMuFactor longMuFactor shortMuPoly u21CollideParam
                              norm_num))
  exact ⟨hev.1 _, hev.2, hcol.1 _, hcol.2⟩
/-- Sharpness (c): `U(3, 3)` parameter (`m = (1, 1, 3)`, `ν = (0, 0, 2)`) with repeated cut `1`. -/
def u33RepeatParam : InducedParam (Fin 3) ℚ := ⟨3, 3, ∅, ![1, 1, 3], ![0, 0, 2]⟩
/-- Sharpness (c): repeated active characters drop `|R_σ(ν)| = 2^1 = 2 < 2 ^ |activeCoords| = 4`. -/
theorem sharpness_repeated_char_rank_drop :
    diffRefl 0 1 ∈ muZeroSet u33RepeatParam ∧ (zeroFiber u33RepeatParam 1).card = 2 ∧
      rgroupRank u33RepeatParam = 1 ∧
      Fintype.card (RgroupQuot u33RepeatParam) < 2 ^ (activeCoords u33RepeatParam).card := by
  have hd : diffRefl 0 1 ∈ muZeroSet u33RepeatParam :=
    diffRefl_mem_muZero u33RepeatParam (by decide) rfl rfl
  have hfib : zeroFiber u33RepeatParam 1 = {0, 1} := Finset.ext fun i => by
    rw [mem_zeroFiber_iff]
    fin_cases i
    · simp [u33RepeatParam]
    · simp [u33RepeatParam]
    · simp [u33RepeatParam]
  have hcoords : activeCoords u33RepeatParam = {0, 1} := Finset.ext fun i => by
    simp only [mem_activeCoords_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · simp [IsActiveCoord, IsEllipticParity, u33RepeatParam]
    · simp [IsActiveCoord, IsEllipticParity, u33RepeatParam]
    · simp [IsActiveCoord, u33RepeatParam]
  have hcuts : activeCuts u33RepeatParam = {1} := by
    rw [activeCuts, hcoords]
    decide
  have hrank : rgroupRank u33RepeatParam = 1 := by
    rw [rgroupRank, hcuts]
    decide
  refine ⟨hd, by rw [hfib]
                 decide, hrank, ?_⟩
  rw [(rgroup_elem_abelian_two u33RepeatParam).1, hrank, hcoords]
  decide

end GroundAndSharpness

end RepresentationTheory.RealReductive.TemperRgroupSplit
