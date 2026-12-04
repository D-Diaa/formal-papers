module

public import PaperLib.LinearAlgebra.End.LocallyNilpotent
public import PaperLib.RingTheory.Derivation.EDerivation.Basic
public import Mathlib.Algebra.Module.Rat

import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Van den Essen's Correspondence for Locally Nilpotent Derivations and $\mathscr{E}$-Derivations

Let $R$ be a commutative ring and let $A$ be a (not necessarily unital or associative)
$R$-algebra whose underlying additive group carries a $\mathbb{Q}$-vector space structure. This
module develops van den Essen's canonical bijection between locally nilpotent derivations and
locally nilpotent $\mathscr{E}$-derivations of $A$:

1. For every locally nilpotent derivation $D \in \mathrm{Der}_R(A)$, the pointwise exponential
   $\exp_{\mathrm{loc}}(D)$ is a non-unital $R$-algebra automorphism of $A$, so
   $\Xi(D) := \mathrm{id}_A - \exp_{\mathrm{loc}}(D)$ is a locally nilpotent
   $\mathscr{E}$-derivation of $A$.
2. Conversely, for every locally nilpotent $\mathscr{E}$-derivation $\delta \in \mathrm{EDer}_R(A)$,
   the pointwise logarithm $\Lambda(\delta) := \log_{\mathrm{loc}}(\mathrm{id}_A - \delta)$ is
   a locally nilpotent $R$-derivation of $A$, proved directly from the higher twisted Leibniz
   rule (`PaperLib.EDerivation.pow_apply_mul`) and the truncated negative-binomial identity.
3. The maps $\Xi$ and $\Lambda$ form mutually inverse bijections preserving kernels and ranges
   ($\ker(\Xi(D)) = \ker(D)$ and $\mathrm{im}(\Xi(D)) = \mathrm{im}(D)$); consequently, every
   locally nilpotent $\mathscr{E}$-derivation kills every central idempotent of $A$.
4. On $\mathbb{Q}[X]$, the backward difference operator $p(X) \mapsto p(X) - p(X - 1)$ is
   locally nilpotent, and $\Xi(\frac{\mathrm{d}}{\mathrm{d}X})$ sends
   $p(X) \mapsto p(X) - p(X + 1)$.

## Main definitions

* `PaperLib.DerivationLieAlgebra.locallyNilpotentExpHom`: `exp_loc D` bundled as `A →ₙₐ[R] A`.
* `PaperLib.DerivationLieAlgebra.toLocallyNilpotentEDerivation`:
  $\Xi(D) = \mathrm{id}_A - \exp_{\mathrm{loc}}(D)$.
* `PaperLib.EDerivation.toLocallyNilpotentDerivation`:
  $\Lambda(\delta) = \log_{\mathrm{loc}}(\mathrm{id}_A - \delta)$.
* `PaperLib.EDerivation.locallyNilpotentDerivEquiv`: van den Essen's mutually inverse equivalence
  between locally nilpotent derivations and locally nilpotent $\mathscr{E}$-derivations.

## Main results

* `PaperLib.DerivationLieAlgebra.inv_factorial_smul_pow_apply_mul_nonUnital`: divided higher
  Leibniz rule for non-unital non-associative derivations.
* `PaperLib.DerivationLieAlgebra.locallyNilpotentExpHom_comp_neg`,
  `PaperLib.DerivationLieAlgebra.neg_comp_locallyNilpotentExpHom`: inverse laws for `exp_loc D`.
* `PaperLib.DerivationLieAlgebra.isLocallyNilpotent_toLocallyNilpotentEDerivation`,
  `PaperLib.EDerivation.isLocallyNilpotent_toLocallyNilpotentDerivation`: preservation of local
  nilpotency under $\Xi$ and $\Lambda$.
* `PaperLib.EDerivation.ker_toLocallyNilpotentEDerivation`,
  `PaperLib.EDerivation.range_toLocallyNilpotentEDerivation`,
  `PaperLib.EDerivation.ker_toLocallyNilpotentDerivation`,
  `PaperLib.EDerivation.range_toLocallyNilpotentDerivation`: kernel and image equality under $\Xi$
  and $\Lambda$.
* `PaperLib.EDerivation.apply_eq_zero_of_isIdempotentElem_of_mem_center_of_isLocallyNilpotent`:
  annihilation of central idempotents by locally nilpotent $\mathscr{E}$-derivations.
* `PaperLib.Polynomial.isLocallyNilpotent_lie_derivative'`,
  `PaperLib.Polynomial.isLocallyNilpotent_neg_lie_derivative'`,
  `PaperLib.Polynomial.isLocallyNilpotent_backwardDiffEDerivation`,
  `PaperLib.Polynomial.toLocallyNilpotentEDerivation_derivative'`,
  `PaperLib.Polynomial.toLocallyNilpotentEDerivation_neg_derivative'`:
  concrete correspondence witnesses on $\mathbb{Q}[X]$.

## References

* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Birkhäuser (2000),
  DOI `10.1007/978-3-0348-8440-2`.
* A. van den Essen, D. Wright, and W. Zhao, *Images of locally finite derivations of polynomial
  algebras in two variables*, *J. Pure Appl. Algebra* **215** (2011), no. 9, 2130–2134,
  DOI `10.1016/j.jpaa.2010.12.002`.
* W. Zhao, *Some open problems on locally finite or locally nilpotent derivations and
  $\mathscr{E}$-derivations*, *Commun. Contemp. Math.* **20** (2018), no. 4, 1750056,
  DOI `10.1142/s0219199717500560`.
* W. Zhao, *Idempotents in intersection of the kernel and the image of locally finite derivations
  and $\mathscr{E}$-derivations*, *Eur. J. Math.* **4** (2018), no. 4, 1491–1504,
  DOI `10.1007/s40879-017-0209-6`.
-/

public section

open Finset

open scoped Nat

namespace PaperLib

section RatAlgebraHelpers

private lemma nat_smul_mul {A : Type*} [NonUnitalNonAssocRing A] (n : ℕ) (a b : A) :
    (n • a) * b = n • (a * b) := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, add_mul, ih]

private lemma mul_nat_smul {A : Type*} [NonUnitalNonAssocRing A] (n : ℕ) (a b : A) :
    a * (n • b) = n • (a * b) := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, mul_add, ih]

private lemma int_smul_mul {A : Type*} [NonUnitalNonAssocRing A] (n : ℤ) (a b : A) :
    (n • a) * b = n • (a * b) := by
  cases n with
  | ofNat m => simpa using nat_smul_mul m a b
  | negSucc m =>
    rw [Int.negSucc_eq]
    simp_rw [neg_zsmul]
    simp only [neg_mul, add_zsmul, one_zsmul, natCast_zsmul, add_mul, nat_smul_mul]

private lemma mul_int_smul {A : Type*} [NonUnitalNonAssocRing A] (n : ℤ) (a b : A) :
    a * (n • b) = n • (a * b) := by
  cases n with
  | ofNat m => simpa using mul_nat_smul m a b
  | negSucc m =>
    rw [Int.negSucc_eq]
    simp_rw [neg_zsmul]
    simp only [mul_neg, add_zsmul, one_zsmul, natCast_zsmul, mul_add, mul_nat_smul]

private lemma rat_smul_mul {A : Type*} [NonUnitalNonAssocRing A] [Module ℚ A]
    (q : ℚ) (a b : A) : (q • a) * b = q • (a * b) := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have h1 : (q.den • (q • a)) * b = q.den • ((q • a) * b) := nat_smul_mul q.den (q • a) b
  have h2 : q.den • (q • a) = q.num • a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num,
      Int.cast_smul_eq_zsmul]
  have h3 : q.den • (q • (a * b)) = q.num • (a * b) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num,
      Int.cast_smul_eq_zsmul]
  rw [h2, int_smul_mul] at h1
  have hmul : (q.den : ℚ) • ((q • a) * b) = (q.den : ℚ) • (q • (a * b)) := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← h1, h3]
  have h := congrArg ((q.den : ℚ)⁻¹ • ·) hmul
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, one_smul] using h

private lemma mul_rat_smul {A : Type*} [NonUnitalNonAssocRing A] [Module ℚ A]
    (q : ℚ) (a b : A) : a * (q • b) = q • (a * b) := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have h1 : a * (q.den • (q • b)) = q.den • (a * (q • b)) := mul_nat_smul q.den a (q • b)
  have h2 : q.den • (q • b) = q.num • b := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num,
      Int.cast_smul_eq_zsmul]
  have h3 : q.den • (q • (a * b)) = q.num • (a * b) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num,
      Int.cast_smul_eq_zsmul]
  rw [h2, mul_int_smul] at h1
  have hmul : (q.den : ℚ) • (a * (q • b)) = (q.den : ℚ) • (q • (a * b)) := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← h1, h3]
  have h := congrArg ((q.den : ℚ)⁻¹ • ·) hmul
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, one_smul] using h

private lemma rat_smul_mul_rat_smul {A : Type*} [NonUnitalNonAssocRing A] [Module ℚ A]
    (p q : ℚ) (a b : A) : (p • a) * (q • b) = (p * q) • (a * b) := by
  rw [rat_smul_mul, mul_rat_smul, smul_smul]

end RatAlgebraHelpers

namespace DerivationLieAlgebra

open TauCeti (derivationLieAlgebra)

section LocallyNilpotentExp

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [Module ℚ A]

/-- **Divided higher Leibniz rule** for derivations of a non-unital non-associative algebra. -/
theorem inv_factorial_smul_pow_apply_mul_nonUnital (D : derivationLieAlgebra R A)
    (n : ℕ) (a b : A) :
    (n ! : ℚ)⁻¹ • ((D : Module.End R A) ^ n) (a * b) =
      ∑ ij ∈ antidiagonal n,
        ((ij.1 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.1) a) *
          ((ij.2 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.2) b) := by
  rw [TauCeti.derivationLieAlgebra.pow_apply_mul, smul_sum]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  subst n
  rw [rat_smul_mul_rat_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    Nat.inv_factorial_mul_choose _ _ _ rfl]

/-- **Pointwise exponential as a non-unital algebra endomorphism**: for a locally nilpotent
derivation $D$ of a non-unital non-associative $\mathbb{Q}$-algebra $A$, `locallyNilpotentExp D`
preserves multiplication and defines a non-unital $R$-algebra automorphism of $A$. -/
@[expose]
noncomputable def locallyNilpotentExpHom (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) : A →ₙₐ[R] A where
  toFun := Module.End.locallyNilpotentExp (D : Module.End R A) hD
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' a b := by
    obtain ⟨m, hm⟩ := hD a
    obtain ⟨n, hn⟩ := hD b
    have hm' := Module.End.pow_map_zero_of_le (le_max_left m n) hm
    have hn' := Module.End.pow_map_zero_of_le (le_max_right m n) hn
    set N := max m n
    have hab : ((D : Module.End R A) ^ (N + N)) (a * b) = 0 := by
      rw [pow_apply_mul_eq_sum_range]
      refine sum_eq_zero fun i _ ↦ ?_
      rcases le_or_gt N i with h | h
      · rw [Module.End.pow_map_zero_of_le h hm', zero_mul, smul_zero]
      · rw [Module.End.pow_map_zero_of_le (by omega) hn', mul_zero, smul_zero]
    change Module.End.locallyNilpotentExp (D : Module.End R A) hD (a * b) =
      Module.End.locallyNilpotentExp (D : Module.End R A) hD a *
        Module.End.locallyNilpotentExp (D : Module.End R A) hD b
    rw [Module.End.locallyNilpotentExp_apply_eq_sum _ hD hab,
      Module.End.locallyNilpotentExp_apply_eq_sum _ hD hm',
      Module.End.locallyNilpotentExp_apply_eq_sum _ hD hn',
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, inv_factorial_smul_pow_apply_mul_nonUnital]
    rw [TauCeti.sum_range_add_antidiagonal_of_support N N
      (fun ij ↦ ((ij.1 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.1) a) *
        ((ij.2 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.2) b))
      fun i j hij ↦ by
        rcases hij with h | h
        · rw [Module.End.pow_map_zero_of_le h hm', smul_zero, zero_mul]
        · rw [Module.End.pow_map_zero_of_le h hn', smul_zero, mul_zero]]

/-- Underlying linear endomorphism of `locallyNilpotentExpHom D hD`. -/
@[simp]
theorem locallyNilpotentExpHom_toLinearMap (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    NonUnitalAlgHom.toLinearMap (locallyNilpotentExpHom D hD) =
      (Module.End.locallyNilpotentExp (D : Module.End R A) hD : Module.End R A) :=
  rfl

/-- Applying `locallyNilpotentExpHom D hD` agrees with `Module.End.locallyNilpotentExp`. -/
@[simp]
theorem locallyNilpotentExpHom_apply (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) (a : A) :
    locallyNilpotentExpHom D hD a = Module.End.locallyNilpotentExp (D : Module.End R A) hD a :=
  rfl

omit [Module ℚ A] in
private lemma coe_neg_derivationLieAlgebra (D : derivationLieAlgebra R A) :
    ((-D : derivationLieAlgebra R A) : Module.End R A) = -(D : Module.End R A) := by
  ext x; rfl

omit [Module ℚ A] in
/-- Negation preserves local nilpotency in `TauCeti.derivationLieAlgebra`. -/
theorem isLocallyNilpotent_neg {D : derivationLieAlgebra R A}
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    Module.End.IsLocallyNilpotent ((-D : derivationLieAlgebra R A) : Module.End R A) := by
  rw [coe_neg_derivationLieAlgebra]
  exact hD.neg

private lemma locallyNilpotentExp_neg_apply (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) (a : A) :
    Module.End.locallyNilpotentExp ((-D : derivationLieAlgebra R A) : Module.End R A)
        (isLocallyNilpotent_neg hD) a =
      (Module.End.locallyNilpotentExp (D : Module.End R A) hD).symm a := by
  obtain ⟨k, hk⟩ := hD a
  have hk' : (((-D : derivationLieAlgebra R A) : Module.End R A) ^ k) a = 0 := by
    rw [coe_neg_derivationLieAlgebra, Module.End.neg_pow_apply_eq_zero_iff]
    exact hk
  rw [Module.End.locallyNilpotentExp_apply_eq_sum _ (isLocallyNilpotent_neg hD) hk',
    Module.End.locallyNilpotentExp_symm_apply_eq_sum _ hD hk]
  simp only [coe_neg_derivationLieAlgebra]

/-- `locallyNilpotentExpHom (-D)` is the right inverse of `locallyNilpotentExpHom D`. -/
theorem locallyNilpotentExpHom_comp_neg (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    (locallyNilpotentExpHom D hD).comp
        (locallyNilpotentExpHom (-D) (isLocallyNilpotent_neg hD)) =
      _root_.NonUnitalAlgHom.id R A := by
  ext a
  simp only [_root_.NonUnitalAlgHom.comp_apply, locallyNilpotentExpHom_apply,
    _root_.NonUnitalAlgHom.coe_id, id_eq]
  rw [locallyNilpotentExp_neg_apply D hD, LinearEquiv.apply_symm_apply]

/-- `locallyNilpotentExpHom (-D)` is the left inverse of `locallyNilpotentExpHom D`. -/
theorem neg_comp_locallyNilpotentExpHom (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    (locallyNilpotentExpHom (-D) (isLocallyNilpotent_neg hD)).comp
        (locallyNilpotentExpHom D hD) =
      _root_.NonUnitalAlgHom.id R A := by
  ext a
  simp only [_root_.NonUnitalAlgHom.comp_apply, locallyNilpotentExpHom_apply,
    _root_.NonUnitalAlgHom.coe_id, id_eq]
  rw [locallyNilpotentExp_neg_apply D hD, LinearEquiv.symm_apply_apply]

/-- **Van den Essen forward map** $\Xi(D) = \mathrm{id}_A - \exp_{\mathrm{loc}}(D)$ sending a
locally nilpotent $R$-derivation of $A$ to a bundled $R$-linear $\mathscr{E}$-derivation of $A$. -/
@[expose]
noncomputable def toLocallyNilpotentEDerivation (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) : EDerivation R A :=
  EDerivation.ofNonUnitalAlgHom (locallyNilpotentExpHom D hD)

/-- Definitional characterization of `toLocallyNilpotentEDerivation`. -/
theorem toLocallyNilpotentEDerivation_def (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    toLocallyNilpotentEDerivation D hD =
      EDerivation.ofNonUnitalAlgHom (locallyNilpotentExpHom D hD) :=
  rfl

/-- Underlying linear endomorphism of `toLocallyNilpotentEDerivation D hD` is
`1 - exp_loc D`. -/
@[simp]
theorem toLocallyNilpotentEDerivation_toLinearMap (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    (toLocallyNilpotentEDerivation D hD : Module.End R A) =
      1 - (Module.End.locallyNilpotentExp (D : Module.End R A) hD : Module.End R A) :=
  rfl

/-- Pointwise evaluation of `toLocallyNilpotentEDerivation D hD`. -/
@[simp]
theorem toLocallyNilpotentEDerivation_apply (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) (a : A) :
    toLocallyNilpotentEDerivation D hD a =
      a - Module.End.locallyNilpotentExp (D : Module.End R A) hD a :=
  rfl

/-- The $\mathscr{E}$-derivation $\Xi(D) = \mathrm{id}_A - \exp_{\mathrm{loc}}(D)$ associated to
a locally nilpotent derivation $D$ is locally nilpotent. -/
theorem isLocallyNilpotent_toLocallyNilpotentEDerivation (D : derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    Module.End.IsLocallyNilpotent (toLocallyNilpotentEDerivation D hD : Module.End R A) := by
  intro x
  obtain ⟨k, hk⟩ := Module.End.isLocallyUnipotent_locallyNilpotentExp (D : Module.End R A) hD x
  refine ⟨k, ?_⟩
  rw [toLocallyNilpotentEDerivation_toLinearMap]
  have hneg : (1 - (Module.End.locallyNilpotentExp (D : Module.End R A) hD : Module.End R A)) =
      -((Module.End.locallyNilpotentExp (D : Module.End R A) hD : Module.End R A) - 1) := by
    ext y; simp [sub_eq_add_neg, add_comm]
  rw [hneg, Module.End.neg_pow_apply_eq_zero_iff]
  exact hk

end LocallyNilpotentExp

end DerivationLieAlgebra

namespace EDerivation

section LocallyNilpotentLog

private lemma neg_binom_one_sub_sum {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module ℚ M] (f : Module.End R M) {y : M} {N : ℕ} (hN : (f ^ N) y = 0) :
    ∀ i : ℕ, ((1 - f) ^ (i + 1))
      (∑ k ∈ range N, ((k + i).choose i : ℚ) • (f ^ k) y) = y := by
  have hstep : ∀ (a : ℕ → ℚ),
      (1 - f) (∑ k ∈ range N, a k • (f ^ k) y) =
        a 0 • y + ∑ k ∈ range N, (a (k + 1) - a k) • (f ^ (k + 1)) y := by
    intro a
    rw [_root_.LinearMap.sub_apply, _root_.one_apply_eq_self]
    have hsplit : ∑ k ∈ range N, a k • (f ^ k) y =
        a 0 • y + ∑ k ∈ range N, a (k + 1) • (f ^ (k + 1)) y := by
      have hzero : ∑ k ∈ range (N + 1), a k • (f ^ k) y = ∑ k ∈ range N, a k • (f ^ k) y := by
        rw [Finset.sum_range_succ, hN, smul_zero, add_zero]
      rw [← hzero, Finset.sum_range_succ']
      simp only [pow_zero, _root_.one_apply_eq_self, add_comm]
    have hfsum : f (∑ k ∈ range N, a k • (f ^ k) y) =
        ∑ k ∈ range N, a k • (f ^ (k + 1)) y := by
      rw [map_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [map_rat_smul, ← _root_.mul_apply_eq_comp, ← pow_succ']
    rw [hfsum, hsplit, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sub_smul]
  intro i
  induction i with
  | zero =>
    rw [zero_add, pow_one]
    have h := hstep (fun _ ↦ (1 : ℚ))
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, sub_self, zero_smul, sum_const_zero,
      add_zero] at h ⊢
    exact h
  | succ i ih =>
    have h1 : (1 - f) (∑ k ∈ range N, ((k + (i + 1)).choose (i + 1) : ℚ) • (f ^ k) y) =
        ∑ k ∈ range N, ((k + i).choose i : ℚ) • (f ^ k) y := by
      rw [hstep]
      have hsub : ∀ k : ℕ, (((k + 1 + (i + 1)).choose (i + 1) : ℚ) -
          ((k + (i + 1)).choose (i + 1) : ℚ)) = ((k + i + 1).choose i : ℚ) := by
        intro k
        have hc := Nat.choose_succ_succ' (k + i + 1) i
        have h1' : k + i + 1 + 1 = k + 1 + (i + 1) := by omega
        have h2' : k + i + 1 = k + (i + 1) := by omega
        rw [h1', h2'] at hc
        have hcq : ((k + 1 + (i + 1)).choose (i + 1) : ℚ) =
            ((k + i + 1).choose i : ℚ) + ((k + (i + 1)).choose (i + 1) : ℚ) := by
          exact_mod_cast hc
        linarith
      have hsum : (((0 + (i + 1)).choose (i + 1) : ℕ) : ℚ) • y +
          ∑ k ∈ range N, (((k + 1 + (i + 1)).choose (i + 1) : ℚ) -
            ((k + (i + 1)).choose (i + 1) : ℚ)) • (f ^ (k + 1)) y =
          ∑ k ∈ range N, ((k + i).choose i : ℚ) • (f ^ k) y := by
        have hsum0 : ∑ k ∈ range (N + 1), ((k + i).choose i : ℚ) • (f ^ k) y =
            ∑ k ∈ range N, ((k + i).choose i : ℚ) • (f ^ k) y := by
          rw [Finset.sum_range_succ, hN, smul_zero, add_zero]
        rw [← hsum0, Finset.sum_range_succ']
        simp only [zero_add, Nat.choose_self, Nat.cast_one, one_smul, pow_zero,
          _root_.one_apply_eq_self]
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun k _ ↦ ?_
        rw [hsub k, show k + 1 + i = k + i + 1 by omega]
      simpa only [Nat.cast_smul_eq_nsmul] using hsum
    rw [pow_succ, _root_.mul_apply_eq_comp, h1, ih]

private lemma inv_nat_mul_choose_eq_inv_succ_mul_choose (k i : ℕ) :
    ((k + (i + 1) : ℕ) : ℚ)⁻¹ * (((k + (i + 1)).choose (i + 1) : ℕ) : ℚ) =
      ((i + 1 : ℕ) : ℚ)⁻¹ * (((k + i).choose i : ℕ) : ℚ) := by
  have h1 : ((k + (i + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hc : (k + (i + 1)) * (k + i).choose i = (i + 1) * (k + (i + 1)).choose (i + 1) := by
    have := Nat.add_one_mul_choose_eq (k + i) i
    simpa [Nat.add_assoc, mul_comm (i + 1)] using this
  have hcq : ((k + (i + 1) : ℕ) : ℚ) * ((k + i).choose i : ℚ) =
      ((i + 1 : ℕ) : ℚ) * ((k + (i + 1)).choose (i + 1) : ℚ) := by
    exact_mod_cast hc
  field_simp
  linarith

private lemma sum_range_inv_mul_choose_pow_one_sub {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module ℚ M] (f : Module.End R M) {y : M} {N : ℕ} (hN : (f ^ N) y = 0)
    (i : ℕ) :
    ∑ k ∈ range N,
        (((k + (i + 1) : ℕ) : ℚ)⁻¹ * (((k + (i + 1)).choose (i + 1) : ℕ) : ℚ)) •
          (f ^ k) (((1 - f) ^ (i + 1)) y) =
      ((i + 1 : ℕ) : ℚ)⁻¹ • y := by
  have hcomm : Commute (1 - f) f := (Commute.one_left f).sub_left (Commute.refl f)
  have hpow : ∀ k : ℕ, (f ^ k) (((1 - f) ^ (i + 1)) y) = ((1 - f) ^ (i + 1)) ((f ^ k) y) :=
    fun k ↦ by
      rw [← _root_.mul_apply_eq_comp, (hcomm.pow_pow (i + 1) k).symm.eq, _root_.mul_apply_eq_comp]
  simp_rw [inv_nat_mul_choose_eq_inv_succ_mul_choose, hpow, ← smul_smul]
  rw [← Finset.smul_sum]
  have hpush : ∑ k ∈ range N, ((k + i).choose i : ℚ) • ((1 - f) ^ (i + 1)) ((f ^ k) y) =
      ((1 - f) ^ (i + 1)) (∑ k ∈ range N, ((k + i).choose i : ℚ) • (f ^ k) y) := by
    rw [map_sum]
    refine sum_congr rfl fun k _ ↦ (map_rat_smul ((1 - f) ^ (i + 1)) _ _).symm
  rw [hpush, neg_binom_one_sub_sum f hN i]

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [Module ℚ A]

omit [Module ℚ A] in
/-- If $\delta$ is locally nilpotent, then $\mathrm{id}_A - \delta$ is locally unipotent. -/
theorem isLocallyUnipotent_one_sub (δ : EDerivation R A)
    (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) :
    Module.End.IsLocallyUnipotent (1 - (δ : Module.End R A)) := by
  rw [Module.End.isLocallyUnipotent_def, sub_sub_cancel_left]
  exact hδ.neg

omit [Module ℚ A] in
private lemma pow_apply_mul_eq_zero_of_ederiv (δ : EDerivation R A) {a b : A} {M N : ℕ}
    (ha : ((δ : Module.End R A) ^ M) a = 0) (hb : ((δ : Module.End R A) ^ N) b = 0) :
    ((δ : Module.End R A) ^ (M + N)) (a * b) = 0 := by
  rw [δ.pow_apply_mul]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : M ≤ i
  · rw [Module.End.pow_map_zero_of_le hi ha, zero_mul, smul_zero]
  · have hj : N ≤ M + N - i := by omega
    have hcomm : Commute (1 - (δ : Module.End R A)) (δ : Module.End R A) :=
      (Commute.one_left _).sub_left (Commute.refl _)
    have hpow : ((δ : Module.End R A) ^ (M + N - i))
        (((1 - (δ : Module.End R A)) ^ i) b) = 0 := by
      rw [← _root_.mul_apply_eq_comp, (hcomm.pow_pow i (M + N - i)).symm.eq,
        _root_.mul_apply_eq_comp, Module.End.pow_map_zero_of_le hj hb, map_zero]
    rw [hpow, mul_zero, smul_zero]

/-- **Van den Essen inverse map** $\Lambda(\delta) = \log_{\mathrm{loc}}(\mathrm{id}_A - \delta)$
mapping a locally nilpotent $R$-linear $\mathscr{E}$-derivation $\delta$ of $A$ to a bundled
$R$-derivation of $A$. -/
@[expose]
noncomputable def toLocallyNilpotentDerivation (δ : EDerivation R A)
    (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) :
    TauCeti.derivationLieAlgebra R A :=
  ⟨Module.End.locallyNilpotentLog (1 - (δ : Module.End R A)) (isLocallyUnipotent_one_sub δ hδ),
    TauCeti.mem_derivationLieAlgebra.mpr fun a b ↦ by
      obtain ⟨M, ha⟩ := hδ a
      obtain ⟨N, hb⟩ := hδ b
      have ha' : ((δ : Module.End R A) ^ (M + 1)) a = 0 :=
        Module.End.pow_map_zero_of_le (Nat.le_succ M) ha
      have hb' : ((δ : Module.End R A) ^ (N + 1)) b = 0 :=
        Module.End.pow_map_zero_of_le (Nat.le_succ N) hb
      set M₁ := M + 1
      set N₁ := N + 1
      have hab : ((δ : Module.End R A) ^ (M₁ + N₁)) (a * b) = 0 :=
        pow_apply_mul_eq_zero_of_ederiv δ ha' hb'
      let logD := Module.End.locallyNilpotentLog (1 - (δ : Module.End R A))
        (isLocallyUnipotent_one_sub δ hδ)
      have hlog_a : logD a =
          -∑ i ∈ Finset.Ico 1 M₁, (i : ℚ)⁻¹ • ((δ : Module.End R A) ^ i) a :=
        Module.End.locallyNilpotentLog_one_sub_apply_eq_sum hδ ha'
      have hlog_b : logD b =
          -∑ k ∈ Finset.Ico 1 N₁, (k : ℚ)⁻¹ • ((δ : Module.End R A) ^ k) b :=
        Module.End.locallyNilpotentLog_one_sub_apply_eq_sum hδ hb'
      have hlog_ab : logD (a * b) =
          -∑ n ∈ Finset.Ico 1 (M₁ + N₁), (n : ℚ)⁻¹ • ((δ : Module.End R A) ^ n) (a * b) :=
        Module.End.locallyNilpotentLog_one_sub_apply_eq_sum hδ hab
      change logD (a * b) = logD a * b + a * logD b
      rw [hlog_ab]
      have hexp_term : ∀ n ∈ Finset.Ico 1 (M₁ + N₁),
          (n : ℚ)⁻¹ • ((δ : Module.End R A) ^ n) (a * b) =
            ∑ i ∈ range (M₁ + N₁),
              (if i ≤ n then
                ((n : ℚ)⁻¹ * (n.choose i : ℚ)) •
                  (((δ : Module.End R A) ^ i) a *
                    ((δ : Module.End R A) ^ (n - i)) (((1 - (δ : Module.End R A)) ^ i) b))
              else 0) := by
        intro n hn
        have hn_lt : n < M₁ + N₁ := (Finset.mem_Ico.mp hn).2
        rw [δ.pow_apply_mul, Finset.smul_sum]
        have hsub : range (n + 1) ⊆ range (M₁ + N₁) :=
          Finset.range_mono (Nat.succ_le_of_lt hn_lt)
        rw [← Finset.sum_subset hsub]
        · refine sum_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          split_ifs
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        · intro i _ hi'
          have hin : ¬ i ≤ n := fun h ↦ hi' (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          split_ifs
          rfl
      rw [Finset.sum_congr rfl hexp_term, Finset.sum_comm]
      have hsplit_i : range (M₁ + N₁) = insert 0 (Finset.Ico 1 (M₁ + N₁)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hsplit_i, Finset.sum_insert (by simp)]
      have hi0 :
          (∑ n ∈ Finset.Ico 1 (M₁ + N₁),
            if 0 ≤ n then
              ((n : ℚ)⁻¹ * (n.choose 0 : ℚ)) •
                (((δ : Module.End R A) ^ 0) a *
                  ((δ : Module.End R A) ^ (n - 0))
                    (((1 - (δ : Module.End R A) : Module.End R A) ^ 0) b))
            else 0) = - (a * logD b) := by
        rw [hlog_b, mul_neg, neg_neg]
        have hcongr :
            (∑ n ∈ Finset.Ico 1 (M₁ + N₁),
              if 0 ≤ n then
                ((n : ℚ)⁻¹ * (n.choose 0 : ℚ)) •
                  (((δ : Module.End R A) ^ 0) a *
                    ((δ : Module.End R A) ^ (n - 0))
                      (((1 - (δ : Module.End R A) : Module.End R A) ^ 0) b))
              else 0) =
              ∑ n ∈ Finset.Ico 1 (M₁ + N₁),
                a * ((n : ℚ)⁻¹ • ((δ : Module.End R A) ^ n) b) := by
          refine sum_congr rfl fun n _ ↦ ?_
          simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, mul_one,
            pow_zero, _root_.one_apply_eq_self, Nat.sub_zero, mul_rat_smul]
        rw [hcongr, ← Finset.mul_sum]
        congr 1
        refine (Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) ?_).symm
        intro n hn hn'
        simp only [Finset.mem_Ico, not_and, not_lt] at hn hn'
        have hnN : N₁ ≤ n := hn' hn.1
        rw [Module.End.pow_map_zero_of_le hnN hb', smul_zero]
      have hpos :
          (∑ i ∈ Finset.Ico 1 (M₁ + N₁),
            ∑ n ∈ Finset.Ico 1 (M₁ + N₁),
              if i ≤ n then
                ((n : ℚ)⁻¹ * (n.choose i : ℚ)) •
                  (((δ : Module.End R A) ^ i) a *
                    ((δ : Module.End R A) ^ (n - i)) (((1 - (δ : Module.End R A)) ^ i) b))
              else 0) = - (logD a * b) := by
        rw [hlog_a, neg_mul, neg_neg]
        have hM_sub : Finset.Ico 1 M₁ ⊆ Finset.Ico 1 (M₁ + N₁) :=
          Finset.Ico_subset_Ico_right (by omega)
        rw [← Finset.sum_subset hM_sub]
        · rw [Finset.sum_mul]
          refine sum_congr rfl fun i hi ↦ ?_
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 :=
            ⟨i - 1, (Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1).symm⟩
          have hhi_lt : i' + 1 < M₁ := (Finset.mem_Ico.mp hi).2
          have hcomm : Commute (1 - (δ : Module.End R A)) (δ : Module.End R A) :=
            (Commute.one_left _).sub_left (Commute.refl _)
          have hinner_eq :
              (∑ n ∈ Finset.Ico 1 (M₁ + N₁),
                if i' + 1 ≤ n then
                  ((n : ℚ)⁻¹ * (n.choose (i' + 1) : ℚ)) •
                    (((δ : Module.End R A) ^ (i' + 1)) a *
                      ((δ : Module.End R A) ^ (n - (i' + 1)))
                        (((1 - (δ : Module.End R A)) ^ (i' + 1)) b))
                else 0) =
                ((δ : Module.End R A) ^ (i' + 1)) a *
                  ∑ k ∈ range N₁,
                    (((k + (i' + 1) : ℕ) : ℚ)⁻¹ * (((k + (i' + 1)).choose (i' + 1) : ℕ) : ℚ)) •
                      ((δ : Module.End R A) ^ k) (((1 - (δ : Module.End R A)) ^ (i' + 1)) b) := by
            have hIco : Finset.Ico (i' + 1) (i' + 1 + N₁) ⊆ Finset.Ico 1 (M₁ + N₁) := by
              intro n hn
              simp only [Finset.mem_Ico] at hn ⊢
              omega
            rw [← Finset.sum_subset hIco]
            · rw [Finset.mul_sum]
              have hshift :
                  ∑ k ∈ range N₁,
                    ((δ : Module.End R A) ^ (i' + 1)) a *
                      ((((k + (i' + 1) : ℕ) : ℚ)⁻¹ *
                        (((k + (i' + 1)).choose (i' + 1) : ℕ) : ℚ)) •
                          ((δ : Module.End R A) ^ k) (((1 - (δ : Module.End R A)) ^ (i' + 1)) b)) =
                    ∑ n ∈ Finset.Ico (i' + 1) (i' + 1 + N₁),
                      if i' + 1 ≤ n then
                        ((n : ℚ)⁻¹ * (n.choose (i' + 1) : ℚ)) •
                          (((δ : Module.End R A) ^ (i' + 1)) a *
                            ((δ : Module.End R A) ^ (n - (i' + 1)))
                              (((1 - (δ : Module.End R A)) ^ (i' + 1)) b))
                      else 0 := by
                refine Finset.sum_bij'
                  (fun k _ ↦ k + (i' + 1))
                  (fun n _ ↦ n - (i' + 1))
                  (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega)
                  (fun n hn ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hn ⊢; omega)
                  (fun k _ ↦ by omega)
                  (fun n hn ↦ by simp only [Finset.mem_Ico] at hn; omega)
                  (fun k _ ↦ by
                    have hle : i' + 1 ≤ k + (i' + 1) := by omega
                    split_ifs
                    rw [Nat.add_sub_cancel, mul_rat_smul])
              exact hshift.symm
            · intro n hn hn'
              simp only [Finset.mem_Ico] at hn hn'
              by_cases hin : i' + 1 ≤ n
              · have hk : N₁ ≤ n - (i' + 1) := by omega
                have hzero : ((δ : Module.End R A) ^ (n - (i' + 1)))
                    (((1 - (δ : Module.End R A)) ^ (i' + 1)) b) = 0 := by
                  rw [← _root_.mul_apply_eq_comp,
                    (hcomm.pow_pow (i' + 1) (n - (i' + 1))).symm.eq,
                    _root_.mul_apply_eq_comp, Module.End.pow_map_zero_of_le hk hb', map_zero]
                split_ifs
                rw [hzero, mul_zero, smul_zero]
              · split_ifs
                rfl
          rw [hinner_eq, sum_range_inv_mul_choose_pow_one_sub (δ : Module.End R A) hb' i',
            mul_rat_smul, rat_smul_mul]
        · intro i hi hi'
          simp only [Finset.mem_Ico, not_and, not_lt] at hi hi'
          have hiM : M₁ ≤ i := hi' hi.1
          refine sum_eq_zero fun n _ ↦ ?_
          split_ifs
          · rw [Module.End.pow_map_zero_of_le hiM ha', zero_mul, smul_zero]
          · rfl
      rw [hi0, hpos, neg_add, neg_neg, neg_neg, add_comm]⟩

/-- Underlying linear endomorphism of `PaperLib.EDerivation.toLocallyNilpotentDerivation δ hδ` is
`Module.End.locallyNilpotentLog (1 - δ) _`. -/
@[simp]
theorem toLocallyNilpotentDerivation_toLinearMap (δ : EDerivation R A)
    (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) :
    ((toLocallyNilpotentDerivation δ hδ : TauCeti.derivationLieAlgebra R A) : Module.End R A) =
      Module.End.locallyNilpotentLog (1 - (δ : Module.End R A))
        (isLocallyUnipotent_one_sub δ hδ) :=
  rfl

/-- Pointwise evaluation of `PaperLib.EDerivation.toLocallyNilpotentDerivation δ hδ`. -/
theorem toLocallyNilpotentDerivation_apply (δ : EDerivation R A)
    (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) (a : A) :
    ((toLocallyNilpotentDerivation δ hδ : TauCeti.derivationLieAlgebra R A) : Module.End R A)
        a =
      Module.End.locallyNilpotentLog (1 - (δ : Module.End R A))
        (isLocallyUnipotent_one_sub δ hδ) a :=
  rfl

/-- The derivation $\Lambda(\delta) = \log_{\mathrm{loc}}(\mathrm{id}_A - \delta)$ associated to
a locally nilpotent $\mathscr{E}$-derivation $\delta$ is locally nilpotent. -/
theorem isLocallyNilpotent_toLocallyNilpotentDerivation (δ : EDerivation R A)
    (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) :
    Module.End.IsLocallyNilpotent
      ((toLocallyNilpotentDerivation δ hδ : TauCeti.derivationLieAlgebra R A) :
        Module.End R A) := by
  rw [toLocallyNilpotentDerivation_toLinearMap]
  exact Module.End.isLocallyNilpotent_locallyNilpotentLog _ (isLocallyUnipotent_one_sub δ hδ)

variable (R A) in
/-- **Van den Essen's one-to-one correspondence** between locally nilpotent $R$-derivations of $A$
and locally nilpotent $R$-linear $\mathscr{E}$-derivations of $A$, given by
$\Xi(D) = \mathrm{id}_A - \exp_{\mathrm{loc}}(D)$ and
$\Lambda(\delta) = \log_{\mathrm{loc}}(\mathrm{id}_A - \delta)$. -/
@[expose]
noncomputable def locallyNilpotentDerivEquiv :
    {D : TauCeti.derivationLieAlgebra R A //
        Module.End.IsLocallyNilpotent (D : Module.End R A)} ≃
      {δ : EDerivation R A // Module.End.IsLocallyNilpotent (δ : Module.End R A)} where
  toFun D := ⟨DerivationLieAlgebra.toLocallyNilpotentEDerivation D.1 D.2,
    DerivationLieAlgebra.isLocallyNilpotent_toLocallyNilpotentEDerivation D.1 D.2⟩
  invFun δ := ⟨δ.1.toLocallyNilpotentDerivation δ.2,
    δ.1.isLocallyNilpotent_toLocallyNilpotentDerivation δ.2⟩
  left_inv D := by
    apply Subtype.ext
    apply TauCeti.derivationLieAlgebra.ext
    intro a
    change Module.End.locallyNilpotentLog
        (1 - (DerivationLieAlgebra.toLocallyNilpotentEDerivation D.1 D.2 :
          Module.End R A))
        (isLocallyUnipotent_one_sub _
          (DerivationLieAlgebra.isLocallyNilpotent_toLocallyNilpotentEDerivation D.1 D.2))
        a =
      (D.1 : Module.End R A) a
    have hsub :
        1 - (DerivationLieAlgebra.toLocallyNilpotentEDerivation D.1 D.2 :
          Module.End R A) =
          (Module.End.locallyNilpotentExp (D.1 : Module.End R A) D.2 : Module.End R A) := by
      ext x
      simp [DerivationLieAlgebra.toLocallyNilpotentEDerivation_toLinearMap]
    have hu :
        Module.End.IsLocallyUnipotent
          (Module.End.locallyNilpotentExp (D.1 : Module.End R A) D.2 : Module.End R A) :=
      Module.End.isLocallyUnipotent_locallyNilpotentExp (D.1 : Module.End R A) D.2
    obtain ⟨kx, hkx⟩ := hu a
    have hkx' :
        (((1 - (DerivationLieAlgebra.toLocallyNilpotentEDerivation D.1 D.2 :
          Module.End R A)) - 1) ^ kx) a = 0 := by
      rwa [hsub]
    rw [Module.End.locallyNilpotentLog_apply_eq_sum _ _ hkx']
    have hsum_eq :
        ∑ i ∈ Finset.range kx, ((-1 : ℚ) ^ (i + 1) / i) •
          (((1 - (DerivationLieAlgebra.toLocallyNilpotentEDerivation D.1 D.2 :
            Module.End R A)) - 1) ^ i) a =
        ∑ i ∈ Finset.range kx, ((-1 : ℚ) ^ (i + 1) / i) •
          (((Module.End.locallyNilpotentExp (D.1 : Module.End R A) D.2 :
            Module.End R A) - 1) ^ i) a := by
      simp only [hsub]
    rw [hsum_eq, ← Module.End.locallyNilpotentLog_apply_eq_sum _ hu hkx,
      _root_.LinearMap.congr_fun (Module.End.locallyNilpotentLog_locallyNilpotentExp
        (D.1 : Module.End R A) D.2) a]
  right_inv δ := by
    apply Subtype.ext
    ext a
    change a - Module.End.locallyNilpotentExp
        ((δ.1.toLocallyNilpotentDerivation δ.2 : TauCeti.derivationLieAlgebra R A) :
          Module.End R A)
        (δ.1.isLocallyNilpotent_toLocallyNilpotentDerivation δ.2) a = δ.1 a
    have hlog :
        ((δ.1.toLocallyNilpotentDerivation δ.2 : TauCeti.derivationLieAlgebra R A) :
          Module.End R A) =
          Module.End.locallyNilpotentLog (1 - (δ.1 : Module.End R A))
            (isLocallyUnipotent_one_sub δ.1 δ.2) :=
      toLocallyNilpotentDerivation_toLinearMap δ.1 δ.2
    obtain ⟨k, hk⟩ := δ.1.isLocallyNilpotent_toLocallyNilpotentDerivation δ.2 a
    have hk' :
        ((Module.End.locallyNilpotentLog (1 - (δ.1 : Module.End R A))
          (isLocallyUnipotent_one_sub δ.1 δ.2)) ^ k) a = 0 := by
      rwa [← hlog]
    rw [Module.End.locallyNilpotentExp_apply_eq_sum _
        (δ.1.isLocallyNilpotent_toLocallyNilpotentDerivation δ.2) hk]
    have hsum_eq :
        ∑ i ∈ Finset.range k, (i.factorial : ℚ)⁻¹ •
          (((δ.1.toLocallyNilpotentDerivation δ.2 : TauCeti.derivationLieAlgebra R A) :
            Module.End R A) ^ i) a =
        ∑ i ∈ Finset.range k, (i.factorial : ℚ)⁻¹ •
          ((Module.End.locallyNilpotentLog (1 - (δ.1 : Module.End R A))
            (isLocallyUnipotent_one_sub δ.1 δ.2)) ^ i) a := by
      simp only [hlog]
    have hExp :
        Module.End.locallyNilpotentExp
          (Module.End.locallyNilpotentLog (1 - (δ.1 : Module.End R A))
            (isLocallyUnipotent_one_sub δ.1 δ.2))
          (Module.End.isLocallyNilpotent_locallyNilpotentLog _
            (isLocallyUnipotent_one_sub δ.1 δ.2)) a =
          (1 - (δ.1 : Module.End R A)) a :=
      _root_.LinearMap.congr_fun (Module.End.locallyNilpotentExp_locallyNilpotentLog
        (1 - (δ.1 : Module.End R A)) (isLocallyUnipotent_one_sub δ.1 δ.2)) a
    rw [hsum_eq,
      ← Module.End.locallyNilpotentExp_apply_eq_sum _
        (Module.End.isLocallyNilpotent_locallyNilpotentLog _ (isLocallyUnipotent_one_sub δ.1 δ.2))
        hk',
      hExp]
    simp

/-- Applying `PaperLib.EDerivation.locallyNilpotentDerivEquiv` yields
`DerivationLieAlgebra.toLocallyNilpotentEDerivation`. -/
@[simp]
theorem locallyNilpotentDerivEquiv_apply
    (D : {D : TauCeti.derivationLieAlgebra R A //
      Module.End.IsLocallyNilpotent (D : Module.End R A)}) :
    (locallyNilpotentDerivEquiv R A D).1 =
      DerivationLieAlgebra.toLocallyNilpotentEDerivation D.1 D.2 :=
  rfl

/-- Applying the inverse of `PaperLib.EDerivation.locallyNilpotentDerivEquiv` yields
`toLocallyNilpotentDerivation`. -/
@[simp]
theorem locallyNilpotentDerivEquiv_symm_apply
    (δ : {δ : EDerivation R A // Module.End.IsLocallyNilpotent (δ : Module.End R A)}) :
    ((locallyNilpotentDerivEquiv R A).symm δ).1 = δ.1.toLocallyNilpotentDerivation δ.2 :=
  rfl

/-- Kernel preservation under $\Xi$: $\ker(\Xi(D)) = \ker(D)$. -/
theorem ker_toLocallyNilpotentEDerivation (D : TauCeti.derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    _root_.LinearMap.ker (DerivationLieAlgebra.toLocallyNilpotentEDerivation D hD :
        Module.End R A) =
      _root_.LinearMap.ker (D : Module.End R A) := by
  ext x
  have h1 := Module.End.ker_pow_locallyNilpotentExp_sub_one (D : Module.End R A) hD 1
  simp only [pow_one] at h1
  rw [← h1, DerivationLieAlgebra.toLocallyNilpotentEDerivation_toLinearMap]
  simp only [_root_.LinearMap.mem_ker, _root_.LinearMap.sub_apply, _root_.one_apply_eq_self]
  rw [← neg_sub x, neg_eq_zero]

/-- Range preservation under $\Xi$: $\mathrm{im}(\Xi(D)) = \mathrm{im}(D)$. -/
theorem range_toLocallyNilpotentEDerivation (D : TauCeti.derivationLieAlgebra R A)
    (hD : Module.End.IsLocallyNilpotent (D : Module.End R A)) :
    _root_.LinearMap.range (DerivationLieAlgebra.toLocallyNilpotentEDerivation D hD :
        Module.End R A) =
      _root_.LinearMap.range (D : Module.End R A) := by
  rw [DerivationLieAlgebra.toLocallyNilpotentEDerivation_toLinearMap]
  exact Module.End.range_one_sub_locallyNilpotentExp (D : Module.End R A) hD

/-- Kernel preservation under $\Lambda$: $\ker(\Lambda(\delta)) = \ker(\delta)$. -/
theorem ker_toLocallyNilpotentDerivation (δ : EDerivation R A)
    (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) :
    _root_.LinearMap.ker
        ((δ.toLocallyNilpotentDerivation hδ : TauCeti.derivationLieAlgebra R A) : Module.End R A) =
      _root_.LinearMap.ker (δ : Module.End R A) := by
  have h1 := Module.End.ker_pow_locallyNilpotentLog (1 - (δ : Module.End R A))
    (isLocallyUnipotent_one_sub δ hδ) 1
  simp only [pow_one, sub_sub_cancel_left] at h1
  ext x
  rw [toLocallyNilpotentDerivation_toLinearMap, h1]
  simp only [_root_.LinearMap.mem_ker, _root_.LinearMap.neg_apply, neg_eq_zero]

/-- Range preservation under $\Lambda$: $\mathrm{im}(\Lambda(\delta)) = \mathrm{im}(\delta)$. -/
theorem range_toLocallyNilpotentDerivation (δ : EDerivation R A)
    (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) :
    _root_.LinearMap.range
        ((δ.toLocallyNilpotentDerivation hδ : TauCeti.derivationLieAlgebra R A) : Module.End R A) =
      _root_.LinearMap.range (δ : Module.End R A) := by
  rw [toLocallyNilpotentDerivation_toLinearMap,
    Module.End.range_locallyNilpotentLog _ (isLocallyUnipotent_one_sub δ hδ)]
  ext y
  simp only [_root_.LinearMap.mem_range, sub_sub_cancel_left, _root_.LinearMap.neg_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa only [map_neg] using hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨-x, by simpa only [map_neg, neg_neg] using hx⟩⟩

/-- Every locally nilpotent $\mathscr{E}$-derivation of a $\mathbb{Q}$-algebra kills every
central idempotent of $A$. -/
theorem apply_eq_zero_of_isIdempotentElem_of_mem_center_of_isLocallyNilpotent
    (δ : EDerivation R A) (hδ : Module.End.IsLocallyNilpotent (δ : Module.End R A)) {e : A}
    (he : IsIdempotentElem e) (hcent : e ∈ Set.center A) :
    δ e = 0 := by
  have hker := ker_toLocallyNilpotentDerivation δ hδ
  have hD0 : ((δ.toLocallyNilpotentDerivation hδ : TauCeti.derivationLieAlgebra R A) :
      Module.End R A) e = 0 :=
    DerivationLieAlgebra.apply_eq_zero_of_isIdempotentElem_of_mem_center _ he hcent
  have hemem : e ∈ _root_.LinearMap.ker (δ : Module.End R A) :=
    hker ▸ _root_.LinearMap.mem_ker.mpr hD0
  exact _root_.LinearMap.mem_ker.mp hemem

end LocallyNilpotentLog

end EDerivation

namespace Polynomial

open _root_.Polynomial

private lemma coe_derivationLieAlgebra_derivative' :
    ((TauCeti.derivationEquivDerivationLieAlgebra
        (derivative' : Derivation ℚ ℚ[X] ℚ[X]) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
        Module.End ℚ ℚ[X]) =
      (derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap := by
  apply _root_.LinearMap.ext
  intro q
  exact TauCeti.derivationEquivDerivationLieAlgebra_apply
    (derivative' : Derivation ℚ ℚ[X] ℚ[X]) q

/-- The canonical Lie-algebra derivation `derivative'` on $\mathbb{Q}[X]$ is locally
nilpotent. -/
theorem isLocallyNilpotent_lie_derivative' :
    Module.End.IsLocallyNilpotent
      ((TauCeti.derivationEquivDerivationLieAlgebra
          (derivative' : Derivation ℚ ℚ[X] ℚ[X]) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
        Module.End ℚ ℚ[X]) := by
  rw [coe_derivationLieAlgebra_derivative']
  exact isLocallyNilpotent_derivative' (R := ℚ)

private lemma coe_neg_derivationLieAlgebra_derivative' :
    ((-(TauCeti.derivationEquivDerivationLieAlgebra
        (derivative' : Derivation ℚ ℚ[X] ℚ[X])) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
        Module.End ℚ ℚ[X]) =
      -(derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap := by
  rw [DerivationLieAlgebra.coe_neg_derivationLieAlgebra, coe_derivationLieAlgebra_derivative']

/-- The negation of the canonical Lie-algebra derivation `derivative'` on $\mathbb{Q}[X]$ is
locally nilpotent. -/
theorem isLocallyNilpotent_neg_lie_derivative' :
    Module.End.IsLocallyNilpotent
      ((-(TauCeti.derivationEquivDerivationLieAlgebra
          (derivative' : Derivation ℚ ℚ[X] ℚ[X])) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
        Module.End ℚ ℚ[X]) := by
  rw [coe_neg_derivationLieAlgebra_derivative']
  exact (isLocallyNilpotent_derivative' (R := ℚ)).neg

/-- On $\mathbb{Q}[X]$, van den Essen's map $\Xi(\frac{\mathrm{d}}{\mathrm{d}X})$ is the forward
difference operator $p(X) \mapsto p(X) - p(X + 1)$. -/
theorem toLocallyNilpotentEDerivation_derivative' (p : ℚ[X]) :
    DerivationLieAlgebra.toLocallyNilpotentEDerivation
        (TauCeti.derivationEquivDerivationLieAlgebra
          (derivative' : Derivation ℚ ℚ[X] ℚ[X]))
        isLocallyNilpotent_lie_derivative' p =
      p - p.comp (X + 1) := by
  rw [DerivationLieAlgebra.toLocallyNilpotentEDerivation_apply]
  have h1 := locallyNilpotentExp_derivative'_apply p
  obtain ⟨k, hk⟩ := isLocallyNilpotent_derivative' (R := ℚ) p
  have hk' : (((TauCeti.derivationEquivDerivationLieAlgebra
      (derivative' : Derivation ℚ ℚ[X] ℚ[X]) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
      Module.End ℚ ℚ[X]) ^ k) p = 0 := by
    rwa [coe_derivationLieAlgebra_derivative']
  rw [Module.End.locallyNilpotentExp_apply_eq_sum _ isLocallyNilpotent_lie_derivative' hk', ← h1,
    Module.End.locallyNilpotentExp_apply_eq_sum _ (isLocallyNilpotent_derivative' (R := ℚ)) hk]
  simp only [coe_derivationLieAlgebra_derivative']

/-- On $\mathbb{Q}[X]$, van den Essen's map $\Xi(-\frac{\mathrm{d}}{\mathrm{d}X})$ equals
`PaperLib.Polynomial.backwardDiffEDerivation`, sending $p(X) \mapsto p(X) - p(X - 1)$. -/
theorem toLocallyNilpotentEDerivation_neg_derivative' :
    DerivationLieAlgebra.toLocallyNilpotentEDerivation
        (-(TauCeti.derivationEquivDerivationLieAlgebra
          (derivative' : Derivation ℚ ℚ[X] ℚ[X])))
        isLocallyNilpotent_neg_lie_derivative' =
      backwardDiffEDerivation := by
  ext p
  rw [DerivationLieAlgebra.toLocallyNilpotentEDerivation_apply,
    backwardDiffEDerivation_apply, ← comp_eq_aeval]
  congr 1
  let D : Derivation ℚ ℚ[X] ℚ[X] := (-1 : ℚ) • derivative'
  have hD : ∀ q : ℚ[X], ∃ n, D^[n] q = 0 := exists_iterate_smul_derivative'_apply_eq_zero (-1)
  have h1 := Derivation.taylorExp_apply_eq_locallyNilpotentExp D hD p
  have h2 := AlgHom.congr_fun (taylorExp_smul_derivative' (R := ℚ) (-1)) p
  have h3 : D.toLinearMap =
      ((-(TauCeti.derivationEquivDerivationLieAlgebra
        (derivative' : Derivation ℚ ℚ[X] ℚ[X])) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
        Module.End ℚ ℚ[X]) := by
    rw [coe_neg_derivationLieAlgebra_derivative']
    apply _root_.LinearMap.ext
    intro q
    simp [D]
  have hD_nil : Module.End.IsLocallyNilpotent D.toLinearMap := fun q ↦
    (hD q).imp fun _ hn ↦ by rwa [_root_.pow_apply_eq_iterate, Derivation.coeFn_coe]
  have h4 : Module.End.locallyNilpotentExp D.toLinearMap hD_nil p =
      Module.End.locallyNilpotentExp
        ((-(TauCeti.derivationEquivDerivationLieAlgebra
          (derivative' : Derivation ℚ ℚ[X] ℚ[X])) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
          Module.End ℚ ℚ[X])
        isLocallyNilpotent_neg_lie_derivative' p := by
    obtain ⟨k, hk⟩ := hD_nil p
    have hk' : (((-(TauCeti.derivationEquivDerivationLieAlgebra
        (derivative' : Derivation ℚ ℚ[X] ℚ[X])) : TauCeti.derivationLieAlgebra ℚ ℚ[X]) :
        Module.End ℚ ℚ[X]) ^ k) p = 0 := by rwa [← h3]
    rw [Module.End.locallyNilpotentExp_apply_eq_sum _ hD_nil hk,
      Module.End.locallyNilpotentExp_apply_eq_sum _ isLocallyNilpotent_neg_lie_derivative' hk']
    simp only [h3]
  rw [← h4, ← h1, h2, taylorAlgHom_apply, taylor_apply, map_neg, map_one, ← sub_eq_add_neg]

/-- On $\mathbb{Q}[X]$, the backward difference $\mathscr{E}$-derivation
$p(X) \mapsto p(X) - p(X - 1)$ is locally nilpotent. -/
theorem isLocallyNilpotent_backwardDiffEDerivation :
    Module.End.IsLocallyNilpotent (backwardDiffEDerivation : Module.End ℚ ℚ[X]) := by
  rw [← toLocallyNilpotentEDerivation_neg_derivative']
  exact DerivationLieAlgebra.isLocallyNilpotent_toLocallyNilpotentEDerivation _ _

end Polynomial

end PaperLib
