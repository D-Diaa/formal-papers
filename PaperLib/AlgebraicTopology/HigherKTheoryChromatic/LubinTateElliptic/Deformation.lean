/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.WittVector.Basic

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Lubin–Tate Deformation Coefficient Rings and Zhu's Height-2 Level-4 Elliptic Quartic

Under standard Lean axioms, algebraic foundations for Lubin–Tate deformation theory and height-$2$
elliptic
presentations:

1. **Lubin–Tate deformation coefficient rings $E_0, E_*$ and commutative algebra**:
   the complete local base $E_0 = W(k)\llbracket u_1, \dots, u_{h-1}\rrbracket$
   (`ChromaticHomotopy.lubinTatePowerBase`), deformation coordinates, augmentation and residue
   reduction $E_0 \to+* k$, $2$-periodic Laurent ring $E_* = E_0[u^{\pm 1}]$
   (`ChromaticHomotopy.lubinTateCoeffRing`), Morava $K(h)_*$ reduction, monic reduction to $X^d$,
   double-monomial quotient dimension $\dim_k(k[X]/(X^d, X^m)) = \min(d, m)$, and torsion-cokernel
   exponent bounds (`ChromaticHomotopy.HasTorsionCokernelOfExponent`).
2. **Zhu's height-$2$ level-$4$ elliptic quartic presentation**:
   the monic quartic $P_{\mathrm{Zhu}}(X) = X^4 - 6X^2 + (h_0 - 9)X - 3$ over any commutative
   ring $R$ (`ChromaticHomotopy.zhuEllipticQuarticPoly`), its rank-$4$ power basis, and the
   canonical $R$-algebra isomorphism $R[X]/(P_{\mathrm{Zhu}}(X), X) \simeq_R R/(3)$
   (`ChromaticHomotopy.zhuEllipticModRootAlgEquiv`).

## Main declarations

- `ChromaticHomotopy.lubinTatePowerBase`, `ChromaticHomotopy.lubinTateDeformationVar`,
  `ChromaticHomotopy.lubinTatePowerBaseAugmentation`, `ChromaticHomotopy.lubinTateResidueHom`,
  `ChromaticHomotopy.mulLeft_injective_lubinTateDeformationVar`,
  `ChromaticHomotopy.lubinTateCoeffRing`, `ChromaticHomotopy.lubinTatePowerBaseToCoeff`,
  `ChromaticHomotopy.lubinTateCoeffUnit`, `ChromaticHomotopy.lubinTateToMoravaKCoeffHom`.
- `ChromaticHomotopy.map_eq_X_pow_of_monic_coeff_zero`,
  `ChromaticHomotopy.finrank_quot_X_pow_pair`,
  `ChromaticHomotopy.HasTorsionCokernelOfExponent`,
  `ChromaticHomotopy.HasTorsionCokernelOfExponent.of_dvd`,
  `ChromaticHomotopy.HasTorsionCokernelOfExponent.comp`,
  `ChromaticHomotopy.hasTorsionCokernelOfExponent_natIterate`.
- `ChromaticHomotopy.zhuEllipticQuarticPoly`, `ChromaticHomotopy.monic_zhuEllipticQuarticPoly`,
  `ChromaticHomotopy.natDegree_zhuEllipticQuarticPoly`,
  `ChromaticHomotopy.eval_zero_zhuEllipticQuarticPoly`,
  `ChromaticHomotopy.zhuEllipticPowerBasis`,
  `ChromaticHomotopy.finrank_adjoinRoot_zhuEllipticQuarticPoly`,
  `ChromaticHomotopy.zhuEllipticModRootAlgEquiv`.
-/

@[expose] public section

namespace ChromaticHomotopy

/-! ### 1. Lubin–Tate deformation coefficient rings and commutative algebra -/

section LubinTateCoefficientRing

open Polynomial

/-- Complete local power-series base $E_0 = W(k)\llbracket u_1, \dots, u_{h-1}\rrbracket$ of
height-$h$ Lubin–Tate deformation theory over $k$ at prime $p$. -/
def lubinTatePowerBase (p h : ℕ) (k : Type*) : Type _ :=
  MvPowerSeries (Fin (h - 1)) (WittVector p k)

/-- Definitional unfolding of `lubinTatePowerBase p h k` as
`MvPowerSeries (Fin (h - 1)) (WittVector p k)`. -/
lemma lubinTatePowerBase_def (p h : ℕ) (k : Type*) :
    lubinTatePowerBase p h k = MvPowerSeries (Fin (h - 1)) (WittVector p k) := rfl

section BaseRing
variable (p h : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]

/-- Commutative ring structure on `lubinTatePowerBase p h k` inherited from `MvPowerSeries`. -/
noncomputable instance instCommRingLubinTatePowerBase : CommRing (lubinTatePowerBase p h k) :=
  inferInstanceAs (CommRing (MvPowerSeries (Fin (h - 1)) (WittVector p k)))

/-- Deformation coordinate $u_{i+1} \in W(k)\llbracket u_1, \dots, u_{h-1}\rrbracket$ indexed by
$i \in \mathrm{Fin}(h - 1)$. -/
noncomputable def lubinTateDeformationVar (i : Fin (h - 1)) : lubinTatePowerBase p h k :=
  MvPowerSeries.X i

/-- Definitional unfolding of `lubinTateDeformationVar p h k i` as `MvPowerSeries.X i`. -/
lemma lubinTateDeformationVar_def (i : Fin (h - 1)) :
    lubinTateDeformationVar p h k i =
      (MvPowerSeries.X i : MvPowerSeries (Fin (h - 1)) (WittVector p k)) := rfl

/-- Constant-coefficient projection $W(k)\llbracket u_1, \dots, u_{h-1}\rrbracket \to+* W(k)$
modding out $(u_1, \dots, u_{h-1})$. -/
noncomputable def lubinTatePowerBaseAugmentation :
    lubinTatePowerBase p h k →+* WittVector p k :=
  MvPowerSeries.constantCoeff

/-- Definitional unfolding of `lubinTatePowerBaseAugmentation p h k` as
`MvPowerSeries.constantCoeff`. -/
lemma lubinTatePowerBaseAugmentation_def :
    lubinTatePowerBaseAugmentation p h k = (MvPowerSeries.constantCoeff :
      MvPowerSeries (Fin (h - 1)) (WittVector p k) →+* WittVector p k) := rfl

/-- The augmentation `lubinTatePowerBaseAugmentation` kills every deformation coordinate
$u_{i+1}$. -/
@[simp, grind =]
lemma lubinTatePowerBaseAugmentation_deformationVar (i : Fin (h - 1)) :
    lubinTatePowerBaseAugmentation p h k (lubinTateDeformationVar p h k i) = 0 :=
  MvPowerSeries.constantCoeff_X i

/-- Canonical residue ring homomorphism
$E_0 = W(k)\llbracket u_1, \dots, u_{h-1}\rrbracket \to+* k$ quotienting by
$(p, u_1, \dots, u_{h-1})$ when $\mathrm{char}(k) = p$. -/
noncomputable def lubinTateResidueHom : lubinTatePowerBase p h k →+* k :=
  WittVector.constantCoeff.comp (lubinTatePowerBaseAugmentation p h k)

/-- Definitional unfolding of `lubinTateResidueHom p h k` as the composite of
`WittVector.constantCoeff` with `lubinTatePowerBaseAugmentation p h k`. -/
lemma lubinTateResidueHom_def :
    lubinTateResidueHom p h k =
      WittVector.constantCoeff.comp (lubinTatePowerBaseAugmentation p h k) := rfl

/-- The residue homomorphism `lubinTateResidueHom` kills every deformation coordinate $u_{i+1}$. -/
@[simp, grind =]
lemma lubinTateResidueHom_deformationVar (i : Fin (h - 1)) :
    lubinTateResidueHom p h k (lubinTateDeformationVar p h k i) = 0 := by
  simp [lubinTateResidueHom_def]

/-- When $\mathrm{char}(k) = p$, the residue homomorphism kills $p \in E_0$. -/
theorem lubinTateResidueHom_prime [CharP k p] :
    lubinTateResidueHom p h k (p : lubinTatePowerBase p h k) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]

/-- Whenever `k` is nontrivial, `lubinTatePowerBase p h k` is nontrivial. -/
instance instNontrivialLubinTatePowerBase [Nontrivial k] :
    Nontrivial (lubinTatePowerBase p h k) :=
  (lubinTateResidueHom p h k).domain_nontrivial

/-- Every deformation parameter $u_{i+1} \in E_0$ is left-regular (multiplication by $u_{i+1}$ is
injective on $E_0$). -/
theorem mulLeft_injective_lubinTateDeformationVar (i : Fin (h - 1)) :
    Function.Injective
      (LinearMap.mulLeft (lubinTatePowerBase p h k) (lubinTateDeformationVar p h k i)) := by
  intro (f : MvPowerSeries _ _) (g : MvPowerSeries _ _) hfg
  refine MvPowerSeries.ext fun d ↦ ?_
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1 + d))
    (show MvPowerSeries.X i * f = MvPowerSeries.X i * g from hfg)
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul,
    MvPowerSeries.coeff_add_monomial_mul, one_mul, one_mul] at hc
  exact hc

/-- Full $2$-periodic coefficient ring
$E_* = W(k)\llbracket u_1, \dots, u_{h-1}\rrbracket[u^{\pm 1}]$ of height-$h$ Lubin–Tate Morava
$E$-theory over $k$ at prime $p$. -/
def lubinTateCoeffRing : Type _ :=
  LaurentPolynomial (lubinTatePowerBase p h k)

/-- Definitional unfolding of `lubinTateCoeffRing p h k` as
`LaurentPolynomial (lubinTatePowerBase p h k)`. -/
lemma lubinTateCoeffRing_def :
    lubinTateCoeffRing p h k = LaurentPolynomial (lubinTatePowerBase p h k) := rfl

/-- Commutative ring structure on `lubinTateCoeffRing p h k` inherited from
`LaurentPolynomial`. -/
noncomputable instance instCommRingLubinTateCoeffRing : CommRing (lubinTateCoeffRing p h k) :=
  inferInstanceAs (CommRing (LaurentPolynomial (lubinTatePowerBase p h k)))

/-- Canonical degree-$0$ inclusion $E_0 \hookrightarrow E_* = E_0[u^{\pm 1}]$. -/
noncomputable def lubinTatePowerBaseToCoeff :
    lubinTatePowerBase p h k →+* lubinTateCoeffRing p h k :=
  LaurentPolynomial.C

/-- Definitional unfolding of `lubinTatePowerBaseToCoeff p h k` as `LaurentPolynomial.C`. -/
lemma lubinTatePowerBaseToCoeff_def :
    lubinTatePowerBaseToCoeff p h k = (LaurentPolynomial.C :
      lubinTatePowerBase p h k →+* LaurentPolynomial (lubinTatePowerBase p h k)) := rfl

/-- The degree-$0$ inclusion `lubinTatePowerBaseToCoeff` is injective. -/
theorem lubinTatePowerBaseToCoeff_injective :
    Function.Injective (lubinTatePowerBaseToCoeff p h k) := fun r s hrs ↦ by
  have h' : (LaurentPolynomial.C r : LaurentPolynomial (lubinTatePowerBase p h k)) =
      LaurentPolynomial.C s := hrs
  simpa using congrArg (LaurentPolynomial.eval₂ (RingHom.id (lubinTatePowerBase p h k)) 1) h'

/-- Injectivity equivalence for the degree-$0$ inclusion `lubinTatePowerBaseToCoeff`. -/
@[simp, grind =]
lemma lubinTatePowerBaseToCoeff_inj {r s : lubinTatePowerBase p h k} :
    lubinTatePowerBaseToCoeff p h k r = lubinTatePowerBaseToCoeff p h k s ↔ r = s :=
  (lubinTatePowerBaseToCoeff_injective p h k).eq_iff

/-- Whenever `k` is nontrivial, `lubinTateCoeffRing p h k` is nontrivial. -/
instance instNontrivialLubinTateCoeffRing [Nontrivial k] :
    Nontrivial (lubinTateCoeffRing p h k) :=
  (lubinTatePowerBaseToCoeff_injective p h k).nontrivial

/-- The Bott periodicity unit $u \in (E_*)^\times$ inside `lubinTateCoeffRing p h k`. -/
noncomputable def lubinTateCoeffUnit : (lubinTateCoeffRing p h k)ˣ :=
  Units.map (RingHom.id (LaurentPolynomial (lubinTatePowerBase p h k))).toMonoidHom
    (Units.mk (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
      (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
      (by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]))

/-- The underlying element of `lubinTateCoeffUnit p h k` is `LaurentPolynomial.T 1`. -/
lemma val_lubinTateCoeffUnit_def :
    ((lubinTateCoeffUnit p h k : (lubinTateCoeffRing p h k)ˣ) : lubinTateCoeffRing p h k) =
      (LaurentPolynomial.T 1 : LaurentPolynomial (lubinTatePowerBase p h k)) := rfl

/-- The underlying element of `(lubinTateCoeffUnit p h k)⁻¹` is `LaurentPolynomial.T (-1)`. -/
lemma val_lubinTateCoeffUnit_inv_def :
    (((lubinTateCoeffUnit p h k)⁻¹ : (lubinTateCoeffRing p h k)ˣ) : lubinTateCoeffRing p h k) =
      (LaurentPolynomial.T (-1) : LaurentPolynomial (lubinTatePowerBase p h k)) := rfl

/-- Canonical reduction homomorphism $E_* = E_0[u^{\pm 1}] \to+* K(h)_* = k[u^{\pm 1}]$ induced on
Laurent polynomials by `lubinTateResidueHom`. -/
noncomputable def lubinTateToMoravaKCoeffHom :
    lubinTateCoeffRing p h k →+* LaurentPolynomial k :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (lubinTateResidueHom p h k))
    (Units.mk (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
      (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
      (by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]))

/-- Definitional unfolding of `lubinTateToMoravaKCoeffHom p h k` as a `LaurentPolynomial.eval₂`
homomorphism. -/
lemma lubinTateToMoravaKCoeffHom_def :
    lubinTateToMoravaKCoeffHom p h k =
      LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (lubinTateResidueHom p h k))
        (Units.mk (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
          (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
          (by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero])) := rfl

/-- On the degree-$0$ subring `lubinTatePowerBase`, `lubinTateToMoravaKCoeffHom` reduces via
`lubinTateResidueHom` followed by `LaurentPolynomial.C`. -/
@[simp, grind =]
lemma lubinTateToMoravaKCoeffHom_powerBaseToCoeff (r : lubinTatePowerBase p h k) :
    lubinTateToMoravaKCoeffHom p h k (lubinTatePowerBaseToCoeff p h k r) =
      LaurentPolynomial.C (lubinTateResidueHom p h k r) := by
  rw [lubinTateToMoravaKCoeffHom_def, lubinTatePowerBaseToCoeff_def]
  exact LaurentPolynomial.eval₂_C _ _ r

/-- `lubinTateToMoravaKCoeffHom` maps the Bott unit `lubinTateCoeffUnit` to
`LaurentPolynomial.T 1`. -/
@[simp, grind =]
lemma lubinTateToMoravaKCoeffHom_unit :
    lubinTateToMoravaKCoeffHom p h k (lubinTateCoeffUnit p h k : lubinTateCoeffRing p h k) =
      (LaurentPolynomial.T 1 : LaurentPolynomial k) := by
  rw [val_lubinTateCoeffUnit_def, lubinTateToMoravaKCoeffHom_def]
  change LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (lubinTateResidueHom p h k)) _
      (LaurentPolynomial.T (1 : ℕ)) = _
  rw [LaurentPolynomial.eval₂_T_n, pow_one]

end BaseRing

/-- If $f \in R[X]$ is monic of degree $d$ and every lower coefficient ($j < d$) maps to $0$ under
$\varphi : R \to+* S$, then $f$ maps to $X^d \in S[X]$. -/
theorem map_eq_X_pow_of_monic_coeff_zero {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {f : Polynomial R} {d : ℕ} (hmon : f.Monic) (hdeg : f.natDegree = d)
    (hlow : ∀ j : ℕ, j < d → φ (f.coeff j) = 0) :
    Polynomial.map φ f = (Polynomial.X : Polynomial S) ^ d := by
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
  rcases lt_trichotomy n d with hlt | rfl | hgt
  · simp [hlt.ne, hlow n hlt]
  · simp [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff]
  · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]

/-- Over any field $k$, the double-monomial quotient $k[X] / (X^d, X^m)$ has $k$-dimension
$\min(d, m)$. -/
theorem finrank_quot_X_pow_pair (k : Type*) [Field k] (d m : ℕ) :
    Module.finrank k (Polynomial k ⧸ Ideal.span ({(X : Polynomial k) ^ d,
      (X : Polynomial k) ^ m} : Set (Polynomial k))) = min d m := by
  have hspan : Ideal.span ({(X : Polynomial k) ^ d, (X : Polynomial k) ^ m} : Set (Polynomial k)) =
      Ideal.span {(X : Polynomial k) ^ min d m} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rintro f (rfl | rfl) <;> exact Ideal.mem_span_singleton.mpr (pow_dvd_pow X (by omega))
    · rcases min_choice d m with h | h <;> rw [h] <;> exact Ideal.subset_span (by simp)
  rw [hspan]
  let e : (Polynomial k ⧸ Ideal.span {(X : Polynomial k) ^ min d m}) ≃ₐ[k]
      AdjoinRoot ((X : Polynomial k) ^ min d m) := AlgEquiv.refl
  rw [e.toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis (Polynomial.monic_X_pow (R := k) (min d m)).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]

/-- An additive homomorphism $f : A \to+ B$ has torsion cokernel of exponent dividing $N$
($N \in \mathbb{N}$) if for every $b \in B$, $N \cdot b$ lies in the range of $f$. -/
def HasTorsionCokernelOfExponent {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (N : ℕ) : Prop :=
  ∀ b : B, ∃ a : A, f a = N • b

/-- Unfolding characterization of `HasTorsionCokernelOfExponent f N`. -/
@[grind =]
lemma hasTorsionCokernelOfExponent_iff {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (N : ℕ) : HasTorsionCokernelOfExponent f N ↔ ∀ b : B, ∃ a : A, f a = N • b :=
  Iff.rfl

/-- Reflexivity: the identity homomorphism has torsion cokernel of exponent dividing $1$. -/
theorem hasTorsionCokernelOfExponent_id (A : Type*) [AddCommMonoid A] :
    HasTorsionCokernelOfExponent (AddMonoidHom.id A) 1 :=
  fun b ↦ ⟨b, (one_nsmul b).symm⟩

/-- Every additive homomorphism has torsion cokernel of exponent dividing $0$. -/
theorem hasTorsionCokernelOfExponent_zero {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) : HasTorsionCokernelOfExponent f 0 :=
  fun b ↦ ⟨0, f.map_zero.trans (zero_nsmul b).symm⟩

/-- Divisibility monotonicity: if $f$ has torsion cokernel of exponent dividing $N$ and $N \mid M$,
then $f$ has torsion cokernel of exponent dividing $M$. -/
theorem HasTorsionCokernelOfExponent.of_dvd {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {f : A →+ B} {N M : ℕ} (hf : HasTorsionCokernelOfExponent f N) (hdvd : N ∣ M) :
    HasTorsionCokernelOfExponent f M := by
  rcases hdvd with ⟨q, rfl⟩
  intro b; obtain ⟨a, ha⟩ := hf (q • b); exact ⟨a, ha.trans (mul_nsmul' b N q).symm⟩

/-- Multiplicativity under composition: if $f : A \to+ B$ has exponent dividing $N_1$ and
$g : B \to+ C$ has exponent dividing $N_2$, then $g \circ f$ has exponent dividing $N_1 N_2$. -/
theorem HasTorsionCokernelOfExponent.comp {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] {f : A →+ B} {g : B →+ C} {N₁ N₂ : ℕ}
    (hg : HasTorsionCokernelOfExponent g N₂) (hf : HasTorsionCokernelOfExponent f N₁) :
    HasTorsionCokernelOfExponent (g.comp f) (N₁ * N₂) := fun c ↦ by
  obtain ⟨b, hb⟩ := hg c; obtain ⟨a, ha⟩ := hf b
  exact ⟨a, by rw [AddMonoidHom.comp_apply, ha, map_nsmul, hb, mul_comm, mul_nsmul]⟩

/-- Iterated composition bound: if each step $f_s : A_{s+1} \to+ A_s$ has torsion cokernel of
exponent dividing $N$, then the $k$-fold composite $A_k \to+ A_0$ has exponent dividing $N^k$. -/
theorem hasTorsionCokernelOfExponent_natIterate {A : ℕ → Type*} [∀ s, AddCommMonoid (A s)]
    (step : ∀ s : ℕ, A (s + 1) →+ A s) (N : ℕ)
    (hstep : ∀ s : ℕ, HasTorsionCokernelOfExponent (step s) N) :
    ∀ k : ℕ, HasTorsionCokernelOfExponent
      (Nat.rec (motive := fun m ↦ A m →+ A 0) (AddMonoidHom.id (A 0))
        (fun m acc ↦ acc.comp (step m)) k) (N ^ k)
  | 0 => hasTorsionCokernelOfExponent_id (A 0)
  | k + 1 => pow_succ' N k ▸
      (hasTorsionCokernelOfExponent_natIterate step N hstep k).comp (hstep k)

/-- Non-vacuity witness for `HasTorsionCokernelOfExponent` on $\mathbb{Z}$: multiplication by $2$
has torsion cokernel of exponent dividing $2$. -/
theorem exists_nontrivial_hasTorsionCokernelOfExponent :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Nontrivial A) (f : A →+ A),
      HasTorsionCokernelOfExponent f 2 :=
  ⟨ℤ, inferInstance, inferInstance, nsmulAddMonoidHom 2, fun b ↦ ⟨b, rfl⟩⟩

/-- Non-tautology witness for `HasTorsionCokernelOfExponent` on $\mathbb{Z}$: multiplication by $2$
does not have torsion cokernel of exponent dividing $1$. -/
theorem exists_nontrivial_not_hasTorsionCokernelOfExponent :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Nontrivial A) (f : A →+ A),
      ¬ HasTorsionCokernelOfExponent f 1 :=
  ⟨ℤ, inferInstance, inferInstance, nsmulAddMonoidHom 2, fun h ↦ by
    obtain ⟨a, ha⟩ := h 1
    have : 2 * a = 1 := by simpa [nsmulAddMonoidHom] using ha
    omega⟩

end LubinTateCoefficientRing

/-! ### 2. Zhu's height-2 level-4 elliptic quartic presentation -/

section ZhuEllipticQuartic

variable (R : Type*) [CommRing R]

/-- Zhu's monic quartic polynomial
$P_{\mathrm{Zhu}}(X) = X^4 - 6X^2 + (h_0 - 9)X - 3 \in R[X]$ over a commutative ring $R$ with
deformation parameter $h_0 \in R$. -/
noncomputable def zhuEllipticQuarticPoly (h₀ : R) : Polynomial R :=
  Polynomial.X ^ 4 - Polynomial.C 6 * Polynomial.X ^ 2 +
    Polynomial.C (h₀ - 9) * Polynomial.X - Polynomial.C 3

/-- Definitional unfolding of `zhuEllipticQuarticPoly R h₀`. -/
lemma zhuEllipticQuarticPoly_def (h₀ : R) :
    zhuEllipticQuarticPoly R h₀ =
      Polynomial.X ^ 4 - Polynomial.C 6 * Polynomial.X ^ 2 +
        Polynomial.C (h₀ - 9) * Polynomial.X - Polynomial.C 3 := rfl

/-- `zhuEllipticQuarticPoly R h₀` is monic over every commutative ring $R$. -/
theorem monic_zhuEllipticQuarticPoly (h₀ : R) : (zhuEllipticQuarticPoly R h₀).Monic := by
  rw [zhuEllipticQuarticPoly_def]
  monicity!

/-- Over any nontrivial commutative ring `R`, `zhuEllipticQuarticPoly R h₀` has degree $4$. -/
@[simp]
theorem natDegree_zhuEllipticQuarticPoly [Nontrivial R] (h₀ : R) :
    (zhuEllipticQuarticPoly R h₀).natDegree = 4 := by
  rw [zhuEllipticQuarticPoly_def]
  compute_degree!

/-- Constant term of `zhuEllipticQuarticPoly R h₀`: evaluating at $0$ yields $-3$. -/
@[simp, grind =]
theorem eval_zero_zhuEllipticQuarticPoly (h₀ : R) :
    (zhuEllipticQuarticPoly R h₀).eval 0 = -3 := by
  simp [zhuEllipticQuarticPoly_def]

/-- Free power basis of `AdjoinRoot (zhuEllipticQuarticPoly R h₀)` over any commutative ring $R$
(of rank $4$ whenever `[Nontrivial R]`). -/
noncomputable def zhuEllipticPowerBasis (h₀ : R) :
    PowerBasis R (AdjoinRoot (zhuEllipticQuarticPoly R h₀)) :=
  AdjoinRoot.powerBasis' (monic_zhuEllipticQuarticPoly R h₀)

/-- Definitional unfolding of `zhuEllipticPowerBasis R h₀` via `AdjoinRoot.powerBasis'`. -/
lemma zhuEllipticPowerBasis_def (h₀ : R) :
    zhuEllipticPowerBasis R h₀ = AdjoinRoot.powerBasis' (monic_zhuEllipticQuarticPoly R h₀) := rfl

/-- The dimension of `zhuEllipticPowerBasis R h₀` equals
`(zhuEllipticQuarticPoly R h₀).natDegree`. -/
@[simp]
theorem zhuEllipticPowerBasis_dim (h₀ : R) :
    (zhuEllipticPowerBasis R h₀).dim = (zhuEllipticQuarticPoly R h₀).natDegree :=
  AdjoinRoot.powerBasis'_dim (monic_zhuEllipticQuarticPoly R h₀)

/-- The generator of `zhuEllipticPowerBasis R h₀` is
`AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)`. -/
@[simp]
theorem zhuEllipticPowerBasis_gen (h₀ : R) :
    (zhuEllipticPowerBasis R h₀).gen = AdjoinRoot.root (zhuEllipticQuarticPoly R h₀) :=
  AdjoinRoot.powerBasis'_gen (monic_zhuEllipticQuarticPoly R h₀)

/-- Over any nontrivial commutative ring `R`, `AdjoinRoot (zhuEllipticQuarticPoly R h₀)` is a free
$R$-module of `finrank` $4$. -/
theorem finrank_adjoinRoot_zhuEllipticQuarticPoly [Nontrivial R] (h₀ : R) :
    Module.finrank R (AdjoinRoot (zhuEllipticQuarticPoly R h₀)) = 4 := by
  simp [(zhuEllipticPowerBasis R h₀).finrank]

/-- Canonical $R$-algebra isomorphism identifying
`AdjoinRoot (zhuEllipticQuarticPoly R h₀) ⧸ Ideal.span {root}` with $R / (3)$. -/
noncomputable def zhuEllipticModRootAlgEquiv (h₀ : R) :
    (AdjoinRoot (zhuEllipticQuarticPoly R h₀) ⧸
      Ideal.span {AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)}) ≃ₐ[R]
      (R ⧸ Ideal.span {(3 : R)}) := by
  let P := zhuEllipticQuarticPoly R h₀
  let α : AdjoinRoot P := AdjoinRoot.root P
  let Q := AdjoinRoot P ⧸ Ideal.span {α}
  have hα0 : Ideal.Quotient.mk (Ideal.span {α}) α = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hrel0 : α ^ 4 - 6 * α ^ 2 + (AdjoinRoot.of P h₀ - 9) * α - 3 = 0 := by
    have h0 : AdjoinRoot.mk P P = 0 := AdjoinRoot.mk_self
    conv at h0 => lhs; arg 2; dsimp only [P]; rw [zhuEllipticQuarticPoly_def]
    simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      map_ofNat] at h0
    exact h0
  have h3_in_Q : (3 : Q) = 0 := by
    have hq := congrArg (Ideal.Quotient.mk (Ideal.span {α})) hrel0
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, hα0] at hq
    linear_combination -hq
  let toR3 : AdjoinRoot P →+* (R ⧸ Ideal.span {(3 : R)}) :=
    AdjoinRoot.lift (Ideal.Quotient.mk (Ideal.span {(3 : R)})) 0 (by
      have h30 : Ideal.Quotient.mk (Ideal.span {(3 : R)}) 3 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      simp [P, zhuEllipticQuarticPoly_def, h30])
  let fwd : Q →+* (R ⧸ Ideal.span {(3 : R)}) :=
    Ideal.Quotient.lift (Ideal.span {α}) toR3 fun x hx ↦ by
      rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
      simp [toR3, α]
  let bwd : (R ⧸ Ideal.span {(3 : R)}) →+* Q :=
    Ideal.Quotient.lift (Ideal.span {(3 : R)})
      ((Ideal.Quotient.mk (Ideal.span {α})).comp (AdjoinRoot.of P)) fun r hr ↦ by
      rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
      simp only [map_mul, map_ofNat, h3_in_Q, zero_mul]
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd bwd ?_ ?_) (fun r ↦ ?_)
  · apply Ideal.Quotient.ringHom_ext
    ext r
    change fwd (bwd (Ideal.Quotient.mk (Ideal.span {(3 : R)}) r)) =
      Ideal.Quotient.mk (Ideal.span {(3 : R)}) r
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk, AdjoinRoot.lift_of]
  · apply Ideal.Quotient.ringHom_ext
    apply AdjoinRoot.ringHom_ext
    · ext r
      change bwd (fwd (Ideal.Quotient.mk (Ideal.span {α}) (AdjoinRoot.of P r))) =
        Ideal.Quotient.mk (Ideal.span {α}) (AdjoinRoot.of P r)
      rw [Ideal.Quotient.lift_mk, AdjoinRoot.lift_of, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    · simp [fwd, bwd, toR3, α]
  · change fwd (Ideal.Quotient.mk (Ideal.span {α}) (AdjoinRoot.of P r)) =
      Ideal.Quotient.mk (Ideal.span {(3 : R)}) r
    rw [Ideal.Quotient.lift_mk, AdjoinRoot.lift_of]

/-- `zhuEllipticModRootAlgEquiv R h₀` sends the quotient class of
`AdjoinRoot.of (zhuEllipticQuarticPoly R h₀) r` to the class of `r` in
`R ⧸ Ideal.span {(3 : R)}`. -/
@[simp, grind =]
lemma zhuEllipticModRootAlgEquiv_mk_of (h₀ r : R) :
    zhuEllipticModRootAlgEquiv R h₀
      (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)})
        (AdjoinRoot.of (zhuEllipticQuarticPoly R h₀) r)) =
      Ideal.Quotient.mk (Ideal.span {(3 : R)}) r :=
  (zhuEllipticModRootAlgEquiv R h₀).commutes r

/-- `zhuEllipticModRootAlgEquiv R h₀` maps the quotient class of
`AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)` to `0`. -/
@[grind =]
lemma zhuEllipticModRootAlgEquiv_mk_root (h₀ : R) :
    zhuEllipticModRootAlgEquiv R h₀
      (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)})
        (AdjoinRoot.root (zhuEllipticQuarticPoly R h₀))) = 0 := by
  have h0 : Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)})
      (AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [h0, map_zero]

/-- The inverse `(zhuEllipticModRootAlgEquiv R h₀).symm` maps the class of `r` in
`R ⧸ Ideal.span {(3 : R)}` to the quotient class of
`AdjoinRoot.of (zhuEllipticQuarticPoly R h₀) r`. -/
@[simp, grind =]
lemma zhuEllipticModRootAlgEquiv_symm_mk (h₀ r : R) :
    (zhuEllipticModRootAlgEquiv R h₀).symm (Ideal.Quotient.mk (Ideal.span {(3 : R)}) r) =
      Ideal.Quotient.mk (Ideal.span {AdjoinRoot.root (zhuEllipticQuarticPoly R h₀)})
        (AdjoinRoot.of (zhuEllipticQuarticPoly R h₀) r) :=
  (zhuEllipticModRootAlgEquiv R h₀).injective (by simp)

end ZhuEllipticQuartic

end ChromaticHomotopy
