/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.KodairaFiberType
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Specialization
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Unramified.Quadratic

/-!
# Weight-2 Multiplicative Steinberg $p$-Adic Néron–Tate Periods and Twisted Galois Isomorphisms

Formalizes the concrete weight-$2$ multiplicative (Steinberg) $p$-adic Néron–Tate period
realization for cuspidal newforms $f \in S_2^{\mathrm{new}}(\Gamma_1(N))$ with $v_p(N) = 1$ and
$p \nmid \mathrm{cond}(\chi_f)$:

1. **Weight-$2$ bad-prime $U_p$-eigenvalues & Atkin–Lehner sign**: For $f \in
   S_2^{\mathrm{new}}(\Gamma_1(N))$ with $v_p(N) = 1$ and $p \nmid \mathrm{cond}(\chi_f)$, proves
   $a_p(f)^2 = \chi_f^{(p)}(p)$ (`qExpansion_coeff_prime_sq_weight_two`), $a_p(f) \neq 0$,
   $\|a_p(f)\| = 1$, and $W_p f = -a_p(f) f$; at trivial nebentypus $\chi_f = 1$, constructs
   $\varepsilon_p(f) = -a_p(f) \in \{\pm 1\}$.
2. **Grothendieck monodromy pairing, node thickness $v_p(q_f) \ge 1$, & Tate parameter**:
   On a weighted supersingular dual graph $G$, constructs the degree-zero toric character lattice
   $X = \mathbb{Z}[V]^0$, Grothendieck's positive-definite pairing
   $\langle x, y \rangle = \sum_s e_s x_s y_s$, node thickness $n_\gamma \ge 1$, component group
   $\mathbb{Z}/n_\gamma\mathbb{Z}$ matching `KodairaNeronReduction.geomComponentOrder (.In n)`,
   Atkin–Lehner orthogonality, concrete Tate parameters $q(n, u) = u p^n \in \mathbb{Q}_p^\times$
   (`‖q‖ < 1`), and the curve-level Néron–Tate parameter $q_E \in \mathbb{Q}_p^\times$ with
   $v_p(q_E) = v_p(\Delta_{\min}(E)) \ge 1$.
3. **Canonical twisted Tate-curve local Galois isomorphism**: For odd primes $p$ and any
   multiplicative elliptic curve $E/\mathbb{Q}_p$, proves $E$ is $\mathbb{Q}_p$-isomorphic to
   $\mathrm{Tate}(q_E)$ (split) or an unramified quadratic twist $\mathrm{Tate}(q_E)^{(L)}$
   (nonsplit), inducing a continuous $\mathbb{Z}_\ell$-linear Galois isomorphism
   $T_\ell(E) \cong \psi_{\mathrm{unr}} \otimes T_\ell(\mathrm{Tate}(q_E))$ for every prime
   $\ell$ (including $\ell = p$), plus unipotent inertia action on Tate torsion.

Companion Weil–Deligne Steinberg rigidity, non-split $B_{\mathrm{st}}$ filtered
$(\varphi, N)$-modules, and $p = 3, 5$ ground realizations are formalized in
`PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.SteinbergLocalRealization`.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on $\Gamma_0(m)$*, Math. Ann. **185** (1970).
* A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, LNM **288** (1972).
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290.
* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. **212** (1975), 285–315.
* K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. **100** (1990), 431–476.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM **151** (1994).
-/

public section

open scoped WeierstrassCurve WeierstrassCurve.Affine TauCeti.ExactDivisor ValuativeRel AddSubgroup
open UpperHalfPlane TauCeti WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction

namespace PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves

/-! ### 1. Weight-2 Bad-Prime $U_p$-Eigenvalues and Atkin–Lehner Sign -/

section WeightTwoAtkinLehner

variable {N p : ℕ} [NeZero N]

/-- For a weight-$2$ cuspidal newform $f \in S_2^{\mathrm{new}}(\Gamma_1(N))$ with $v_p(N) = 1$
and $p \nmid \mathrm{cond}(\chi_f)$, $a_p(f)^2 = \chi_f^{(p)}(p)$. -/
theorem qExpansion_coeff_prime_sq_weight_two (f : HeckeRing.GL2.Newform N 2) (hp : p.Prime)
    (hN : N.factorization p = 1) (hc : f.dirichletLift.conductor.factorization p = 0) :
    (qExpansion 1 f.toCuspForm).coeff p ^ 2 = primeToPart p f.dirichletLift p := by
  simpa using f.qExpansion_coeff_prime_sq_of_factorization_eq_one hp hN hc

/-- For a weight-$2$ newform with $v_p(N) = 1$ and $p \nmid \mathrm{cond}(\chi_f)$,
$a_p(f) \neq 0$. -/
theorem qExpansion_coeff_prime_ne_zero_weight_two (f : HeckeRing.GL2.Newform N 2) (hp : p.Prime)
    (hN : N.factorization p = 1) (hc : f.dirichletLift.conductor.factorization p = 0) :
    (qExpansion 1 f.toCuspForm).coeff p ≠ 0 :=
  (f.qExpansion_coeff_prime_ne_zero_iff hp (Nat.dvd_of_factorization_pos (by omega))).mpr (by omega)

/-- For a weight-$2$ newform with $v_p(N) = 1$ and $p \nmid \mathrm{cond}(\chi_f)$,
$\|a_p(f)\| = 1$. -/
theorem norm_qExpansion_coeff_prime_weight_two (f : HeckeRing.GL2.Newform N 2) (hp : p.Prime)
    (hN : N.factorization p = 1) (hc : f.dirichletLift.conductor.factorization p = 0) :
    ‖(qExpansion 1 f.toCuspForm).coeff p‖ = 1 := by
  have hsq := qExpansion_coeff_prime_sq_weight_two f hp hN hc
  have hne : primeToPart p f.dirichletLift p ≠ 0 := primeToPart_apply_prime_ne_zero hp _
  set m := f.dirichletLift.conductor / p ^ f.dirichletLift.conductor.factorization p
  have hm0 : m ≠ 0 := by
    have hdvd : p ^ f.dirichletLift.conductor.factorization p ∣ f.dirichletLift.conductor :=
      Nat.ordProj_dvd _ _
    exact Nat.div_ne_zero_iff.mpr ⟨pow_ne_zero _ hp.ne_zero,
      Nat.le_of_dvd (Nat.pos_of_ne_zero f.dirichletLift.conductor_ne_zero) hdvd⟩
  have : NeZero m := ⟨hm0⟩
  have hu : IsUnit (p : ZMod m) := by
    by_contra h
    exact hne (MulChar.map_nonunit (primeToPart p f.dirichletLift) h)
  have hpow : (primeToPart p f.dirichletLift p) ^ Fintype.card (ZMod m)ˣ = 1 := by
    have hp1 : (p : ZMod m) ^ Fintype.card (ZMod m)ˣ = 1 := by
      rw [← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [← map_pow, hp1, map_one]
  have hnorm1 : ‖primeToPart p f.dirichletLift p‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
      (by rw [← norm_pow, hpow, norm_one])
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
    (by rw [← norm_pow, hsq, hnorm1])

/-- For a weight-$2$ newform with $v_p(N) = 1$ whose nebentypus factors modulo $N/p$, the
Atkin–Lehner operator $W_p$ acts by $-a_p(f)$. -/
theorem atkinLehner_eigenvalue_weight_two (f : HeckeRing.GL2.Newform N 2) (hp : p.Prime)
    (hN : N.factorization p = 1) {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    (hχ : f.χ = χ₀.comp (ZMod.unitsMap
      (Nat.div_dvd_of_dvd (Nat.dvd_of_factorization_pos (by omega))))) :
    atkinLehnerOperatorGamma1Cusp hp.pos (Nat.dvd_of_factorization_pos (by omega))
      (isAtkinLehnerMatrix_descendExtra hp (Nat.dvd_of_factorization_pos (by omega)) (fun h2 ↦ by
        have := (hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mp h2; omega)) 2 f.toCuspForm =
      -(qExpansion 1 f.toCuspForm).coeff p • f.toCuspForm :=
  f.atkinLehnerOperatorGamma1Cusp_eq_neg_qExpansion_coeff_smul hp
    (Nat.dvd_of_factorization_pos (by omega))
    (fun h2 ↦ by have := (hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mp h2; omega) hχ

/-- Exact divisibility $p \parallel N$ from $v_p(N) = 1$ for a prime $p$. -/
theorem isExactDivisor_of_factorization_eq_one (hp : p.Prime) (hN : N.factorization p = 1) :
    p ∥ N :=
  .of_not_sq_dvd hp (Nat.dvd_of_factorization_pos (by omega)) fun h2 ↦ by
    have := (hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mp h2; omega

/-- Weight-$2$ Atkin–Lehner eigenvalue sign $\varepsilon_p(f) = -a_p(f) \in \mathbb{C}$. -/
@[expose] noncomputable def atkinLehnerSignWeightTwo (f : HeckeRing.GL2.Newform N 2)
    (p : ℕ) : ℂ :=
  -(qExpansion 1 f.toCuspForm).coeff p

/-- At trivial nebentypus and $v_p(N) = 1$, `atkinLehnerSignWeightTwo f p` agrees with
`f.atkinLehnerSign`. -/
theorem atkinLehnerSignWeightTwo_eq_atkinLehnerSign (f : HeckeRing.GL2.Newform N 2)
    (hχ : f.χ = 1) (hp : p.Prime) (hN : N.factorization p = 1) :
    atkinLehnerSignWeightTwo f p =
      f.atkinLehnerSign hχ (isExactDivisor_of_factorization_eq_one hp hN) := by
  have hpN : p ∣ N := Nat.dvd_of_factorization_pos (by omega)
  have hpsq : ¬ p ^ 2 ∣ N := fun h2 ↦ by
    have := (hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mp h2; omega
  rw [atkinLehnerSignWeightTwo, f.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ hp hpN hpsq]
  simp

/-- At trivial nebentypus and $v_p(N) = 1$, $\varepsilon_p(f) \in \{1, -1\}$. -/
theorem atkinLehnerSignWeightTwo_mem_pm_one (f : HeckeRing.GL2.Newform N 2) (hχ : f.χ = 1)
    (hp : p.Prime) (hN : N.factorization p = 1) :
    atkinLehnerSignWeightTwo f p = 1 ∨ atkinLehnerSignWeightTwo f p = -1 := by
  rw [atkinLehnerSignWeightTwo_eq_atkinLehnerSign f hχ hp hN]
  exact f.atkinLehnerSign_eq_one_or_neg_one hχ (isExactDivisor_of_factorization_eq_one hp hN)

/-- At trivial nebentypus and $v_p(N) = 1$, $a_p(f) \in \{1, -1\}$. -/
theorem qExpansion_coeff_prime_mem_pm_one_weight_two (f : HeckeRing.GL2.Newform N 2)
    (hχ : f.χ = 1) (hp : p.Prime) (hN : N.factorization p = 1) :
    (qExpansion 1 f.toCuspForm).coeff p = 1 ∨ (qExpansion 1 f.toCuspForm).coeff p = -1 := by
  rcases atkinLehnerSignWeightTwo_mem_pm_one f hχ hp hN with h | h
  · right; exact neg_eq_iff_eq_neg.mp h
  · left; simpa [atkinLehnerSignWeightTwo] using congrArg Neg.neg h

/-- Sign duality $a_p(f) \cdot \varepsilon_p(f) = -1$ at weight $2$, trivial nebentypus,
$v_p(N) = 1$. -/
theorem qExpansion_coeff_prime_mul_atkinLehnerSign_weight_two (f : HeckeRing.GL2.Newform N 2)
    (hχ : f.χ = 1) (hp : p.Prime) (hN : N.factorization p = 1) :
    (qExpansion 1 f.toCuspForm).coeff p * atkinLehnerSignWeightTwo f p = -1 := by
  rcases qExpansion_coeff_prime_mem_pm_one_weight_two f hχ hp hN with h | h <;>
    simp [atkinLehnerSignWeightTwo, h]

/-- Split vs. nonsplit sign correspondence: $\varepsilon_p(f) = -1 \iff a_p(f) = 1$. -/
theorem atkinLehnerSignWeightTwo_eq_neg_one_iff (f : HeckeRing.GL2.Newform N 2) :
    atkinLehnerSignWeightTwo f p = -1 ↔ (qExpansion 1 f.toCuspForm).coeff p = 1 := by
  simp [atkinLehnerSignWeightTwo]

end WeightTwoAtkinLehner

/-! ### 2. Grothendieck Monodromy Pairing, Node Thickness, and Concrete Tate Parameters -/

section MonodromyPairingAndTateParam

/-- A weighted supersingular dual graph of the special fiber $X_0(pM)_{\mathbb{F}_p}$: vertices
index supersingular points $s \in V$, and `thickness s : ℕ+` records the node thickness
$e_s = |\mathrm{Aut}(E_s)/\{\pm 1\}|$ on the regular minimal model. -/
@[ext]
structure MonodromyGraph (V : Type*) where
  /-- Node thickness $e_s \ge 1$ at each supersingular vertex $s \in V$. -/
  thickness : V → ℕ+

namespace MonodromyGraph

variable {V : Type*} [Fintype V]

/-- The degree-zero toric character lattice $X = \mathbb{Z}[V]^0 = \{x \mid \sum_s x_s = 0\}$. -/
@[expose] def characterLattice (_G : MonodromyGraph V) : Submodule ℤ (V → ℤ) where
  carrier := {x | ∑ s : V, x s = 0}
  add_mem' {x y} hx hy := by
    change ∑ s : V, (x s + y s) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ s : V, c * x s = 0; rw [← Finset.mul_sum, hx, mul_zero]

/-- Membership in the character lattice is the zero-sum condition. -/
theorem mem_characterLattice_iff (G : MonodromyGraph V) (x : V → ℤ) :
    x ∈ G.characterLattice ↔ ∑ s : V, x s = 0 := Iff.rfl

/-- Grothendieck's monodromy pairing $\langle x, y \rangle = \sum_s e_s x_s y_s$ on
$\mathbb{Z}[V]^0$. -/
@[expose] def monodromyPairing (G : MonodromyGraph V) :
    G.characterLattice →ₗ[ℤ] G.characterLattice →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ ∑ s : V, (G.thickness s : ℤ) * x.1 s * y.1 s)
    (fun _ _ _ ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Explicit sum formula for `monodromyPairing`. -/
@[simp] theorem monodromyPairing_apply (G : MonodromyGraph V) (x y : G.characterLattice) :
    G.monodromyPairing x y = ∑ s : V, (G.thickness s : ℤ) * x.1 s * y.1 s := rfl

/-- Symmetry of Grothendieck's monodromy pairing. -/
theorem monodromyPairing_symm (G : MonodromyGraph V) (x y : G.characterLattice) :
    G.monodromyPairing x y = G.monodromyPairing y x :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of $\langle x, x \rangle \ge 0$. -/
theorem monodromyPairing_self_nonneg (G : MonodromyGraph V) (x : G.characterLattice) :
    0 ≤ G.monodromyPairing x x :=
  Finset.sum_nonneg fun s _ ↦ by
    simpa [mul_assoc] using mul_nonneg (Int.natCast_nonneg (G.thickness s : ℕ))
      (mul_self_nonneg (x.1 s))

/-- Positive-definiteness: every nonzero character $\gamma \in \mathbb{Z}[V]^0$ satisfies
$\langle \gamma, \gamma \rangle \ge 1$. -/
theorem one_le_monodromyPairing_self (G : MonodromyGraph V) {γ : G.characterLattice}
    (hγ : γ ≠ 0) : 1 ≤ G.monodromyPairing γ γ := by
  obtain ⟨s₀, hs₀⟩ : ∃ s : V, γ.1 s ≠ 0 := by
    by_contra hall; push Not at hall; exact hγ (Subtype.ext (funext hall))
  have hterm : ∀ s ∈ (Finset.univ : Finset V),
      0 ≤ (G.thickness s : ℤ) * γ.1 s * γ.1 s := fun s _ ↦ by
    simpa [mul_assoc] using mul_nonneg (Int.natCast_nonneg (G.thickness s : ℕ))
      (mul_self_nonneg (γ.1 s))
  have hs₀_ge : (1 : ℤ) ≤ (G.thickness s₀ : ℤ) * γ.1 s₀ * γ.1 s₀ := by
    have he : (1 : ℤ) ≤ (G.thickness s₀ : ℤ) := by exact_mod_cast (G.thickness s₀).pos
    have hsq : (1 : ℤ) ≤ γ.1 s₀ * γ.1 s₀ := by
      have habs : (1 : ℤ) ≤ |γ.1 s₀| := Int.one_le_abs hs₀
      nlinarith [sq_abs (γ.1 s₀)]
    nlinarith
  exact hs₀_ge.trans (Finset.single_le_sum hterm (Finset.mem_univ s₀))

/-- Node thickness $v_p(q_f) = \langle \gamma, \gamma \rangle \in \mathbb{N}_+$ of a nonzero
$f$-isotypic character $\gamma \in \mathbb{Z}[V]^0$. -/
@[expose] def nodeThickness (G : MonodromyGraph V) (γ : G.characterLattice)
    (hγ : γ ≠ 0) : ℕ+ :=
  ⟨(G.monodromyPairing γ γ).toNat, by have := G.one_le_monodromyPairing_self hγ; omega⟩

/-- Coercion of `nodeThickness` to $\mathbb{Z}$ equals $\langle \gamma, \gamma \rangle$. -/
@[simp]
theorem coe_nodeThickness (G : MonodromyGraph V) (γ : G.characterLattice) (hγ : γ ≠ 0) :
    ((G.nodeThickness γ hγ : ℕ) : ℤ) = G.monodromyPairing γ γ := by
  have := G.one_le_monodromyPairing_self hγ; simp only [nodeThickness, PNat.mk_coe]; omega

/-- Every nonzero toric character has node thickness at least $1$. -/
theorem one_le_nodeThickness (G : MonodromyGraph V) (γ : G.characterLattice) (hγ : γ ≠ 0) :
    1 ≤ (G.nodeThickness γ hγ : ℕ) := (G.nodeThickness γ hγ).pos

/-- Grothendieck's component-group isomorphism on the $1$-dimensional $f$-isotypic toric quotient:
$\mathbb{Z}/\langle \gamma, \gamma \rangle\mathbb{Z} \simeq_+ \mathbb{Z}/n_\gamma\mathbb{Z}$. -/
noncomputable def componentGroupEquivZMod (G : MonodromyGraph V) (γ : G.characterLattice)
    (hγ : γ ≠ 0) :
    (ℤ ⧸ AddSubgroup.zmultiples (G.monodromyPairing γ γ)) ≃+
      ZMod (G.nodeThickness γ hγ : ℕ) :=
  (QuotientAddGroup.quotientAddEquivOfEq (by rw [G.coe_nodeThickness γ hγ])).trans
    (Int.quotientZMultiplesNatEquivZMod (G.nodeThickness γ hγ : ℕ))

/-- The Grothendieck component-group order agrees with `geomComponentOrder (.In n)` and
`tameDiscVal (.In n)`. -/
theorem card_componentGroup_eq_kodaira (G : MonodromyGraph V) (γ : G.characterLattice)
    (hγ : γ ≠ 0) :
    let n := G.nodeThickness γ hγ
    have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    Fintype.card (ZMod (n : ℕ)) = geomComponentOrder (.In n) ∧
      geomComponentOrder (.In n) = tameDiscVal (.In n) := by
  dsimp only
  have : NeZero (G.nodeThickness γ hγ : ℕ) := ⟨(G.nodeThickness γ hγ).ne_zero⟩
  exact ⟨ZMod.card _, rfl⟩

/-- A thickness-preserving involution $w : V \simeq V$ modelling the Atkin–Lehner involution $w_p$
on the supersingular dual graph. -/
def IsAtkinLehnerInvolution (G : MonodromyGraph V) (w : V ≃ V) : Prop :=
  (∀ s : V, w (w s) = s) ∧ (∀ s : V, G.thickness (w s) = G.thickness s)

/-- Induced linear involution on the character lattice $\mathbb{Z}[V]^0$. -/
@[expose] def involutionMap (G : MonodromyGraph V) (w : V ≃ V) :
    G.characterLattice →ₗ[ℤ] G.characterLattice where
  toFun x := ⟨fun s ↦ x.1 (w s), (Equiv.sum_comp w x.1).trans x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An Atkin–Lehner involution is an isometry of Grothendieck's monodromy pairing. -/
theorem monodromyPairing_involutionMap (G : MonodromyGraph V) {w : V ≃ V}
    (hw : G.IsAtkinLehnerInvolution w) (x y : G.characterLattice) :
    G.monodromyPairing (G.involutionMap w x) (G.involutionMap w y) = G.monodromyPairing x y := by
  simp only [monodromyPairing_apply, involutionMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h : ∀ s : V, (G.thickness s : ℤ) * x.1 (w s) * y.1 (w s) =
      (G.thickness (w s) : ℤ) * x.1 (w s) * y.1 (w s) := fun s ↦ by rw [hw.2 s]
  simp_rw [h]; exact Equiv.sum_comp w (fun s ↦ (G.thickness s : ℤ) * x.1 s * y.1 s)

/-- Orthogonality of $+1$ and $-1$ Atkin–Lehner eigenspaces under Grothendieck's pairing. -/
theorem monodromyPairing_eq_zero_of_opposite_signs (G : MonodromyGraph V) {w : V ≃ V}
    (hw : G.IsAtkinLehnerInvolution w) {x y : G.characterLattice}
    (hx : G.involutionMap w x = x) (hy : G.involutionMap w y = -y) :
    G.monodromyPairing x y = 0 := by
  have h := G.monodromyPairing_involutionMap hw x y; rw [hx, hy, map_neg] at h; omega

end MonodromyGraph

section ConcreteTateParameter

variable (p : ℕ) [hp : Fact p.Prime]

private lemma padicInt_unit_coe_ne_zero (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
  (map_ne_zero_iff (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr u.ne_zero

private lemma padicInt_unit_coe_valuation (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
  have hu0 := padicInt_unit_coe_ne_zero p u
  have hn : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_def, PadicInt.isUnit_iff.mp u.isUnit]
  rw [Padic.norm_eq_zpow_neg_valuation hu0] at hn
  have h0 := StrictMono.injective (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt))
    (hn.trans (zpow_zero (p : ℝ)).symm)
  omega

private lemma exists_padicInt_unit_mul_zpow {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃ u : ℤ_[p]ˣ, x = algebraMap ℤ_[p] ℚ_[p] u * (p : ℚ_[p]) ^ x.valuation := by
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let y : ℚ_[p] := x * (p : ℚ_[p]) ^ (-x.valuation)
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, norm_zpow, Padic.norm_p, inv_zpow,
      ← zpow_neg, neg_neg, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero), neg_add_cancel,
      zpow_zero]
  let yZ : ℤ_[p] := ⟨y, hy_norm.le⟩
  have hyu : IsUnit yZ := PadicInt.isUnit_iff.mpr hy_norm
  refine ⟨hyu.unit, ?_⟩
  change x = y * (p : ℚ_[p]) ^ x.valuation
  simp only [y, mul_assoc, ← zpow_add₀ hpne, neg_add_cancel, zpow_zero, mul_one]

/-- Concrete Tate parameter $q(n, u) = u \cdot p^n \in \mathbb{Q}_p^\times$ attached to a node
thickness $n \in \mathbb{N}_+$ and $p$-adic unit $u \in \mathbb{Z}_p^\times$. -/
@[expose] noncomputable def tateParamOfThickness (n : ℕ+) (u : ℤ_[p]ˣ) : ℚ_[p]ˣ :=
  Units.mk0 (((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℕ))
    (mul_ne_zero
      (norm_ne_zero_iff.mp (by rw [← PadicInt.norm_def, PadicInt.isUnit_iff.mp u.isUnit]; norm_num))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))

/-- Coercion of `tateParamOfThickness p n u` to $\mathbb{Q}_p$. -/
@[simp] theorem coe_tateParamOfThickness (n : ℕ+) (u : ℤ_[p]ˣ) :
    (tateParamOfThickness p n u : ℚ_[p]) =
      ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℕ) := rfl

/-- Exact $p$-adic norm $\|q(n, u)\|_p = p^{-n}$. -/
theorem norm_tateParamOfThickness (n : ℕ+) (u : ℤ_[p]ˣ) :
    ‖(tateParamOfThickness p n u : ℚ_[p])‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  have hu : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_def, PadicInt.isUnit_iff.mp u.isUnit]
  rw [coe_tateParamOfThickness, norm_mul, hu, one_mul, norm_pow, Padic.norm_p, zpow_neg,
    zpow_natCast, inv_pow]

/-- Strict norm contraction $\|q(n, u)\|_p < 1$ for every thickness $n \ge 1$. -/
theorem norm_tateParamOfThickness_lt_one (n : ℕ+) (u : ℤ_[p]ˣ) :
    ‖(tateParamOfThickness p n u : ℚ_[p])‖ < 1 := by
  rw [norm_tateParamOfThickness]
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by have := n.pos; omega)

/-- Exact additive $p$-adic valuation $v_p(q(n, u)) = n \ge 1$. -/
theorem valuation_tateParamOfThickness (n : ℕ+) (u : ℤ_[p]ˣ) :
    (tateParamOfThickness p n u : ℚ_[p]).valuation = (n : ℤ) := by
  rw [coe_tateParamOfThickness, Padic.valuation_mul (padicInt_unit_coe_ne_zero p u)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
    padicInt_unit_coe_valuation p u, zero_add, Padic.valuation_pow, Padic.valuation_p, mul_one]

/-- The specialized Tate curve $\mathrm{Tate}(q(n, u))$ has discriminant valuation $n$. -/
theorem valuation_tateCurveAt_Δ_of_thickness (n : ℕ+) (u : ℤ_[p]ˣ) :
    ((tateCurveAt (tateParamOfThickness p n u)
      (norm_tateParamOfThickness_lt_one p n u)).Δ : ℚ_[p]).valuation = (n : ℤ) := by
  set q := tateParamOfThickness p n u
  set hq := norm_tateParamOfThickness_lt_one p n u
  have hΔnorm := norm_tateCurveAt_Δ q hq
  rw [Padic.norm_eq_zpow_neg_valuation (isUnit_tateCurveAt_Δ q hq).ne_zero,
    Padic.norm_eq_zpow_neg_valuation q.ne_zero] at hΔnorm
  have hneg := StrictMono.injective
    (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt)) hΔnorm
  rw [neg_inj.mp hneg, valuation_tateParamOfThickness]

/-- On $\mathbb{Q}_p$, `intOrder ℤ_[p] x = x.valuation` for every nonzero $x \in \mathbb{Q}_p$. -/
theorem intOrder_padicInt_eq_valuation {x : ℚ_[p]} (hx : x ≠ 0) :
    intOrder ℤ_[p] x = x.valuation := by
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨u, hux⟩ := exists_padicInt_unit_mul_zpow p hx
  have hu0 : algebraMap ℤ_[p] ℚ_[p] u ≠ 0 := padicInt_unit_coe_ne_zero p u
  have hu_ord : intOrder ℤ_[p] (algebraMap ℤ_[p] ℚ_[p] u) = 0 := by
    have h0 : dvrOrder ℤ_[p] (algebraMap ℤ_[p] ℚ_[p] u) = 0 :=
      (dvrOrder_eq_zero_iff ℤ_[p]).mpr ⟨u, rfl⟩
    rw [dvrOrder_eq_coe_intOrder ℤ_[p] hu0] at h0; exact WithTop.coe_injective h0
  have hp_ord : intOrder ℤ_[p] (p : ℚ_[p]) = 1 := by
    have h1 := addVal_padicInt_intCast p (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [padicValInt.self hp.out.one_lt,
      show ((p : ℤ) : ℤ_[p]) = (p : ℤ_[p]) by push_cast; rfl] at h1
    have h2 := addVal_eq_coe_natAddVal ℤ_[p]
      (show (p : ℤ_[p]) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [h1] at h2
    have hdvr : dvrOrder ℤ_[p] (p : ℚ_[p]) = (1 : ℤ) := by
      rw [show (p : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) by simp,
        dvrOrder_algebraMap_of_ne_zero ℤ_[p]
          (show (p : ℤ_[p]) ≠ 0 by exact_mod_cast hp.out.ne_zero),
        (Nat.cast_inj.mp h2).symm]; rfl
    rw [dvrOrder_eq_coe_intOrder ℤ_[p] hpne] at hdvr; exact WithTop.coe_injective hdvr
  conv_lhs => rw [hux]
  rw [intOrder_mul ℤ_[p] hu0 (zpow_ne_zero _ hpne), hu_ord, zero_add,
    intOrder_zpow ℤ_[p] hpne, hp_ord, mul_one]

/-- On $\mathbb{Q}_p$, `dvrOrder ℤ_[p] x = (x.valuation : WithTop ℤ)` for $x \neq 0$. -/
theorem dvrOrder_padicInt_eq_valuation {x : ℚ_[p]} (hx : x ≠ 0) :
    dvrOrder ℤ_[p] x = (x.valuation : WithTop ℤ) := by
  rw [dvrOrder_eq_coe_intOrder ℤ_[p] hx, intOrder_padicInt_eq_valuation p hx]

/-- On $\mathbb{Q}_p$, `dvrOrder 𝒪[ℚ_[p]] x = dvrOrder ℤ_[p] x`. -/
theorem dvrOrder_integerRing_eq_padicInt (x : ℚ_[p]) :
    dvrOrder 𝒪[ℚ_[p]] x = dvrOrder ℤ_[p] x := by
  by_cases hx : x = 0
  · simp [hx]
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_ord : intOrder 𝒪[ℚ_[p]] (p : ℚ_[p]) = 1 := by
    have hirr : Irreducible (p : 𝒪[ℚ_[p]]) := TauCeti.Padic.irreducible_natCast_self p
    have h2 := addVal_eq_coe_natAddVal 𝒪[ℚ_[p]] hirr.ne_zero
    rw [IsDiscreteValuationRing.addVal_uniformizer hirr] at h2
    have hdvr : dvrOrder 𝒪[ℚ_[p]] (p : ℚ_[p]) = (1 : ℤ) := by
      rw [show (p : ℚ_[p]) = algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p : 𝒪[ℚ_[p]]) by simp,
        dvrOrder_algebraMap_of_ne_zero 𝒪[ℚ_[p]] hirr.ne_zero, (Nat.cast_inj.mp h2).symm]; rfl
    rw [dvrOrder_eq_coe_intOrder 𝒪[ℚ_[p]] hpne] at hdvr; exact WithTop.coe_injective hdvr
  obtain ⟨u, hux⟩ := exists_padicInt_unit_mul_zpow p hx
  have hu0 : algebraMap ℤ_[p] ℚ_[p] u ≠ 0 := padicInt_unit_coe_ne_zero p u
  have huO : intOrder 𝒪[ℚ_[p]] (algebraMap ℤ_[p] ℚ_[p] u) = 0 := by
    have h0 : dvrOrder 𝒪[ℚ_[p]] (algebraMap ℤ_[p] ℚ_[p] u) = 0 :=
      (dvrOrder_eq_zero_iff 𝒪[ℚ_[p]]).mpr
        ⟨Units.map (Padic.integerRingEquiv p).symm.toMonoidHom u,
          Padic.coe_integerRingEquiv_symm_apply p (u : ℤ_[p])⟩
    rw [dvrOrder_eq_coe_intOrder 𝒪[ℚ_[p]] hu0] at h0; exact WithTop.coe_injective h0
  rw [dvrOrder_eq_coe_intOrder 𝒪[ℚ_[p]] hx, dvrOrder_padicInt_eq_valuation p hx]
  congr 1
  conv_lhs => rw [hux]
  rw [intOrder_mul 𝒪[ℚ_[p]] hu0 (zpow_ne_zero _ hpne), huO, zero_add,
    intOrder_zpow 𝒪[ℚ_[p]] hpne, hp_ord, mul_one]

/-- Integrality of a Weierstrass curve agrees across $\mathcal{O}_{\mathbb{Q}_p}$ and
$\mathbb{Z}_p$. -/
theorem isIntegral_integerRing_iff_padicInt (W : WeierstrassCurve ℚ_[p]) :
    W.IsIntegral 𝒪[ℚ_[p]] ↔ W.IsIntegral ℤ_[p] := by
  constructor
  · rintro ⟨⟨I, hI⟩⟩
    refine ⟨⟨I.map (Padic.integerRingEquiv p).toRingHom, ?_⟩⟩
    rw [hI, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1; ext x; exact (Padic.coe_integerRingEquiv_apply p x).symm
  · rintro ⟨⟨I, hI⟩⟩
    refine ⟨⟨I.map (Padic.integerRingEquiv p).symm.toRingHom, ?_⟩⟩
    rw [hI, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1; ext x; exact (Padic.coe_integerRingEquiv_symm_apply p x).symm

/-- Minimality of a Weierstrass curve agrees across $\mathcal{O}_{\mathbb{Q}_p}$ and
$\mathbb{Z}_p$. -/
theorem isMinimal_integerRing_iff_padicInt (W : WeierstrassCurve ℚ_[p]) :
    W.IsMinimal 𝒪[ℚ_[p]] ↔ W.IsMinimal ℤ_[p] := by
  constructor
  · intro hmin
    have _ : W.IsIntegral ℤ_[p] := (isIntegral_integerRing_iff_padicInt p W).mp inferInstance
    rw [isMinimal_iff_dvrOrder_le ℤ_[p] W]
    refine ⟨inferInstance, fun C hC ↦ ?_⟩
    have _ : (C • W).IsIntegral 𝒪[ℚ_[p]] := (isIntegral_integerRing_iff_padicInt p _).mpr hC
    simpa only [dvrOrder_integerRing_eq_padicInt p] using
      ((isMinimal_iff_dvrOrder_le 𝒪[ℚ_[p]] W).mp hmin).2 C inferInstance
  · intro hmin
    have _ : W.IsIntegral 𝒪[ℚ_[p]] :=
      (isIntegral_integerRing_iff_padicInt p W).mpr inferInstance
    rw [isMinimal_iff_dvrOrder_le 𝒪[ℚ_[p]] W]
    refine ⟨inferInstance, fun C hC ↦ ?_⟩
    have _ : (C • W).IsIntegral ℤ_[p] := (isIntegral_integerRing_iff_padicInt p _).mp hC
    simpa only [dvrOrder_integerRing_eq_padicInt p] using
      ((isMinimal_iff_dvrOrder_le ℤ_[p] W).mp hmin).2 C inferInstance

/-- Multiplicative reduction agrees across $\mathcal{O}_{\mathbb{Q}_p}$ and $\mathbb{Z}_p$. -/
theorem hasMultiplicativeReduction_integerRing_iff_padicInt (W : WeierstrassCurve ℚ_[p])
    [W.IsMinimal 𝒪[ℚ_[p]]] [W.IsMinimal ℤ_[p]] :
    W.HasMultiplicativeReduction 𝒪[ℚ_[p]] ↔ W.HasMultiplicativeReduction ℤ_[p] := by
  rw [hasMultiplicativeReduction_iff_dvrOrder 𝒪[ℚ_[p]] W,
    hasMultiplicativeReduction_iff_dvrOrder ℤ_[p] W,
    dvrOrder_integerRing_eq_padicInt p, dvrOrder_integerRing_eq_padicInt p]

/-- Split multiplicative reduction agrees across $\mathcal{O}_{\mathbb{Q}_p}$ and $\mathbb{Z}_p$
for every odd prime $p$. -/
theorem hasSplitMultiplicativeReduction_integerRing_iff_padicInt (hp2 : p ≠ 2)
    (W : WeierstrassCurve ℚ_[p])
    [W.HasMultiplicativeReduction 𝒪[ℚ_[p]]] [W.HasMultiplicativeReduction ℤ_[p]] :
    W.HasSplitMultiplicativeReduction 𝒪[ℚ_[p]] ↔
      W.HasSplitMultiplicativeReduction ℤ_[p] := by
  have h2Z : (2 : ResidueField ℤ_[p]) ≠ 0 := by
    rw [← map_ofNat (IsLocalRing.residue ℤ_[p]) 2, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_two_padicInt p hp2
  have h2O : (2 : ResidueField 𝒪[ℚ_[p]]) ≠ 0 := by
    rw [← map_ofNat (IsLocalRing.residue 𝒪[ℚ_[p]]) 2, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact Padic.isUnit_two_integerRing hp2
  rw [hasSplitMultiplicativeReduction_iff_isSquare 𝒪[ℚ_[p]] W h2O,
    hasSplitMultiplicativeReduction_iff_isSquare ℤ_[p] W h2Z]
  let e := IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)
  have hmodel : (W.integralModel 𝒪[ℚ_[p]]).map (Padic.integerRingEquiv p).toRingHom =
      W.integralModel ℤ_[p] :=
    WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) (by
      dsimp only
      rw [WeierstrassCurve.map_map,
        show (algebraMap ℤ_[p] ℚ_[p]).comp (Padic.integerRingEquiv p).toRingHom =
          algebraMap 𝒪[ℚ_[p]] ℚ_[p] from RingHom.ext fun x ↦ Padic.coe_integerRingEquiv_apply p x]
      exact (baseChange_integralModel_eq 𝒪[ℚ_[p]] W).trans
        (baseChange_integralModel_eq ℤ_[p] W).symm)
  have hred : (W.reduction 𝒪[ℚ_[p]]).map e.toRingHom = W.reduction ℤ_[p] := by
    rw [WeierstrassCurve.reduction, WeierstrassCurve.reduction, WeierstrassCurve.map_map,
      ← hmodel, WeierstrassCurve.map_map]
    congr 1
  have hc4 : e (W.reduction 𝒪[ℚ_[p]]).c₄ = (W.reduction ℤ_[p]).c₄ := by
    rw [← hred, WeierstrassCurve.map_c₄]; rfl
  have hc6 : e (W.reduction 𝒪[ℚ_[p]]).c₆ = (W.reduction ℤ_[p]).c₆ := by
    rw [← hred, WeierstrassCurve.map_c₆]; rfl
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨e s, ?_⟩
    simpa [map_div₀, map_neg, hc4, hc6, map_mul] using congrArg e hs
  · rintro ⟨s, hs⟩
    exact ⟨e.symm s, e.injective (by simpa [map_div₀, map_neg, hc4, hc6, map_mul] using hs)⟩

/-- Over $\mathbb{Q}_p$ ($p \neq 2$), the specialized Tate curve $\mathrm{Tate}(q)$ is integral,
minimal, and has split multiplicative reduction over $\mathcal{O}_{\mathbb{Q}_p}$, with reduced
invariants $\overline{c}_4 = 1$ and $\overline{c}_6 = -1$. -/
theorem tateCurveAt_hasSplitMultiplicativeReduction_padic (hp2 : p ≠ 2) (q : ℚ_[p]ˣ)
    (hq : ‖(q : ℚ_[p])‖ < 1) :
    ∃ (_ : (tateCurveAt q hq).IsIntegral 𝒪[ℚ_[p]])
      (_ : (tateCurveAt q hq).IsMinimal 𝒪[ℚ_[p]])
      (_ : (tateCurveAt q hq).HasMultiplicativeReduction 𝒪[ℚ_[p]]),
      (tateCurveAt q hq).HasSplitMultiplicativeReduction 𝒪[ℚ_[p]] ∧
      ((tateCurveAt q hq).reduction 𝒪[ℚ_[p]]).c₄ = 1 ∧
      ((tateCurveAt q hq).reduction 𝒪[ℚ_[p]]).c₆ = -1 := by
  set W := tateCurveAt q hq
  have ha4_le : ‖tateCurveA₄ (q : ℚ_[p]) hq‖ ≤ 1 :=
    (norm_tateCurveA₄_le (q : ℚ_[p]) hq).trans hq.le
  have ha6_le : ‖tateCurveA₆ (q : ℚ_[p]) hq‖ ≤ 1 := by
    rw [norm_tateCurveA₆]; exact hq.le
  let a4O : 𝒪[ℚ_[p]] := ⟨tateCurveA₄ (q : ℚ_[p]) hq, by
    rw [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]; exact ha4_le⟩
  let a6O : 𝒪[ℚ_[p]] := ⟨tateCurveA₆ (q : ℚ_[p]) hq, by
    rw [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]; exact ha6_le⟩
  let I : WeierstrassCurve 𝒪[ℚ_[p]] := ⟨1, 0, 0, a4O, a6O⟩
  have hbase : W = I⁄ℚ_[p] := by
    ext
    · simp [W, I, WeierstrassCurve.baseChange]
    · simp [W, I, WeierstrassCurve.baseChange]
    · simp [W, I, WeierstrassCurve.baseChange]
    · exact (tateCurveAt_a₄ q hq)
    · exact (tateCurveAt_a₆ q hq)
  have hint : W.IsIntegral 𝒪[ℚ_[p]] := ⟨⟨I, hbase⟩⟩
  have hIeq : W.integralModel 𝒪[ℚ_[p]] = I :=
    WeierstrassCurve.map_injective (IsFractionRing.injective 𝒪[ℚ_[p]] ℚ_[p])
      ((baseChange_integralModel_eq 𝒪[ℚ_[p]] W).trans hbase)
  have hc4_norm : ‖W.c₄‖ = 1 := norm_tateCurveAt_c₄ q hq
  have hc4_ne : W.c₄ ≠ 0 := norm_pos_iff.mp (by rw [hc4_norm]; norm_num)
  have hc4_val : W.c₄.valuation = 0 := by
    have h1 := Padic.norm_eq_zpow_neg_valuation hc4_ne
    rw [hc4_norm] at h1
    have h0 := StrictMono.injective (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt))
      (h1.symm.trans (zpow_zero (p : ℝ)).symm)
    omega
  have hc4_ord : dvrOrder 𝒪[ℚ_[p]] W.c₄ = 0 := by
    rw [dvrOrder_integerRing_eq_padicInt p, dvrOrder_padicInt_eq_valuation p hc4_ne, hc4_val]; rfl
  have hmin : W.IsMinimal 𝒪[ℚ_[p]] := isMinimal_of_dvrOrder_c₄_lt_four 𝒪[ℚ_[p]] W
    (by rw [hc4_ord]; exact WithTop.coe_lt_coe.mpr (by decide))
  have hΔne : W.Δ ≠ 0 := (isUnit_tateCurveAt_Δ q hq).ne_zero
  have hΔpos : 0 < W.Δ.valuation := by
    have hlt : ‖W.Δ‖ < 1 := by rw [norm_tateCurveAt_Δ]; exact hq
    rw [Padic.norm_eq_zpow_neg_valuation hΔne] at hlt
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    by_contra hle; push Not at hle
    have hge : (1 : ℝ) ≤ (p : ℝ) ^ (-W.Δ.valuation) := one_le_zpow₀ hp1.le (by omega)
    linarith
  have hmult : W.HasMultiplicativeReduction 𝒪[ℚ_[p]] :=
    (hasMultiplicativeReduction_iff_dvrOrder 𝒪[ℚ_[p]] W).mpr
      ⟨by rw [dvrOrder_integerRing_eq_padicInt p, dvrOrder_padicInt_eq_valuation p hΔne]
          exact WithTop.coe_lt_coe.mpr hΔpos, hc4_ord⟩
  have h2O : (2 : ResidueField 𝒪[ℚ_[p]]) ≠ 0 := by
    rw [← map_ofNat (IsLocalRing.residue 𝒪[ℚ_[p]]) 2, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact Padic.isUnit_two_integerRing hp2
  have ha4_res : IsLocalRing.residue 𝒪[ℚ_[p]] a4O = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hZ : ‖(Padic.integerRingEquiv p a4O : ℚ_[p])‖ = 1 := by
      rw [← PadicInt.norm_def, ← PadicInt.isUnit_iff]
      exact hu.map (Padic.integerRingEquiv p).toRingHom
    rw [Padic.coe_integerRingEquiv_apply] at hZ
    have hlt : ‖(a4O : ℚ_[p])‖ < 1 := (norm_tateCurveA₄_le (q : ℚ_[p]) hq).trans_lt hq
    linarith
  have ha6_res : IsLocalRing.residue 𝒪[ℚ_[p]] a6O = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hZ : ‖(Padic.integerRingEquiv p a6O : ℚ_[p])‖ = 1 := by
      rw [← PadicInt.norm_def, ← PadicInt.isUnit_iff]
      exact hu.map (Padic.integerRingEquiv p).toRingHom
    rw [Padic.coe_integerRingEquiv_apply] at hZ
    have hlt : ‖(a6O : ℚ_[p])‖ < 1 := by
      change ‖tateCurveA₆ (q : ℚ_[p]) hq‖ < 1; rw [norm_tateCurveA₆]; exact hq
    linarith
  have hc4_red : (W.reduction 𝒪[ℚ_[p]]).c₄ = 1 := by
    rw [WeierstrassCurve.reduction, hIeq, WeierstrassCurve.map_c₄]
    simp [I, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha4_res]
  have hc6_red : (W.reduction 𝒪[ℚ_[p]]).c₆ = -1 := by
    rw [WeierstrassCurve.reduction, hIeq, WeierstrassCurve.map_c₆]
    simp [I, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, ha4_res, ha6_res]
  have hsplit : W.HasSplitMultiplicativeReduction 𝒪[ℚ_[p]] := by
    rw [hasSplitMultiplicativeReduction_iff_isSquare 𝒪[ℚ_[p]] W h2O, hc4_red, hc6_red]
    exact ⟨1, by norm_num⟩
  exact ⟨hint, hmin, hmult, hsplit, hc4_red, hc6_red⟩

/-- Every multiplicative elliptic curve over $\mathbb{Q}_p$ satisfies $1 < \|j(E)\|_p$. -/
theorem one_lt_norm_j_of_hasMultiplicativeReduction (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p]) : 1 < ‖E.j‖ := by
  have ⟨_, hj_neg⟩ := dvrOrder_j_eq_neg_Δ_of_multiplicative ℤ_[p] E hmult
  have hjne : E.j ≠ 0 := fun h0 ↦ by
    rw [h0, dvrOrder_zero] at hj_neg; exact not_lt_of_ge le_top hj_neg
  rw [dvrOrder_padicInt_eq_valuation p hjne] at hj_neg
  have hvneg : E.j.valuation < 0 := WithTop.coe_lt_coe.mp hj_neg
  rw [Padic.norm_eq_zpow_neg_valuation hjne]
  exact one_lt_zpow₀ (by exact_mod_cast hp.out.one_lt) (by omega)

/-- Canonical Néron–Tate parameter $q_E \in \mathbb{Q}_p^\times$ of a multiplicative curve
$E / \mathbb{Q}_p$. -/
@[expose] noncomputable def neronTateParam (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p]) : ℚ_[p]ˣ :=
  tateParameterOfJ E.j (one_lt_norm_j_of_hasMultiplicativeReduction p E hmult)

/-- The Néron–Tate parameter satisfies $\|q_E\|_p < 1$. -/
theorem norm_neronTateParam_lt_one (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p]) :
    ‖(neronTateParam p E hmult : ℚ_[p])‖ < 1 :=
  norm_tateParameterOfJ_lt_one E.j (one_lt_norm_j_of_hasMultiplicativeReduction p E hmult)

/-- The Tate curve at `neronTateParam p E hmult` matches $j(E)$. -/
theorem j_tateCurveAt_neronTateParam (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p]) :
    (tateCurveAt (neronTateParam p E hmult) (norm_neronTateParam_lt_one p E hmult)).j = E.j :=
  j_tateCurveAt_tateParameterOfJ E.j (one_lt_norm_j_of_hasMultiplicativeReduction p E hmult)

/-- Exact valuation $v_p(q_E) = v_p(\Delta_{\min}(E)) \ge 1$. -/
theorem valuation_neronTateParam_eq_minimalDiscVal (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p]) :
    (neronTateParam p E hmult : ℚ_[p]).valuation = (minimalDiscVal ℤ_[p] E : ℤ) ∧
      1 ≤ (neronTateParam p E hmult : ℚ_[p]).valuation := by
  have hjnorm := one_lt_norm_j_of_hasMultiplicativeReduction p E hmult
  have hjne : E.j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hjnorm)
  have hnorm : ‖(neronTateParam p E hmult : ℚ_[p])‖ = ‖E.j‖⁻¹ := norm_tateParameterOfJ E.j hjnorm
  rw [Padic.norm_eq_zpow_neg_valuation (neronTateParam p E hmult).ne_zero,
    Padic.norm_eq_zpow_neg_valuation hjne, ← zpow_neg, neg_neg] at hnorm
  have hvq : (neronTateParam p E hmult : ℚ_[p]).valuation = -E.j.valuation := by
    have := StrictMono.injective
      (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt)) hnorm; omega
  have ⟨hj_eq, _⟩ := dvrOrder_j_eq_neg_Δ_of_multiplicative ℤ_[p] E hmult
  rw [dvrOrder_padicInt_eq_valuation p hjne] at hj_eq
  have hjval : E.j.valuation = -intOrder ℤ_[p] E.Δ := WithTop.coe_injective hj_eq
  have hΔne : (E.integralModel ℤ_[p]).Δ ≠ 0 := fun h0 ↦
    E.isUnit_Δ.ne_zero (by rw [← integralModel_Δ_eq ℤ_[p] E, h0, map_zero])
  have hΔord : intOrder ℤ_[p] E.Δ = (minimalDiscVal ℤ_[p] E : ℤ) := by
    have h := dvrOrder_algebraMap_of_ne_zero ℤ_[p] (K := ℚ_[p]) hΔne
    rw [integralModel_Δ_eq ℤ_[p] E, dvrOrder_eq_coe_intOrder ℤ_[p] E.isUnit_Δ.ne_zero,
      ← minimalDiscVal_eq_of_isMinimal ℤ_[p] E] at h
    exact WithTop.coe_injective h
  have hΔpos := ((hasMultiplicativeReduction_iff_dvrOrder ℤ_[p] E).mp hmult).1
  rw [dvrOrder_eq_coe_intOrder ℤ_[p] E.isUnit_Δ.ne_zero, ← WithTop.coe_zero,
    WithTop.coe_lt_coe] at hΔpos
  exact ⟨by omega, by omega⟩

/-- Kodaira–Néron invariants of a multiplicative curve over $\mathbb{Q}_p$: fiber type $I_n$
with $n = v_p(q_E)$, tame conductor exponent $1$, and component group order $v_p(q_E)$. -/
theorem kodairaInvariants_of_neronTateParam (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p]) :
    ∃ n : ℕ+, (n : ℤ) = (neronTateParam p E hmult : ℚ_[p]).valuation ∧
      tameConductorExp (.In n) = 1 ∧ geomComponentOrder (.In n) = minimalDiscVal ℤ_[p] E ∧
      numComponents (.In n) = minimalDiscVal ℤ_[p] E := by
  have ⟨hv_eq, hv_pos⟩ := valuation_neronTateParam_eq_minimalDiscVal p E hmult
  exact ⟨⟨minimalDiscVal ℤ_[p] E, by omega⟩, hv_eq.symm, rfl, rfl, rfl⟩

end ConcreteTateParameter

end MonodromyPairingAndTateParam

/-! ### 3. Canonical Twisted Tate-Curve Local Galois Isomorphism over $\mathbb{Q}_p$ -/

section CurveTateModuleIso

/-- A change of variables $C$ over $K$ induces a Galois-equivariant $\mathbb{Z}_\ell$-linear
equivalence of $\ell$-adic Tate modules $T_\ell(C \cdot W) \simeq T_\ell(W)$. -/
noncomputable def tateModuleVariableChangeEquiv {K M : Type*} [Field K] [Field M] [DecidableEq M]
    [Algebra K M] (W : WeierstrassCurve K) (C : VariableChange K) (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation.Equiv
      ((C • W).tateModuleGaloisRepresentation (K := M) ℓ)
      (W.tateModuleGaloisRepresentation (K := M) ℓ) :=
  Representation.Equiv.mk (TateModule.mapLinearEquiv (W.pointEquivVariableChange M C)) fun σ ↦
    LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TateModule.mapLinearEquiv_apply,
        TateModule.proj_map, TateModule.levelMap_apply, coe_proj_tateModuleGaloisRepresentation]
      exact (W.map_pointEquivVariableChange (K := M) (L := M) C σ.toAlgHom _).symm

/-- Quadratic-twist Tate-module equivalence $T_\ell(W^{(L)}) \simeq_{\mathbb{Z}_\ell} T_\ell(W)$
intertwining the Galois action up to the quadratic character $\chi_L$. -/
noncomputable def quadraticTwistTateEquiv {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [DecidableEq M] (W : WeierstrassCurve K)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    TateModule ℓ ((W.quadraticTwist L)⁄M).toAffine.Point ≃ₗ[ℤ_[ℓ]]
      TateModule ℓ (W⁄M).toAffine.Point :=
  TateModule.mapLinearEquiv (W.quadraticTwistPointEquiv L M)

/-- The quadratic-twist Tate-module equivalence is continuous and twists the Galois action by
$\chi_L(\sigma|_L) \in \{\pm 1\}$. -/
theorem quadraticTwistTateEquiv_spec {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [DecidableEq M] (W : WeierstrassCurve K)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (quadraticTwistTateEquiv (L := L) (M := M) W ℓ) ∧
    ∀ (σ : M ≃ₐ[K] M) (x),
      quadraticTwistTateEquiv (L := L) (M := M) W ℓ
          ((W.quadraticTwist L).tateModuleGaloisRepresentation ℓ σ x) =
        (Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) : ℤ) •
          W.tateModuleGaloisRepresentation ℓ σ
            (quadraticTwistTateEquiv (L := L) (M := M) W ℓ x) := by
  refine ⟨(TateModule.continuous_map (p := ℓ)
      (W.quadraticTwistPointEquiv L M).toAddMonoidHom).congr fun x ↦
        (TateModule.mapLinearEquiv_apply _ x).symm, fun σ x ↦ ?_⟩
  apply TateModule.ext; intro n; apply Subtype.ext
  simp only [quadraticTwistTateEquiv, TateModule.mapLinearEquiv_apply, TateModule.proj_map,
    TateModule.levelMap_apply, coe_proj_tateModuleGaloisRepresentation, map_zsmul,
    AddSubgroup.coe_zsmul]
  exact W.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map L M σ _

private lemma exists_normalized_sq_generator (p : ℕ) [hp : Fact p.Prime]
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [Algebra.IsQuadraticExtension ℚ_[p] L] :
    ∃ (ω : L) (d : 𝒪[ℚ_[p]]), ω ∉ Set.range (algebraMap ℚ_[p] L) ∧
      ω ^ 2 = algebraMap ℚ_[p] L (d : ℚ_[p]) ∧ Algebra.trace ℚ_[p] L ω = 0 ∧
      Algebra.norm ℚ_[p] ω = -(d : ℚ_[p]) ∧ (IsUnit d ∨ (d : ℚ_[p]).valuation = 1) := by
  have h2ne : (2 : ℚ_[p]) ≠ 0 := by norm_num
  obtain ⟨x, hx⟩ : ∃ x : L, x ∉ Set.range (algebraMap ℚ_[p] L) := by
    by_contra h; push Not at h
    have htop : (⊥ : IntermediateField ℚ_[p] L) = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ IntermediateField.mem_bot.mpr (h y)
    have h1 := congrArg (fun F : IntermediateField ℚ_[p] L ↦ Module.finrank ℚ_[p] F) htop
    rw [IntermediateField.finrank_bot,
      (IntermediateField.topEquiv (F := ℚ_[p]) (E := L)).toLinearEquiv.finrank_eq,
      Algebra.IsQuadraticExtension.finrank_eq_two] at h1
    omega
  let t : ℚ_[p] := Algebra.trace ℚ_[p] L x / 2
  let θ : L := x - algebraMap ℚ_[p] L t
  have hθnot : θ ∉ Set.range (algebraMap ℚ_[p] L) := fun ⟨c, hc⟩ ↦
    hx ⟨c + t, by rw [map_add, hc]; ring⟩
  have hθtr : Algebra.trace ℚ_[p] L θ = 0 := by
    have htr1 : Algebra.trace ℚ_[p] L (algebraMap ℚ_[p] L t) = 2 * t := by
      rw [Algebra.trace_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two, nsmul_eq_mul]
      norm_num
    simp only [θ, map_sub, htr1, t]; field_simp [h2ne]; ring
  have hθsq : θ ^ 2 = algebraMap ℚ_[p] L (-Algebra.norm ℚ_[p] θ) := by
    have hp := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ_[p] θ
    rw [hθtr, zero_smul, sub_zero] at hp
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left hp
  set a : ℚ_[p] := -Algebra.norm ℚ_[p] θ
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hθsq; exact hθnot ⟨0, by rw [map_zero, sq_eq_zero_iff.mp hθsq]⟩
  let k : ℤ := a.valuation / 2; let r : ℤ := a.valuation % 2
  have hkr : a.valuation = 2 * k + r := by omega
  have hr01 : r = 0 ∨ r = 1 := by omega
  let sc : ℚ_[p] := (p : ℚ_[p]) ^ (-k)
  have hsc0 : sc ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let ω : L := algebraMap ℚ_[p] L sc * θ
  let dK : ℚ_[p] := sc ^ 2 * a
  have hdK_ne : dK ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsc0) ha0
  have hdK_val : dK.valuation = r := by
    rw [show dK = ((p : ℚ_[p]) ^ (-k)) ^ 2 * a from rfl,
      Padic.valuation_mul (pow_ne_zero 2 hsc0) ha0, Padic.valuation_pow, Padic.valuation_zpow,
      Padic.valuation_p]; omega
  have hdK_norm : ‖dK‖ ≤ 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hdK_ne, hdK_val]
    rcases hr01 with hr | hr <;> rw [hr]
    · simp
    · rw [zpow_neg_one]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
  let d : 𝒪[ℚ_[p]] := ⟨dK, by
    rw [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]; exact hdK_norm⟩
  refine ⟨ω, d, fun ⟨c, hc⟩ ↦ hθnot ⟨sc⁻¹ * c, by
      rw [map_mul, hc]; change algebraMap ℚ_[p] L sc⁻¹ * (algebraMap ℚ_[p] L sc * θ) = θ
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsc0, map_one, one_mul]⟩,
    by change (algebraMap ℚ_[p] L sc * θ) ^ 2 = algebraMap ℚ_[p] L (sc ^ 2 * a)
       rw [mul_pow, hθsq, ← map_pow, ← map_mul],
    by rw [show ω = sc • θ from (Algebra.smul_def sc θ).symm, map_smul, hθtr, smul_zero],
    by change Algebra.norm ℚ_[p] (algebraMap ℚ_[p] L sc * θ) = -(sc ^ 2 * (-Algebra.norm ℚ_[p] θ))
       rw [map_mul, Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two]; ring, ?_⟩
  rcases hr01 with hr | hr
  · left
    have h1 : ‖(d : ℚ_[p])‖ = 1 := by
      change ‖dK‖ = 1; rw [Padic.norm_eq_zpow_neg_valuation hdK_ne, hdK_val, hr]; simp
    have hZ : IsUnit (Padic.integerRingEquiv p d) :=
      PadicInt.isUnit_iff.mpr (by
        rw [PadicInt.norm_def, Padic.coe_integerRingEquiv_apply]; exact h1)
    simpa using hZ.map (Padic.integerRingEquiv p).symm
  · right; exact hdK_val.trans hr

/-- **Unramifiedness & nonsplitness of multiplicative Tate twists**: over $\mathbb{Q}_p$
($p \neq 2$), if a multiplicative elliptic curve $E$ is $\mathbb{Q}_p$-isomorphic to
$\mathrm{Tate}(q)^{(L)}$ for a quadratic subextension $L \subset \overline{\mathbb{Q}}_p$, then
$L/\mathbb{Q}_p$ is **unramified** and $E$ has **nonsplit** multiplicative reduction. -/
theorem isUnramified_and_nonsplit_of_smul_eq_tateCurve_quadraticTwist
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (q : ℚ_[p]ˣ) (hq : ‖(q : ℚ_[p])‖ < 1)
    (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic] [E.IsMinimal ℤ_[p]]
    (hmult : E.HasMultiplicativeReduction ℤ_[p])
    (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [Algebra.IsQuadraticExtension ℚ_[p] L]
    (C : VariableChange ℚ_[p]) (hCE : C • E = (tateCurveAt q hq).quadraticTwist L) :
    let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    have _ := finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    IsUnramified ℚ_[p] L ∧ ¬ E.HasSplitMultiplicativeReduction ℤ_[p] := by
  let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  let _ := finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  have _ := finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
  obtain ⟨ω, d, hωnot, hωsq, hωtr, hωnorm, hd_case⟩ := exists_normalized_sq_generator p L
  set Eq := tateCurveAt q hq
  obtain ⟨hEq_int, hEq_min, hEq_mult, hEq_split, hc4Eq_red, hc6Eq_red⟩ :=
    tateCurveAt_hasSplitMultiplicativeReduction_padic p hp2 q hq
  obtain ⟨C₁, hC₁⟩ := Eq.exists_smul_quadraticTwist_eq hωnot
  rw [hωtr, hωnorm] at hC₁
  set E' := Eq.quadraticTwistOf 0 (-(d : ℚ_[p]))
  have hC₂ : (C₁ * C) • E = E' := by rw [mul_smul, hCE, hC₁]
  have hE'_base :
      E' = ((Eq.integralModel 𝒪[ℚ_[p]]).quadraticTwistOf 0 (-d))⁄ℚ_[p] := by
    have hEq_base : Eq = (Eq.integralModel 𝒪[ℚ_[p]])⁄ℚ_[p] :=
      (baseChange_integralModel_eq 𝒪[ℚ_[p]] Eq).symm
    have ha₁ := congrArg WeierstrassCurve.a₁ hEq_base
    have ha₂ := congrArg WeierstrassCurve.a₂ hEq_base
    have ha₃ := congrArg WeierstrassCurve.a₃ hEq_base
    have ha₄ := congrArg WeierstrassCurve.a₄ hEq_base
    have ha₆ := congrArg WeierstrassCurve.a₆ hEq_base
    ext <;> simp [E', WeierstrassCurve.baseChange, ha₁, ha₂, ha₃, ha₄, ha₆] <;> rfl
  have hE'_int : E'.IsIntegral 𝒪[ℚ_[p]] := ⟨⟨_, hE'_base⟩⟩
  have _ : E'.IsElliptic := by rw [← hC₂]; infer_instance
  have hc4_Eq : dvrOrder 𝒪[ℚ_[p]] Eq.c₄ = 0 :=
    ((hasMultiplicativeReduction_iff_dvrOrder 𝒪[ℚ_[p]] Eq).mp hEq_mult).2
  have hc4_E' : E'.c₄ = (4 * (d : ℚ_[p])) ^ 2 * Eq.c₄ := by
    simp only [E', c₄_quadraticTwistOf]; ring
  have h2u : IsUnit (2 : 𝒪[ℚ_[p]]) := Padic.isUnit_two_integerRing hp2
  have h4u : IsUnit (4 : 𝒪[ℚ_[p]]) := by
    rw [show (4 : 𝒪[ℚ_[p]]) = 2 * 2 by norm_num]; exact h2u.mul h2u
  have h4ord : dvrOrder 𝒪[ℚ_[p]] (4 : ℚ_[p]) = 0 :=
    (dvrOrder_eq_zero_iff 𝒪[ℚ_[p]]).mpr ⟨h4u.unit, map_ofNat _ 4⟩
  have _ : E.IsMinimal 𝒪[ℚ_[p]] := (isMinimal_integerRing_iff_padicInt p E).mpr inferInstance
  have hmultO : E.HasMultiplicativeReduction 𝒪[ℚ_[p]] :=
    (hasMultiplicativeReduction_integerRing_iff_padicInt p E).mpr hmult
  have hd_unit : IsUnit d := by
    rcases hd_case with hu | hval1
    · exact hu
    · exfalso
      have hdne : (d : ℚ_[p]) ≠ 0 := fun h0 ↦ by rw [h0, Padic.valuation_zero] at hval1; omega
      have hc4_ord : dvrOrder 𝒪[ℚ_[p]] E'.c₄ = (2 : ℤ) := by
        rw [hc4_E', dvrOrder_mul, dvrOrder_pow, dvrOrder_mul, h4ord, zero_add,
          dvrOrder_integerRing_eq_padicInt p, dvrOrder_padicInt_eq_valuation p hdne, hval1,
          hc4_Eq, add_zero]; rfl
      have _ : E'.IsMinimal 𝒪[ℚ_[p]] := isMinimal_of_dvrOrder_c₄_lt_four 𝒪[ℚ_[p]] E'
        (by rw [hc4_ord]; exact WithTop.coe_lt_coe.mpr (by decide))
      obtain ⟨u, hu, _⟩ := existsUnique_variableChange_of_isMinimal 𝒪[ℚ_[p]] hC₂
      have hc4_eq := dvrOrder_variableChange_c₄ 𝒪[ℚ_[p]] (C₁ * C) E
      rw [hC₂, hc4_ord, ((hasMultiplicativeReduction_iff_dvrOrder 𝒪[ℚ_[p]] E).mp hmultO).2]
        at hc4_eq
      have hu0 : uOrder 𝒪[ℚ_[p]] (C₁ * C) = 0 := by
        have h0 : dvrOrder 𝒪[ℚ_[p]] ((C₁ * C).u : ℚ_[p]) = 0 :=
          (dvrOrder_eq_zero_iff 𝒪[ℚ_[p]]).mpr
            ⟨u.u, by
              simpa [VariableChange.baseChange] using
                congrArg Units.val (congrArg VariableChange.u hu)⟩
        rw [dvrOrder_eq_coe_intOrder 𝒪[ℚ_[p]] (C₁ * C).u.ne_zero] at h0
        exact WithTop.coe_injective h0
      rw [hu0] at hc4_eq; norm_num at hc4_eq
  obtain ⟨B, -, hB1, hBtr, hBnm⟩ :=
    TauCeti.exists_basis_integerRing_of_sq_eq_of_isUnit h2u hd_unit hωnot hωsq
  let ωO : 𝒪[L] := B 1
  have htrO : Algebra.trace 𝒪[ℚ_[p]] 𝒪[L] ωO = 0 :=
    Subtype.ext (by rw [TauCeti.coe_trace_integerRing, ZeroMemClass.coe_zero]; exact hBtr)
  have hnmO : Algebra.norm 𝒪[ℚ_[p]] ωO = -d :=
    Subtype.ext (by rw [TauCeti.coe_norm_integerRing, NegMemClass.coe_neg]; exact hBnm)
  have hdiscU :
      IsUnit (Algebra.trace 𝒪[ℚ_[p]] 𝒪[L] ωO ^ 2 - 4 * Algebra.norm 𝒪[ℚ_[p]] ωO) := by
    rw [htrO, hnmO]; simpa [sub_neg_eq_add] using h4u.mul hd_unit
  refine ⟨TauCeti.isUnramified_of_isUnit_discrim hdiscU, fun hsplit ↦ ?_⟩
  have hsplitO := (hasSplitMultiplicativeReduction_integerRing_iff_padicInt p hp2 E).mpr hsplit
  have h4d_u : IsUnit ((4 : 𝒪[ℚ_[p]]) * d) := h4u.mul hd_unit
  have hd_ord : dvrOrder 𝒪[ℚ_[p]] (d : ℚ_[p]) = 0 :=
    (dvrOrder_eq_zero_iff 𝒪[ℚ_[p]]).mpr ⟨hd_unit.unit, rfl⟩
  have hc4_0 : dvrOrder 𝒪[ℚ_[p]] E'.c₄ = 0 := by
    rw [hc4_E', dvrOrder_mul, dvrOrder_pow, dvrOrder_mul, h4ord, zero_add, hd_ord, hc4_Eq]; simp
  have _ : E'.IsMinimal 𝒪[ℚ_[p]] := isMinimal_of_dvrOrder_c₄_lt_four 𝒪[ℚ_[p]] E'
    (by rw [hc4_0]; exact WithTop.coe_lt_coe.mpr (by decide))
  have hsplitE' := hsplitO.of_isMinimal_smul 𝒪[ℚ_[p]] (C₁ * C) hC₂
  have h2res : (2 : ResidueField 𝒪[ℚ_[p]]) ≠ 0 := by
    rw [← map_ofNat (IsLocalRing.residue 𝒪[ℚ_[p]]) 2, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]; exact h2u
  obtain ⟨s₁, hs₁⟩ :=
    (hasSplitMultiplicativeReduction_iff_isSquare 𝒪[ℚ_[p]] E' h2res).mp hsplitE'
  have hI_E' :
      E'.integralModel 𝒪[ℚ_[p]] = (Eq.integralModel 𝒪[ℚ_[p]]).quadraticTwistOf 0 (-d) :=
    WeierstrassCurve.map_injective (IsFractionRing.injective 𝒪[ℚ_[p]] ℚ_[p])
      ((baseChange_integralModel_eq 𝒪[ℚ_[p]] E').trans hE'_base)
  have hc4r : (E'.reduction 𝒪[ℚ_[p]]).c₄ = (IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d)) ^ 2 := by
    simp only [WeierstrassCurve.reduction, hI_E', WeierstrassCurve.map_c₄, c₄_quadraticTwistOf,
      zero_pow two_ne_zero, mul_neg, sub_neg_eq_add, zero_add]
    change (IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d)) ^ 2 * (Eq.reduction 𝒪[ℚ_[p]]).c₄ = _
    rw [hc4Eq_red, mul_one]
  have hc6r : (E'.reduction 𝒪[ℚ_[p]]).c₆ = -(IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d)) ^ 3 := by
    simp only [WeierstrassCurve.reduction, hI_E', WeierstrassCurve.map_c₆, c₆_quadraticTwistOf,
      zero_pow two_ne_zero, mul_neg, sub_neg_eq_add, zero_add]
    change (IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d)) ^ 3 * (Eq.reduction 𝒪[ℚ_[p]]).c₆ = _
    rw [hc6Eq_red, mul_neg, mul_one]
  have h4dr : IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h4d_u
  have hsqd : IsSquare (IsLocalRing.residue 𝒪[ℚ_[p]] d) := by
    refine ⟨s₁ / 2, ?_⟩
    rw [hc4r, hc6r, neg_neg, show (IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d)) ^ 3 /
      (IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d)) ^ 2 = IsLocalRing.residue 𝒪[ℚ_[p]] (4 * d) by
        field_simp [h4dr], map_mul, map_ofNat] at hs₁
    field_simp [h2res]
    linear_combination hs₁
  obtain ⟨r₀, hr₀⟩ := hsqd
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r₀
  have hrmem : r ^ 2 + 0 * r + -d ∈ 𝓂[ℚ_[p]] := (IsLocalRing.residue_eq_zero_iff _).mp (by
    rw [zero_mul, add_zero, ← sub_eq_add_neg, map_sub, map_pow, sq, hr₀, sub_self])
  have hrootO : ωO ^ 2 + algebraMap 𝒪[ℚ_[p]] 𝒪[L] 0 * ωO + algebraMap 𝒪[ℚ_[p]] 𝒪[L] (-d) = 0 := by
    have hroot := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero 𝒪[ℚ_[p]] ωO
    rw [htrO, hnmO, zero_smul, sub_zero] at hroot
    simpa only [map_zero, zero_mul, add_zero] using hroot
  obtain ⟨s, hs⟩ := TauCeti.HenselianRing.mem_range_algebraMap_of_isUnit_discrim
    (R := 𝒪[ℚ_[p]]) (S := 𝒪[L]) (I := 𝓂[ℚ_[p]]) (b := 0) (c := -d) (t := r)
    (by simpa [sub_neg_eq_add] using h4d_u) hrmem (x := ωO) hrootO
  exact hωnot ⟨(s : ℚ_[p]), by
    rw [← Valuation.HasExtension.val_algebraMap (vA := ValuativeRel.valuation L), hs, hB1]⟩

/-- **Local Tate uniformization dichotomy over $\mathbb{Q}_p$ ($p \neq 2$)**: every multiplicative
elliptic curve $E/\mathbb{Q}_p$ is $\mathbb{Q}_p$-isomorphic to $\mathrm{Tate}(q_E)$ (split) or
an unramified quadratic twist $\mathrm{Tate}(q_E)^{(L)}$ (nonsplit). -/
theorem exists_unramifiedTwist_tateCurve_of_hasMultiplicativeReduction
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p]) :
    let q := neronTateParam p E hmult
    let hq := norm_neronTateParam_lt_one p E hmult
    (E.HasSplitMultiplicativeReduction ℤ_[p] ∧
      ∃ C : VariableChange ℚ_[p], C • E = tateCurveAt q hq) ∨
    (¬ E.HasSplitMultiplicativeReduction ℤ_[p] ∧
      ∃ (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
        (_ : Algebra.IsQuadraticExtension ℚ_[p] L),
        (let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
         let _ := finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
         have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
           (AlgebraicClosure ℚ_[p]) L
         have _ := finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
         IsUnramified ℚ_[p] L) ∧
        ∃ C : VariableChange ℚ_[p], C • E = (tateCurveAt q hq).quadraticTwist L) := by
  intro q hq
  have hjnorm := one_lt_norm_j_of_hasMultiplicativeReduction p E hmult
  have hjEq := j_tateCurveAt_neronTateParam p E hmult
  have hj0 : (tateCurveAt q hq).j ≠ 0 := by
    rw [hjEq]; exact norm_pos_iff.mp (zero_lt_one.trans hjnorm)
  have hj1728 : (tateCurveAt q hq).j ≠ 1728 := fun h ↦ by
    rw [hjEq] at h
    have hle : ‖(1728 : ℚ_[p])‖ ≤ 1 := by
      rw [show (1728 : ℚ_[p]) = ((1728 : ℤ_[p]) : ℚ_[p]) from rfl, ← PadicInt.norm_def]
      exact PadicInt.norm_le_one _
    rw [← h] at hle; linarith
  rcases (tateCurveAt q hq).exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
      (Ω := AlgebraicClosure ℚ_[p]) hj0 hj1728 E hjEq.symm with ⟨C, hC⟩ | ⟨L, hL, C, hC⟩
  · left
    obtain ⟨_, _, _, hEq_split, _, _⟩ :=
      tateCurveAt_hasSplitMultiplicativeReduction_padic p hp2 q hq
    have _ : E.IsMinimal 𝒪[ℚ_[p]] := (isMinimal_integerRing_iff_padicInt p E).mpr inferInstance
    have _ : E.HasMultiplicativeReduction 𝒪[ℚ_[p]] :=
      (hasMultiplicativeReduction_integerRing_iff_padicInt p E).mpr hmult
    have hsplitO := hEq_split.of_isMinimal_smul 𝒪[ℚ_[p]] C⁻¹ (by rw [← hC, inv_smul_smul])
    exact ⟨(hasSplitMultiplicativeReduction_integerRing_iff_padicInt p hp2 E).mp hsplitO, C, hC⟩
  · right
    obtain ⟨hunram, hnonsplit⟩ :=
      isUnramified_and_nonsplit_of_smul_eq_tateCurve_quadraticTwist p hp2 q hq E hmult L C hC
    exact ⟨hnonsplit, L, hL, hunram, C, hC⟩

private lemma tateModule_cast_equivariant {K M : Type*} [Field K] [Field M] [DecidableEq M]
    [Algebra K M] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : M ≃ₐ[K] M) (x : TateModule ℓ (W₁⁄M).toAffine.Point) :
    TateModule.mapLinearEquiv (p := ℓ)
        (AddEquiv.cast (M := fun V : WeierstrassCurve M ↦ V.toAffine.Point)
          (congrArg (fun W ↦ W⁄M) h))
        (W₁.tateModuleGaloisRepresentation ℓ σ x) =
      W₂.tateModuleGaloisRepresentation ℓ σ
        (TateModule.mapLinearEquiv (p := ℓ)
          (AddEquiv.cast (M := fun V : WeierstrassCurve M ↦ V.toAffine.Point)
            (congrArg (fun W ↦ W⁄M) h)) x) := by
  subst h
  apply TateModule.ext; intro n; apply Subtype.ext
  simp [TateModule.mapLinearEquiv_apply, TateModule.proj_map, TateModule.levelMap_apply]

/-- **Canonical twisted Tate-curve local Galois isomorphism over $\mathbb{Q}_p$**: for every odd
prime $p$, every multiplicative elliptic curve $E/\mathbb{Q}_p$, and every prime $\ell$
(including $\ell = p$), there exist an unramified character
$\psi_{\mathrm{unr}} : G_{\mathbb{Q}_p} \to \{\pm 1\}$ (trivial on inertia, and trivial globally
iff $E$ is split multiplicative) and a continuous $\mathbb{Z}_\ell$-linear isomorphism
$\Phi : T_\ell(E) \simeq_{\mathbb{Z}_\ell} T_\ell(\mathrm{Tate}(q_E))$ satisfying
$\Phi(\rho_{E,\ell}(\sigma) x) = \psi_{\mathrm{unr}}(\sigma) \cdot
\rho_{\mathrm{Tate}(q_E),\ell}(\sigma)(\Phi x)$. -/
theorem twisted_tate_galois_isomorphism_of_hasMultiplicativeReduction
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    [E.IsMinimal ℤ_[p]] (hmult : E.HasMultiplicativeReduction ℤ_[p])
    (ℓ : ℕ) [Fact ℓ.Prime] [DecidableEq (AlgebraicClosure ℚ_[p])] :
    let q := neronTateParam p E hmult
    let hq := norm_neronTateParam_lt_one p E hmult
    ∃ (ψ : (AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) →* ℤˣ)
      (Φ : TateModule ℓ (E⁄(AlgebraicClosure ℚ_[p])).toAffine.Point ≃ₗ[ℤ_[ℓ]]
        TateModule ℓ ((tateCurveAt q hq)⁄(AlgebraicClosure ℚ_[p])).toAffine.Point),
      Continuous Φ ∧ (∀ σ ∈ inertiaSubgroup ℚ_[p], ψ σ = 1) ∧
      (ψ = 1 ↔ E.HasSplitMultiplicativeReduction ℤ_[p]) ∧
      ∀ (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) (x),
        Φ (E.tateModuleGaloisRepresentation ℓ σ x) =
          (ψ σ : ℤ) • (tateCurveAt q hq).tateModuleGaloisRepresentation ℓ σ (Φ x) := by
  intro q hq
  rcases exists_unramifiedTwist_tateCurve_of_hasMultiplicativeReduction p hp2 E hmult with
    ⟨hsplit, C, hC⟩ | ⟨hnonsplit, L, hL, hunram, C, hC⟩
  · let eC := tateModuleVariableChangeEquiv (M := AlgebraicClosure ℚ_[p]) E C ℓ
    let eCast := AddEquiv.cast (M := fun V : WeierstrassCurve _ ↦ V.toAffine.Point)
      (congrArg (fun W ↦ W⁄(AlgebraicClosure ℚ_[p])) hC)
    let eEq := TateModule.mapLinearEquiv (p := ℓ) eCast
    let Φ := eC.toLinearEquiv.symm.trans eEq
    have heC_symm : ∀ x, TateModule.map (p := ℓ)
        (E.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C).symm.toAddMonoidHom x =
        eC.toLinearEquiv.symm x := fun x ↦ eC.toLinearEquiv.injective (by
      rw [LinearEquiv.apply_symm_apply]
      change TateModule.mapLinearEquiv (p := ℓ)
        (E.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C) _ = x
      rw [← TateModule.mapLinearEquiv_apply]
      apply TateModule.ext; intro n; apply Subtype.ext
      simp [TateModule.proj_map, TateModule.levelMap_apply])
    have hcont : Continuous Φ :=
      ((TateModule.continuous_map (p := ℓ) eCast.toAddMonoidHom).congr fun x ↦
          (TateModule.mapLinearEquiv_apply _ x).symm).comp
        ((TateModule.continuous_map (p := ℓ)
          (E.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C).symm.toAddMonoidHom).congr
          heC_symm)
    refine ⟨1, Φ, hcont, fun _ _ ↦ rfl, iff_of_true rfl hsplit, fun σ x ↦ ?_⟩
    simp only [MonoidHom.one_apply, Units.val_one, one_zsmul, Φ, LinearEquiv.trans_apply]
    have h1 : eC.toLinearEquiv.symm (E.tateModuleGaloisRepresentation ℓ σ x) =
        (C • E).tateModuleGaloisRepresentation ℓ σ (eC.toLinearEquiv.symm x) :=
      eC.toLinearEquiv.injective (by
        have h := (LinearMap.congr_fun (eC.isIntertwining' σ) (eC.toLinearEquiv.symm x)).symm
        change (E.tateModuleGaloisRepresentation ℓ σ)
            (eC.toLinearEquiv (eC.toLinearEquiv.symm x)) =
          eC.toLinearEquiv
            ((C • E).tateModuleGaloisRepresentation ℓ σ (eC.toLinearEquiv.symm x)) at h
        rw [LinearEquiv.apply_symm_apply] at h ⊢
        exact h)
    rw [h1]
    exact tateModule_cast_equivariant hC ℓ σ (eC.toLinearEquiv.symm x)
  · let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    let _ := finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    have _ := finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) L
    have _ : IsUnramified ℚ_[p] L := hunram
    have _ : Algebra.IsSeparable ℚ_[p] L := inferInstance
    let eC := tateModuleVariableChangeEquiv (M := AlgebraicClosure ℚ_[p]) E C ℓ
    let eCast := AddEquiv.cast (M := fun V : WeierstrassCurve _ ↦ V.toAffine.Point)
      (congrArg (fun W ↦ W⁄(AlgebraicClosure ℚ_[p])) hC)
    let eEq := TateModule.mapLinearEquiv (p := ℓ) eCast
    let eTw :=
      quadraticTwistTateEquiv (L := L) (M := AlgebraicClosure ℚ_[p]) (tateCurveAt q hq) ℓ
    let Φ := (eC.toLinearEquiv.symm.trans eEq).trans eTw
    let ψ : (AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) →* ℤˣ :=
      (Algebra.IsQuadraticExtension.quadraticCharacter ℚ_[p] L).comp
        (AlgEquiv.restrictNormalHom L)
    obtain ⟨hcontTw, hgalTw⟩ :=
      quadraticTwistTateEquiv_spec (L := L) (M := AlgebraicClosure ℚ_[p]) (tateCurveAt q hq) ℓ
    have heC_symm : ∀ x, TateModule.map (p := ℓ)
        (E.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C).symm.toAddMonoidHom x =
        eC.toLinearEquiv.symm x := fun x ↦ eC.toLinearEquiv.injective (by
      rw [LinearEquiv.apply_symm_apply]
      change TateModule.mapLinearEquiv (p := ℓ)
        (E.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C) _ = x
      rw [← TateModule.mapLinearEquiv_apply]
      apply TateModule.ext; intro n; apply Subtype.ext
      simp [TateModule.proj_map, TateModule.levelMap_apply])
    have hcont : Continuous Φ :=
      hcontTw.comp (((TateModule.continuous_map (p := ℓ) eCast.toAddMonoidHom).congr fun x ↦
          (TateModule.mapLinearEquiv_apply _ x).symm).comp
        ((TateModule.continuous_map (p := ℓ)
          (E.pointEquivVariableChange (AlgebraicClosure ℚ_[p]) C).symm.toAddMonoidHom).congr
          heC_symm))
    have hiner : ∀ σ ∈ inertiaSubgroup ℚ_[p], ψ σ = 1 := fun σ hσ ↦ by
      have hfix : σ.restrictNormal L = 1 := AlgEquiv.ext fun x ↦ Subtype.ext <| by
        have hcomm := AlgEquiv.restrictNormal_commutes σ L x
        have hmem := (IntermediateField.mem_fixingSubgroup_iff L σ).mp
          ((inertiaSubgroup_le_fixingSubgroup_iff L).mpr inferInstance hσ) x x.2
        exact hcomm.trans hmem
      change Algebra.IsQuadraticExtension.quadraticCharacter ℚ_[p] L (σ.restrictNormal L) = 1
      rw [hfix, map_one]
    have hψne : ψ ≠ 1 := fun h1 ↦ by
      have hnt : Nontrivial (L ≃ₐ[ℚ_[p]] L) := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
      obtain ⟨τ, hτ⟩ := exists_ne (1 : L ≃ₐ[ℚ_[p]] L)
      obtain ⟨σ, hσ⟩ :=
        AlgEquiv.restrictNormalHom_surjective (F := ℚ_[p]) (K₁ := L) (AlgebraicClosure ℚ_[p]) τ
      have hval := congrArg (fun f ↦ f σ) h1
      simp only [ψ, MonoidHom.comp_apply, hσ, MonoidHom.one_apply] at hval
      exact hτ ((Algebra.IsQuadraticExtension.quadraticCharacter_eq_one_iff ℚ_[p] L).mp hval)
    refine ⟨ψ, Φ, hcont, hiner, iff_of_false hψne hnonsplit, fun σ x ↦ ?_⟩
    have h1 : eC.toLinearEquiv.symm (E.tateModuleGaloisRepresentation ℓ σ x) =
        (C • E).tateModuleGaloisRepresentation ℓ σ (eC.toLinearEquiv.symm x) :=
      eC.toLinearEquiv.injective (by
        have h := (LinearMap.congr_fun (eC.isIntertwining' σ) (eC.toLinearEquiv.symm x)).symm
        change (E.tateModuleGaloisRepresentation ℓ σ)
            (eC.toLinearEquiv (eC.toLinearEquiv.symm x)) =
          eC.toLinearEquiv
            ((C • E).tateModuleGaloisRepresentation ℓ σ (eC.toLinearEquiv.symm x)) at h
        rw [LinearEquiv.apply_symm_apply] at h ⊢
        exact h)
    have h2 : eEq ((C • E).tateModuleGaloisRepresentation ℓ σ (eC.toLinearEquiv.symm x)) =
        ((tateCurveAt q hq).quadraticTwist L).tateModuleGaloisRepresentation ℓ σ
          (eEq (eC.toLinearEquiv.symm x)) :=
      tateModule_cast_equivariant hC ℓ σ (eC.toLinearEquiv.symm x)
    simp only [Φ, LinearEquiv.trans_apply, h1, h2]
    exact hgalTw σ _

/-- **Unipotent inertia on Tate-curve torsion**: on any complete ultrametric extension
$M/\mathbb{Q}_p$, any continuous automorphism fixing $\mu_{\ell^\infty}$ satisfies
$(\rho_{\mathrm{Tate}(q),\ell}(\sigma) - 1)^2 = 0$ on $T_\ell(\mathrm{Tate}(q))$. -/
theorem tateCurve_unipotent_galois_action (p : ℕ) [Fact p.Prime] {M : Type*} [NormedField M]
    [NormedAlgebra ℚ_[p] M] [CompleteSpace M] [IsUltrametricDist M] [DecidableEq M]
    (q : ℚ_[p]ˣ) (hq : ‖(q : ℚ_[p])‖ < 1) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : M ≃ₐ[ℚ_[p]] M) (hσ : Continuous σ)
    (hζ : ∀ k, ∀ ζ : rootsOfUnity (ℓ ^ k) M,
      restrictRootsOfUnity σ.toAlgHom (ℓ ^ k) ζ = ζ) :
    ((tateCurveAt q hq).tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  apply LinearMap.ext; intro x; apply TateModule.ext; intro k
  have hdisp : ∀ P : (((tateCurveAt q hq)⁄M).toAffine.Point)[((ℓ ^ k : ℕ) : ℤ)],
      torsionByMap ((ℓ ^ k : ℕ) : ℤ) (Affine.Point.map σ.toAlgHom).toIntLinearMap P - P ∈
        (tateRootsOfUnityHom M q hq (ℓ ^ k)).range := fun P ↦ by
    apply (exact_tateRootsOfUnityHom_tateTorsionExponent M q hq (ℓ ^ k) _).mp
    rw [map_sub, tateTorsionExponent_torsionByMap q hq (ℓ ^ k) σ.toAlgHom hσ, sub_self]
  have hproj : ∀ y : TateModule ℓ (((tateCurveAt q hq)⁄M).toAffine.Point),
      TateModule.proj k (((tateCurveAt q hq).tateModuleGaloisRepresentation ℓ σ - 1) y) =
        torsionByMap ((ℓ ^ k : ℕ) : ℤ) (Affine.Point.map σ.toAlgHom).toIntLinearMap
          (TateModule.proj k y) - TateModule.proj k y := fun y ↦ Subtype.ext <| by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, AddSubgroupClass.coe_sub,
      coe_proj_tateModuleGaloisRepresentation, coe_torsionByMap_apply,
      AddMonoidHom.coe_toIntLinearMap]
  obtain ⟨ζ, hζeq⟩ := hdisp (TateModule.proj k x)
  obtain ⟨ζ, rfl⟩ := Additive.ofMul.surjective ζ
  have hfix := torsionByMap_tateRootsOfUnityHom q hq (ℓ ^ k) σ.toAlgHom hσ ζ
  rw [hζ k ζ] at hfix
  simp only [pow_two, mul_apply_eq_comp, LinearMap.zero_apply, hproj]
  rw [← hζeq, hfix, sub_self, map_zero]

end CurveTateModuleIso

end PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves
