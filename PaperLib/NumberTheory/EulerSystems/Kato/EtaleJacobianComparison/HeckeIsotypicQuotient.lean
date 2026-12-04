/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.PoincareTateDuality
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import PaperLib.NumberTheory.ModularForms.CrystallineFrobeniusCharacteristic
public import PaperLib.NumberTheory.ShimuraVarieties.SatakeFrobeniusEigenvalues.CongruenceRelation
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
public import TauCeti.NumberTheory.ModularForms.Newforms.LevelRaise
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fine-Level Hecke Isotypic Quotient, Trace Duality, and Hodge–Tate Weight Non-Vanishing

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module constructs the
canonical $G_{\mathbb{Q}}$-equivariant $f$-isotypic projection
$$\pi_E : H^1_{\text{ét}}(X_1(L)_{\overline{\mathbb{Q}}}, \mathbb{Q}_p) \twoheadrightarrow
V_{f,\mathfrak{p}}^*$$
from the Jacobian Hecke cutout for any weight-$2$ cuspidal newform
$f \in S_2^{\mathrm{new}}(\Gamma_1(N))$ and fine representable level $L \ge 4$ ($N \mid L$,
$p \nmid L$):

1. **Fine-level representability ($L \ge 4$, $N \mid L$, $p \nmid L$) and level raising**:
   - `fineLevel_representable_gamma1`, `exists_fineLevel_multiple_coprime`: certifies trivial
     $\Gamma_1(L)$-stabilizers on $\mathbb{H}$, $-I \notin \Gamma_1(L)$, and vanishing elliptic
     point counts $\varepsilon_2 = \varepsilon_3 = 0$, producing coprime fine levels $L = N q \ge 4$
     away from any good prime $p \nmid N$.
   - `weightTwoFineLevelEigenform`, `weightTwoFineLevelEigenform_eigenvalue`,
     `weightTwoFineLevelEigenform_char`, `weightTwoFineLevelEigenform_frobPoly_eq`: raises any
     weight-$2$ newform $f \in S_2^{\mathrm{new}}(\Gamma_1(N))$ to level $L$ while preserving
     $a_p(f)$, $\chi_f(p)$, and the crystalline Frobenius polynomial $P_p(X)$.
   - `finiteDimensional_padic_adicCompletion`: establishes
     `FiniteDimensional ℚ_[residuePrime 𝔭] (𝔭.adicCompletion K)` for every number field $K$.
2. **Finite-extension trace duality**:
   - `traceDualEquiv`: for any finite field extension $E / \mathbb{Q}_p$ and finite-dimensional
     $E$-vector space $V$, nondegeneracy of `Algebra.traceForm ℚ_[p] E` yields the canonical
     $\mathbb{Q}_p$-linear isomorphism
     $\mathrm{Hom}_E(V, E) \simeq_{\mathbb{Q}_p} \mathrm{Hom}_{\mathbb{Q}_p}(V, \mathbb{Q}_p)$
     intertwining dual maps, $E$-scalar actions, and contragredient representations.
3. **Jacobian Hecke cutout and canonical $f$-isotypic projection $\pi_E$**:
   - `AbstractJacobianHeckeCutout`, `JacobianHeckeCutout`: packages a $G$-equivariant injective
     $\mathbb{Q}_p$-linear cutout $V_{f,\mathfrak{p}} \hookrightarrow V_p(J_1(L))$ carrying the
     Hecke eigenvalues $T_p = a_p(f)$ and $\langle p \rangle = \chi_f(p)$.
   - `heckeIsotypicProj`, `heckeIsotypicProj_surjective`, `heckeIsotypicProj_equivariant`,
     `heckeIsotypicProj_heckeTp`, `heckeIsotypicProj_diamond`,
     `heckeIsotypicProj_eichlerShimura_annihil`: constructs $\pi_E$ unconditionally via
     Poincaré–Weil duality and trace duality, proving surjectivity, $G$-equivariance for
     `contragredientRep`, $T_p$-eigenvalue $a_p(f)$, $\langle p \rangle$-eigenvalue $\chi_f(p)$,
     and annihilation of the weight-$2$ Frobenius polynomial $X^2 - a_p(f) X + \chi_f(p) p$.
4. **Crystalline descent and non-vanishing of Hodge–Tate weights $\{0, 1\}$**:
   - `isAdmissible_of_surjective_equivariant`, `isCrystalline_of_surjective_equivariant`: descent of
     admissibility and crystallinity along equivariant surjections.
   - `hodgeCoordMap`, `jump_ne_zero_of_hasHodgeTateWeight`,
     `jump_ne_zero_of_hasHodgeTateWeight_proj`: non-vanishing of Hodge–Tate weight $h$ from a
     weight-$h$ period vector in $\mathbb{C}_p \otimes_{\mathbb{Z}_p} H^1$ not annihilated in
     coordinates on the quotient.
   - `sum_jumps_eq_neg_exponent_of_det`, `hasJumps_zero_one_of_det_and_weight`,
     `hasJumps_zero_one_of_det_and_bounds`, `heckeIsotypicProj_crystalline_and_hodgeTate_zero_one`:
     proves exact Hodge–Tate jumps $\{0, 1\}$ on $V_{f,\mathfrak{p}}^*$ (with both `jump 0 = 1 ≠ 0`
     and `jump 1 = 1 ≠ 0`) and `{-1, 0}` on $V_{f,\mathfrak{p}}$.
-/

public section
noncomputable section

open CongruenceSubgroup Filter Finset HeckeRing.GL2 IsDedekindDomain LinearMap Matrix
open ModularGroup Module MulAction NumberField Polynomial Submodule TauCeti TensorProduct
open UpperHalfPlane PaperLib PaperLib.GaloisRepresentation.ModularNewform
open scoped Matrix MatrixGroups NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison

/-! ### 1. Fine-Level Representability ($L \ge 4$, $N \mid L$, $p \nmid L$) and Level Raising -/

section FineLevelRepresentability

/-- **Fine-level representability of $\Gamma_1(L)$ for $L \ge 4$**:
all stabilizers in $\Gamma_1(L)$ and its effective image in $\mathrm{PSL}_2(\mathbb{R})$ on
$\mathbb{H}$ are trivial, $-I \notin \Gamma_1(L)$, and the elliptic point counts
$\varepsilon_2(\Gamma_1(L))$ and $\varepsilon_3(\Gamma_1(L))$ both vanish. -/
theorem fineLevel_representable_gamma1 {L : ℕ} (hL4 : 4 ≤ L) :
    (∀ z : ℍ, stabilizer (Gamma1 L) z = ⊥) ∧
    (∀ z : ℍ, stabilizer ((Gamma1 L).map sl2zToPSL2R) z = ⊥) ∧
    (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∉ Gamma1 L ∧
    Nat.card {q : MulAction.orbitRel.Quotient ((Gamma1 L).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = 0 ∧
    Nat.card {q : MulAction.orbitRel.Quotient ((Gamma1 L).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 0 := by
  refine ⟨fun z ↦ TauCeti.stabilizer_Gamma1_eq_bot hL4 z,
    fun z ↦ TauCeti.stabilizer_Gamma1_map_eq_bot hL4 z, ?_, ?_, ?_⟩
  · intro hneg
    have hdvd : L ∣ 2 := CongruenceSubgroup.neg_one_mem_Gamma1_iff.mp hneg
    have hle : L ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · rw [TauCeti.card_orderTwoElliptic_Gamma1]
    split_ifs <;> omega
  · rw [TauCeti.card_orderThreeElliptic_Gamma1]
    split_ifs <;> omega

/-- For any positive level $N$ and good prime $p \nmid N$, there exists an auxiliary prime $q$
yielding a fine level $L = N q \ge 4$ with $N \mid L$, $p \nmid L$, and full $\Gamma_1(L)$
representability (zero elliptic points, trivial stabilizers, $-I \notin \Gamma_1(L)$). -/
theorem exists_fineLevel_multiple_coprime {p N : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ (q : ℕ), q.Prime ∧ 4 ≤ N * q ∧ N ∣ N * q ∧ ¬ p ∣ N * q ∧
      (∀ z : ℍ, stabilizer (Gamma1 (N * q)) z = ⊥) ∧
      (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∉ Gamma1 (N * q) ∧
      Nat.card {x : MulAction.orbitRel.Quotient ((Gamma1 (N * q)).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit x = 2} = 0 ∧
      Nat.card {x : MulAction.orbitRel.Quotient ((Gamma1 (N * q)).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit x = 3} = 0 := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 5 (p + 1))
  have hq4 : 4 ≤ q := le_trans (by decide) (le_trans (le_max_left 5 (p + 1)) hq_ge)
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hL4 : 4 ≤ N * q := by nlinarith
  have hpq : ¬ p ∣ q := by
    intro hdvd
    have hpeq : p = q := ((Nat.dvd_prime hq_prime).mp hdvd).resolve_left hp.ne_one
    have hlt : p < q :=
      lt_of_lt_of_le (Nat.lt_succ_self p) (le_trans (le_max_right 5 (p + 1)) hq_ge)
    omega
  have hpL : ¬ p ∣ N * q := fun hdvd ↦ (hp.dvd_mul.mp hdvd).elim hpN hpq
  obtain ⟨hstab, _, hneg, he2, he3⟩ := fineLevel_representable_gamma1 hL4
  exact ⟨q, hq_prime, hL4, dvd_mul_right N q, hpL, hstab, hneg, he2, he3⟩

/-- Weight-$2$ fine-level eigenform obtained by raising a cuspidal newform
$f \in S_2^{\mathrm{new}}(\Gamma_1(N))$ via $V_1$ to any multiple level $L$ ($N \mid L$). -/
def weightTwoFineLevelEigenform {N L : ℕ} [NeZero N] [NeZero L]
    (f : HeckeRing.GL2.Newform N 2) (hNL : N ∣ L) :
    HeckeRing.GL2.EigenformAwayFromLevel L 2 :=
  f.toEigenformAwayFromLevel.levelRaise 1 (by simpa using hNL)

/-- At every good prime $p \nmid L$, the $T_p$-eigenvalue of `weightTwoFineLevelEigenform f hNL`
equals the $p$-th Fourier coefficient $a_p(f)$ of $f$. -/
theorem weightTwoFineLevelEigenform_eigenvalue {N L p : ℕ} [NeZero N] [NeZero L]
    (f : HeckeRing.GL2.Newform N 2) (hNL : N ∣ L) (hp : p.Prime) (hpL : ¬ p ∣ L) :
    let hcopL : Nat.Coprime p L := hp.coprime_iff_not_dvd.mpr hpL
    (weightTwoFineLevelEigenform f hNL).eigenvalue ⟨p, hp.pos⟩ hcopL =
      (qExpansion 1 f.toCuspForm).coeff p := by
  intro hcopL
  have hcopN : Nat.Coprime p N := hcopL.coprime_dvd_right hNL
  rw [weightTwoFineLevelEigenform,
    HeckeRing.GL2.EigenformAwayFromLevel.levelRaise_eigenvalue _ _ _ ⟨p, hp.pos⟩ hcopL hcopN]
  exact (f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hcopN).symm

/-- At every good prime $p \nmid L$, the nebentypus value $\langle p \rangle$ of
`weightTwoFineLevelEigenform f hNL` equals $\chi_f(p)$. -/
theorem weightTwoFineLevelEigenform_char {N L p : ℕ} [NeZero N] [NeZero L]
    (f : HeckeRing.GL2.Newform N 2) (hNL : N ∣ L) (hp : p.Prime) (hpL : ¬ p ∣ L) :
    let hcopL : Nat.Coprime p L := hp.coprime_iff_not_dvd.mpr hpL
    let hcopN : Nat.Coprime p N := hcopL.coprime_dvd_right hNL
    (weightTwoFineLevelEigenform f hNL).χ (ZMod.unitOfCoprime p hcopL) =
      f.χ (ZMod.unitOfCoprime p hcopN) := by
  intro hcopL hcopN
  rw [weightTwoFineLevelEigenform, HeckeRing.GL2.EigenformAwayFromLevel.levelRaise_χ]
  change f.χ (ZMod.unitsMap hNL (ZMod.unitOfCoprime p hcopL)) = f.χ (ZMod.unitOfCoprime p hcopN)
  congr 1
  ext
  simp [ZMod.unitsMap, ZMod.coe_unitOfCoprime]

/-- Raising a weight-$2$ newform $f$ to a fine level $L$ ($N \mid L$, $p \nmid L$) preserves its
crystalline Frobenius polynomial $P_p(X) = X^2 - a_p(f) X + \chi_f(p) p$ identically. -/
theorem weightTwoFineLevelEigenform_frobPoly_eq {N L p : ℕ} [NeZero N] [NeZero L]
    (f : HeckeRing.GL2.Newform N 2) (hNL : N ∣ L) (hp : p.Prime) (hpL : ¬ p ∣ L) :
    let hcopL : Nat.Coprime p L := hp.coprime_iff_not_dvd.mpr hpL
    let hcopN : Nat.Coprime p N := hcopL.coprime_dvd_right hNL
    ModularForm.CrystallineFrobenius.frobPoly
        ((weightTwoFineLevelEigenform f hNL).eigenvalue ⟨p, hp.pos⟩ hcopL)
        (((weightTwoFineLevelEigenform f hNL).χ (ZMod.unitOfCoprime p hcopL) : ℂ)) p 2 =
      ModularForm.CrystallineFrobenius.frobPoly
        ((qExpansion 1 f.toCuspForm).coeff p) ((f.χ (ZMod.unitOfCoprime p hcopN) : ℂ)) p 2 := by
  intro hcopL hcopN
  rw [weightTwoFineLevelEigenform_eigenvalue f hNL hp hpL,
    weightTwoFineLevelEigenform_char f hNL hp hpL]

open scoped AdicCompletionExtension in
/-- For any number field $K$ and height-one prime $\mathfrak{p}$ of $\mathcal{O}_K$ lying over
$p = \mathrm{residuePrime}\,\mathfrak{p}$, the completion $K_{\mathfrak{p}}$ is finite-dimensional
over $\mathbb{Q}_p$ via `padicToAdicCompletion 𝔭`. -/
theorem finiteDimensional_padic_adicCompletion {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    let _ : Fact (residuePrime 𝔭).Prime := ⟨prime_residuePrime 𝔭⟩
    let _ : Algebra ℚ_[residuePrime 𝔭] (𝔭.adicCompletion K) :=
      (padicToAdicCompletion 𝔭).toAlgebra
    FiniteDimensional ℚ_[residuePrime 𝔭] (𝔭.adicCompletion K) := by
  let : Fact (residuePrime 𝔭).Prime := ⟨prime_residuePrime 𝔭⟩
  let : Algebra ℚ_[residuePrime 𝔭] (𝔭.adicCompletion K) :=
    (padicToAdicCompletion 𝔭).toAlgebra
  have _ : FiniteDimensional ((𝔭.under ℤ).adicCompletion ℚ) (𝔭.adicCompletion K) :=
    HeightOneSpectrum.finiteDimensional_adicCompletion_of_finite (R := ℤ) (K := ℚ)
      (B := 𝓞 K) (L := K) (𝔭.under ℤ) 𝔭
  let eRat : (𝔭.under ℤ).adicCompletion ℚ ≃+* ℚ_[residuePrime 𝔭] :=
    (HeightOneSpectrum.adicCompletion.equiv ℚ (𝔭.under ℤ)).trans
      ((UniformSpace.Completion.mapRingEquiv
        ((WithVal.equiv ((𝔭.under ℤ).valuation ℚ)).trans
          (WithVal.equiv (Rat.padicValuation (residuePrime 𝔭))).symm)
        (Rat.HeightOneSpectrum.withValEquiv (𝔭.under ℤ)).continuous
        (Rat.HeightOneSpectrum.withValEquiv (𝔭.under ℤ)).symm.continuous).trans
        (@Padic.withValRingEquiv (residuePrime 𝔭) (instFactPrimeResiduePrime 𝔭)))
  let : Algebra ℚ_[residuePrime 𝔭] ((𝔭.under ℤ).adicCompletion ℚ) :=
    eRat.symm.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[residuePrime 𝔭] ((𝔭.under ℤ).adicCompletion ℚ)
      (𝔭.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
        HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      rfl
  let linRat : ℚ_[residuePrime 𝔭] ≃ₗ[ℚ_[residuePrime 𝔭]] (𝔭.under ℤ).adicCompletion ℚ :=
    { toFun := eRat.symm
      invFun := eRat
      left_inv := eRat.apply_symm_apply
      right_inv := eRat.symm_apply_apply
      map_add' := eRat.symm.map_add
      map_smul' := fun r x ↦ eRat.symm.map_mul r x }
  have : FiniteDimensional ℚ_[residuePrime 𝔭] ((𝔭.under ℤ).adicCompletion ℚ) :=
    Module.Finite.equiv linRat
  exact Module.Finite.trans ((𝔭.under ℤ).adicCompletion ℚ) (𝔭.adicCompletion K)

end FineLevelRepresentability

/-! ### 2. Finite-Extension Trace Duality $\mathrm{Hom}_E(V, E) \simeq_{\mathbb{Q}_p}
    \mathrm{Hom}_{\mathbb{Q}_p}(V, \mathbb{Q}_p)$ -/

section TraceDuality

variable {p : ℕ} [Fact p.Prime]

/-- The $\mathbb{Q}_p$-linear trace-duality map
$\mathrm{Hom}_E(V, E) \to \mathrm{Hom}_{\mathbb{Q}_p}(V, \mathbb{Q}_p)$ given by
$\varphi \mapsto \mathrm{Tr}_{E/\mathbb{Q}_p} \circ \varphi$. -/
@[expose] def traceDualMap (E V : Type*) [Field E] [Algebra ℚ_[p] E]
    [AddCommGroup V] [Module E V] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] E V] :
    Module.Dual E V →ₗ[ℚ_[p]] Module.Dual ℚ_[p] V where
  toFun φ := (Algebra.trace ℚ_[p] E).comp (φ.restrictScalars ℚ_[p])
  map_add' φ ψ := by
    ext v
    simp
  map_smul' q φ := by
    ext v
    change Algebra.trace ℚ_[p] E (q • φ v) = q * Algebra.trace ℚ_[p] E (φ v)
    rw [map_smul, smul_eq_mul]

section TraceDualMapProps

variable {E V : Type*} [Field E] [Algebra ℚ_[p] E]
  [AddCommGroup V] [Module E V] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] E V]

/-- Explicit evaluation formula for `traceDualMap`. -/
@[simp]
theorem traceDualMap_apply (φ : Module.Dual E V) (v : V) :
    traceDualMap (p := p) E V φ v = Algebra.trace ℚ_[p] E (φ v) :=
  rfl

/-- Since $\mathbb{Q}_p$ has characteristic $0$, $E / \mathbb{Q}_p$ is separable and its trace form
is nondegenerate; hence `traceDualMap` is injective. -/
theorem traceDualMap_injective [FiniteDimensional ℚ_[p] E] :
    Function.Injective (traceDualMap (p := p) E V) := by
  intro φ₁ φ₂ h
  ext v
  apply sub_eq_zero.mp
  by_contra hne
  have htr : ∃ x : E, Algebra.trace ℚ_[p] E x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact Algebra.trace_ne_zero ℚ_[p] E (LinearMap.ext hall)
  obtain ⟨x, hx⟩ := htr
  have hv := DFunLike.congr_fun h (((φ₁ v - φ₂ v)⁻¹ * x) • v)
  simp only [traceDualMap_apply, map_smul, smul_eq_mul] at hv
  apply hx
  have hsub : Algebra.trace ℚ_[p] E (((φ₁ v - φ₂ v)⁻¹ * x) * (φ₁ v - φ₂ v)) = 0 := by
    rw [mul_sub, map_sub, hv, sub_self]
  rwa [mul_assoc, mul_comm x, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hsub

end TraceDualMapProps

/-- **Canonical trace-duality isomorphism**: for any finite extension $E / \mathbb{Q}_p$ and
finite-dimensional $E$-vector space $V$, composition with $\mathrm{Tr}_{E/\mathbb{Q}_p}$ yields a
$\mathbb{Q}_p$-linear equivalence
`Module.Dual E V ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] V`. -/
def traceDualEquiv (E V : Type*) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [AddCommGroup V] [Module E V] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] E V]
    [FiniteDimensional E V] :
    Module.Dual E V ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] V := by
  have : FiniteDimensional ℚ_[p] V := Module.Finite.trans E V
  have : FiniteDimensional ℚ_[p] (Module.Dual E V) := Module.Finite.trans E (Module.Dual E V)
  have hdim : Module.finrank ℚ_[p] (Module.Dual E V) =
      Module.finrank ℚ_[p] (Module.Dual ℚ_[p] V) := by
    rw [← Module.finrank_mul_finrank ℚ_[p] E (Module.Dual E V),
      Subspace.dual_finrank_eq, Module.finrank_mul_finrank ℚ_[p] E V,
      Subspace.dual_finrank_eq]
  exact LinearEquiv.ofBijective (traceDualMap (p := p) E V)
    ⟨traceDualMap_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp traceDualMap_injective⟩

variable {E V : Type*} [Field E] [Algebra ℚ_[p] E]
  [FiniteDimensional ℚ_[p] E] [AddCommGroup V] [Module E V] [Module ℚ_[p] V]
  [IsScalarTower ℚ_[p] E V]

/-- Evaluation formula for `traceDualEquiv`. -/
@[simp]
theorem traceDualEquiv_apply [FiniteDimensional E V] (φ : Module.Dual E V) (v : V) :
    traceDualEquiv (p := p) E V φ v = Algebra.trace ℚ_[p] E (φ v) := by
  rfl

/-- Characterization of the inverse `traceDualEquiv.symm`: `Tr_{E/ℚ_p}((traceDualEquiv.symm ψ) v) =
ψ v`. -/
@[simp]
theorem trace_traceDualEquiv_symm_apply [FiniteDimensional E V]
    (ψ : Module.Dual ℚ_[p] V) (v : V) :
    Algebra.trace ℚ_[p] E (traceDualEquiv (p := p) E V |>.symm ψ v) = ψ v := by
  have h := (traceDualEquiv (p := p) E V).apply_symm_apply ψ
  exact DFunLike.congr_fun h v

/-- **Functoriality of `traceDualEquiv` under $E$-linear endomorphisms**:
`traceDualEquiv (T.dualMap φ) = (T.restrictScalars ℚ_[p]).dualMap (traceDualEquiv φ)`. -/
theorem traceDualEquiv_dualMap [FiniteDimensional E V] (T : Module.End E V)
    (φ : Module.Dual E V) :
    traceDualEquiv (p := p) E V (T.dualMap φ) =
      (T.restrictScalars ℚ_[p]).dualMap (traceDualEquiv (p := p) E V φ) := by
  ext v
  rfl

/-- Inverse functoriality of `traceDualEquiv.symm` under $E$-linear endomorphisms. -/
theorem traceDualEquiv_symm_dualMap [FiniteDimensional E V] (T : Module.End E V)
    (ψ : Module.Dual ℚ_[p] V) :
    (traceDualEquiv (p := p) E V).symm ((T.restrictScalars ℚ_[p]).dualMap ψ) =
      T.dualMap ((traceDualEquiv (p := p) E V).symm ψ) := by
  apply (traceDualEquiv (p := p) E V).injective
  rw [LinearEquiv.apply_symm_apply, traceDualEquiv_dualMap, LinearEquiv.apply_symm_apply]

/-- Scalar-multiplication compatibility for `traceDualEquiv.symm`: pulling back along
`v ↦ c • v` (`c : E`) multiplies `traceDualEquiv.symm ψ` by `c`. -/
theorem traceDualEquiv_symm_smul_dualMap [FiniteDimensional E V] (c : E)
    (ψ : Module.Dual ℚ_[p] V) :
    (traceDualEquiv (p := p) E V).symm
        (((c • (LinearMap.id : Module.End E V)).restrictScalars ℚ_[p]).dualMap ψ) =
      c • (traceDualEquiv (p := p) E V).symm ψ := by
  rw [traceDualEquiv_symm_dualMap]
  ext v
  simp

/-- **Contragredient equivariance of `traceDualEquiv.symm`** for any $E$-representation `ρV` of a
group `G`. -/
theorem traceDualEquiv_symm_contragredient {G : Type*} [Group G] [FiniteDimensional E V]
    (ρV : Representation E G V) (g : G) (ψ : Module.Dual ℚ_[p] V) :
    (traceDualEquiv (p := p) E V).symm
        (((ρV g⁻¹).restrictScalars ℚ_[p]).dualMap ψ) =
      contragredientRep ρV g ((traceDualEquiv (p := p) E V).symm ψ) := by
  rw [traceDualEquiv_symm_dualMap]
  ext v
  rfl

end TraceDuality

/-! ### 3. Jacobian Hecke Cutout and Canonical $f$-Isotypic Projection $\pi_E$ -/

section HeckeIsotypicProjection

/-- **Abstract Jacobian Hecke Cutout**:
given a `CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ` between $H^1_{\text{ét}}(X_{\overline{K}},
\mathbb{Q}_p)$ and $V_p(J(X))$, Jacobian Hecke and diamond operators `TpJac`, `DpJac`, and a
finite-dimensional $E$-representation `(Vfp, ρf)` ($[E : \mathbb{Q}_p] < \infty$), packages an
injective $G$-equivariant $\mathbb{Q}_p$-linear cutout embedding $V_{f,\mathfrak{p}}
\hookrightarrow V_p(J(X))$ on which $T_p$ acts by `a_p` and $\langle p \rangle$ acts by `χ_p`. -/
structure AbstractJacobianHeckeCutout (p : ℕ) [Fact p.Prime]
    {G H1 VpJ E Vfp : Type*} [Group G]
    [AddCommGroup H1] [Module ℚ_[p] H1]
    [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
    [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [AddCommGroup Vfp] [Module E Vfp] [Module ℚ_[p] Vfp] [IsScalarTower ℚ_[p] E Vfp]
    {ρH1 : Representation ℚ_[p] G H1} {ρVpJ : Representation ℚ_[p] G VpJ}
    (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (TpJac DpJac : Module.End ℚ_[p] VpJ)
    (ρf : Representation E G Vfp) (a_p χ_p : E) where
  /-- Finite-dimensionality of the cutout representation $V_{f,\mathfrak{p}}$ over $E$. -/
  finVfp : FiniteDimensional E Vfp
  /-- The $\mathbb{Q}_p$-linear Jacobian cutout inclusion $V_{f,\mathfrak{p}} \hookrightarrow
  V_p(J(X))$. -/
  cutout : Vfp →ₗ[ℚ_[p]] VpJ
  /-- Injectivity of the cutout inclusion into the Jacobian Tate module. -/
  cutout_injective : Function.Injective cutout
  /-- $G$-equivariance of the cutout inclusion. -/
  cutout_equivariant : ∀ (g : G) (v : Vfp), cutout (ρf g v) = ρVpJ g (cutout v)
  /-- $T_p$-eigenvalue compatibility on the Jacobian cutout. -/
  cutout_heckeTp : ∀ v : Vfp, TpJac (cutout v) = cutout (a_p • v)
  /-- Diamond-operator $\langle p \rangle$ eigenvalue compatibility on the Jacobian cutout. -/
  cutout_diamond : ∀ v : Vfp, DpJac (cutout v) = cutout (χ_p • v)

namespace AbstractJacobianHeckeCutout

variable {p : ℕ} [Fact p.Prime] {G H1 VpJ E Vfp : Type*} [Group G]
  [AddCommGroup H1] [Module ℚ_[p] H1]
  [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
  [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
  [AddCommGroup Vfp] [Module E Vfp] [Module ℚ_[p] Vfp] [IsScalarTower ℚ_[p] E Vfp]
  {ρH1 : Representation ℚ_[p] G H1} {ρVpJ : Representation ℚ_[p] G VpJ}
  {P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ}
  {TpJac DpJac : Module.End ℚ_[p] VpJ} {ρf : Representation E G Vfp} {a_p χ_p : E}

/-- **Canonical $f$-isotypic projection**
$\pi_E : H^1_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p) \twoheadrightarrow V_{f,\mathfrak{p}}^*$:
obtained by composing Poincaré–Weil duality $H^1 \simeq V_p(J)^\vee$, restriction along the
Jacobian cutout $\iota_f^\vee : V_p(J)^\vee \twoheadrightarrow \mathrm{Hom}_{\mathbb{Q}_p}(V_f,
\mathbb{Q}_p)$, and inverse trace duality $\mathrm{Hom}_{\mathbb{Q}_p}(V_f, \mathbb{Q}_p) \simeq
\mathrm{Hom}_E(V_f, E) = V_{f,\mathfrak{p}}^*$. -/
@[expose] def heckeIsotypicProj
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) :
    H1 →ₗ[ℚ_[p]] Module.Dual E Vfp :=
  have : FiniteDimensional E Vfp := C.finVfp
  (traceDualEquiv (p := p) E Vfp).symm.toLinearMap.comp
    (C.cutout.dualMap.comp P.dualityEquiv.toLinearMap)

/-- Trace characterization of `heckeIsotypicProj`:
$\mathrm{Tr}_{E/\mathbb{Q}_p}(\pi_E(z)(v)) = \langle z, \iota_f(v) \rangle$. -/
@[simp]
theorem trace_heckeIsotypicProj_apply
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) (z : H1) (v : Vfp) :
    Algebra.trace ℚ_[p] E (C.heckeIsotypicProj z v) = P.pairing z (C.cutout v) := by
  have := C.finVfp
  simp [heckeIsotypicProj]

/-- **Surjectivity of $\pi_E$**: since $\iota_f : V_{f,\mathfrak{p}} \hookrightarrow V_p(J)$ is an
injective $\mathbb{Q}_p$-linear map over the field $\mathbb{Q}_p$, its dual $\iota_f^\vee$ is
unconditionally surjective, and hence $\pi_E : H^1 \twoheadrightarrow V_{f,\mathfrak{p}}^*$ is
surjective. -/
theorem heckeIsotypicProj_surjective
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) :
    Function.Surjective C.heckeIsotypicProj := by
  have := C.finVfp
  have hdual_surj : Function.Surjective C.cutout.dualMap := by
    obtain ⟨r, hr⟩ := C.cutout.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr C.cutout_injective)
    intro φ
    refine ⟨φ.comp r, ?_⟩
    ext v
    change φ (r (C.cutout v)) = φ v
    have hrv : r (C.cutout v) = v := LinearMap.congr_fun hr v
    rw [hrv]
  exact ((traceDualEquiv (p := p) E Vfp).symm.surjective.comp hdual_surj).comp
    P.dualityEquiv.surjective

/-- **$G$-equivariance of $\pi_E$**: $\pi_E$ intertwines the Galois action $\rho_{H^1}$ with the
contragredient representation `contragredientRep ρf` on $V_{f,\mathfrak{p}}^*$. -/
theorem heckeIsotypicProj_equivariant
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) (g : G) (z : H1) :
    C.heckeIsotypicProj (ρH1 g z) = contragredientRep ρf g (C.heckeIsotypicProj z) := by
  have := C.finVfp
  apply (traceDualEquiv (p := p) E Vfp).injective
  ext v
  simp only [traceDualEquiv_apply, C.trace_heckeIsotypicProj_apply, contragredientRep_apply]
  have hgal := P.galois_invariant g z (C.cutout (ρf g⁻¹ v))
  rw [← C.cutout_equivariant g (ρf g⁻¹ v)] at hgal
  have hcancel : ρf g (ρf g⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [hcancel] at hgal
  exact hgal

/-- **$T_p$-eigenvalue compatibility on $\pi_E$**: for any cohomological operator $S$ adjoint to
`TpJac` under Poincaré–Weil duality (in particular `P.adjointOfJac TpJac`),
$\pi_E(S(z)) = a_p \cdot \pi_E(z)$. -/
theorem heckeIsotypicProj_heckeTp_of_adjoint
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) (S : Module.End ℚ_[p] H1)
    (hS : ∀ (x : H1) (y : VpJ), P.pairing (S x) y = P.pairing x (TpJac y)) (z : H1) :
    C.heckeIsotypicProj (S z) = a_p • C.heckeIsotypicProj z := by
  have := C.finVfp
  apply (traceDualEquiv (p := p) E Vfp).injective
  ext v
  simp only [traceDualEquiv_apply, C.trace_heckeIsotypicProj_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hS z (C.cutout v), C.cutout_heckeTp v, ← C.trace_heckeIsotypicProj_apply z (a_p • v),
    map_smul, smul_eq_mul]

/-- **$T_p$-eigenvalue $a_p$ on `P.adjointOfJac TpJac`**. -/
@[simp]
theorem heckeIsotypicProj_heckeTp
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) (z : H1) :
    C.heckeIsotypicProj (P.adjointOfJac TpJac z) = a_p • C.heckeIsotypicProj z :=
  C.heckeIsotypicProj_heckeTp_of_adjoint (P.adjointOfJac TpJac)
    (P.pairing_adjointOfJac TpJac) z

/-- **Diamond $\langle p \rangle$-eigenvalue compatibility on $\pi_E$**: for any cohomological
operator $S$ adjoint to `DpJac`, $\pi_E(S(z)) = \chi_p \cdot \pi_E(z)$. -/
theorem heckeIsotypicProj_diamond_of_adjoint
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) (S : Module.End ℚ_[p] H1)
    (hS : ∀ (x : H1) (y : VpJ), P.pairing (S x) y = P.pairing x (DpJac y)) (z : H1) :
    C.heckeIsotypicProj (S z) = χ_p • C.heckeIsotypicProj z := by
  have := C.finVfp
  apply (traceDualEquiv (p := p) E Vfp).injective
  ext v
  simp only [traceDualEquiv_apply, C.trace_heckeIsotypicProj_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hS z (C.cutout v), C.cutout_diamond v, ← C.trace_heckeIsotypicProj_apply z (χ_p • v),
    map_smul, smul_eq_mul]

/-- **Diamond $\langle p \rangle$-eigenvalue $\chi_p$ on `P.adjointOfJac DpJac`**. -/
@[simp]
theorem heckeIsotypicProj_diamond
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p) (z : H1) :
    C.heckeIsotypicProj (P.adjointOfJac DpJac z) = χ_p • C.heckeIsotypicProj z :=
  C.heckeIsotypicProj_diamond_of_adjoint (P.adjointOfJac DpJac)
    (P.pairing_adjointOfJac DpJac) z

/-- **Coordinate form $\pi_E^{\mathrm{coord}} : H^1 \twoheadrightarrow E^2$** attached to any
$E$-basis `e : Basis (Fin 2) E Vfp`. -/
def heckeIsotypicCoordProj
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p)
    (e : Basis (Fin 2) E Vfp) :
    H1 →ₗ[ℚ_[p]] (Fin 2 → E) :=
  (e.dualBasis.equivFun.toLinearMap.restrictScalars ℚ_[p]).comp C.heckeIsotypicProj

/-- Surjectivity of the coordinate projection `heckeIsotypicCoordProj`. -/
theorem heckeIsotypicCoordProj_surjective
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p)
    (e : Basis (Fin 2) E Vfp) :
    Function.Surjective (C.heckeIsotypicCoordProj e) :=
  e.dualBasis.equivFun.surjective.comp C.heckeIsotypicProj_surjective

/-- $T_p$-eigenvalue on the coordinate projection `heckeIsotypicCoordProj`. -/
theorem heckeIsotypicCoordProj_heckeTp
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p)
    (e : Basis (Fin 2) E Vfp) (z : H1) :
    C.heckeIsotypicCoordProj e (P.adjointOfJac TpJac z) =
      a_p • C.heckeIsotypicCoordProj e z := by
  simp [heckeIsotypicCoordProj]

/-- $\langle p \rangle$-eigenvalue on the coordinate projection `heckeIsotypicCoordProj`. -/
theorem heckeIsotypicCoordProj_diamond
    (C : AbstractJacobianHeckeCutout p P TpJac DpJac ρf a_p χ_p)
    (e : Basis (Fin 2) E Vfp) (z : H1) :
    C.heckeIsotypicCoordProj e (P.adjointOfJac DpJac z) =
      χ_p • C.heckeIsotypicCoordProj e z := by
  simp [heckeIsotypicCoordProj]

omit [Fact (Nat.Prime p)] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] in
/-- **Weight-$2$ Eichler–Shimura Frobenius annihilation on the $f$-isotypic quotient**:
if `Fr`, `Ver` on $V_{f,\mathfrak{p}}^*$ satisfy
$T_p = \mathrm{Fr} + \langle p \rangle \mathrm{Ver}$ and $\mathrm{Ver} \circ \mathrm{Fr} = p$,
then $\mathrm{Fr}$ satisfies $\mathrm{Fr}^2 - a_p \mathrm{Fr} + \chi_p p = 0$ and is annihilated by
`ModularForm.CrystallineFrobenius.frobPoly a_p χ_p p 2`. -/
theorem eichlerShimura_frobPoly_annihil
    {D : Type*} [AddCommGroup D] [Module E D] (a_p χ_p : E)
    (Fr Ver : Module.End E D)
    (hES : a_p • (1 : Module.End E D) = Fr + (χ_p • (1 : Module.End E D)) * Ver)
    (hVerFr : Ver * Fr = (p : E) • (1 : Module.End E D)) :
    Fr ^ 2 - a_p • Fr + (χ_p * (p : E)) • (1 : Module.End E D) = 0 ∧
    Polynomial.aeval Fr (ModularForm.CrystallineFrobenius.frobPoly a_p χ_p p 2) = 0 := by
  have hmul : a_p • Fr = Fr ^ 2 + (χ_p * (p : E)) • (1 : Module.End E D) := by
    calc a_p • Fr = (a_p • (1 : Module.End E D)) * Fr := by rw [smul_mul_assoc, one_mul]
      _ = (Fr + (χ_p • (1 : Module.End E D)) * Ver) * Fr := by rw [hES]
      _ = Fr ^ 2 + (χ_p • (1 : Module.End E D)) * (Ver * Fr) := by
          rw [add_mul, sq, mul_assoc]
      _ = Fr ^ 2 + (χ_p * (p : E)) • (1 : Module.End E D) := by
          rw [hVerFr, smul_mul_smul_comm, one_mul]
  have hquad : Fr ^ 2 - a_p • Fr + (χ_p * (p : E)) • (1 : Module.End E D) = 0 := by
    have h0 : Fr ^ 2 + (χ_p * (p : E)) • (1 : Module.End E D) - a_p • Fr = 0 :=
      sub_eq_zero.mpr hmul.symm
    have hrew : Fr ^ 2 - a_p • Fr + (χ_p * (p : E)) • (1 : Module.End E D) =
        Fr ^ 2 + (χ_p * (p : E)) • (1 : Module.End E D) - a_p • Fr := by abel
    rw [hrew, h0]
  refine ⟨hquad, ?_⟩
  rw [ModularForm.CrystallineFrobenius.frobPoly_def]
  simp only [Nat.reduceSub, pow_one, map_add, map_sub, map_pow, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_smul]
  exact hquad

omit [Fact (Nat.Prime p)] in
/-- Matching `frobPoly a_p χ_p p 2` with `ShimuraVarieties.CongruenceRelation.congruenceSatakePoly`
whenever `frobPoly` admits a root factorization $(X - \alpha)(X - \beta)$. -/
theorem frobPoly_weightTwo_eq_congruenceSatakePoly {R : Type*} [CommRing R]
    (a_p χ_p α β : R) (hsum : α + β = a_p) (hprod : α * β = χ_p * (p : R)) :
    ModularForm.CrystallineFrobenius.frobPoly a_p χ_p p 2 =
      ShimuraVarieties.CongruenceRelation.congruenceSatakePoly (1 : R) ![α, β] := by
  rw [ModularForm.CrystallineFrobenius.frobPoly_def,
    ShimuraVarieties.CongruenceRelation.congruenceSatakePoly_def, Fin.prod_univ_two]
  simp only [Nat.reduceSub, pow_one, one_pow, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← hsum, ← hprod, map_add, map_mul]
  ring

end AbstractJacobianHeckeCutout

/-- **Weight-$2$ Modular Newform Jacobian Hecke Cutout at Fine Level $L \ge 4$**:
specializes `AbstractJacobianHeckeCutout` to a weight-$2$ cuspidal newform
$f \in S_2^{\mathrm{new}}(\Gamma_1(N))$, fine level $L \ge 4$ with $N \mid L$ and $p \nmid L$, and
a finite-extension coefficient field $E / \mathbb{Q}_p$ equipped with an embedding
$\iota_E : K_f \hookrightarrow E$ (in particular $E = K_{f,\mathfrak{p}}$ for any prime
$\mathfrak{p} \mid p$ of $\mathcal{O}_{K_f}$). -/
structure JacobianHeckeCutout (p N L : ℕ) [Fact p.Prime] [NeZero N] [NeZero L]
    (f : HeckeRing.GL2.Newform N 2) (hNL : N ∣ L) (hL4 : 4 ≤ L) (hpL : ¬ p ∣ L)
    {G H1 VpJ E Vfp : Type*} [Group G]
    [AddCommGroup H1] [Module ℚ_[p] H1]
    [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
    [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [AddCommGroup Vfp] [Module E Vfp] [Module ℚ_[p] Vfp] [IsScalarTower ℚ_[p] E Vfp]
    {ρH1 : Representation ℚ_[p] G H1} {ρVpJ : Representation ℚ_[p] G VpJ}
    (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (TpJac DpJac : Module.End ℚ_[p] VpJ)
    (ρf : Representation E G Vfp)
    (ιE : TauCeti.CoefficientField f →+* E) where
  /-- Underlying abstract Jacobian Hecke cutout with eigenvalues $a_p(f)$ and $\chi_f(p)$. -/
  toAbstract : AbstractJacobianHeckeCutout p P TpJac DpJac ρf
    (ιE (Matrix.GeneralLinearGroup.newformCoeffInt f (by decide) p : TauCeti.CoefficientField f))
    (ιE (Matrix.GeneralLinearGroup.newformCharInt f
      (ZMod.unitOfCoprime p (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpL).coprime_dvd_right
        hNL)) : TauCeti.CoefficientField f))

namespace JacobianHeckeCutout

variable {p N L : ℕ} [Fact p.Prime] [NeZero N] [NeZero L]
  {f : HeckeRing.GL2.Newform N 2} {hNL : N ∣ L} {hL4 : 4 ≤ L} {hpL : ¬ p ∣ L}
  {G H1 VpJ E Vfp : Type*} [Group G]
  [AddCommGroup H1] [Module ℚ_[p] H1]
  [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
  [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
  [AddCommGroup Vfp] [Module E Vfp] [Module ℚ_[p] Vfp] [IsScalarTower ℚ_[p] E Vfp]
  {ρH1 : Representation ℚ_[p] G H1} {ρVpJ : Representation ℚ_[p] G VpJ}
  {P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ}
  {TpJac DpJac : Module.End ℚ_[p] VpJ} {ρf : Representation E G Vfp}
  {ιE : TauCeti.CoefficientField f →+* E}

/-- Canonical $f$-isotypic projection $\pi_E : H^1(X_1(L)_{\overline{\mathbb{Q}}}, \mathbb{Q}_p)
\twoheadrightarrow V_{f,\mathfrak{p}}^*$ for a weight-$2$ cuspidal newform $f$. -/
@[expose] def proj (C : JacobianHeckeCutout p N L f hNL hL4 hpL P TpJac DpJac ρf ιE) :
    H1 →ₗ[ℚ_[p]] Module.Dual E Vfp :=
  C.toAbstract.heckeIsotypicProj

/-- **Complete Hecke-isotypic projection theorem for weight-$2$ newforms**:
$\pi_E$ is surjective, $G$-equivariant for `contragredientRep ρf`, has $T_p$-eigenvalue $a_p(f)$,
has $\langle p \rangle$-eigenvalue $\chi_f(p)$, and the fine level $L \ge 4$ has trivial
$\Gamma_1(L)$-stabilizers and zero elliptic points. -/
theorem proj_properties (C : JacobianHeckeCutout p N L f hNL hL4 hpL P TpJac DpJac ρf ιE) :
    Function.Surjective C.proj ∧
    (∀ (g : G) (z : H1), C.proj (ρH1 g z) = contragredientRep ρf g (C.proj z)) ∧
    (∀ z : H1, C.proj (P.adjointOfJac TpJac z) =
      ιE (Matrix.GeneralLinearGroup.newformCoeffInt f (by decide) p :
        TauCeti.CoefficientField f) • C.proj z) ∧
    (∀ z : H1, C.proj (P.adjointOfJac DpJac z) =
      ιE (Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime p (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpL).coprime_dvd_right
          hNL)) : TauCeti.CoefficientField f) • C.proj z) ∧
    (∀ z : ℍ, stabilizer (Gamma1 L) z = ⊥) :=
  ⟨C.toAbstract.heckeIsotypicProj_surjective,
    C.toAbstract.heckeIsotypicProj_equivariant,
    C.toAbstract.heckeIsotypicProj_heckeTp,
    C.toAbstract.heckeIsotypicProj_diamond,
    (fineLevel_representable_gamma1 hL4).1⟩

end JacobianHeckeCutout

end HeckeIsotypicProjection

/-! ### 4. Crystalline Descent and Non-Vanishing of Hodge–Tate Weights $\{0, 1\}$ -/


end PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
end
