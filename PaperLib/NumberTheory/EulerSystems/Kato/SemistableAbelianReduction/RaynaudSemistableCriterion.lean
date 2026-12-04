/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.KodairaFiberType
public import PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction.GrothendieckMonodromyInertia
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor
public import PaperLib.NumberTheory.GaloisRepresentations.TameMonodromyPair

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raynaud's Semistable Reduction Criterion and Néron–Ogg–Shafarevich / Serre–Tate Criteria

Canonical formalization of Raynaud's semistable reduction criterion, the Néron–Ogg–Shafarevich
good reduction criterion, and the Serre–Tate potentially good reduction criterion for abelian
varieties over $p$-adic fields (Grothendieck SGA 7 I, Exposé IX; Serre–Tate 1968), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Prime-Power Threshold for Raynaud Levels**: every integer $m \ge 3$ coprime to $p$ is
   divisible by a prime power $\ell^r \ge 3$ with $\ell \ne p$ (`exists_prime_pow_ge_three_dvd`),
   matching the exact Minkowski–Serre torsion-freeness threshold for $\Gamma(\ell^r)$.
2. **Saturated $\mathbb{Z}_\ell$-Sublattices and Graded Minkowski–Serre**: for any
   $\mathbb{Q}_\ell$-subspaces $W_1 \le W_2 \le \mathbb{Q}_\ell^n$, the saturated sublattice
   subquotient $L_{W_2} / L_{W_1}$ is finitely generated and torsion-free over the PID
   $\mathbb{Z}_\ell$, hence free of finite rank; any finite-order automorphism congruent to $1$
   modulo $\ell^r \ge 3$ is the identity (`minkowski_serre_free_module`,
   `graded_inertia_trivial_of_congruence`).
3. **Raynaud's Semistable Reduction Criterion**: for an integral $\ell$-adic representation
   $\rho : G \to^* \mathrm{GL}_n(\mathbb{Z}_\ell)$ satisfying Grothendieck's monodromy theorem with
   $I$-commuting monodromy $N$ ($N^k = 0$), every element of the $\ell^r$-torsion inertia group
   $I \cap \rho^{-1}(\Gamma(\ell^r))$ ($\ell^r \ge 3$) acts unipotently of echelon $\le k$
   (`congruence_unipotent_of_nilpotent_monodromy`). In the abelian-variety regime $N^2 = 0$, every
   $\sigma \in I_{K(A[\ell^r])}$ satisfies $(\rho_{\mathbb{Q}}(\sigma) - 1)^2 = 0$ and
   $\rho_{\mathbb{Q}}(\sigma) = 1 + t_\ell(\sigma) \cdot N$
   (`raynaud_semistable_reduction_criterion`), giving semistable reduction over $K(A[m])$ for every
   $m \ge 3$ coprime to $p$. Sharpness at $m = 2$ is established both at the matrix level
   ($-I_2 \in \Gamma(2)$) and on the explicit elliptic curve $E : y^2 = x^3 - 25 x$ over
   $\mathbb{Q}_5$ of Kodaira type $\mathrm{I}_0^*$ with full $\mathbb{Q}_5$-rational $2$-torsion
   (`raynaud_elliptic_m2_sharpness_p5`).
4. **Néron–Ogg–Shafarevich and Serre–Tate Criteria**:
   - **Good reduction** (`neron_ogg_shafarevich_good_reduction_criterion`): unramified action on
     $T_\ell(A)$ iff $V_\ell(A)^{I_K} = V_\ell(A)$ iff $\dim V_\ell(A)^{I_K} = n$ iff semistable
     reduction with $N = 0$.
   - **Potentially good reduction** (`serre_tate_potentially_good_reduction_criterion`): five-way
     equivalence between (i) good reduction after a finite Galois extension $L/K$, (ii) trivial
     action on a finite-index inertia subgroup, (iii) finite inertia image $\rho(I_K)$,
     (iv) vanishing monodromy $N = 0$, and (v) good reduction already over $K(A[\ell^r])$ for
     every $\ell^r \ge 3$.
   - **Kodaira–Néron bridge** (`kodaira_potentiallyGood_iff_tameBaseChange_good`): characterizes
     potentially good and semistable Kodaira fiber types via tame ramified base change.

## Main definitions

* `padicIntVecToPadic`, `saturatedLattice`, `torsionKernel`, `IsUnramifiedOn`,
  `HasSemistableInertia`, `HasPotentiallyGoodInertia`, `inertiaFixedSubspace`.

## Main results

* `exists_prime_pow_ge_three_dvd`, `minkowski_serre_free_module`,
  `graded_inertia_trivial_of_congruence`, `congruence_unipotent_of_nilpotent_monodromy`,
  `raynaud_semistable_reduction_criterion`, `raynaud_m_eq_two_counterexample_matrix`,
  `raynaud_elliptic_m2_sharpness_p5`, `neron_ogg_shafarevich_good_reduction_criterion`,
  `serre_tate_potentially_good_reduction_criterion`,
  `kodaira_potentiallyGood_iff_tameBaseChange_good`.

## References

* A. Grothendieck, *Modèles de Néron et monodromie*, Séminaire de Géométrie Algébrique du Bois
  Marie 1967–1969 (SGA 7 I), Exposé IX, Lecture Notes in Math. **288**, Springer (1972), 313–523.
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) **88** (1968),
  492–517.
* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **21**, Springer (1990), §7.4.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM **106**, Springer (2009),
  Chapter VII §7.

## Tags

Raynaud semistable reduction, Néron-Ogg-Shafarevich, Serre-Tate, potentially good reduction,
torsion field, saturated lattice, Minkowski-Serre, Kodaira-Néron
-/

public noncomputable section

open scoped WeierstrassCurve.Affine
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open NumberTheory.GaloisRepresentations.TameMonodromyPair

namespace PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction

/-! ### 1. Prime-Power Divisors Above the Minkowski–Serre Threshold ($m \ge 3$) -/

section RaynaudLevelThreshold

/-- **Raynaud Level Prime-Power Extraction**: every integer $m \ge 3$ coprime to $p$ is divisible
by a prime power $\ell^r \ge 3$ with $\ell$ prime, $\ell \ne p$, and $r \ge 1$ (either an odd prime
$\ell \mid m$ with $r = 1$, or $\ell = 2, r = 2$ when $m$ is a power of $2$). -/
theorem exists_prime_pow_ge_three_dvd {m p : ℕ} (hm : 3 ≤ m) (hcop : Nat.Coprime m p) :
    ∃ ℓ r : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ 1 ≤ r ∧ 3 ≤ ℓ ^ r ∧ ℓ ^ r ∣ m := by
  let k : ℕ := m.factorization 2
  let u : ℕ := m / 2 ^ k
  have hm_ne : m ≠ 0 := by omega
  have h2_dvd : 2 ^ k ∣ m := Nat.ordProj_dvd m 2
  have hm_eq : m = 2 ^ k * u := (Nat.mul_div_cancel' h2_dvd).symm
  have hu_odd : ¬ (2 ∣ u) := Nat.not_dvd_ordCompl Nat.prime_two hm_ne
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ hm_ne (by rw [hm_eq, h0, mul_zero])
  by_cases hu1 : u = 1
  · have h2pow : m = 2 ^ k := by rw [hm_eq, hu1, mul_one]
    have hexp : 2 ≤ k := by
      by_contra hlt
      have hle : k ≤ 1 := by omega
      have hbound : 2 ^ k ≤ 2 := by simpa using Nat.pow_le_pow_right (by omega) hle
      rw [h2pow] at hm; omega
    have h4_dvd : 2 ^ 2 ∣ m := by
      rw [h2pow]; exact pow_dvd_pow 2 hexp
    have h2_ne_p : 2 ≠ p := by
      intro hp
      have h2m : 2 ∣ m := dvd_trans ⟨2, by norm_num⟩ h4_dvd
      have h2p : 2 ∣ p := by rw [← hp]
      have h1 : 2 ∣ Nat.gcd m p := Nat.dvd_gcd h2m h2p
      rw [hcop.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1; omega
    exact ⟨2, 2, Nat.prime_two, h2_ne_p, by omega, by norm_num, h4_dvd⟩
  · let ℓ : ℕ := u.minFac
    have hℓ_prime : ℓ.Prime := Nat.minFac_prime hu1
    have hℓ_dvd_u : ℓ ∣ u := Nat.minFac_dvd u
    have hℓ_dvd_m : ℓ ∣ m := dvd_trans hℓ_dvd_u ⟨2 ^ k, by rw [hm_eq, mul_comm]⟩
    have hℓ_ne_two : ℓ ≠ 2 := fun h2 ↦ hu_odd (h2 ▸ hℓ_dvd_u)
    have hℓ_ge3 : 3 ≤ ℓ := by have := hℓ_prime.two_le; omega
    have hℓ_ne_p : ℓ ≠ p := by
      intro hp
      have h1 : ℓ ∣ Nat.gcd m p := Nat.dvd_gcd hℓ_dvd_m (by rw [hp])
      rw [hcop.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1; omega
    exact ⟨ℓ, 1, hℓ_prime, hℓ_ne_p, le_rfl, by simpa using hℓ_ge3, by simpa using hℓ_dvd_m⟩

end RaynaudLevelThreshold

/-! ### 2. Saturated $\mathbb{Z}_\ell$-Sublattices and Graded Minkowski–Serre Criterion -/

section SaturatedLattices

variable {ℓ n : ℕ} [Fact ℓ.Prime]

/-- Canonical $\mathbb{Z}_\ell$-linear embedding
$\mathbb{Z}_\ell^n \hookrightarrow \mathbb{Q}_\ell^n$. -/
@[expose] def padicIntVecToPadic : (Fin n → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin n → ℚ_[ℓ]) where
  toFun v i := (v i : ℚ_[ℓ])
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp [Algebra.smul_def]

@[simp] theorem padicIntVecToPadic_apply (v : Fin n → ℤ_[ℓ]) (i : Fin n) :
    padicIntVecToPadic v i = (v i : ℚ_[ℓ]) := rfl

theorem padicIntVecToPadic_injective : Function.Injective (padicIntVecToPadic (ℓ := ℓ) (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)

theorem padicIntVecToPadic_mulVec (A : Matrix (Fin n) (Fin n) ℤ_[ℓ]) (v : Fin n → ℤ_[ℓ]) :
    padicIntVecToPadic (A.mulVec v) = (padicIntMatToPadic A).mulVec (padicIntVecToPadic v) := by
  ext i
  simp only [padicIntVecToPadic_apply, Matrix.mulVec, dotProduct, padicIntMatToPadic_apply,
    PadicInt.coe_sum, PadicInt.coe_mul]

/-- Clearing denominators in $\mathbb{Q}_\ell^n$: every vector $v \in \mathbb{Q}_\ell^n$ admits a
nonzero scalar $c \in \mathbb{Z}_\ell$ such that $c \cdot v \in \mathbb{Z}_\ell^n$. -/
theorem exists_padicInt_multiple_vec (v : Fin n → ℚ_[ℓ]) :
    ∃ (c : ℤ_[ℓ]) (_ : c ≠ 0) (u : Fin n → ℤ_[ℓ]),
      padicIntVecToPadic u = (c : ℚ_[ℓ]) • v := by
  classical
  have hfrac : ∀ i : Fin n, ∃ a b : ℤ_[ℓ], b ≠ 0 ∧ v i = (a : ℚ_[ℓ]) / (b : ℚ_[ℓ]) := fun i ↦ by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := ℤ_[ℓ]) (v i)
    refine ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, ?_⟩
    simpa [IsFractionRing.mk'_eq_div] using hab.symm
  choose a b hb hab using hfrac
  let c : ℤ_[ℓ] := ∏ j : Fin n, b j
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb j
  let u : Fin n → ℤ_[ℓ] := fun i ↦ a i * ∏ j ∈ Finset.univ.erase i, b j
  refine ⟨c, hc, u, funext fun i ↦ ?_⟩
  simp only [padicIntVecToPadic_apply, Pi.smul_apply, smul_eq_mul, u, c]
  have hsplit : (∏ j : Fin n, b j) = b i * ∏ j ∈ Finset.univ.erase i, b j :=
    (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
  rw [hsplit, hab i]
  have hbi_ne : (b i : ℚ_[ℓ]) ≠ 0 := fun h ↦ hb i (Subtype.ext h)
  push_cast
  field_simp [hbi_ne]

/-- The **saturated $\mathbb{Z}_\ell$-sublattice** $L_W := \mathbb{Z}_\ell^n \cap W$ cut out by a
$\mathbb{Q}_\ell$-subspace $W \le \mathbb{Q}_\ell^n$. -/
@[expose] def saturatedLattice (W : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ])) :
    Submodule ℤ_[ℓ] (Fin n → ℤ_[ℓ]) :=
  (W.restrictScalars ℤ_[ℓ]).comap padicIntVecToPadic

@[simp] theorem mem_saturatedLattice (W : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ])) (v : Fin n → ℤ_[ℓ]) :
    v ∈ saturatedLattice W ↔ padicIntVecToPadic v ∈ W := Iff.rfl

theorem saturatedLattice_mono {W₁ W₂ : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ])} (h : W₁ ≤ W₂) :
    saturatedLattice W₁ ≤ saturatedLattice W₂ := fun _ hv ↦ h hv

/-- Every subquotient $L_{W_2} / L_{W_1}$ of saturated $\mathbb{Z}_\ell$-lattices is torsion-free
over $\mathbb{Z}_\ell$. -/
theorem saturatedLattice_quotient_isTorsionFree {W₁ W₂ : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ])}
    (_hW : W₁ ≤ W₂) :
    Module.IsTorsionFree ℤ_[ℓ]
      (saturatedLattice W₂ ⧸ (saturatedLattice W₁).comap (saturatedLattice W₂).subtype) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro c x hcx
  by_cases hc : c = 0
  · exact Or.inl hc
  · right
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcx
      rw [Submodule.Quotient.mk_eq_zero]
      change padicIntVecToPadic (c • v.1) ∈ W₁ at hcx
      rw [map_smul] at hcx
      have hcq : (c : ℚ_[ℓ]) • padicIntVecToPadic v.1 ∈ W₁ := hcx
      have hcq_ne : (c : ℚ_[ℓ]) ≠ 0 := fun h ↦ hc (Subtype.ext h)
      have hv1 : padicIntVecToPadic v.1 ∈ W₁ := by
        have := W₁.smul_mem (c : ℚ_[ℓ])⁻¹ hcq
        rwa [inv_smul_smul₀ hcq_ne] at this
      exact hv1

/-- **Free-Module Minkowski–Serre Theorem**: if $Q$ is a finitely generated free $\mathbb{Z}_\ell$-
module (with basis $b : \mathrm{Fin}\,d \to Q$), $\ell^r \ge 3$, and
$f \in \mathrm{Aut}_{\mathbb{Z}_\ell}(Q)$ has finite order $e \ge 1$ and satisfies
$f(x) - x \in \ell^r Q$ for all $x \in Q$, then $f = \mathrm{id}$. -/
theorem minkowski_serre_free_module {Q : Type*} [AddCommGroup Q] [Module ℤ_[ℓ] Q]
    {d r e : ℕ} (b : Module.Basis (Fin d) ℤ_[ℓ] Q) (h3 : 3 ≤ ℓ ^ r) (he : 1 ≤ e)
    (f : Q ≃ₗ[ℤ_[ℓ]] Q)
    (hcong : ∀ x : Q, ∃ y : Q, f x - x = (ℓ : ℤ_[ℓ]) ^ r • y)
    (hord : (f : Q →ₗ[ℤ_[ℓ]] Q) ^ e = 1) :
    ∀ x : Q, f x = x := by
  let A : Matrix (Fin d) (Fin d) ℤ_[ℓ] := LinearMap.toMatrix b b f.toLinearMap
  let Ainv : Matrix (Fin d) (Fin d) ℤ_[ℓ] := LinearMap.toMatrix b b f.symm.toLinearMap
  have hAAinv : A * Ainv = 1 := by
    rw [← LinearMap.toMatrix_comp, show f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ f.apply_symm_apply x, LinearMap.toMatrix_id]
  have hAinvA : Ainv * A = 1 := by
    rw [← LinearMap.toMatrix_comp, show f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ f.symm_apply_apply x, LinearMap.toMatrix_id]
  let u : Matrix.GeneralLinearGroup (Fin d) ℤ_[ℓ] := ⟨A, Ainv, hAAinv, hAinvA⟩
  have hu_mem : u ∈ congruenceSubgroup ℓ d r := by
    rw [mem_congruenceSubgroup_iff]
    intro i j
    obtain ⟨y, hy⟩ := hcong (b j)
    refine ⟨b.repr y i, ?_⟩
    change (LinearMap.toMatrix b b f.toLinearMap) i j -
      (1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j = (ℓ : ℤ_[ℓ]) ^ r * b.repr y i
    have h1 : (1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j = b.repr (b j) i := by
      simp [b.repr_self, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [h1, LinearMap.toMatrix_apply, ← Finsupp.sub_apply, ← map_sub]
    change b.repr (f (b j) - b j) i = (ℓ : ℤ_[ℓ]) ^ r * b.repr y i
    rw [hy, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hu_pow : u ^ e = 1 := by
    ext i j
    have hmat_pow : ∀ k : ℕ, (u ^ k).val = LinearMap.toMatrix b b ((f : Q →ₗ[ℤ_[ℓ]] Q) ^ k) := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Units.val_one, Module.End.one_eq_id, LinearMap.toMatrix_id]
      | succ k ih =>
        rw [pow_succ, pow_succ, Units.val_mul, ih, show u.val = A from rfl,
          Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b]
    rw [hmat_pow e, hord, Module.End.one_eq_id, LinearMap.toMatrix_id, Units.val_one]
  have hu_one : u = 1 := minkowski_serre_torsion_free h3 he hu_mem hu_pow
  have hA_one : A = 1 := congrArg Units.val hu_one
  have hf_id : f.toLinearMap = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_id]; exact hA_one
  exact fun x ↦ LinearMap.congr_fun hf_id x

/-- **Graded Inertia Triviality on Saturated Subquotients**: let $W_1 \le W_2 \le \mathbb{Q}_\ell^n$
be $g_{\mathbb{Q}}$-invariant subspaces for $g \in \Gamma(\ell^r)$ ($\ell^r \ge 3$). If
$g_{\mathbb{Q}}^e$ acts trivially on $W_2 / W_1$ for some $e \ge 1$
(i.e. $(g_{\mathbb{Q}}^e - 1) W_2 \le W_1$), then $g_{\mathbb{Q}}$ itself already acts trivially
on $W_2 / W_1$ (i.e. $(g_{\mathbb{Q}} - 1) W_2 \le W_1$). -/
theorem graded_inertia_trivial_of_congruence {r e : ℕ} (h3 : 3 ≤ ℓ ^ r) (he : 1 ≤ e)
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]} (hg : g ∈ congruenceSubgroup ℓ n r)
    {W₁ W₂ : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ])} (hW : W₁ ≤ W₂)
    (hinv₁ : ∀ v ∈ W₁, (padicIntMatToPadic g.val).mulVec v ∈ W₁)
    (hinv₁' : ∀ v ∈ W₁, (padicIntMatToPadic (g⁻¹).val).mulVec v ∈ W₁)
    (hinv₂ : ∀ v ∈ W₂, (padicIntMatToPadic g.val).mulVec v ∈ W₂)
    (hinv₂' : ∀ v ∈ W₂, (padicIntMatToPadic (g⁻¹).val).mulVec v ∈ W₂)
    (hpow : ∀ v ∈ W₂, ((padicIntMatToPadic g.val) ^ e).mulVec v - v ∈ W₁) :
    ∀ v ∈ W₂, (padicIntMatToPadic g.val).mulVec v - v ∈ W₁ := by
  let L₁ := saturatedLattice (ℓ := ℓ) W₁
  let L₂ := saturatedLattice (ℓ := ℓ) W₂
  let M₁ : Submodule ℤ_[ℓ] L₂ := L₁.comap L₂.subtype
  let Q := L₂ ⧸ M₁
  have _ : Module.IsTorsionFree ℤ_[ℓ] Q := saturatedLattice_quotient_isTorsionFree hW
  have _ : Module.Finite ℤ_[ℓ] L₂ := inferInstance
  have _ : Module.Finite ℤ_[ℓ] Q := inferInstance
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[ℓ]) (M := Q)
  -- Induced ℤ_[ℓ]-linear automorphism of L₂
  have hmem₂ : ∀ v : L₂, g.val.mulVec v.1 ∈ L₂ := fun v ↦ by
    rw [mem_saturatedLattice, padicIntVecToPadic_mulVec]; exact hinv₂ _ v.2
  have hmem₂' : ∀ v : L₂, (g⁻¹).val.mulVec v.1 ∈ L₂ := fun v ↦ by
    rw [mem_saturatedLattice, padicIntVecToPadic_mulVec]; exact hinv₂' _ v.2
  let fL₂ : L₂ →ₗ[ℤ_[ℓ]] L₂ :=
    { toFun := fun v ↦ ⟨g.val.mulVec v.1, hmem₂ v⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add g.val u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul g.val c v.1) }
  let fL₂Inv : L₂ →ₗ[ℤ_[ℓ]] L₂ :=
    { toFun := fun v ↦ ⟨(g⁻¹).val.mulVec v.1, hmem₂' v⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add (g⁻¹).val u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul (g⁻¹).val c v.1) }
  have hfM₁ : M₁ ≤ M₁.comap fL₂ := fun v hv ↦ by
    change padicIntVecToPadic (g.val.mulVec v.1) ∈ W₁
    rw [padicIntVecToPadic_mulVec]; exact hinv₁ _ hv
  have hfM₁' : M₁ ≤ M₁.comap fL₂Inv := fun v hv ↦ by
    change padicIntVecToPadic ((g⁻¹).val.mulVec v.1) ∈ W₁
    rw [padicIntVecToPadic_mulVec]; exact hinv₁' _ hv
  let fQ_lin : Q →ₗ[ℤ_[ℓ]] Q := Submodule.mapQ M₁ M₁ fL₂ hfM₁
  let fQ_inv : Q →ₗ[ℤ_[ℓ]] Q := Submodule.mapQ M₁ M₁ fL₂Inv hfM₁'
  have hfQ_left : ∀ x : Q, fQ_inv (fQ_lin x) = x := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk ⟨(g⁻¹).val.mulVec (g.val.mulVec v.1), _⟩ =
        Submodule.Quotient.mk v
      congr 1; apply Subtype.ext
      change (g⁻¹).val.mulVec (g.val.mulVec v.1) = v.1
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hfQ_right : ∀ x : Q, fQ_lin (fQ_inv x) = x := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk ⟨g.val.mulVec ((g⁻¹).val.mulVec v.1), _⟩ =
        Submodule.Quotient.mk v
      congr 1; apply Subtype.ext
      change g.val.mulVec ((g⁻¹).val.mulVec v.1) = v.1
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  let fQ : Q ≃ₗ[ℤ_[ℓ]] Q := LinearEquiv.ofLinearMap fQ_lin fQ_inv
    (LinearMap.ext hfQ_right) (LinearMap.ext hfQ_left)
  -- Congruence mod ℓ^r descends to Q by saturation of L₂
  have hdvd := (mem_congruenceSubgroup_iff g).mp hg
  let B : Matrix (Fin n) (Fin n) ℤ_[ℓ] := Matrix.of fun i j ↦ (hdvd i j).choose
  have hB : g.val = 1 + (ℓ : ℤ_[ℓ]) ^ r • B := Matrix.ext fun i j ↦ by
    have hsp := (hdvd i j).choose_spec
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, B]
    rw [← hsp, Matrix.sub_apply]; ring
  have hcong : ∀ x : Q, ∃ y : Q, fQ x - x = (ℓ : ℤ_[ℓ]) ^ r • y := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have hdiff : g.val.mulVec v.1 - v.1 = (ℓ : ℤ_[ℓ]) ^ r • B.mulVec v.1 := by
        rw [hB, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left, Matrix.smul_mulVec]
      have hBv_mem : B.mulVec v.1 ∈ L₂ := by
        rw [mem_saturatedLattice]
        have h1 : padicIntVecToPadic (g.val.mulVec v.1 - v.1) ∈ W₂ := by
          rw [map_sub, padicIntVecToPadic_mulVec]
          exact W₂.sub_mem (hinv₂ _ v.2) v.2
        rw [hdiff, map_smul] at h1
        have hℓr_ne : ((ℓ : ℚ_[ℓ]) ^ r) ≠ 0 :=
          pow_ne_zero r (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)
        have h2 : ((ℓ : ℚ_[ℓ]) ^ r) • padicIntVecToPadic (B.mulVec v.1) ∈ W₂ := by
          simpa [Algebra.smul_def] using h1
        have h3 := W₂.smul_mem ((ℓ : ℚ_[ℓ]) ^ r)⁻¹ h2
        rwa [inv_smul_smul₀ hℓr_ne] at h3
      refine ⟨Submodule.Quotient.mk (⟨B.mulVec v.1, hBv_mem⟩ : L₂), ?_⟩
      change Submodule.Quotient.mk (fL₂ v) - Submodule.Quotient.mk v =
        (ℓ : ℤ_[ℓ]) ^ r • Submodule.Quotient.mk (⟨B.mulVec v.1, hBv_mem⟩ : L₂)
      rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul]
      congr 1; exact Subtype.ext hdiff
  -- Finite order fQ^e = 1 on Q
  have hfL₂_pow : ∀ (k : ℕ) (v : L₂), ((fL₂ ^ k) v).1 = (g.val ^ k).mulVec v.1 := fun k ↦ by
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      change g.val.mulVec ((fL₂ ^ k) v).1 = (g.val * g.val ^ k).mulVec v.1
      rw [ih v, Matrix.mulVec_mulVec]
  have hfQ_pow : ∀ (k : ℕ) (v : L₂),
      ((fQ : Q →ₗ[ℤ_[ℓ]] Q) ^ k) (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk ((fL₂ ^ k) v) := fun k ↦ by
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih v, pow_succ', mul_apply_eq_comp]; rfl
  have hord : (fQ : Q →ₗ[ℤ_[ℓ]] Q) ^ e = 1 := by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [one_apply_eq_self, hfQ_pow e v]
      rw [Submodule.Quotient.eq]
      change padicIntVecToPadic (((fL₂ ^ e) v).1 - v.1) ∈ W₁
      rw [hfL₂_pow e v, map_sub, padicIntVecToPadic_mulVec, padicIntMatToPadic_pow]
      exact hpow (padicIntVecToPadic v.1) v.2
  -- Minkowski-Serre forces fQ = id, so (g - 1)(L₂) ⊆ L₁, hence (g_Q - 1)(W₂) ⊆ W₁
  have htrivQ : ∀ x : Q, fQ x = x := minkowski_serre_free_module b h3 he fQ hcong hord
  intro v hv
  obtain ⟨c, hc, u, hu⟩ := exists_padicInt_multiple_vec (ℓ := ℓ) v
  have huL₂ : u ∈ L₂ := by
    rw [mem_saturatedLattice, hu]; exact W₂.smul_mem (c : ℚ_[ℓ]) hv
  have hqu : fQ (Submodule.Quotient.mk ⟨u, huL₂⟩) = Submodule.Quotient.mk ⟨u, huL₂⟩ :=
    htrivQ _
  have huW₁ : padicIntVecToPadic (g.val.mulVec u - u) ∈ W₁ :=
    (Submodule.Quotient.eq M₁).mp hqu
  rw [map_sub, padicIntVecToPadic_mulVec, hu, Matrix.mulVec_smul, ← smul_sub] at huW₁
  have hcq_ne : (c : ℚ_[ℓ]) ≠ 0 := fun h ↦ hc (Subtype.ext h)
  have hres := W₁.smul_mem (c : ℚ_[ℓ])⁻¹ huW₁
  rwa [inv_smul_smul₀ hcq_ne] at hres

end SaturatedLattices

/-! ### 3. Raynaud's Semistable Reduction Criterion over Torsion Fields $K(A[m])$ -/

section RaynaudCriterion

/-- The $\ell^r$-torsion kernel
$\ker(\rho \bmod \ell^r) = \rho^{-1}(\Gamma(\ell^r)) \trianglelefteq G$,
corresponding via Galois theory to the $\ell^r$-torsion field $K(A[\ell^r])$. -/
@[expose] def torsionKernel {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (r : ℕ) : Subgroup G :=
  (congruenceSubgroup ℓ n r).comap ρ

theorem torsionKernel_normal {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (r : ℕ) :
    (torsionKernel ρ r).Normal :=
  Subgroup.Normal.comap (congruenceSubgroup_normal ℓ n r) ρ

theorem torsionKernel_finiteIndex {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (r : ℕ) :
    (torsionKernel ρ r).FiniteIndex := by
  let f := (Matrix.GeneralLinearGroup.map (n := Fin n) (PadicInt.toZModPow (p := ℓ) r)).comp ρ
  have _ : NeZero (ℓ ^ r) := ⟨pow_ne_zero r (Fact.out : ℓ.Prime).ne_zero⟩
  have hker : torsionKernel ρ r = f.ker := rfl
  have _ : Finite (G ⧸ f.ker) :=
    Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).toEquiv.symm
  rw [hker]; exact Subgroup.finiteIndex_of_finite_quotient

/-- Unramifiedness of $\rho$ on a subgroup $H \le G$: every $\sigma \in H$ acts trivially. -/
@[expose] def IsUnramifiedOn {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (H : Subgroup G) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) : Prop :=
  ∀ σ ∈ H, ρ σ = 1

/-- Grothendieck's semistable inertia condition on $H \le G$: every $\sigma \in H$ acts unipotently
of echelon at most $2$, i.e. $(\rho_{\mathbb{Q}}(\sigma) - 1)^2 = 0$. -/
@[expose] def HasSemistableInertia {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (H : Subgroup G) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) : Prop :=
  ∀ σ ∈ H, (padicIntMatToPadic (ρ σ).val - 1) ^ 2 = 0

/-- Potentially good inertia condition: there exists a finite-index normal subgroup
$L \trianglelefteq G$ (corresponding to a finite Galois extension $L/K$) on whose inertia
$I \cap L$ the representation $\rho$ is unramified. -/
@[expose] def HasPotentiallyGoodInertia {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (I : Subgroup G) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) : Prop :=
  ∃ L : Subgroup G, L.Normal ∧ L.FiniteIndex ∧ IsUnramifiedOn (I ⊓ L) ρ

/-- The inertia-fixed subspace $V_\ell^I = \{v \in \mathbb{Q}_\ell^n \mid \forall \sigma \in I,\,
\rho_{\mathbb{Q}}(\sigma) v = v\}$. -/
@[expose] def inertiaFixedSubspace {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (I : Subgroup G) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :
    Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ]) where
  carrier := { v | ∀ σ ∈ I, (padicIntMatToPadic (ρ σ).val).mulVec v = v }
  zero_mem' := fun σ _ ↦ Matrix.mulVec_zero _
  add_mem' := fun hu hv σ hσ ↦ by rw [Matrix.mulVec_add, hu σ hσ, hv σ hσ]
  smul_mem' := fun c _ hv σ hσ ↦ by rw [Matrix.mulVec_smul, hv σ hσ]

@[simp] theorem mem_inertiaFixedSubspace {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (I : Subgroup G) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (v : Fin n → ℚ_[ℓ]) :
    v ∈ inertiaFixedSubspace I ρ ↔ ∀ σ ∈ I, (padicIntMatToPadic (ρ σ).val).mulVec v = v :=
  Iff.rfl

private lemma exp_sub_one_maps_ker_pow {K : Type*} [Field K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (c : K) (k : ℕ) {v : Fin n → K}
    (hv : (N ^ (k + 1)).mulVec v = 0) :
    (N ^ k).mulVec ((nilpotentMatrixExp n (c • N) - 1).mulVec v) = 0 := by
  change (N ^ k).mulVec (((∑ j ∈ Finset.range n,
    (Nat.factorial j : K)⁻¹ • (c • N) ^ j) - 1).mulVec v) = 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
    rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [smul_pow, smul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← pow_add]
    have hge : k + 1 ≤ k + j := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
    rw [hm, pow_add, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]

private lemma subgroup_pow_index_mem {G : Type*} [Group G] {I I' : Subgroup G}
    [hN : (I'.subgroupOf I).Normal] [hF : (I'.subgroupOf I).FiniteIndex]
    (σ : G) (hσ : σ ∈ I) : σ ^ (I'.subgroupOf I).index ∈ I' := by
  have _ : Finite (I ⧸ (I'.subgroupOf I)) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (I ⧸ (I'.subgroupOf I)) := Fintype.ofFinite _
  have hcard : Fintype.card (I ⧸ (I'.subgroupOf I)) = (I'.subgroupOf I).index := by
    rw [Fintype.card_eq_nat_card]; rfl
  have hq : (QuotientGroup.mk (⟨σ, hσ⟩ : I) : I ⧸ (I'.subgroupOf I)) ^
      (I'.subgroupOf I).index = 1 := by
    rw [← hcard]; exact pow_card_eq_one
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  exact hq

/-- **General Congruence Unipotency over $K(A[\ell^r])$**: if
$\rho : G \to^* \mathrm{GL}_n(\mathbb{Z}_\ell)$ acts via $\exp(t_\ell(\sigma) N)$ on a normal
finite-index inertia subgroup $I' \le I$ with $N^k = 0$ and $N$ commuting with $\rho(I)$, then for
every $r$ with $\ell^r \ge 3$, every $\sigma \in I \cap \rho^{-1}(\Gamma(\ell^r))$ is unipotent of
echelon $\le k$: $(\rho_{\mathbb{Q}}(\sigma) - 1)^k = 0$. -/
theorem congruence_unipotent_of_nilpotent_monodromy {ℓ n r k : ℕ} [Fact ℓ.Prime]
    (h3 : 3 ≤ ℓ ^ r) {G : Type*} [Group G] (I I' : Subgroup G) (hI' : I' ≤ I)
    [(I'.subgroupOf I).Normal] [(I'.subgroupOf I).FiniteIndex]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (N : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hNk : N ^ k = 0)
    (hI_comm : ∀ σ ∈ I, padicIntMatToPadic (ρ σ).val * N = N * padicIntMatToPadic (ρ σ).val)
    (hexp : ∀ (σ : G) (hσ : σ ∈ I'),
      padicIntMatToPadic (ρ σ).val =
        nilpotentMatrixExp n
          (((Multiplicative.toAdd (t_ℓ ⟨σ, hI' hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N)) :
    ∀ σ ∈ I ⊓ torsionKernel ρ r, (padicIntMatToPadic (ρ σ).val - 1) ^ k = 0 := by
  intro σ ⟨hσI, hσK⟩
  let g := ρ σ
  let gQ := padicIntMatToPadic g.val
  let e : ℕ := (I'.subgroupOf I).index
  have he : 1 ≤ e := Subgroup.index_pos (H := I'.subgroupOf I)
  have hσe : σ ^ e ∈ I' := subgroup_pow_index_mem σ hσI
  let c : ℚ_[ℓ] := ((Multiplicative.toAdd (t_ℓ ⟨σ ^ e, hI' hσe⟩) : ℤ_[ℓ]) : ℚ_[ℓ])
  have hgQe : gQ ^ e = nilpotentMatrixExp n (c • N) := by
    have h1 := hexp (σ ^ e) hσe
    rw [map_pow, Units.val_pow_eq_pow_val, padicIntMatToPadic_pow] at h1
    exact h1
  -- Commutativity of gQ and gQ⁻¹ with N^j
  have hgQ_comm_pow : ∀ j : ℕ, gQ * N ^ j = N ^ j * gQ := fun j ↦
    Commute.pow_right (hI_comm σ hσI) j
  have hgQinv_comm_pow : ∀ j : ℕ,
      padicIntMatToPadic (g⁻¹).val * N ^ j = N ^ j * padicIntMatToPadic (g⁻¹).val := fun j ↦ by
    have hinv_I : σ⁻¹ ∈ I := I.inv_mem hσI
    have hcomm1 := hI_comm σ⁻¹ hinv_I
    rw [map_inv] at hcomm1
    exact Commute.pow_right hcomm1 j
  -- Step-by-step drop across ker(N^{j+1}) / ker(N^j) via graded Minkowski-Serre
  have hstep : ∀ j : ℕ, ∀ v : Fin n → ℚ_[ℓ],
      (N ^ (j + 1)).mulVec v = 0 → (N ^ j).mulVec ((gQ - 1).mulVec v) = 0 := fun j v hv ↦ by
    let W₁ := LinearMap.ker (Matrix.toLin' (N ^ j))
    let W₂ := LinearMap.ker (Matrix.toLin' (N ^ (j + 1)))
    have hW : W₁ ≤ W₂ := fun w hw ↦ by
      change (N ^ (j + 1)).mulVec w = 0
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change (N ^ j).mulVec w = 0 at hw
      rw [hw, Matrix.mulVec_zero]
    have hinv₁ : ∀ w ∈ W₁, gQ.mulVec w ∈ W₁ := fun w hw ↦ by
      change (N ^ j).mulVec (gQ.mulVec w) = 0
      rw [Matrix.mulVec_mulVec, ← hgQ_comm_pow j, ← Matrix.mulVec_mulVec]
      change (N ^ j).mulVec w = 0 at hw
      rw [hw, Matrix.mulVec_zero]
    have hinv₁' : ∀ w ∈ W₁, (padicIntMatToPadic (g⁻¹).val).mulVec w ∈ W₁ := fun w hw ↦ by
      change (N ^ j).mulVec ((padicIntMatToPadic (g⁻¹).val).mulVec w) = 0
      rw [Matrix.mulVec_mulVec, ← hgQinv_comm_pow j, ← Matrix.mulVec_mulVec]
      change (N ^ j).mulVec w = 0 at hw
      rw [hw, Matrix.mulVec_zero]
    have hinv₂ : ∀ w ∈ W₂, gQ.mulVec w ∈ W₂ := fun w hw ↦ by
      change (N ^ (j + 1)).mulVec (gQ.mulVec w) = 0
      rw [Matrix.mulVec_mulVec, ← hgQ_comm_pow (j + 1), ← Matrix.mulVec_mulVec]
      change (N ^ (j + 1)).mulVec w = 0 at hw
      rw [hw, Matrix.mulVec_zero]
    have hinv₂' : ∀ w ∈ W₂, (padicIntMatToPadic (g⁻¹).val).mulVec w ∈ W₂ := fun w hw ↦ by
      change (N ^ (j + 1)).mulVec ((padicIntMatToPadic (g⁻¹).val).mulVec w) = 0
      rw [Matrix.mulVec_mulVec, ← hgQinv_comm_pow (j + 1), ← Matrix.mulVec_mulVec]
      change (N ^ (j + 1)).mulVec w = 0 at hw
      rw [hw, Matrix.mulVec_zero]
    have hpowW : ∀ w ∈ W₂, (gQ ^ e).mulVec w - w ∈ W₁ := fun w hw ↦ by
      change (N ^ j).mulVec ((gQ ^ e).mulVec w - w) = 0
      have hsub : (nilpotentMatrixExp n (c • N)).mulVec w - w =
          (nilpotentMatrixExp n (c • N) - 1).mulVec w := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [hgQe, hsub]
      exact exp_sub_one_maps_ker_pow c j hw
    have hres := graded_inertia_trivial_of_congruence h3 he hσK hW
      hinv₁ hinv₁' hinv₂ hinv₂' hpowW v hv
    change (N ^ j).mulVec (gQ.mulVec v - v) = 0 at hres
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec]
  -- Induction on j: ((gQ - 1)^j) annihilates ker(N^j)
  have hind : ∀ j : ℕ, ∀ v : Fin n → ℚ_[ℓ],
      (N ^ j).mulVec v = 0 → ((gQ - 1) ^ j).mulVec v = 0 := fun j ↦ by
    induction j with
    | zero => intro v hv; simpa using hv
    | succ j ih =>
      intro v hv
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact ih _ (hstep j v hv)
  have hall : ∀ v : Fin n → ℚ_[ℓ], ((gQ - 1) ^ k).mulVec v = 0 := fun v ↦
    hind k v (by rw [hNk, Matrix.zero_mulVec])
  exact Matrix.ext fun i j ↦ by
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this

/-- **Raynaud's Semistable Reduction Criterion (Grothendieck SGA 7 I, Exposé IX, Prop. 4.7)**:
for any integral $\ell$-adic representation $\rho : G \to^* \mathrm{GL}_n(\mathbb{Z}_\ell)$
satisfying Grothendieck's monodromy theorem whose monodromy operator satisfies $N^2 = 0$ (the
abelian-variety regime, e.g. all $2$-dimensional representations and symplectic Tate modules with
isotropic $\mathrm{im}(N)$) and commutes with $\rho(I)$ (since $\chi_\ell|_I = 1$ for $\ell \ne p$),
for every $r \ge 1$ with $\ell^r \ge 3$ (hence over $K(A[m])$ for every integer $m \ge 3$ coprime
to $p$), the inertia subgroup $I_{K(A[\ell^r])} = I \cap \ker(\rho \bmod \ell^r)$ is normal of
finite index in $I$ and satisfies:
1. **Unipotency of echelon $\le 2$ (semistable reduction)**:
   $(\rho_{\mathbb{Q}}(\sigma) - 1)^2 = 0$;
2. **Exact exponential monodromy law**:
   $\rho_{\mathbb{Q}}(\sigma) = 1 + t_\ell(\sigma) \cdot N = \exp(t_\ell(\sigma) \cdot N)$
   for all $\sigma \in I_{K(A[\ell^r])}$. -/
theorem raynaud_semistable_reduction_criterion {ℓ n r : ℕ} [Fact ℓ.Prime]
    (h3 : 3 ≤ ℓ ^ r) {G : Type*} [Group G] (I I' : Subgroup G) (hI' : I' ≤ I)
    [(I'.subgroupOf I).Normal] [(I'.subgroupOf I).FiniteIndex]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (N : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hN2 : N ^ 2 = 0)
    (hI_comm : ∀ σ ∈ I, padicIntMatToPadic (ρ σ).val * N = N * padicIntMatToPadic (ρ σ).val)
    (hexp : ∀ (σ : G) (hσ : σ ∈ I'),
      padicIntMatToPadic (ρ σ).val =
        nilpotentMatrixExp n
          (((Multiplicative.toAdd (t_ℓ ⟨σ, hI' hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N)) :
    ((I ⊓ torsionKernel ρ r).subgroupOf I).Normal ∧
      ((I ⊓ torsionKernel ρ r).subgroupOf I).FiniteIndex ∧
      HasSemistableInertia (I ⊓ torsionKernel ρ r) ρ ∧
      ∀ (σ : G) (hσ : σ ∈ I ⊓ torsionKernel ρ r),
        padicIntMatToPadic (ρ σ).val =
          1 + ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N := by
  have _ : (torsionKernel ρ r).Normal := torsionKernel_normal ρ r
  have _ : (torsionKernel ρ r).FiniteIndex := torsionKernel_finiteIndex ρ r
  have hsub_eq : (I ⊓ torsionKernel ρ r).subgroupOf I = (torsionKernel ρ r).subgroupOf I := by
    ext ⟨σ, _⟩; simp [Subgroup.mem_subgroupOf]
  have hnorm : ((I ⊓ torsionKernel ρ r).subgroupOf I).Normal := by
    rw [hsub_eq]; exact Subgroup.normal_subgroupOf
  have hfin : ((I ⊓ torsionKernel ρ r).subgroupOf I).FiniteIndex := by
    rw [hsub_eq]; infer_instance
  have hsemi : HasSemistableInertia (I ⊓ torsionKernel ρ r) ρ :=
    congruence_unipotent_of_nilpotent_monodromy h3 I I' hI' ρ t_ℓ N hN2 hI_comm hexp
  refine ⟨hnorm, hfin, hsemi, fun σ hσ ↦ ?_⟩
  let gQ := padicIntMatToPadic (ρ σ).val
  let U := gQ - 1
  have hU2 : U ^ 2 = 0 := hsemi σ hσ
  have hgQ_eq : gQ = 1 + U := by simp [U]
  let e : ℕ := (I'.subgroupOf I).index
  have he_pos : 0 < e := Subgroup.index_pos (H := I'.subgroupOf I)
  have hσe : σ ^ e ∈ I' := subgroup_pow_index_mem σ hσ.1
  -- (1 + U)^e = 1 + e • U since U^2 = 0
  have hpow_lin : ∀ (m : ℕ) (X : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
      X ^ 2 = 0 → (1 + X) ^ m = 1 + (m : ℚ_[ℓ]) • X := fun m X hX2 ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
        Matrix.smul_mul, show X * X = X ^ 2 from (sq X).symm, hX2, smul_zero, add_zero,
        add_assoc, Nat.cast_succ, add_smul, one_smul]
  have hLHS : gQ ^ e = 1 + (e : ℚ_[ℓ]) • U := by rw [hgQ_eq, hpow_lin e U hU2]
  -- Also gQ^e = exp(t_ℓ(σ^e) • N) = 1 + (e * t_ℓ(σ)) • N since N^2 = 0
  have ht_pow : Multiplicative.toAdd (t_ℓ ⟨σ ^ e, hI' hσe⟩) =
      (e : ℤ_[ℓ]) * Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) := by
    have h1 : (⟨σ ^ e, hI' hσe⟩ : I) = (⟨σ, hσ.1⟩ : I) ^ e := Subtype.ext rfl
    rw [h1, map_pow, toAdd_pow, nsmul_eq_mul]
  have hexp_lin : ∀ c : ℚ_[ℓ], nilpotentMatrixExp n (c • N) = 1 + c • N := fun c ↦ by
    rcases n with _ | _ | n'
    · ext i; exact Fin.elim0 i
    · have hN0 : N = 0 := by
        ext i j
        have hi := Fin.eq_zero i; have hj := Fin.eq_zero j; subst hi; subst hj
        have hsq := congrFun (congrFun hN2 0) 0
        simp only [sq, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
          Fin.isValue, Matrix.zero_apply] at hsq
        exact mul_self_eq_zero.mp hsq
      rw [hN0, smul_zero, nilpotentMatrixExp_zero le_rfl, add_zero]
    · change ∑ j ∈ Finset.range (n' + 2),
        (Nat.factorial j : ℚ_[ℓ])⁻¹ • (c • N) ^ j = 1 + c • N
      have hsplit : Finset.range (n' + 2) = insert 0 (insert 1 (Finset.Ico 2 (n' + 2))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hrest : ∑ j ∈ Finset.Ico 2 (n' + 2),
          (Nat.factorial j : ℚ_[ℓ])⁻¹ • (c • N) ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj.1
          rw [smul_pow, hm, pow_add N m 2, hN2, Matrix.mul_zero, smul_zero, smul_zero]
      rw [hrest, add_zero]
      simp
  have hRHS : gQ ^ e =
      1 + ((e : ℚ_[ℓ]) * ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ])) • N := by
    have h1 := hexp (σ ^ e) hσe
    rw [map_pow, Units.val_pow_eq_pow_val, padicIntMatToPadic_pow] at h1
    rw [h1, ht_pow, hexp_lin]; push_cast; rfl
  have heq : (e : ℚ_[ℓ]) • U =
      (e : ℚ_[ℓ]) • (((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) := by
    have h1 := hLHS.symm.trans hRHS
    rw [smul_smul]
    exact add_left_cancel h1
  have he_ne : (e : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU_eq : U = ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N :=
    smul_right_injective (Matrix (Fin n) (Fin n) ℚ_[ℓ]) he_ne heq
  change gQ = 1 + ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N
  rw [hgQ_eq, hU_eq]

/-- **Sharpness Counterexample at $m = 2$ (Matrix Level)**:
$-I_2 \in \Gamma(2) \le \mathrm{GL}_2(\mathbb{Z}_2)$ has order $2$ and is NOT unipotent, showing
the Raynaud / Minkowski–Serre threshold $\ell^r \ge 3$ cannot be relaxed to $m = 2$. -/
theorem raynaud_m_eq_two_counterexample_matrix :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℤ_[2],
      A ∈ congruenceSubgroup 2 2 1 ∧ A ^ 2 = 1 ∧ A ≠ 1 ∧
      ∀ k : ℕ, (padicIntMatToPadic A.val - 1) ^ k ≠ 0 := by
  let A : Matrix.GeneralLinearGroup (Fin 2) ℤ_[2] :=
    ⟨-(1 : Matrix (Fin 2) (Fin 2) ℤ_[2]), -(1 : Matrix (Fin 2) (Fin 2) ℤ_[2]),
      by simp, by simp⟩
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · rw [mem_congruenceSubgroup_iff]
    intro i j
    change ((2 : ℤ_[2]) ^ 1) ∣ ((-(1 : Matrix (Fin 2) (Fin 2) ℤ_[2])) - 1) i j
    rw [pow_one]
    by_cases hij : i = j
    · subst hij; refine ⟨-1, ?_⟩; simp; ring
    · refine ⟨0, ?_⟩; simp [Matrix.one_apply_ne hij]
  · exact Units.ext (by
      rw [sq, Units.val_mul]; change (-(1 : Matrix (Fin 2) (Fin 2) ℤ_[2])) * (-1) = 1; simp)
  · intro h1
    have h00 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 2) ℤ_[2] ↦ u.val) h1) 0) 0
    simp only [A, Matrix.neg_apply, Matrix.one_apply_eq, Units.val_one] at h00
    have h20 : (2 : ℤ_[2]) = 0 := by linear_combination -h00
    have hne : (2 : ℤ_[2]) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)
    exact hne h20
  · intro k hk
    have hmat : padicIntMatToPadic A.val - 1 =
        (-2 : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [A, Matrix.sub_apply, padicIntMatToPadic_apply, Matrix.neg_apply,
          Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one, PadicInt.coe_neg,
          PadicInt.coe_one]
        norm_num
      · simp only [A, Matrix.sub_apply, padicIntMatToPadic_apply, Matrix.neg_apply,
          Matrix.one_apply_ne hij, neg_zero, PadicInt.coe_zero, sub_zero, Matrix.smul_apply,
          smul_eq_mul, mul_zero]
    rw [hmat, smul_pow, one_pow] at hk
    have h00 := congrFun (congrFun hk 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    exact pow_ne_zero k (by norm_num : (-2 : ℚ_[2]) ≠ 0) h00

/-- **Sharpness Counterexample at $m = 2$ (Elliptic Curve over $\mathbb{Q}_5$)**:
the elliptic curve $E : y^2 = x^3 - 25 x = x(x - 5)(x + 5)$ over $\mathbb{Q}_5$ has ALL $2$-torsion
points already $\mathbb{Q}_5$-rational (so $\mathbb{Q}_5(E[2]) = \mathbb{Q}_5$), yet has additive
Kodaira reduction $\mathrm{I}_0^*$ (NOT semistable; minimal semistable ramification index $e = 2$,
achieving good reduction $\mathrm{I}_0$ over $\mathbb{Q}_5(\sqrt{5})$). -/
theorem raynaud_elliptic_m2_sharpness_p5 :
    IsTamePadicRealization 5 (-25) 0 .I0Star ∧
      (∀ x : ℚ_[5], x ^ 3 - 25 * x = x * (x - 5) * (x + 5)) ∧
      KodairaType.I0Star.toReductionType = .additive ∧
      KodairaType.I0Star.isPotentiallyGood ∧
      KodairaType.I0Star.minSemistableRamDeg = 2 ∧
      KodairaType.I0Star.baseChangeTame 2 = .I0 := by
  refine ⟨?_, fun x ↦ by ring, rfl, trivial, rfl, rfl⟩
  have h2 := isUnit_two_padicInt 5 (by decide)
  have h3 := isUnit_three_padicInt 5 (by decide)
  have hDne_int : (4 * (-25 : ℤ) ^ 3 + 27 * (0 : ℤ) ^ 2) ≠ 0 := by norm_num
  have hinner_ne : ((4 * (-25 : ℤ) ^ 3 + 27 * (0 : ℤ) ^ 2 : ℤ) : ℤ_[5]) ≠ 0 :=
    fun h0 ↦ hDne_int ((PadicInt.intCast_eq _ 0).mp h0)
  have hm16 : IsUnit (-16 : ℤ_[5]) := (isUnit_tame_constants ℤ_[5] h2 h3).2.2.2.2.2.1
  have hΔne : (shortWeierstrass ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5])).Δ ≠ 0 := by
    rw [(shortWeierstrass_invariants ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5])).2.2]
    have heq : (-16 : ℤ_[5]) * (4 * ((-25 : ℤ) : ℤ_[5]) ^ 3 + 27 * ((0 : ℤ) : ℤ_[5]) ^ 2) =
        (-16 : ℤ_[5]) * ((4 * (-25 : ℤ) ^ 3 + 27 * (0 : ℤ) ^ 2 : ℤ) : ℤ_[5]) := by
      norm_num
    rw [heq]; exact mul_ne_zero hm16.ne_zero hinner_ne
  have hE : ((shortWeierstrass ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5]))⁄ℚ_[5]).IsElliptic := by
    refine ⟨IsUnit.mk0 _ ?_⟩
    change ((shortWeierstrass ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5])).map
      (algebraMap ℤ_[5] ℚ_[5])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ hΔne (Subtype.ext h0)
  have hvalA : padicValInt 5 (-25 : ℤ) = 2 := by
    have hnat : ((-25 : ℤ).natAbs) = 5 ^ 2 := by norm_num
    rw [padicValInt, hnat, Nat.multiplicity_prime_pow]
  have hvalD : padicValInt 5 (4 * (-25 : ℤ) ^ 3 + 27 * (0 : ℤ) ^ 2) = 6 := by
    have hnat : ((4 * (-25 : ℤ) ^ 3 + 27 * (0 : ℤ) ^ 2).natAbs) = 4 * 5 ^ 6 := by norm_num
    rw [padicValInt, hnat, Nat.multiplicity_mul (by norm_num) (by norm_num),
      multiplicity_eq_zero_of_not_dvd (by norm_num), zero_add, Nat.multiplicity_prime_pow]
  have hcapA : cappedVal (IsDiscreteValuationRing.addVal ℤ_[5] ((-25 : ℤ) : ℤ_[5])) 4 = 2 := by
    rw [addVal_padicInt_intCast 5 (by norm_num), hvalA]; rfl
  have hcapB : cappedVal (IsDiscreteValuationRing.addVal ℤ_[5] ((0 : ℤ) : ℤ_[5])) 6 = 6 := by
    simp
  have hnatD : natAddVal ℤ_[5] (shortWeierstrass ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5])).Δ = 6 := by
    have h1 := addVal_eq_coe_natAddVal ℤ_[5] hΔne
    rw [(addVal_shortWeierstrass_invariants ℤ_[5] h2 h3 _ _).2.2,
      show (4 * ((-25 : ℤ) : ℤ_[5]) ^ 3 + 27 * ((0 : ℤ) : ℤ_[5]) ^ 2 : ℤ_[5]) =
        ((4 * (-25 : ℤ) ^ 3 + 27 * (0 : ℤ) ^ 2 : ℤ) : ℤ_[5]) by norm_num,
      addVal_padicInt_intCast 5 hDne_int, hvalD] at h1
    exact (Nat.cast_inj.mp h1).symm
  have hmin : ((shortWeierstrass ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5]))⁄ℚ_[5]).IsMinimal ℤ_[5] := by
    rw [shortWeierstrass_isMinimal_iff_addVal ℤ_[5] (K := ℚ_[5]) h2 h3]
    left; rw [addVal_padicInt_intCast 5 (by norm_num), hvalA]; decide
  have hT : tameKodairaType ℤ_[5] ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5]) = .I0Star := by
    have _ := hE; have _ := hmin
    have hm1 := tameKodairaType_matchesTameTable ℤ_[5] (K := ℚ_[5]) h2 h3
      ((-25 : ℤ) : ℤ_[5]) ((0 : ℤ) : ℤ_[5])
    rw [hcapA, hcapB, hnatD] at hm1
    have hm2 : MatchesTameTable .I0Star 2 6 6 := ⟨by omega, by omega, Or.inl rfl, rfl⟩
    exact matchesTameTable_unique hm1 hm2
  exact ⟨hE, hmin, hT, by rw [hnatD]; rfl, oggSaitoFormula .I0Star⟩

end RaynaudCriterion

/-! ### 4. Néron–Ogg–Shafarevich and Serre–Tate Reduction Criteria -/

section NeronOggShafarevichSerreTate

private lemma eq_one_of_unipotent_two_and_pow_eq_one {K : Type*} [Field K] [CharZero K]
    {n e : ℕ} (he : 1 ≤ e) {A : Matrix (Fin n) (Fin n) K}
    (hU2 : (A - 1) ^ 2 = 0) (hAe : A ^ e = 1) : A = 1 := by
  let U := A - 1
  have hA : A = 1 + U := by simp [U]
  have hpow : ∀ m : ℕ, (1 + U) ^ m = 1 + (m : K) • U := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
        Matrix.smul_mul, show U * U = U ^ 2 from (sq U).symm, hU2, smul_zero, add_zero,
        add_assoc, Nat.cast_succ, add_smul, one_smul]
  rw [hA, hpow e] at hAe
  have heU : (e : K) • U = 0 := by
    have := congrArg (· - (1 : Matrix (Fin n) (Fin n) K)) hAe
    simpa only [add_sub_cancel_left, sub_self] using this
  have hU0 : U = 0 := (smul_eq_zero.mp heU).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  rw [hA, hU0, add_zero]

/-- **Néron–Ogg–Shafarevich Good Reduction Criterion**: under Grothendieck's $\ell$-adic monodromy
theorem with $I$-commuting monodromy $N$ ($N^n = 0$), the following characterizations of good
reduction are equivalent:
1. $T_\ell(A)$ is unramified (`IsUnramifiedOn I ρ`),
2. $V_\ell(A)^{I_K} = V_\ell(A)$ (`inertiaFixedSubspace I ρ = ⊤`),
3. $\dim_{\mathbb{Q}_\ell} V_\ell(A)^{I_K} = n$,
4. $T_\ell(A)$ has semistable inertia (`HasSemistableInertia I ρ`) AND vanishing monodromy
   ($N = 0$). -/
theorem neron_ogg_shafarevich_good_reduction_criterion {ℓ n : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] (I I' : Subgroup G) (hI' : I' ≤ I)
    [(I'.subgroupOf I).Normal] [(I'.subgroupOf I).FiniteIndex]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (s : Multiplicative ℤ_[ℓ] →* I) (hs : ∀ x, t_ℓ (s x) = x)
    (N : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hNn : N ^ n = 0)
    (hexp : ∀ (σ : G) (hσ : σ ∈ I'),
      padicIntMatToPadic (ρ σ).val =
        nilpotentMatrixExp n
          (((Multiplicative.toAdd (t_ℓ ⟨σ, hI' hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N)) :
    (IsUnramifiedOn I ρ ↔ inertiaFixedSubspace I ρ = ⊤) ∧
      (inertiaFixedSubspace I ρ = ⊤ ↔ Module.finrank ℚ_[ℓ] (inertiaFixedSubspace I ρ) = n) ∧
      (IsUnramifiedOn I ρ ↔ HasSemistableInertia I ρ ∧ N = 0) := by
  have h12 : IsUnramifiedOn I ρ ↔ inertiaFixedSubspace I ρ = ⊤ := by
    refine ⟨fun hunr ↦ ?_, fun htop σ hσ ↦ ?_⟩
    · rw [eq_top_iff]; intro v _ σ hσ
      rw [hunr σ hσ, Units.val_one, padicIntMatToPadic_one, Matrix.one_mulVec]
    · apply Units.ext
      apply padicIntMatToPadic_injective
      rw [Units.val_one, padicIntMatToPadic_one]
      ext i j
      have hvec : (padicIntMatToPadic (ρ σ).val).mulVec (Pi.single j 1) = Pi.single j 1 :=
        (htop ▸ Submodule.mem_top : Pi.single j (1 : ℚ_[ℓ]) ∈ inertiaFixedSubspace I ρ) σ hσ
      have h := congrFun hvec i
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using h
  have h23 : inertiaFixedSubspace I ρ = ⊤ ↔
      Module.finrank ℚ_[ℓ] (inertiaFixedSubspace I ρ) = n := by
    refine ⟨fun htop ↦ by rw [htop, finrank_top, Module.finrank_fin_fun], fun hdim ↦ ?_⟩
    exact Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
  have h14 : IsUnramifiedOn I ρ ↔ HasSemistableInertia I ρ ∧ N = 0 := by
    refine ⟨fun hunr ↦ ⟨fun σ hσ ↦ by
        rw [hunr σ hσ, Units.val_one, padicIntMatToPadic_one, sub_self, zero_pow (by decide)], ?_⟩,
      fun ⟨hsemi, hN0⟩ σ hσ ↦ ?_⟩
    · let e : ℕ := (I'.subgroupOf I).index
      have he_pos : 0 < e := Subgroup.index_pos (H := I'.subgroupOf I)
      let τ : I := s (Multiplicative.ofAdd (1 : ℤ_[ℓ]))
      have hτe : (τ.1) ^ e ∈ I' := subgroup_pow_index_mem τ.1 τ.2
      have ht_τe : Multiplicative.toAdd (t_ℓ ⟨(τ.1) ^ e, hI' hτe⟩) = (e : ℤ_[ℓ]) := by
        have h1 : (⟨(τ.1) ^ e, hI' hτe⟩ : I) = τ ^ e := Subtype.ext rfl
        rw [h1, map_pow, hs, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
      have h1 := hexp ((τ.1) ^ e) hτe
      rw [hunr _ (hI' hτe), Units.val_one, padicIntMatToPadic_one, ht_τe,
        PadicInt.coe_natCast] at h1
      have heN_nil : ((e : ℚ_[ℓ]) • N) ^ n = 0 := by rw [smul_pow, hNn, smul_zero]
      have hlog := congrArg (nilpotentMatrixLog n) h1.symm
      rw [nilpotentMatrixLog_nilpotentMatrixExp heN_nil, nilpotentMatrixLog_one] at hlog
      exact (smul_eq_zero.mp hlog).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)
      · let e : ℕ := (I'.subgroupOf I).index
        have he : 1 ≤ e := Subgroup.index_pos (H := I'.subgroupOf I)
        have hσe : σ ^ e ∈ I' := subgroup_pow_index_mem σ hσ
        have hgQe : (padicIntMatToPadic (ρ σ).val) ^ e = 1 := by
          have h1 := hexp (σ ^ e) hσe
          rw [map_pow, Units.val_pow_eq_pow_val, padicIntMatToPadic_pow, hN0, smul_zero,
            nilpotentMatrixExp_zero hn] at h1
          exact h1
        have hgQ1 : padicIntMatToPadic (ρ σ).val = 1 :=
          eq_one_of_unipotent_two_and_pow_eq_one he (hsemi σ hσ) hgQe
        exact Units.ext (padicIntMatToPadic_injective (by simpa using hgQ1))
  exact ⟨h12, h23, h14⟩

/-- **Serre–Tate Potentially Good Reduction Criterion (1968, Theorem 2)**: under Grothendieck's
$\ell$-adic monodromy theorem, the following five conditions are equivalent:
1. **Potentially good reduction**: there exists a finite Galois extension $L/K$
   ($L \trianglelefteq G$ of finite index) over which $T_\ell(A)$ is unramified;
2. **Open trivial inertia**: there exists a finite-index subgroup $I_0 \le I$ acting trivially;
3. **Finite inertia image**: $\rho(I) \subseteq \mathrm{GL}_n(\mathbb{Z}_\ell)$ is finite;
4. **Vanishing monodromy**: the Grothendieck monodromy operator satisfies $N = 0$;
5. **Raynaud–Serre–Tate good reduction over $K(A[\ell^r])$**: $T_\ell(A)$ is unramified over
   $K(A[\ell^r])$ for EVERY prime power $\ell^r \ge 3$. -/
theorem serre_tate_potentially_good_reduction_criterion {ℓ n : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] (I I' : Subgroup G) (hI' : I' ≤ I)
    [(I'.subgroupOf I).Normal] [(I'.subgroupOf I).FiniteIndex]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (s : Multiplicative ℤ_[ℓ] →* I) (hs : ∀ x, t_ℓ (s x) = x)
    (N : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hNn : N ^ n = 0)
    (hexp : ∀ (σ : G) (hσ : σ ∈ I'),
      padicIntMatToPadic (ρ σ).val =
        nilpotentMatrixExp n
          (((Multiplicative.toAdd (t_ℓ ⟨σ, hI' hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N)) :
    (HasPotentiallyGoodInertia I ρ ↔
        ∃ I₀ : Subgroup G, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧ IsUnramifiedOn I₀ ρ) ∧
      ((∃ I₀ : Subgroup G, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧ IsUnramifiedOn I₀ ρ) ↔
        Set.Finite (Set.range fun σ : I ↦ ρ σ.1)) ∧
      (Set.Finite (Set.range fun σ : I ↦ ρ σ.1) ↔ N = 0) ∧
      (N = 0 ↔ ∀ r : ℕ, 3 ≤ ℓ ^ r → IsUnramifiedOn (I ⊓ torsionKernel ρ r) ρ) ∧
      ((∀ r : ℕ, 3 ≤ ℓ ^ r → IsUnramifiedOn (I ⊓ torsionKernel ρ r) ρ) ↔
        HasPotentiallyGoodInertia I ρ) := by
  -- 1 → 2
  have h12 : HasPotentiallyGoodInertia I ρ →
      ∃ I₀ : Subgroup G, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧ IsUnramifiedOn I₀ ρ := by
    rintro ⟨L, _, hLfin, hunr⟩
    have hsub : (I ⊓ L).subgroupOf I = L.subgroupOf I := by
      ext ⟨σ, _⟩; simp [Subgroup.mem_subgroupOf]
    exact ⟨I ⊓ L, inf_le_left, by rw [hsub]; infer_instance, hunr⟩
  -- 2 → 3
  have h23 : (∃ I₀ : Subgroup G, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧ IsUnramifiedOn I₀ ρ) →
      Set.Finite (Set.range fun σ : I ↦ ρ σ.1) := by
    rintro ⟨I₀, _, hfin, hunr⟩
    have _ : Finite (I ⧸ (I₀.subgroupOf I)) := Subgroup.finite_quotient_of_finiteIndex
    let g : I ⧸ (I₀.subgroupOf I) → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] :=
      Quotient.lift (fun σ : I ↦ ρ σ.1) fun σ₁ σ₂ hrel ↦ by
        change (QuotientGroup.leftRel (I₀.subgroupOf I)) σ₁ σ₂ at hrel
        rw [QuotientGroup.leftRel_apply] at hrel
        have h1 : ρ (σ₁⁻¹ * σ₂).1 = 1 := hunr _ hrel
        change ρ (σ₁.1⁻¹ * σ₂.1) = 1 at h1
        rw [map_mul, map_inv, inv_mul_eq_one] at h1
        exact h1
    have hsub : Set.range (fun σ : I ↦ ρ σ.1) ⊆ Set.range g := by
      rintro _ ⟨σ, rfl⟩; exact ⟨QuotientGroup.mk σ, rfl⟩
    exact (Set.finite_range g).subset hsub
  -- 3 → 4
  have h34 : Set.Finite (Set.range fun σ : I ↦ ρ σ.1) → N = 0 := by
    intro hfin
    let e : ℕ := (I'.subgroupOf I).index
    have he_pos : 0 < e := Subgroup.index_pos (H := I'.subgroupOf I)
    let τ : I := s (Multiplicative.ofAdd (1 : ℤ_[ℓ]))
    have hτe : (τ.1) ^ e ∈ I' := subgroup_pow_index_mem τ.1 τ.2
    let γ : I := ⟨(τ.1) ^ e, hI' hτe⟩
    have hpow_mem : ∀ k : ℕ, (ρ γ.1) ^ k ∈ Set.range (fun σ : I ↦ ρ σ.1) := fun k ↦
      ⟨γ ^ k, by change ρ (γ.1 ^ k) = (ρ γ.1) ^ k; rw [map_pow]⟩
    have hnotinj : ¬ Function.Injective (fun k : ℕ ↦ (⟨(ρ γ.1) ^ k, hpow_mem k⟩ :
        Set.range (fun σ : I ↦ ρ σ.1))) := by
      have _ : Finite (Set.range (fun σ : I ↦ ρ σ.1)) := hfin.to_subtype
      intro hinj
      have _ : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    have hval : (ρ γ.1) ^ a = (ρ γ.1) ^ b := congrArg Subtype.val hab
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (Ne.symm hne) hval.symm (by omega)
    let d : ℕ := b - a
    have hd_pos : 0 < d := by omega
    have hpow_d : (ρ γ.1) ^ d = 1 := by
      have hba : a + d = b := by omega
      rw [← hba, pow_add] at hval
      exact (mul_left_cancel (show (ρ γ.1) ^ a * 1 = (ρ γ.1) ^ a * (ρ γ.1) ^ d by
        simpa using hval)).symm
    have hγd : (γ.1) ^ d ∈ I' := I'.pow_mem hτe d
    have ht_γd : Multiplicative.toAdd (t_ℓ ⟨(γ.1) ^ d, hI' hγd⟩) = ((d * e : ℕ) : ℤ_[ℓ]) := by
      have h1 : (⟨(γ.1) ^ d, hI' hγd⟩ : I) = τ ^ (e * d) := Subtype.ext (by
        change ((τ.1) ^ e) ^ d = (τ.1) ^ (e * d); rw [← pow_mul])
      rw [h1, map_pow, hs, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, mul_comm]
    have h1 := hexp ((γ.1) ^ d) hγd
    rw [map_pow, hpow_d, Units.val_one, padicIntMatToPadic_one, ht_γd,
      PadicInt.coe_natCast] at h1
    have hdeN_nil : (((d * e : ℕ) : ℚ_[ℓ]) • N) ^ n = 0 := by rw [smul_pow, hNn, smul_zero]
    have hlog := congrArg (nilpotentMatrixLog n) h1.symm
    rw [nilpotentMatrixLog_nilpotentMatrixExp hdeN_nil, nilpotentMatrixLog_one] at hlog
    exact (smul_eq_zero.mp hlog).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  -- 4 → 5
  have h45 : N = 0 → ∀ r : ℕ, 3 ≤ ℓ ^ r → IsUnramifiedOn (I ⊓ torsionKernel ρ r) ρ := by
    intro hN0 r h3 σ ⟨hσI, hσK⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)
    · let e : ℕ := (I'.subgroupOf I).index
      have he : 1 ≤ e := Subgroup.index_pos (H := I'.subgroupOf I)
      have hσe : σ ^ e ∈ I' := subgroup_pow_index_mem σ hσI
      have hpow_one : (ρ σ) ^ e = 1 := by
        apply Units.ext; apply padicIntMatToPadic_injective
        rw [Units.val_one, padicIntMatToPadic_one, Units.val_pow_eq_pow_val, padicIntMatToPadic_pow]
        have h1 := hexp (σ ^ e) hσe
        rw [map_pow, Units.val_pow_eq_pow_val, padicIntMatToPadic_pow, hN0, smul_zero,
          nilpotentMatrixExp_zero hn] at h1
        exact h1
      exact minkowski_serre_torsion_free h3 he hσK hpow_one
  -- 5 → 1
  have h51 : (∀ r : ℕ, 3 ≤ ℓ ^ r → IsUnramifiedOn (I ⊓ torsionKernel ρ r) ρ) →
      HasPotentiallyGoodInertia I ρ := by
    intro hall
    have hℓ2 : 3 ≤ ℓ ^ 2 := by have := (Fact.out : ℓ.Prime).two_le; nlinarith
    exact ⟨torsionKernel ρ 2, torsionKernel_normal ρ 2, torsionKernel_finiteIndex ρ 2, hall 2 hℓ2⟩
  exact ⟨⟨h12, fun h ↦ h51 (h45 (h34 (h23 h)))⟩,
    ⟨h23, fun h ↦ h12 (h51 (h45 (h34 h)))⟩,
    ⟨h34, fun h ↦ h23 (h12 (h51 (h45 h)))⟩,
    ⟨h45, fun h ↦ h34 (h23 (h12 (h51 h)))⟩,
    ⟨h51, fun h ↦ h45 (h34 (h23 (h12 h)))⟩⟩

/-- **Kodaira–Néron Bridge for Potentially Good Reduction**: a Kodaira fiber type $T$ is
potentially good (`T.isPotentiallyGood`) if and only if some tame ramified base change $e \ge 1$
produces good reduction $\mathrm{I}_0$, and is semistable (`good` or `multiplicative`) if and only
if its minimal semistable ramification index equals $1$. -/
theorem kodaira_potentiallyGood_iff_tameBaseChange_good (T : KodairaType) :
    (T.isPotentiallyGood ↔ ∃ e : ℕ+, T.baseChangeTame e = .I0) ∧
      ((T.toReductionType = .good ∨ T.toReductionType = .multiplicative) ↔
        T.minSemistableRamDeg = 1) := by
  refine ⟨⟨fun hpg ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩, ?_⟩
  · cases T with
    | In _ | InStar _ => exact False.elim hpg
    | I0 => exact ⟨⟨1, by decide⟩, rfl⟩
    | II | IIStar => exact ⟨⟨6, by decide⟩, rfl⟩
    | III | IIIStar => exact ⟨⟨4, by decide⟩, rfl⟩
    | IV | IVStar => exact ⟨⟨3, by decide⟩, rfl⟩
    | I0Star => exact ⟨⟨2, by decide⟩, rfl⟩
  · cases T with
    | In _ => cases he
    | InStar n =>
      change (if 2 ∣ e.val then KodairaType.In (e * n) else KodairaType.InStar (e * n)) = .I0 at he
      split_ifs at he
    | I0 | II | III | IV | I0Star | IVStar | IIIStar | IIStar => trivial
  · cases T with
    | I0 => exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl⟩
    | In _ => exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩
    | II | III | IV | I0Star | InStar _ | IVStar | IIIStar | IIStar =>
      exact ⟨fun h ↦ (by rcases h with h | h <;> cases h), fun h ↦ (by cases h)⟩

/-- **Weil–Deligne Conductor Equivalence for Good Reduction**: for any finite-dimensional
Weil–Deligne representation $(V, \rho, N)$ equipped with a tame ramification filtration, the
Weil–Deligne Artin conductor vanishes if and only if $I$ acts trivially and $N = 0$. -/
theorem wdArtinConductor_eq_zero_iff_good {K : Type*} [Field K] {W : Type*} [Group W]
    {ν : W →* Kˣ} {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (R : WDRep K ν V) (I : Subgroup W) :
    R.wdArtinConductor (RamificationFiltration.tame I) = 0 ↔
      (∀ i ∈ I, R.rho i = 1) ∧ R.monodromy = 0 :=
  R.wdArtinConductor_eq_zero_iff (RamificationFiltration.tame I)

end NeronOggShafarevichSerreTate

end PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction
