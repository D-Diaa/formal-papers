module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.GaloisRepresentation.UnramifiedFrobenius
public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.Stabilization

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.Padics.ProperSpace
import PaperLib.NumberTheory.GaloisDeformation.SerreInvariants
import PaperLib.NumberTheory.ModularForms.DeligneRamanujan
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Hida's Freeness, Control, and Big Galois Representation Theorems

This module states Hida's freeness and exact control theorem for the universal $p$-ordinary
cuspidal Hecke algebra `HidaFamily.hOrd p N` over the Iwasawa algebra
$\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$ (for primes $p \ge 5$ and tame levels $N \ge 1$
with $p \nmid N$), together with representation-uniqueness, weight-$2$ base-case, and
torsion/faithfulness sharpness theorems under standard Lean axioms, ergonomic control and Galois
interfaces, Deligne/Coleman–Edixhoven bridges for `OrdinaryEigenform`, a complete proof of Hida's
big Galois representation theorem via Chebotarev density, compactness, and Wiles–Taylor odd
pseudorepresentation reconstruction, and intended-domain non-vacuity at $(N = 1, p = 11)$.

## Main definitions

- `HidaFamily.weightTwoArithSpec`: weight-$2$ specialization of `hOrd p N` induced by any
  $\mathbb{Z}_p$-valued $p$-ordinary character of `fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2`
  (under standard Lean axioms).
- `HidaFamily.IsControlSpec`: relation asserting that an `OrdinaryEigenform` matches an arithmetic
  specialization of `hOrd p N` in weight and all positive-index Hecke eigenvalues.
- `HidaFamily.IsBigGaloisRep`: predicate characterizing Hida's big Galois representation
  $\rho_{\mathfrak{a}} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
  \mathrm{GL}_2(Q(\mathfrak{a}))$ and integral trace map
  $\mathrm{tr}_{\mathfrak{a}} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
  R(\mathfrak{a})$ attached to a prime ideal $\mathfrak{a}$ of `hOrd p N`.

## Main results

- **Base cases, Brauer–Nesbitt uniqueness, and hypothesis sharpness (standard Lean axioms)**:
  - `HidaFamily.OrdinaryEigenform.IsPadicGaloisRep.isUnramifiedOutsideNat` and
    `HidaFamily.OrdinaryEigenform.IsPadicGaloisRep.frobTrace_eq_padicCoeff`;
  - `HidaFamily.areConjugate_galoisRep_of_trace_eq`: odd $2$-dimensional Brauer–Nesbitt uniqueness
    over any characteristic-zero field;
  - `HidaFamily.arithmeticWeight_weightTwoArithSpec`: weight-$2$ base case for `weightTwoArithSpec`;
  - `HidaFamily.not_neg_one_mem_gamma1_of_three_le` vs `modularGroup_S_torsion_gamma1_one` /
    `modularGroup_ST_sq_torsion_gamma1_one`: $p = 2, 3$ torsion sharpness for $p \ge 5$;
  - `HidaFamily.IsControlSpec.unique`: uniqueness of the eigenform matching an arithmetic
    specialization.
- **Hida's freeness, finite generation, and exact control theorem**:
  `HidaFamily.hOrd_free_finite_and_control` (megatheorem), with corollaries
  `HidaFamily.moduleFree_hOrd`, `HidaFamily.moduleFinite_hOrd`,
  `HidaFamily.moduleIsTorsionFree_hOrd`, `HidaFamily.exists_controlEquiv`, and
  `HidaFamily.existsUnique_isControlSpec`.
- **Deligne and Coleman–Edixhoven bridges for `OrdinaryEigenform`**:
  `HidaFamily.OrdinaryEigenform.exists_galoisRep_padicAlgCl`,
  `HidaFamily.OrdinaryEigenform.norm_fourierCoeff_prime_le`,
  `HidaFamily.OrdinaryEigenform.hasDistinctFrobEigenvaluesAt_iff_norm_fourierCoeff_lt`,
  `HidaFamily.OrdinaryEigenform.hasDistinctFrobEigenvaluesAt_of_weight_eq_two`.
- **Hida's big Galois representation theorem (proved as `@[megatheorem_corollary]`)**:
  `HidaFamily.exists_bigGaloisRep`, with corollaries
  `HidaFamily.exists_isBigGaloisRep`, `HidaFamily.charZero_hidaFractionField_hOrd`, and
  `HidaFamily.IsBigGaloisRep.areConjugate`.
- **Intended-domain $(N = 1, p = 11)$ non-vacuity**:
  `HidaFamily.exists_discriminantArithSpec`, `HidaFamily.nontrivial_hOrd_eleven_one`,
  `HidaFamily.nonempty_minimalPrimes_hOrd_eleven_one`, and
  `HidaFamily.infinite_arithSpec_hOrd_eleven_one`.

## References

- H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. École Norm. Sup.
  (4) **19** (1986), no. 2, 231–273, Theorems 1.2 and 3.1.
  DOI: `10.24033/asens.1507`.
- H. Hida, *Galois representations into $\mathrm{GL}_2(\mathbb{Z}_p\llbracket X \rrbracket)$
  attached to ordinary cusp forms*, Invent. Math. **85** (1986), no. 3, 545–613, Theorem 2.1.
  DOI: `10.1007/bf01390329`.
- H. Hida, *On $p$-adic Hecke algebras for $\mathrm{GL}_2$*, Proc. ICM Berkeley 1986, Amer. Math.
  Soc., 1987, 434–443, Theorems 2.2 and 3.1.
- A. Wiles, *On ordinary $\lambda$-adic representations associated to modular forms*,
  Invent. Math. **94** (1988), no. 3, 529–573, §2.2. DOI: `10.1007/bf01394275`.
- R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. **63** (1991), no. 2, 281–332, §1. DOI: `10.1215/s0012-7094-91-06312-x`.
- H. Hida, *Elementary Theory of $L$-functions and Eisenstein Series*, London Math. Soc. Student
  Texts **26**, Cambridge University Press, 1993. DOI: `10.1017/cbo9780511623691`.
- H. Hida, *Modular Forms and Galois Cohomology*, Cambridge Studies in Advanced Mathematics **69**,
  Cambridge University Press, 2000. DOI: `10.1017/cbo9780511526046`.
- M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, Invent. Math. **164** (2006), 1–84. DOI: `10.1007/s00222-005-0448-x`.

## Tags

Hida family, control theorem, ordinary Hecke algebra, big Galois representation, Iwasawa algebra
-/

public section

open CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.GeneralLinearGroup ModularForm TauCeti
open UpperHalfPlane
open scoped MatrixGroups ModularForm NumberField

namespace HidaFamily

/-! ### 1. Galois Uniqueness, Weight-Two Base Cases, and Sharpness (under standard Lean axioms)-/

section StandardLeanAxiomsFoundations

namespace OrdinaryEigenform

/-- Continuity of a $p$-adic Galois representation attached to an `OrdinaryEigenform`. -/
theorem IsPadicGaloisRep.continuous {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f : OrdinaryEigenform p i_inf i_p N}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) :
    Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p))) := by
  obtain ⟨_, _, _, _, hcont, -⟩ := hρ
  exact hcont

/-- Total oddness of a $p$-adic Galois representation attached to an `OrdinaryEigenform`. -/
theorem IsPadicGaloisRep.isTotallyOddRep {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f : OrdinaryEigenform p i_inf i_p N}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) :
    IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ := by
  obtain ⟨_, _, _, _, -, hodd, -⟩ := hρ
  exact hodd

/-- Absolute irreducibility of a $p$-adic Galois representation attached to an
`OrdinaryEigenform`. -/
theorem IsPadicGaloisRep.isAbsIrreducible {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f : OrdinaryEigenform p i_inf i_p N}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) :
    IsAbsIrreducibleOnSubgroup ⊤ ρ := by
  obtain ⟨_, _, _, _, -, -, hirr, -⟩ := hρ
  exact hirr

/-- Every $p$-adic Galois representation attached to an `OrdinaryEigenform` of tame level $N$ is
unramified outside $N p$. -/
theorem IsPadicGaloisRep.isUnramifiedOutsideNat {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f : OrdinaryEigenform p i_inf i_p N}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) :
    IsUnramifiedOutsideNat ρ (N * p) :=
  fun _ hℓ hℓNp Q _ _ ↦ (hρ.inertia_and_trace hℓ hℓNp Q).1

/-- At every prime $\ell \nmid N p$, the well-defined `frobTrace` of $\rho$ equals
`f.padicCoeff ℓ`. -/
theorem IsPadicGaloisRep.frobTrace_eq_padicCoeff {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] {f : OrdinaryEigenform p i_inf i_p N}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓNp : ¬ ℓ ∣ N * p) :
    frobTrace ρ hℓ (hρ.isUnramifiedOutsideNat ℓ hℓ hℓNp) = f.padicCoeff ℓ := by
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobTrace_eq _ hℓ _ Q hσ]
  exact (hρ.inertia_and_trace hℓ hℓNp Q).2 σ hσ

end OrdinaryEigenform

/-- **Odd $2$-dimensional Brauer–Nesbitt uniqueness (under standard Lean axioms)**: over any field
$K$ of characteristic zero, any two totally odd Galois representations
$\rho_1, \rho_2 : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(K)$ with
$\rho_1$ absolutely irreducible and $\mathrm{tr}\,\rho_1(g) = \mathrm{tr}\,\rho_2(g)$ for all
$g \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ are $\mathrm{GL}_2(K)$-conjugate. -/
theorem areConjugate_galoisRep_of_trace_eq {K : Type*} [Field K] [CharZero K]
    {ρ₁ ρ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) K}
    (hodd₁ : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ₁)
    (hodd₂ : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ₂)
    (hirr₁ : IsAbsIrreducibleOnSubgroup ⊤ ρ₁)
    (htr : ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      Matrix.trace (ρ₁ g : Matrix (Fin 2) (Fin 2) K) =
        Matrix.trace (ρ₂ g : Matrix (Fin 2) (Fin 2) K)) :
    ∃ u : GL (Fin 2) K, ρ₂ = conjRep u ρ₁ := by
  obtain ⟨c, hc⟩ := AlgebraicClosure.exists_isArchimedeanConj
  refine PaperLib.Matrix.GeneralLinearGroup.areConjugate_of_isOdd_of_trace_eq two_ne_zero
    hc.sq_eq_one (hodd₁ ⟨c, hc⟩) (hodd₂ ⟨c, hc⟩) ?_ htr
  intro W hW hall
  refine hirr₁ K W hW fun g _ v hv ↦ ?_
  simpa using hall g v hv

/-- **Base case (under standard Lean axioms)**: every $\mathbb{Z}_p$-valued $p$-ordinary character
$\psi$ of `fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2` induces a bundled weight-$2$ arithmetic
specialization of `hOrd p N` into any characteristic-zero $\mathbb{Z}_p$-field `Qpbar`, matching
$\psi$ on all universal Hecke operators `heckeT p N n`. -/
@[expose] noncomputable def weightTwoArithSpec (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (Qpbar : Type*) [Field Qpbar] [Algebra ℤ_[p] Qpbar] :
    ArithSpec p (hOrd p N) Qpbar :=
  ⟨(Algebra.ofId ℤ_[p] Qpbar).comp (weightTwoLiftAlgHom p N r' ψ hu),
    ⟨2, isArithmeticSpecializationOfWeight_two_weightTwoLiftAlgHom p N r' ψ hu Qpbar⟩⟩

/-- Definitional unfolding of `weightTwoArithSpec`. -/
theorem weightTwoArithSpec_def (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (Qpbar : Type*) [Field Qpbar] [Algebra ℤ_[p] Qpbar] :
    weightTwoArithSpec p N r' ψ hu Qpbar =
      ⟨(Algebra.ofId ℤ_[p] Qpbar).comp (weightTwoLiftAlgHom p N r' ψ hu),
        ⟨2, isArithmeticSpecializationOfWeight_two_weightTwoLiftAlgHom p N r' ψ hu Qpbar⟩⟩ :=
  rfl

/-- The canonical weight of `weightTwoArithSpec` equals $2$ (standard Lean axioms only). -/
@[simp, grind =]
theorem arithmeticWeight_weightTwoArithSpec (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N]
    (ψ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 →+* ℤ_[p])
    (hu : IsUnit (ψ ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 p ⟨hp.out.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hp.out⟩))
    (Qpbar : Type*) [Field Qpbar] [CharZero Qpbar] [Algebra ℤ_[p] Qpbar] :
    arithmeticWeight (weightTwoArithSpec p N r' ψ hu Qpbar) = 2 :=
  arithmeticWeight_eq_of_isArithmeticSpecializationOfWeight
    (isArithmeticSpecializationOfWeight_two_weightTwoLiftAlgHom p N r' ψ hu Qpbar)

/-- **Torsion-freeness dichotomy (under standard Lean axioms)**: for every modulus $M \ge 3$ (and
hence for every $M = N p^{r'+1}$ with $p \ge 5$ and $N \ge 1$), $-1 \notin \Gamma_1(M)$, whereas
$-1 \in \Gamma_1(2)$ has order $2$ and $\Gamma_1(3)$ contains an element of order $3$
(`modularGroup_S_torsion_gamma1_one`, `modularGroup_ST_sq_torsion_gamma1_one`). -/
theorem not_neg_one_mem_gamma1_of_three_le {M : ℕ} (hM : 3 ≤ M) :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∉ CongruenceSubgroup.Gamma1 M := by
  intro hmem
  have h00 : ((-1 : ℤ) : ZMod M) = 1 := ((CongruenceSubgroup.Gamma1_mem M (-1)).mp hmem).1
  have h2 : ((2 : ℕ) : ZMod M) = 0 := by
    have h0 : ((-1 : ℤ) : ZMod M) - 1 = 0 := sub_eq_zero.mpr h00
    have heq : ((-1 : ℤ) : ZMod M) - 1 = -((2 : ℕ) : ZMod M) := by push_cast; ring
    exact neg_eq_zero.mp (heq ▸ h0)
  have hdvd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp h2
  have hle : M ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

-- Intended-domain joint-hypothesis non-vacuity under standard Lean axioms at (p = 11, N = 1).
example (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11) :
    (11 : ℕ).Prime ∧ 5 ≤ 11 ∧ ¬ 11 ∣ 1 ∧
      ∃ f : OrdinaryEigenform 11 i_inf i_11 1, f.weight = 12 ∧ f.fourierCoeff 2 = -24 :=
  ⟨Nat.prime_eleven, by decide, by decide, discriminantOrdinaryEigenform i_inf i_11,
    discriminantOrdinaryEigenform_weight i_inf i_11,
    discriminantOrdinaryEigenform_fourierCoeff_two i_inf i_11⟩

end StandardLeanAxiomsFoundations

/-! ### 2. Canonical Megatheorem 1: Hida's Freeness and Exact Control Theorem -/

/-- **Hida's freeness and exact control theorem** (H. Hida, *Iwasawa modules attached to congruences
of cusp forms*, Ann. Sci. École Norm. Sup. (4) **19** (1986), no. 2, 231–273, Theorems 1.2 and 3.1,
DOI `10.24033/asens.1507`; see also H. Hida, *On $p$-adic Hecke algebras for $\mathrm{GL}_2$*,
Proc. ICM Berkeley 1986, Amer. Math. Soc., 1987, 434–443, Theorem 2.2): for every prime $p \ge 5$,
every integer $N \ge 1$ with $p \nmid N$, and fixed embeddings
$i_\infty : \overline{\mathbb{Q}} \to \mathbb{C}$ and
$i_p : \overline{\mathbb{Q}} \to \overline{\mathbb{Q}_p}$, the universal $p$-ordinary cuspidal
Hecke algebra `hOrd p N` is free and finitely generated as a module over the Iwasawa algebra
$\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, and its arithmetic specializations
`ArithSpec p (hOrd p N) (PadicAlgCl p)` are in weight- and Hecke-preserving bijection with
classical $p$-ordinary normalized eigenforms `OrdinaryEigenform p i_inf i_p N`. -/
megatheorem hOrd_free_finite_and_control (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    [NeZero N] (hpN : ¬ p ∣ N)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p) :
    Module.Free (PowerSeries ℤ_[p]) (hOrd p N) ∧
    Module.Finite (PowerSeries ℤ_[p]) (hOrd p N) ∧
    ∃ e : ArithSpec p (hOrd p N) (PadicAlgCl p) ≃ OrdinaryEigenform p i_inf i_p N,
      ∀ sp : ArithSpec p (hOrd p N) (PadicAlgCl p),
        arithmeticWeight sp = (e sp).weight ∧
        ∀ n : ℕ+, sp.1 (heckeT p N n) = (e sp).padicCoeff n

/-- For $p \ge 5$ prime and $N \ge 1$ with $p \nmid N$, `hOrd p N` is a free module over
`PowerSeries ℤ_[p]`. -/
@[megatheorem_corollary]
theorem moduleFree_hOrd (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p) [NeZero N] (hpN : ¬ p ∣ N) :
    Module.Free (PowerSeries ℤ_[p]) (hOrd p N) := by
  let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let i_p : AlgebraicClosure ℚ →+* PadicAlgCl p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  exact (hOrd_free_finite_and_control p N hp hpN i_inf i_p).1

/-- For $p \ge 5$ prime and $N \ge 1$ with $p \nmid N$, `hOrd p N` is finitely generated over
`PowerSeries ℤ_[p]`. -/
@[megatheorem_corollary]
theorem moduleFinite_hOrd (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p) [NeZero N] (hpN : ¬ p ∣ N) :
    Module.Finite (PowerSeries ℤ_[p]) (hOrd p N) := by
  let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let i_p : AlgebraicClosure ℚ →+* PadicAlgCl p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  exact (hOrd_free_finite_and_control p N hp hpN i_inf i_p).2.1

/-- For $p \ge 5$ prime and $N \ge 1$ with $p \nmid N$, `hOrd p N` is torsion-free as a module over
`PowerSeries ℤ_[p]`. -/
@[megatheorem_corollary]
theorem moduleIsTorsionFree_hOrd (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    [NeZero N] (hpN : ¬ p ∣ N) :
    Module.IsTorsionFree (PowerSeries ℤ_[p]) (hOrd p N) := by
  have _ : Module.Free (PowerSeries ℤ_[p]) (hOrd p N) := moduleFree_hOrd p N hp hpN
  infer_instance

/-- Relation under standard Lean axioms asserting that a classical $p$-ordinary eigenform `f`
matches an arithmetic specialization `sp` of `hOrd p N` in weight and all positive-index Hecke
eigenvalues. -/
@[expose] def IsControlSpec (p N : ℕ) [Fact p.Prime] [NeZero N]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (sp : ArithSpec p (hOrd p N) (PadicAlgCl p))
    (f : OrdinaryEigenform p i_inf i_p N) : Prop :=
  arithmeticWeight sp = f.weight ∧ ∀ n : ℕ+, sp.1 (heckeT p N n) = f.padicCoeff n

/-- Definitional unfolding of `IsControlSpec`. -/
theorem isControlSpec_def (p N : ℕ) [Fact p.Prime] [NeZero N]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (sp : ArithSpec p (hOrd p N) (PadicAlgCl p))
    (f : OrdinaryEigenform p i_inf i_p N) :
    IsControlSpec p N i_inf i_p sp f =
      (arithmeticWeight sp = f.weight ∧ ∀ n : ℕ+, sp.1 (heckeT p N n) = f.padicCoeff n) := rfl

/-- Uniqueness under standard Lean axioms of the `OrdinaryEigenform` matching an arithmetic
specialization `sp` of `hOrd p N` (by graded $q$-expansion extensionality). -/
theorem IsControlSpec.unique {p N : ℕ} [Fact p.Prime] [NeZero N]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {sp : ArithSpec p (hOrd p N) (PadicAlgCl p)}
    {f₁ f₂ : OrdinaryEigenform p i_inf i_p N}
    (h₁ : IsControlSpec p N i_inf i_p sp f₁) (h₂ : IsControlSpec p N i_inf i_p sp f₂) :
    f₁ = f₂ :=
  OrdinaryEigenform.eq_of_forall_pnat_padicCoeff_eq fun n ↦ (h₁.2 n).symm.trans (h₂.2 n)

/-- **Hida's control bijection (`@[megatheorem_corollary]`)** between arithmetic specializations
`ArithSpec p (hOrd p N) (PadicAlgCl p)` and classical $p$-ordinary eigenforms
`OrdinaryEigenform p i_inf i_p N` ($p \ge 5$, $p \nmid N$). -/
@[megatheorem_corollary]
theorem exists_controlEquiv (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p) [NeZero N] (hpN : ¬ p ∣ N)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p) :
    ∃ e : ArithSpec p (hOrd p N) (PadicAlgCl p) ≃ OrdinaryEigenform p i_inf i_p N,
      ∀ sp : ArithSpec p (hOrd p N) (PadicAlgCl p),
        IsControlSpec p N i_inf i_p sp (e sp) :=
  (hOrd_free_finite_and_control p N hp hpN i_inf i_p).2.2

/-- **Pointwise existence and uniqueness** of the classical $p$-ordinary eigenform attached to each
arithmetic specialization `sp` of `hOrd p N` ($p \ge 5$, $p \nmid N$). -/
@[megatheorem_corollary]
theorem existsUnique_isControlSpec (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p) [NeZero N] (hpN : ¬ p ∣ N)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (sp : ArithSpec p (hOrd p N) (PadicAlgCl p)) :
    ∃! f : OrdinaryEigenform p i_inf i_p N, IsControlSpec p N i_inf i_p sp f := by
  obtain ⟨e, he⟩ := exists_controlEquiv p N hp hpN i_inf i_p
  exact ⟨e sp, he sp, fun f hf ↦ hf.unique (he sp)⟩

/-! ### 3. Galois, Deligne, and Coleman–Edixhoven Corollaries for `OrdinaryEigenform` -/

namespace OrdinaryEigenform

/-- Every `OrdinaryEigenform` admits a continuous, totally odd, absolutely irreducible $p$-adic
Galois representation over `PadicAlgCl p` satisfying `IsPadicGaloisRep`. -/
@[megatheorem_corollary]
theorem exists_galoisRep_padicAlgCl {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p),
      f.IsPadicGaloisRep ρ := by
  obtain ⟨r', hM, F, hF, -⟩ := f.exists_eigenform
  have hnorm : (qExpansion 1 F.toCuspForm).coeff 1 = 1 := (hF 1).trans f.fourierCoeff_one
  obtain ⟨ρ, hρ⟩ :=
    PaperLib.HeckeRing.GL2.Eigenform.exists_galoisRep_padicAlgCl p i_inf i_p F f.two_le_weight hnorm
  exact ⟨ρ, r', hM, F, hF, hρ⟩

/-- **Deligne's Ramanujan–Petersson bound for `OrdinaryEigenform`**: for every prime
$\ell \nmid N p$, $\|a_\ell(f)\| \le 2 \ell^{(k - 1)/2}$. -/
@[megatheorem_corollary]
theorem norm_fourierCoeff_prime_le {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓNp : ¬ ℓ ∣ N * p) :
    ‖f.fourierCoeff ℓ‖ ≤ 2 * (ℓ : ℝ) ^ (((f.weight : ℝ) - 1) / 2) := by
  obtain ⟨r', _, F, hF, -⟩ := f.exists_eigenform
  have hnorm : (qExpansion 1 F.toCuspForm).coeff 1 = 1 := (hF 1).trans f.fourierCoeff_one
  have hℓM : ¬ ℓ ∣ N * p ^ (r' + 1) := fun hd ↦ hℓNp <| by
    rcases hℓ.dvd_mul.mp hd with hN | hp_pow
    · exact dvd_mul_of_dvd_left hN p
    · exact dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hp_pow) N
  rw [← hF ℓ]
  exact F.norm_qExpansion_coeff_prime_le f.two_le_weight hnorm hℓ hℓM

/-- **Equivalence between distinct Frobenius eigenvalues and strict Ramanujan inequality** for an
`OrdinaryEigenform` $f$ at any prime $\ell \nmid N p$. -/
@[megatheorem_corollary]
theorem hasDistinctFrobEigenvaluesAt_iff_norm_fourierCoeff_lt {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N)
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓNp : ¬ ℓ ∣ N * p) :
    HasDistinctFrobEigenvaluesAt ρ hℓ ↔
      ‖f.fourierCoeff ℓ‖ < 2 * (ℓ : ℝ) ^ (((f.weight : ℝ) - 1) / 2) := by
  have hur : IsUnramifiedAtRatPrime ρ ℓ := hρ.isUnramifiedOutsideNat ℓ hℓ hℓNp
  rw [hasDistinctFrobEigenvaluesAt_iff_frobDiscr_ne_zero hℓ two_ne_zero hur]
  obtain ⟨r', _, F, hF, -, -, -, hfrob⟩ := hρ
  have hnorm : (qExpansion 1 F.toCuspForm).coeff 1 = 1 := (hF 1).trans f.fourierCoeff_one
  have hℓM : ¬ ℓ ∣ N * p ^ (r' + 1) := fun hd ↦ hℓNp <| by
    rcases hℓ.dvd_mul.mp hd with hN | hp_pow
    · exact dvd_mul_of_dvd_left hN p
    · exact dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hp_pow) N
  have hℓMp : ¬ ℓ ∣ (N * p ^ (r' + 1)) * p := fun hd ↦
    (hℓ.dvd_mul.mp hd).elim hℓM fun hp' ↦ hℓNp (dvd_mul_of_dvd_right hp' N)
  obtain ⟨a, c, ha, hc, hQmatch⟩ := hfrob ℓ hℓ hℓMp
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  obtain ⟨htr, hdet⟩ := (hQmatch Q).2 σ hσ
  have hkZ : ((f.weight : ℤ) - 1) = ((f.weight - 1 : ℕ) : ℤ) := by
    have hk2 := f.two_le_weight
    omega
  have hdisc_eq : frobDiscr ρ hℓ hur =
      i_p (a ^ 2 - 4 * (c * (ℓ : AlgebraicClosure ℚ) ^ (f.weight - 1))) := by
    rw [frobDiscr_eq_trace_sq_sub_four_det, frobTrace_eq ρ hℓ hur Q hσ, frobDet_eq ρ hℓ hur Q hσ,
      htr, hdet, hkZ, zpow_natCast, map_sub, map_pow, map_mul, map_ofNat, map_mul, map_pow,
      map_natCast]
  have hdisc_iff : frobDiscr ρ hℓ hur ≠ 0 ↔
      (qExpansion 1 F.toCuspForm).coeff ℓ ^ 2 ≠
        4 * ((F.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) : ℂ) *
          (ℓ : ℂ) ^ (f.weight - 1)) := by
    rw [hdisc_eq, Ne, map_eq_zero_iff i_p i_p.injective,
      ← map_eq_zero_iff i_inf i_inf.injective]
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_natCast, ha, hc, sub_eq_zero]
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ :=
    F.hasPureSatakeParameters_of_not_dvd f.two_le_weight hnorm hℓ hℓM
  have hR : 0 < (ℓ : ℝ) ^ (((f.weight : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hℓ.pos) _
  rw [hdisc_iff, ← hF ℓ, ← hsum, ← hprod]
  exact (Complex.norm_add_lt_two_mul_iff_sq_ne_four_mul hR hα hβ).symm

/-- **Coleman–Edixhoven weight-two distinct Frobenius eigenvalues for `OrdinaryEigenform`**: if
`f.weight = 2`, then at every prime $\ell \nmid N p$, Frobenius acts on $\rho_f$ with distinct
eigenvalues (and nonzero Frobenius discriminant). -/
@[megatheorem_corollary]
theorem hasDistinctFrobEigenvaluesAt_of_weight_eq_two {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {N : ℕ} [NeZero N] (f : OrdinaryEigenform p i_inf i_p N) (hw : f.weight = 2)
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : f.IsPadicGaloisRep ρ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓNp : ¬ ℓ ∣ N * p) :
    HasDistinctFrobEigenvaluesAt ρ hℓ := by
  have hur : IsUnramifiedAtRatPrime ρ ℓ := hρ.isUnramifiedOutsideNat ℓ hℓ hℓNp
  rw [hasDistinctFrobEigenvaluesAt_iff_frobDiscr_ne_zero hℓ two_ne_zero hur]
  rcases f with ⟨weight, two_le_weight, fourierCoeff, fourierCoeff_one, exists_eigenform⟩
  dsimp at hw
  subst hw
  obtain ⟨r', _, F, hF, hFρ⟩ := hρ
  have hnorm : (qExpansion 1 F.toCuspForm).coeff 1 = 1 := (hF 1).trans fourierCoeff_one
  have hℓMp : ¬ ℓ ∣ (N * p ^ (r' + 1)) * p := fun hd ↦ hℓNp <| by
    rcases hℓ.dvd_mul.mp hd with h₁ | h₂
    · rcases hℓ.dvd_mul.mp h₁ with hN | hp_pow
      · exact dvd_mul_of_dvd_left hN p
      · exact dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hp_pow) N
    · exact dvd_mul_of_dvd_right h₂ N
  obtain ⟨Q, _, _, σ, hσ⟩ := AlgebraicClosure.exists_prime_and_isArithFrobAt_ratPrime hℓ
  rw [frobDiscr_eq_trace_sq_sub_four_det, frobTrace_eq ρ hℓ hur Q hσ, frobDet_eq ρ hℓ hur Q hσ]
  exact (PaperLib.HeckeRing.GL2.Eigenform.galoisRep_frob_distinct_eigenvalues_weight_two
    i_inf i_p F hnorm hFρ hℓ hℓMp Q hσ).2.1

end OrdinaryEigenform

/-! ### 4. Hida's Big Galois Representation Theorem -/

/-- For $p \ge 5$ prime, $N \ge 1$ with $p \nmid N$, and $\mathfrak{a} \in
\mathrm{minimalPrimes}(\mathbf{h}^{\mathrm{ord}}(N; \mathbb{Z}_p))$, the fraction field
`HidaFractionField (hOrd p N) 𝔞` has characteristic zero. -/
@[megatheorem_corollary]
theorem charZero_hidaFractionField_hOrd (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    [NeZero N] (hpN : ¬ p ∣ N)
    {𝔞 : Ideal (hOrd p N)} (h𝔞 : 𝔞 ∈ minimalPrimes (hOrd p N)) :
    let _ : 𝔞.IsPrime := h𝔞.1.1
    CharZero (HidaFractionField (hOrd p N) 𝔞) := by
  let _ : 𝔞.IsPrime := h𝔞.1.1
  have _ : Module.IsTorsionFree (PowerSeries ℤ_[p]) (hOrd p N) :=
    moduleIsTorsionFree_hOrd p N hp hpN
  have hfaith : FaithfulSMul (PowerSeries ℤ_[p]) (HidaQuotient (hOrd p N) 𝔞) :=
    faithfulSMul_hidaQuotient_of_mem_minimalPrimes p (hOrd p N) h𝔞
  have hinj_ps : Function.Injective
      (algebraMap (PowerSeries ℤ_[p]) (HidaQuotient (hOrd p N) 𝔞)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mp hfaith
  have hinj_zp : Function.Injective (algebraMap ℤ_[p] (HidaQuotient (hOrd p N) 𝔞)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] (PowerSeries ℤ_[p]) (HidaQuotient (hOrd p N) 𝔞)]
    exact hinj_ps.comp PowerSeries.C_injective
  have hinj_frac : Function.Injective
      (algebraMap (HidaQuotient (hOrd p N) 𝔞) (HidaFractionField (hOrd p N) 𝔞)) :=
    IsFractionRing.injective (HidaQuotient (hOrd p N) 𝔞) (HidaFractionField (hOrd p N) 𝔞)
  have _ : CharZero (HidaQuotient (hOrd p N) 𝔞) := charZero_of_injective_algebraMap hinj_zp
  exact charZero_of_injective_algebraMap hinj_frac

/-- Predicate asserting that $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
\mathrm{GL}_2(Q(\mathfrak{a}))$ and $\mathrm{tr} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})
\to R(\mathfrak{a})$ form Hida's big Galois representation attached to a minimal prime ideal
$\mathfrak{a}$ of `hOrd p N`: totally odd, absolutely irreducible over $Q(\mathfrak{a})$,
unramified outside $N p$, with integral trace $T_\ell \bmod \mathfrak{a}$ at arithmetic Frobenii
above $\ell \nmid N p$ and specializing along every arithmetic specialization $\lambda$ vanishing
on $\mathfrak{a}$ to the trace of $\rho_{f_\lambda}$. -/
@[expose] def IsBigGaloisRep (p N : ℕ) [Fact p.Prime] [NeZero N]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (𝔞 : Ideal (hOrd p N)) [𝔞.IsPrime]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (HidaFractionField (hOrd p N) 𝔞))
    (tr : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → HidaQuotient (hOrd p N) 𝔞) : Prop :=
  IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
  IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
  IsUnramifiedOutsideNat ρ (N * p) ∧
  (∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    algebraMap (HidaQuotient (hOrd p N) 𝔞) (HidaFractionField (hOrd p N) 𝔞) (tr g) =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (HidaFractionField (hOrd p N) 𝔞))) ∧
  (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (_ : ¬ ℓ ∣ N * p)
      (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
      (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    IsArithFrobAt ℤ σ Q →
      tr σ = Ideal.Quotient.mk 𝔞 (heckeT p N ⟨ℓ, hℓ.pos⟩)) ∧
  ∀ (sp : ArithSpec p (hOrd p N) (PadicAlgCl p)) (hsp : 𝔞 ≤ RingHom.ker sp.1.toRingHom)
    (f : OrdinaryEigenform p i_inf i_p N),
    (∀ n : ℕ+, sp.1 (heckeT p N n) = f.padicCoeff n) →
    ∀ (ρ_f : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)),
      f.IsPadicGaloisRep ρ_f →
      ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        quotientLiftAlgHom 𝔞 sp.1 hsp (tr g) =
          Matrix.trace (ρ_f g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p))

/-- Definitional unfolding of `IsBigGaloisRep`. -/
theorem isBigGaloisRep_def (p N : ℕ) [Fact p.Prime] [NeZero N]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (𝔞 : Ideal (hOrd p N)) [𝔞.IsPrime]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (HidaFractionField (hOrd p N) 𝔞))
    (tr : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → HidaQuotient (hOrd p N) 𝔞) :
    IsBigGaloisRep p N i_inf i_p 𝔞 ρ tr =
      (IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      IsUnramifiedOutsideNat ρ (N * p) ∧
      (∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        algebraMap (HidaQuotient (hOrd p N) 𝔞) (HidaFractionField (hOrd p N) 𝔞) (tr g) =
          Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (HidaFractionField (hOrd p N) 𝔞))) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (_ : ¬ ℓ ∣ N * p)
          (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
          (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        IsArithFrobAt ℤ σ Q →
          tr σ = Ideal.Quotient.mk 𝔞 (heckeT p N ⟨ℓ, hℓ.pos⟩)) ∧
      ∀ (sp : ArithSpec p (hOrd p N) (PadicAlgCl p)) (hsp : 𝔞 ≤ RingHom.ker sp.1.toRingHom)
        (f : OrdinaryEigenform p i_inf i_p N),
        (∀ n : ℕ+, sp.1 (heckeT p N n) = f.padicCoeff n) →
        ∀ (ρ_f : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)),
          f.IsPadicGaloisRep ρ_f →
          ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
            quotientLiftAlgHom 𝔞 sp.1 hsp (tr g) =
              Matrix.trace (ρ_f g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p))) := rfl

section BigGaloisProofHelpers

private lemma continuous_finset_sum' {α ι β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      fun a ↦ by simp [Finset.sum_insert hi]

private lemma norm_finset_sum_le_nonarch {α β : Type*} [SeminormedAddCommGroup β]
    (hna : IsNonarchimedean (norm : β → ℝ)) (s : Finset α) (f : α → β) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_finset_sum_lt_nonarch {α β : Type*} [SeminormedAddCommGroup β]
    (hna : IsNonarchimedean (norm : β → ℝ)) (s : Finset α) (f : α → β) {B : ℝ} (hB : 0 < B)
    (hf : ∀ i ∈ s, ‖f i‖ < B) : ‖∑ i ∈ s, f i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_padicAlgCl_algebraMap_padicInt (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (PadicAlgCl p) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
    PadicAlgCl.norm_extends p, PadicInt.norm_def]
  rfl

private lemma norm_padicAlgCl_p_lt_one (p : ℕ) [hp : Fact p.Prime] :
    ‖(p : PadicAlgCl p)‖ < 1 := by
  have hp_eq : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
  rw [hp_eq, PadicAlgCl.norm_extends p, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

private lemma norm_padicAlgCl_le_one_of_isIntegral_padicInt (p : ℕ) [Fact p.Prime]
    {x : PadicAlgCl p} (hx : IsIntegral ℤ_[p] x) : ‖x‖ ≤ 1 := by
  by_contra! hgt
  obtain ⟨P, hPm, hPe⟩ := hx
  set d := P.natDegree
  rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | hd_pos
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hPm hd0.symm, Polynomial.eval₂_one] at hPe
    exact one_ne_zero hPe
  · have hsum0 : ∑ i ∈ Finset.range (d + 1),
        algebraMap ℤ_[p] (PadicAlgCl p) (P.coeff i) * x ^ i = 0 := by
      simpa [Polynomial.eval₂_eq_sum_range, d] using hPe
    rw [Finset.sum_range_succ, add_comm] at hsum0
    have hlead : algebraMap ℤ_[p] (PadicAlgCl p) (P.coeff d) = 1 := by
      have hm : P.coeff d = 1 := hPm
      rw [hm, map_one]
    rw [hlead, one_mul] at hsum0
    have hxd : x ^ d =
        -∑ i ∈ Finset.range d, algebraMap ℤ_[p] (PadicAlgCl p) (P.coeff i) * x ^ i :=
      eq_neg_of_add_eq_zero_left hsum0
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hgt
    have hpow_pos : 0 < ‖x‖ ^ (d - 1) := pow_pos hx_pos _
    have hterm : ∀ i ∈ Finset.range d,
        ‖algebraMap ℤ_[p] (PadicAlgCl p) (P.coeff i) * x ^ i‖ ≤ ‖x‖ ^ (d - 1) := by
      intro i hi
      rw [norm_mul, norm_pow, norm_padicAlgCl_algebraMap_padicInt]
      have hpow_le : ‖x‖ ^ i ≤ ‖x‖ ^ (d - 1) :=
        pow_le_pow_right₀ hgt.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
      calc
        ‖P.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (d - 1) :=
          mul_le_mul (PadicInt.norm_le_one _) hpow_le (pow_nonneg hx_pos.le i) zero_le_one
        _ = ‖x‖ ^ (d - 1) := one_mul _
    have hnorm_xd : ‖x‖ ^ d ≤ ‖x‖ ^ (d - 1) := by
      rw [← norm_pow, hxd, norm_neg]
      exact norm_finset_sum_le_nonarch (PadicAlgCl.isNonarchimedean p)
        (Finset.range d) _ hpow_pos.le hterm
    have hsplit : ‖x‖ ^ d = ‖x‖ ^ (d - 1) * ‖x‖ := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
    linarith [mul_lt_mul_of_pos_left hgt hpow_pos]

private lemma norm_lt_one_of_one_add_pow_prime_sub_one_lt_one (p : ℕ) [hp : Fact p.Prime]
    {y : PadicAlgCl p} (hy : ‖(1 + y) ^ p - 1‖ < 1) : ‖y‖ < 1 := by
  by_contra! hge
  have hle : ‖y‖ ≤ 1 := by
    by_contra! hgt
    have h1y : ‖1 + y‖ = ‖y‖ := by
      refine le_antisymm
        ((PadicAlgCl.isNonarchimedean p 1 y).trans (max_le (by simpa using hgt.le) le_rfl)) ?_
      have hle' := PadicAlgCl.isNonarchimedean p (1 + y) (-1)
      rw [add_neg_cancel_comm, norm_neg, norm_one] at hle'
      exact (le_max_iff.mp hle').resolve_right (not_le.mpr hgt)
    have hpow_gt : 1 < ‖(1 + y) ^ p‖ := by
      rw [norm_pow, h1y]; exact one_lt_pow₀ hgt hp.out.ne_zero
    have hle' := PadicAlgCl.isNonarchimedean p ((1 + y) ^ p - 1) 1
    rw [sub_add_cancel, norm_one] at hle'
    rcases le_max_iff.mp hle' with h | h <;> linarith
  have hy1 : ‖y‖ = 1 := le_antisymm hle hge
  have hbinom : (1 + y) ^ p - 1 = y ^ p +
      ∑ i ∈ Finset.Ico 1 p, (p.choose i : PadicAlgCl p) * y ^ i := by
    have hexp : (1 + y) ^ p = ∑ i ∈ Finset.range (p + 1), y ^ i * (p.choose i : PadicAlgCl p) := by
      simpa [add_comm, one_pow, mul_one] using add_pow y (1 : PadicAlgCl p) p
    rw [hexp, Finset.sum_range_succ]
    have hIco : ∑ i ∈ Finset.range (p - 1), y ^ (i + 1) * (p.choose (i + 1) : PadicAlgCl p) =
        ∑ i ∈ Finset.Ico 1 p, (p.choose i : PadicAlgCl p) * y ^ i := by
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
          by have := Finset.mem_Ico.mp hj; omega⟩)
        (fun _ _ ↦ by ring)
    have hsum_split : ∑ i ∈ Finset.range p, y ^ i * (p.choose i : PadicAlgCl p) =
        1 + ∑ i ∈ Finset.Ico 1 p, (p.choose i : PadicAlgCl p) * y ^ i := by
      have hrange : Finset.range p = Finset.range (p - 1 + 1) := by
        rw [Nat.sub_add_cancel hp.out.pos]
      rw [hrange, Finset.sum_range_succ']
      simp [hIco, add_comm]
    rw [hsum_split, Nat.choose_self, Nat.cast_one, mul_one]
    ring
  have hmid : ‖∑ i ∈ Finset.Ico 1 p, (p.choose i : PadicAlgCl p) * y ^ i‖ < 1 := by
    refine norm_finset_sum_lt_nonarch (PadicAlgCl.isNonarchimedean p) _ _ zero_lt_one fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out (by omega) hi.2
    rw [hm, Nat.cast_mul, norm_mul, norm_mul, norm_pow, hy1, one_pow, mul_one]
    have hm_le : ‖(m : PadicAlgCl p)‖ ≤ 1 := by
      have hm_eq : (m : PadicAlgCl p) = algebraMap ℤ_[p] (PadicAlgCl p) (m : ℤ_[p]) := by simp
      rw [hm_eq, norm_padicAlgCl_algebraMap_padicInt]
      exact PadicInt.norm_le_one _
    exact (mul_le_mul_of_nonneg_left hm_le (norm_nonneg _)).trans_lt
      (by simpa using norm_padicAlgCl_p_lt_one p)
  have hle' := PadicAlgCl.isNonarchimedean p ((1 + y) ^ p - 1)
    (-∑ i ∈ Finset.Ico 1 p, (p.choose i : PadicAlgCl p) * y ^ i)
  have hadd : (1 + y) ^ p - 1 +
      (-∑ i ∈ Finset.Ico 1 p, (p.choose i : PadicAlgCl p) * y ^ i) = y ^ p := by
    rw [hbinom]; ring
  rw [hadd, norm_pow, hy1, one_pow, norm_neg] at hle'
  linarith [(le_max_iff.mp hle').resolve_right (not_le.mpr hmid)]

private lemma norm_lt_one_of_one_add_pow_prime_pow_sub_one_lt_one (p : ℕ) [Fact p.Prime] :
    ∀ (n : ℕ) {y : PadicAlgCl p}, ‖(1 + y) ^ (p ^ n) - 1‖ < 1 → ‖y‖ < 1
  | 0, _, hy => by simpa using hy
  | n + 1, y, hy => by
    have h1 : ‖(1 + ((1 + y) ^ p - 1)) ^ (p ^ n) - 1‖ < 1 := by
      rw [add_sub_cancel, ← pow_mul, ← pow_succ']; exact hy
    exact norm_lt_one_of_one_add_pow_prime_sub_one_lt_one p
      (norm_lt_one_of_one_add_pow_prime_pow_sub_one_lt_one p n h1)

private lemma norm_apply_X_lt_one_of_arithmeticWeightSeries_zero (p k r : ℕ) [Fact p.Prime]
    (φ : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] PadicAlgCl p)
    (hzero : φ (arithmeticWeightSeries p k r) = 0) :
    ‖φ PowerSeries.X‖ < 1 := by
  have heq : (1 + φ PowerSeries.X) ^ (p ^ (r - 1)) =
      algebraMap ℤ_[p] (PadicAlgCl p) ((1 + (p : ℤ_[p])) ^ ((k - 2) * p ^ (r - 1))) := by
    rw [arithmeticWeightSeries_eq] at hzero
    exact sub_eq_zero.mp (by simpa [PowerSeries.C_eq_algebraMap, AlgHom.commutes] using hzero)
  refine norm_lt_one_of_one_add_pow_prime_pow_sub_one_lt_one p (r - 1) ?_
  rw [heq, ← map_one (algebraMap ℤ_[p] (PadicAlgCl p)), ← map_sub]
  obtain ⟨q, hq⟩ : (p : ℤ_[p]) ∣ (1 + (p : ℤ_[p])) ^ ((k - 2) * p ^ (r - 1)) - 1 := by
    simpa using sub_dvd_pow_sub_pow (1 + (p : ℤ_[p])) (1 : ℤ_[p]) ((k - 2) * p ^ (r - 1))
  rw [hq, map_mul, norm_mul, map_natCast, norm_padicAlgCl_algebraMap_padicInt]
  exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (norm_nonneg _)).trans_lt
    (by simpa using norm_padicAlgCl_p_lt_one p)

private lemma norm_apply_le_one_of_arithmeticWeightSeries_zero (p k r : ℕ) [Fact p.Prime]
    (φ : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] PadicAlgCl p)
    (hzero : φ (arithmeticWeightSeries p k r) = 0) (G : PowerSeries ℤ_[p]) :
    ‖φ G‖ ≤ 1 := by
  let I : Ideal (PowerSeries ℤ_[p]) := Ideal.span {arithmeticWeightSeries p k r}
  have hI : I ≤ RingHom.ker φ.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
  have _ : Module.Finite ℤ_[p] (PowerSeries ℤ_[p] ⧸ I) :=
    moduleFinite_iwasawaQuotientWeight p k r
  have hint : IsIntegral ℤ_[p] (φ G) := by
    simpa [quotientLiftAlgHom_mk] using
      (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) (Ideal.Quotient.mk I G)).map
        (quotientLiftAlgHom I φ hI)
  exact norm_padicAlgCl_le_one_of_isIntegral_padicInt p hint

private lemma continuous_comp_powerSeriesMk_of_arithmeticWeightSeries_zero (p k r : ℕ)
    [Fact p.Prime] (φ : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] PadicAlgCl p)
    (hzero : φ (arithmeticWeightSeries p k r) = 0) :
    Continuous (fun c : ℕ → ℤ_[p] ↦ φ (PowerSeries.mk c)) := by
  have hxlt := norm_apply_X_lt_one_of_arithmeticWeightSeries_zero p k r φ hzero
  have hG := norm_apply_le_one_of_arithmeticWeightSeries_zero p k r φ hzero
  rw [continuous_iff_continuousAt]
  intro c₁
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hxlt
  have hopen : IsOpen {c₂ : ℕ → ℤ_[p] | ∀ m ∈ Finset.range M, ‖c₂ m - c₁ m‖ < ε} := by
    have heq : {c₂ : ℕ → ℤ_[p] | ∀ m ∈ Finset.range M, ‖c₂ m - c₁ m‖ < ε} =
        ⋂ m ∈ Finset.range M, (fun c₂ : ℕ → ℤ_[p] ↦ c₂ m) ⁻¹' Metric.ball (c₁ m) ε := by
      ext c₂; simp [dist_eq_norm]
    rw [heq]
    exact (Finset.finite_toSet _).isOpen_biInter fun m _ ↦
      Metric.isOpen_ball.preimage (continuous_apply m)
  refine Filter.mem_of_superset (hopen.mem_nhds fun m _ ↦ by simpa using hε) fun c₂ hc₂ ↦ ?_
  change dist (φ (PowerSeries.mk c₂)) (φ (PowerSeries.mk c₁)) < ε
  rw [dist_eq_norm, ← map_sub]
  let S : PowerSeries ℤ_[p] :=
    ∑ m ∈ Finset.range M, PowerSeries.C (c₂ m - c₁ m) * PowerSeries.X ^ m
  obtain ⟨G, hGeq⟩ : PowerSeries.X ^ M ∣ PowerSeries.mk c₂ - PowerSeries.mk c₁ - S := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
    have hS : (∑ i ∈ Finset.range M,
        (PowerSeries.coeff m) (PowerSeries.C (c₂ i - c₁ i) * PowerSeries.X ^ i)) =
        c₂ m - c₁ m := by
      rw [Finset.sum_eq_single m]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp
      · intro i _ him
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right fun h ↦ (him h.symm).elim, mul_zero]
      · intro hm'; exact (hm' (Finset.mem_range.mpr hm)).elim
    rw [hS, sub_self]
  rw [eq_add_of_sub_eq' hGeq, map_add, map_mul, map_pow]
  refine (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_sum]
    refine norm_finset_sum_lt_nonarch (PadicAlgCl.isNonarchimedean p) _ _ hε fun m hm ↦ ?_
    rw [map_mul, map_pow, PowerSeries.C_eq_algebraMap, AlgHom.commutes, norm_mul, norm_pow,
      norm_padicAlgCl_algebraMap_padicInt]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hxlt.le) (norm_nonneg _)).trans_lt
      (by simpa using hc₂ m hm)
  · rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (hG G) (pow_nonneg (norm_nonneg _) M)).trans_lt
      (by simpa using hM)

private lemma exists_arithFrob_restrictNormal_eq (M : ℕ) [NeZero M]
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) :
    ∃ (ℓ : ℕ) (_ : ℓ.Prime) (_ : ¬ ℓ ∣ M)
      (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (_ : Q.IsPrime)
      (_ : Q.LiesOver (Ideal.span {(ℓ : ℤ)}))
      (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      IsArithFrobAt ℤ σ Q ∧
      AlgEquiv.restrictNormalHom L.1 σ = AlgEquiv.restrictNormalHom L.1 g := by
  have _ : NumberField L.1 := ⟨⟩
  let gL : L.1 ≃ₐ[ℚ] L.1 := AlgEquiv.restrictNormalHom L.1 g
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L.1 (ConjClasses.mk gL)
  have hSbad_fin : ({v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) |
      Ideal.absNorm v.asIdeal ∣ M}).Finite := by
    have hdiv_fin : ({n : ℕ | n ∣ M} : Set ℕ).Finite :=
      (Nat.divisors M).finite_toSet.subset fun n hn ↦
        Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hn, NeZero.ne M⟩)
    exact hdiv_fin.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn
  obtain ⟨v, hv_mem, hv_not⟩ := (hinf.sdiff hSbad_fin).nonempty
  let ℓ : ℕ := Ideal.absNorm v.asIdeal
  have hℓ : ℓ.Prime := by
    have hnat := Rat.HeightOneSpectrum.prime_natGenerator v
    rwa [← Rat.HeightOneSpectrum.absNorm_asIdeal v] at hnat
  obtain ⟨QL, hQL_frob⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
    hv_mem
  have _ : QL.1.IsPrime := QL.2.1
  have _ : QL.1.LiesOver v.asIdeal := QL.2.2
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) QL.1 :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv_mem QL.1
  have hQL_liesZ : QL.1.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
    Rat.HeightOneSpectrum.liesOver_span_absNorm v QL.1
  have hker : RingHom.ker (algebraMap (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ))) ≤ QL.1 := fun x hx ↦ by
    have hx0 : x = 0 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L.1) L.1
      apply (algebraMap L.1 (AlgebraicClosure ℚ)).injective
      rw [map_zero, map_zero, ← IsScalarTower.algebraMap_apply (𝓞 L.1) L.1 (AlgebraicClosure ℚ),
        IsScalarTower.algebraMap_apply (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ),
        RingHom.mem_ker.mp hx, map_zero]
    rw [hx0]; exact QL.1.zero_mem
  obtain ⟨Q, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 (AlgebraicClosure ℚ)) QL.1 hker
  have _ : Q.LiesOver QL.1 := ⟨hQunder.symm⟩
  have hQ_liesZ : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
    Ideal.LiesOver.trans Q QL.1 (Ideal.span {(ℓ : ℤ)})
  obtain ⟨σ, hσ⟩ := PaperLib.AlgebraicClosure.exists_isArithFrobAt_of_liesOver hℓ Q
  have hσL_int : IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom L.1 σ) QL.1 := by
    intro x
    have hcard : Nat.card (ℤ ⧸ QL.1.under ℤ) = Nat.card (ℤ ⧸ Q.under ℤ) := by
      rw [← hQL_liesZ.over, ← hQ_liesZ.over]
    rw [MulSemiringAction.toAlgHom_apply, hcard]
    have hmemQ : algebraMap (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ))
        (AlgEquiv.restrictNormalHom L.1 σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ)) ∈ Q := by
      rw [map_sub, map_pow]
      have hsmul : algebraMap (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ))
          (AlgEquiv.restrictNormalHom L.1 σ • x) =
          σ • algebraMap (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ)) x :=
        Subtype.ext (AlgEquiv.restrictNormal_commutes σ L.1 x.1)
      rw [hsmul]
      exact hσ (algebraMap (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ)) x)
    have hmem' : AlgEquiv.restrictNormalHom L.1 σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈
        Q.under (𝓞 L.1) := hmemQ
    rwa [hQunder] at hmem'
  have hσL_rat : IsArithFrobAt (𝓞 ℚ) (AlgEquiv.restrictNormalHom L.1 σ) QL.1 :=
    (Ideal.isArithFrobAt_ringOfIntegers_rat_iff (AlgEquiv.restrictNormalHom L.1 σ) QL.1).mpr hσL_int
  exact ⟨ℓ, hℓ, hv_not, Q, hQprime, hQ_liesZ, σ, hσ,
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσL_rat hQL_frob⟩

private lemma tendsto_krull_of_restrictNormal_eq
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (σ : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) →
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (hσ : ∀ L, AlgEquiv.restrictNormalHom L.1 (σ L) = AlgEquiv.restrictNormalHom L.1 g) :
    Filter.Tendsto σ Filter.atTop (nhds g) := by
  have h1 : Filter.Tendsto (fun L ↦ g⁻¹ * σ L) Filter.atTop (nhds 1) := by
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨E, _, _, hEs⟩ :=
      (krullTopology_mem_nhds_one_iff_of_normal ℚ (AlgebraicClosure ℚ) s).mp hs
    have _ : IsGalois ℚ E := ⟨⟩
    let L₀ : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) := { toIntermediateField := E }
    refine Filter.mem_atTop_sets.mpr ⟨L₀, fun L hL ↦ hEs ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hxE
    have hxL : x ∈ L.1 := hL hxE
    have hres := congrArg (fun f : L.1 ≃ₐ[ℚ] L.1 ↦ (f ⟨x, hxL⟩ : AlgebraicClosure ℚ)) (hσ L)
    have h1' : ((AlgEquiv.restrictNormalHom L.1 (σ L) ⟨x, hxL⟩ : L.1) : AlgebraicClosure ℚ) =
        σ L x := AlgEquiv.restrictNormal_commutes (σ L) L.1 ⟨x, hxL⟩
    have h2' : ((AlgEquiv.restrictNormalHom L.1 g ⟨x, hxL⟩ : L.1) : AlgebraicClosure ℚ) =
        g x := AlgEquiv.restrictNormal_commutes g L.1 ⟨x, hxL⟩
    rw [h1', h2'] at hres
    change g.symm (σ L x) = x
    rw [hres, AlgEquiv.symm_apply_apply]
  have hmul : Filter.Tendsto (fun L ↦ g * (g⁻¹ * σ L)) Filter.atTop (nhds (g * 1)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp h1
  simpa [mul_inv_cancel_left] using hmul

private lemma eq_zero_of_cofinite_arithSpec (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℤ_[p] R] [Algebra (PowerSeries ℤ_[p]) R]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) R]
    [Module.Finite (PowerSeries ℤ_[p]) R] [FaithfulSMul (PowerSeries ℤ_[p]) R]
    {x : R} {S : Set (ArithSpec p R (PadicAlgCl p))} (hS : S.Finite)
    (hx : ∀ lam : ArithSpec p R (PadicAlgCl p), lam ∉ S → lam.1 x = 0) : x = 0 := by
  by_contra hxne
  have hZ' : {lam : ArithSpec p R (PadicAlgCl p) | lam.1 x = 0}.Finite :=
    ((finite_isArithmeticSpecialization_apply_eq_zero p hxne).preimage
      Subtype.val_injective.injOn).subset fun lam hlam ↦ ⟨lam.2, hlam⟩
  have huniv : (Set.univ : Set (ArithSpec p R (PadicAlgCl p))).Finite :=
    (hS.union hZ').subset fun lam _ ↦ by
      by_cases h : lam ∈ S
      · exact Or.inl h
      · exact Or.inr (hx lam h)
  have _ : Infinite (ArithSpec p R (PadicAlgCl p)) := infinite_arithSpec p R (PadicAlgCl p)
  exact Set.infinite_univ huniv

private lemma exists_offdiag_ne_zero_of_absIrreducible {G k : Type*} [Group G] [Field k]
    {ρ : G →* GL (Fin 2) k} (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ)
    (P : GL (Fin 2) k) {i j : Fin 2} (hij : i ≠ j) :
    ∃ g : G, (conjRep P ρ g : Matrix (Fin 2) (Fin 2) k) j i ≠ 0 := by
  let σ := conjRep P ρ
  change ∃ g : G, (σ g : Matrix (Fin 2) (Fin 2) k) j i ≠ 0
  by_contra! hall0
  let Pinv : Matrix (Fin 2) (Fin 2) k := (P⁻¹ : GL (Fin 2) k)
  let v : Fin 2 → k := Pinv.mulVec (Pi.single i 1)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h := congrArg (P : Matrix (Fin 2) (Fin 2) k).mulVec hv0
    rw [Matrix.mulVec_mulVec, show (P : Matrix (Fin 2) (Fin 2) k) * Pinv = 1 from
      congrArg Units.val (mul_inv_cancel P), Matrix.one_mulVec, Matrix.mulVec_zero] at h
    simpa using congrFun h i
  refine hirr k (Submodule.span k {v}) (finrank_span_singleton hv_ne) fun g _ w hw ↦ ?_
  rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
  refine Submodule.mem_span_singleton.mpr ⟨a * (σ g : Matrix (Fin 2) (Fin 2) k) i i, ?_⟩
  have hact : (ρ g : Matrix (Fin 2) (Fin 2) k) * Pinv = Pinv * (σ g : Matrix (Fin 2) (Fin 2) k) :=
    congrArg Units.val (show ρ g * P⁻¹ = P⁻¹ * (P * ρ g * P⁻¹) by group)
  have he : (σ g : Matrix (Fin 2) (Fin 2) k).mulVec (Pi.single i 1) =
      (σ g : Matrix (Fin 2) (Fin 2) k) i i • Pi.single i 1 := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun y _ hy ↦ by simp [hy]) (by simp)]
    by_cases hxi : x = i
    · subst hxi; simp
    · have hxj : x = j := by fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all
      subst hxj; simp [hij.symm, hall0 g]
  have hmap : ((ρ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k) =
      ((ρ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by ext r s; simp
  rw [hmap]; symm; dsimp [v]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hact, ← Matrix.mulVec_mulVec, he,
    Matrix.mulVec_smul, smul_smul, mul_comm]

private lemma isAbsIrreducible_of_oddReflection_and_offdiag {G k : Type*} [Group G] [Field k]
    [CharZero k] {ρ : G →* GL (Fin 2) k} {c g₀ h₀ : G}
    (hc : (ρ c : Matrix (Fin 2) (Fin 2) k) = oddReflectionGL2 k)
    (hg₀ : (ρ g₀ : Matrix (Fin 2) (Fin 2) k) 0 1 ≠ 0)
    (hh₀ : (ρ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) :
    IsAbsIrreducibleOnSubgroup ⊤ ρ := by
  intro k' _ _ W hW hinvar
  have _ : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  have hWne : W ≠ ⊥ := fun hbot ↦ one_ne_zero (by rw [hbot, finrank_bot] at hW; exact hW.symm)
  obtain ⟨v, hvW, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hspan : Submodule.span k' {v} = W :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
      ((finrank_span_singleton hvne).trans hW.symm)
  have heig : ∀ g : G, ∃ μ : k',
      ((ρ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).map (algebraMap k k') *ᵥ v = μ • v := by
    intro g
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hinvar g trivial v hvW)
    exact ⟨μ, hμ.symm⟩
  obtain ⟨μc, hμc⟩ := heig c
  rw [hc, oddReflectionGL2_def] at hμc
  have hμc0 : v 0 = μc * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hμc 0
  have hμc1 : -v 1 = μc * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hμc 1
  have hv0_or_v1 : v 0 = 0 ∨ v 1 = 0 := by
    by_contra! hboth
    have hμ1 : μc = 1 := mul_right_cancel₀ hboth.1 (by linear_combination -hμc0)
    have hμm1 : μc = -1 := mul_right_cancel₀ hboth.2 (by linear_combination -hμc1)
    have h1m1 : (1 : k') = -1 := hμ1.symm.trans hμm1
    exact (two_ne_zero : (2 : k') ≠ 0) (by linear_combination h1m1)
  rcases hv0_or_v1 with hv0 | hv1
  · have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hvne (by ext i; fin_cases i <;> simp [hv0, h1])
    obtain ⟨μg, hμg⟩ := heig g₀
    have h0 := congrFun hμg 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, hv0, mul_zero,
      zero_add, Pi.smul_apply, smul_eq_mul] at h0
    exact mul_ne_zero ((map_ne_zero_iff (algebraMap k k') (algebraMap k k').injective).mpr hg₀)
      hv1_ne h0
  · have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hvne (by ext i; fin_cases i <;> simp [h0, hv1])
    obtain ⟨μh, hμh⟩ := heig h₀
    have h1 := congrFun hμh 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, hv1, mul_zero,
      add_zero, Pi.smul_apply, smul_eq_mul] at h1
    exact mul_ne_zero ((map_ne_zero_iff (algebraMap k k') (algebraMap k k').injective).mpr hh₀)
      hv0_ne h1

end BigGaloisProofHelpers

/-- **Hida's big Galois representation theorem** (H. Hida, *Galois representations into
$\mathrm{GL}_2(\mathbb{Z}_p\llbracket X \rrbracket)$ attached to ordinary cusp forms*,
Invent. Math. **85** (1986), no. 3, 545–613, Theorem 2.1, DOI `10.1007/bf01390329`; see also
H. Hida, *On $p$-adic Hecke algebras for $\mathrm{GL}_2$*, Proc. ICM Berkeley 1986, Amer. Math.
Soc., 1987, 434–443, Theorem 3.1; Wiles 1988, §2.2; Taylor 1991, §1): for every prime $p \ge 5$,
integer $N \ge 1$ with $p \nmid N$, fixed embeddings $(i_\infty, i_p)$, and minimal prime ideal
$\mathfrak{a}$ of `hOrd p N`, there exist a Galois representation
$\rho_{\mathfrak{a}} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
\mathrm{GL}_2(Q(\mathfrak{a}))$ and an integral trace map
$\mathrm{tr}_{\mathfrak{a}} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to R(\mathfrak{a})$
satisfying `IsBigGaloisRep`. Proved from `hOrd_free_finite_and_control` and
`OrdinaryEigenform.exists_galoisRep_padicAlgCl`. -/
@[megatheorem_corollary]
theorem exists_bigGaloisRep (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    [NeZero N] (hpN : ¬ p ∣ N)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {𝔞 : Ideal (hOrd p N)} (h𝔞 : 𝔞 ∈ minimalPrimes (hOrd p N)) :
    let _ : 𝔞.IsPrime := h𝔞.1.1
    ∃ (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          GL (Fin 2) (HidaFractionField (hOrd p N) 𝔞))
      (tr : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → HidaQuotient (hOrd p N) 𝔞),
      IsBigGaloisRep p N i_inf i_p 𝔞 ρ tr := by
  classical
  let _ : 𝔞.IsPrime := h𝔞.1.1
  set R := HidaQuotient (hOrd p N) 𝔞
  set Q := HidaFractionField (hOrd p N) 𝔞
  have _ : Module.Finite (PowerSeries ℤ_[p]) (hOrd p N) := moduleFinite_hOrd p N hp hpN
  have _ : Module.IsTorsionFree (PowerSeries ℤ_[p]) (hOrd p N) :=
    moduleIsTorsionFree_hOrd p N hp hpN
  have _ : Module.Finite (PowerSeries ℤ_[p]) R := moduleFinite_hidaQuotient p (hOrd p N) 𝔞
  have _ : FaithfulSMul (PowerSeries ℤ_[p]) R :=
    faithfulSMul_hidaQuotient_of_mem_minimalPrimes p (hOrd p N) h𝔞
  have _ : CharZero Q := charZero_hidaFractionField_hOrd p N hp hpN h𝔞
  have _ : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨e, he⟩ := exists_controlEquiv p N hp hpN i_inf i_p
  -- Step 1: Compact parameterization `π : (Fin d → ℕ → ℤ_[p]) → R`.
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := PowerSeries ℤ_[p]) (M := hOrd p N)
  let K := Fin d → ℕ → ℤ_[p]
  let π : K → R := fun y ↦ Ideal.Quotient.mk 𝔞 (∑ i : Fin d, PowerSeries.mk (y i) • v i)
  have hπ_surj : Function.Surjective π := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hx : x ∈ Submodule.span (PowerSeries ℤ_[p]) (Set.range v) := hv.symm ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    refine ⟨fun i m ↦ (f i).coeff m, ?_⟩
    dsimp [π]; congr 1
    rw [← hf, Finsupp.sum_fintype f (fun i a ↦ a • v i) (fun _ ↦ zero_smul _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      congr 1; exact PowerSeries.ext fun m ↦ PowerSeries.coeff_mk m _
  have hπ_cont : ∀ (lam : R →ₐ[ℤ_[p]] PadicAlgCl p),
      IsArithmeticSpecialization p lam → Continuous (lam ∘ π) := by
    intro lam ⟨k, _, r, _, hzero⟩
    let φ : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] PadicAlgCl p :=
      lam.comp (IsScalarTower.toAlgHom ℤ_[p] (PowerSeries ℤ_[p]) R)
    have hφ_cont := continuous_comp_powerSeriesMk_of_arithmeticWeightSeries_zero p k r φ hzero
    have hfun : lam ∘ π = fun y : K ↦
        ∑ i : Fin d, φ (PowerSeries.mk (y i)) * lam (Ideal.Quotient.mk 𝔞 (v i)) := by
      ext y
      change lam (Ideal.Quotient.mk 𝔞 (∑ i : Fin d, PowerSeries.mk (y i) • v i)) = _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, map_mul, map_mul]; rfl
    rw [hfun]
    exact continuous_finset_sum' Finset.univ fun i _ ↦
      (hφ_cont.comp (continuous_apply i)).mul continuous_const
  -- Step 2: Construct `tr : G_ℚ → R` via Chebotarev density and compactness of `K`.
  have htr_exists : ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∃ r : R,
        ∀ (sp : ArithSpec p (hOrd p N) (PadicAlgCl p)) (hsp : 𝔞 ≤ RingHom.ker sp.1.toRingHom)
          (f : OrdinaryEigenform p i_inf i_p N),
          (∀ n : ℕ+, sp.1 (heckeT p N n) = f.padicCoeff n) →
          ∀ (ρ_f : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)),
            f.IsPadicGaloisRep ρ_f →
            quotientLiftAlgHom 𝔞 sp.1 hsp r =
              Matrix.trace (ρ_f g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) := by
    intro g
    choose ℓ hℓ hℓNp Q_id hQ_prime hQ_lies σ hσ hσ_res using
      fun L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) ↦
        exists_arithFrob_restrictNormal_eq (N * p) g L
    choose y hy using fun L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) ↦
      hπ_surj (Ideal.Quotient.mk 𝔞 (heckeT p N ⟨ℓ L, (hℓ L).pos⟩))
    have _ : (Filter.map y Filter.atTop).NeBot := Filter.map_neBot
    obtain ⟨y₀, -, hy₀⟩ :=
      isCompact_univ.exists_clusterPt (f := Filter.map y Filter.atTop) (by simp)
    refine ⟨π y₀, fun sp hsp f hf ρ_f hρ_f ↦ ?_⟩
    let lam : R →ₐ[ℤ_[p]] PadicAlgCl p := quotientLiftAlgHom 𝔞 sp.1 hsp
    have hlam_arith : IsArithmeticSpecialization p lam :=
      (isArithmeticSpecialization_quotientLiftAlgHom_iff 𝔞 sp.1 hsp).mpr sp.2
    have hclust : ClusterPt (lam (π y₀))
        (Filter.map (fun L ↦ lam (π (y L))) Filter.atTop) := by
      simpa [Filter.map_map, Function.comp_def] using
        hy₀.map (hπ_cont lam hlam_arith).continuousAt Filter.tendsto_map
    have heq_frob : (fun L ↦ lam (π (y L))) =
        fun L ↦ Matrix.trace (ρ_f (σ L) : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) := by
      ext L
      rw [hy L]
      change sp.1 (heckeT p N ⟨ℓ L, (hℓ L).pos⟩) = _
      rw [hf ⟨ℓ L, (hℓ L).pos⟩]
      have _ : (Q_id L).IsPrime := hQ_prime L
      have _ : (Q_id L).LiesOver (Ideal.span {((ℓ L : ℕ) : ℤ)}) := hQ_lies L
      exact ((hρ_f.inertia_and_trace (hℓ L) (hℓNp L) (Q_id L)).2 (σ L) (hσ L)).symm
    have htend : Filter.Tendsto (fun L ↦ lam (π (y L))) Filter.atTop
        (nhds (Matrix.trace (ρ_f g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)))) := by
      rw [heq_frob]
      have htr_cont : Continuous
          (fun h : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
            Matrix.trace (ρ_f h : Matrix (Fin 2) (Fin 2) (PadicAlgCl p))) :=
        continuous_finset_sum' Finset.univ fun i _ ↦
          (_root_.continuous_apply i).comp ((_root_.continuous_apply i).comp hρ_f.continuous)
      exact htr_cont.continuousAt.tendsto.comp (tendsto_krull_of_restrictNormal_eq g σ hσ_res)
    exact eq_of_nhds_neBot (hclust.mono htend)
  choose tr htr_spec using htr_exists
  -- Step 3: Lift every `lam : ArithSpec p R (PadicAlgCl p)` to an eigenform and odd rep.
  let liftSpec : ArithSpec p R (PadicAlgCl p) → ArithSpec p (hOrd p N) (PadicAlgCl p) :=
    fun lam ↦ ⟨lam.1.comp (Ideal.Quotient.mkₐ ℤ_[p] 𝔞),
      let ⟨k, hk⟩ := lam.2
      ⟨k, hk.1, let ⟨r, hr, hzero⟩ := hk.2; ⟨r, hr, by
        change lam.1 (Ideal.Quotient.mk 𝔞 _) = 0; exact hzero⟩⟩⟩
  have hlift_ker : ∀ lam : ArithSpec p R (PadicAlgCl p),
      𝔞 ≤ RingHom.ker (liftSpec lam).1.toRingHom := fun lam a ha ↦ by
    change lam.1 (Ideal.Quotient.mk 𝔞 a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hlift_eq : ∀ lam : ArithSpec p R (PadicAlgCl p),
      quotientLiftAlgHom 𝔞 (liftSpec lam).1 (hlift_ker lam) = lam.1 := fun lam ↦
    AlgHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  have htr_frob : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (_ : ¬ ℓ ∣ N * p)
      (Q_id : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q_id.IsPrime]
      [Q_id.LiesOver (Ideal.span {(ℓ : ℤ)})]
      (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      IsArithFrobAt ℤ σ Q_id →
      tr σ = Ideal.Quotient.mk 𝔞 (heckeT p N ⟨ℓ, hℓ.pos⟩) := by
    intro ℓ hℓ hℓNp Q_id _ _ σ hσ
    apply sub_eq_zero.mp
    refine eq_zero_of_cofinite_arithSpec p (S := ∅) Set.finite_empty fun lam _ ↦ ?_
    rw [map_sub]
    let f := e (liftSpec lam)
    obtain ⟨ρ_f, hρ_f⟩ := f.exists_galoisRep_padicAlgCl
    have h1 : lam.1 (tr σ) = Matrix.trace (ρ_f σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) := by
      rw [← hlift_eq lam]
      exact htr_spec σ (liftSpec lam) (hlift_ker lam) f (he (liftSpec lam)).2 ρ_f hρ_f
    rw [h1, (hρ_f.inertia_and_trace hℓ hℓNp Q_id).2 σ hσ,
      show lam.1 (Ideal.Quotient.mk 𝔞 (heckeT p N ⟨ℓ, hℓ.pos⟩)) = f.padicCoeff ℓ from
        (he (liftSpec lam)).2 ⟨ℓ, hℓ.pos⟩, sub_self]
  -- Step 4: Wiles–Taylor odd 2×2 pseudorepresentation reconstruction over `Q`.
  obtain ⟨c, hc⟩ := AlgebraicClosure.exists_isArchimedeanConj
  have hrep_lam : ∀ lam : ArithSpec p R (PadicAlgCl p),
      ∃ ρ' : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p),
        ρ' c = oddReflectionGL2 (PadicAlgCl p) ∧
        IsTotallyOddRep (Subtype.val : {c' // AlgebraicClosure.IsArchimedeanConj c'} → _) ρ' ∧
        IsAbsIrreducibleOnSubgroup ⊤ ρ' ∧
        IsUnramifiedOutsideNat ρ' (N * p) ∧
        ∀ g, lam.1 (tr g) = Matrix.trace (ρ' g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) := by
    intro lam
    let f := e (liftSpec lam)
    obtain ⟨ρ_f, hρ_f⟩ := f.exists_galoisRep_padicAlgCl
    obtain ⟨u, hu⟩ :=
      PaperLib.Matrix.GeneralLinearGroup.exists_conj_diag_one_neg_one_of_sq_eq_one_det_neg_one
      (two_ne_zero : (2 : PadicAlgCl p) ≠ 0) (ρ_f c)
      (by rw [← map_pow, hc.sq_eq_one, map_one]) (hρ_f.isTotallyOddRep ⟨c, hc⟩)
    refine ⟨conjRep u ρ_f, hu,
      (isTotallyOddRep_conjRep_iff _ u ρ_f).mpr hρ_f.isTotallyOddRep, ?_,
      hρ_f.isUnramifiedOutsideNat.conjRep u, fun g ↦ ?_⟩
    · intro k' _ _ W hW hinvar
      let φk := algebraMap (PadicAlgCl p) k'
      let u' : GL (Fin 2) k' := Matrix.GeneralLinearGroup.map φk u
      let u'inv : Matrix (Fin 2) (Fin 2) k' := (u'⁻¹ : GL (Fin 2) k')
      let W' : Submodule k' (Fin 2 → k') := W.map (Matrix.toLin' u'inv)
      have hinj : Function.Injective (Matrix.toLin' u'inv) := fun x y hxy ↦ by
        have h := congrArg (u' : Matrix (Fin 2) (Fin 2) k').mulVec hxy
        simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          show (u' : Matrix (Fin 2) (Fin 2) k') * u'inv = 1 from
            congrArg Units.val (mul_inv_cancel u'), Matrix.one_mulVec] at h
        exact h
      have hfinW' : Module.finrank k' W' = 1 := by
        rw [← (W.equivMapOfInjective (Matrix.toLin' u'inv) hinj).finrank_eq, hW]
      refine hρ_f.isAbsIrreducible k' W' hfinW' fun g _ w hw ↦ ?_
      rcases Submodule.mem_map.mp hw with ⟨v, hvW, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨((conjRep u ρ_f g : GL (Fin 2) (PadicAlgCl p)) :
            Matrix (Fin 2) (Fin 2) (PadicAlgCl p)).map φk *ᵥ v,
          hinvar g trivial v hvW, ?_⟩
      simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
      congr 1
      have hmap_conj : ((conjRep u ρ_f g : GL (Fin 2) (PadicAlgCl p)) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl p)).map φk =
          ((u' * Matrix.GeneralLinearGroup.map φk (ρ_f g) * u'⁻¹ : GL (Fin 2) k') :
            Matrix (Fin 2) (Fin 2) k') := by
        simp [conjRep_apply, u', Matrix.map_mul, Matrix.GeneralLinearGroup.map]
      rw [hmap_conj]
      exact congrArg Units.val (show u'⁻¹ * (u' * Matrix.GeneralLinearGroup.map φk (ρ_f g) * u'⁻¹) =
        Matrix.GeneralLinearGroup.map φk (ρ_f g) * u'⁻¹ by group)
    · rw [trace_conjRep_apply, ← hlift_eq lam]
      exact htr_spec g (liftSpec lam) (hlift_ker lam) f (he (liftSpec lam)).2 ρ_f hρ_f
  choose ρ' hρ'_c hρ'_odd hρ'_irr hρ'_ur hρ'_tr using hrep_lam
  let aR : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → R := fun g ↦ tr g + tr (c * g)
  let dR : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → R := fun g ↦ tr g - tr (c * g)
  let xR : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → R :=
    fun g h ↦ 2 * aR (g * h) - aR g * aR h
  have hlam_a : ∀ (lam : ArithSpec p R (PadicAlgCl p)) g,
      lam.1 (aR g) = 2 * (ρ' lam g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) 0 0 := fun lam g ↦ by
    dsimp [aR]
    rw [map_add, hρ'_tr lam g, hρ'_tr lam (c * g), map_mul, Units.val_mul, hρ'_c lam,
      oddReflectionGL2_def, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add, neg_mul]
    ring
  have hlam_d : ∀ (lam : ArithSpec p R (PadicAlgCl p)) g,
      lam.1 (dR g) = 2 * (ρ' lam g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) 1 1 := fun lam g ↦ by
    dsimp [dR]
    rw [map_sub, hρ'_tr lam g, hρ'_tr lam (c * g), map_mul, Units.val_mul, hρ'_c lam,
      oddReflectionGL2_def, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add, neg_mul]
    ring
  have hlam_x : ∀ (lam : ArithSpec p R (PadicAlgCl p)) g h,
      lam.1 (xR g h) = 4 * ((ρ' lam g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) 0 1 *
        (ρ' lam h : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) 1 0) := fun lam g h ↦ by
    dsimp [xR]
    rw [map_sub, map_mul, map_ofNat, map_mul, hlam_a lam (g * h), hlam_a lam g, hlam_a lam h]
    simp only [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have _ : Infinite (ArithSpec p R (PadicAlgCl p)) := infinite_arithSpec p R (PadicAlgCl p)
  let lam₀ : ArithSpec p R (PadicAlgCl p) := Classical.arbitrary _
  obtain ⟨g₀, hg₀⟩ := exists_offdiag_ne_zero_of_absIrreducible (hρ'_irr lam₀) 1
    (by decide : (1 : Fin 2) ≠ 0)
  obtain ⟨h₀, hh₀⟩ := exists_offdiag_ne_zero_of_absIrreducible (hρ'_irr lam₀) 1
    (by decide : (0 : Fin 2) ≠ 1)
  simp only [conjRep_one] at hg₀ hh₀
  let ΔR : R := xR g₀ h₀
  have hΔR_ne : ΔR ≠ 0 := fun h0 ↦ by
    have hlam0 := congrArg lam₀.1 h0
    rw [map_zero, hlam_x lam₀ g₀ h₀] at hlam0
    exact mul_ne_zero (by norm_num : (4 : PadicAlgCl p) ≠ 0) (mul_ne_zero hg₀ hh₀) hlam0
  let Sbad_spec : Set (ArithSpec p R (PadicAlgCl p)) := {lam | lam.1 ΔR = 0}
  have hSbad_spec_fin : Sbad_spec.Finite :=
    ((finite_isArithmeticSpecialization_apply_eq_zero p hΔR_ne).preimage
      Subtype.val_injective.injOn).subset fun lam hlam ↦ ⟨lam.2, hlam⟩
  let P : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → Matrix (Fin 2) (Fin 2) R := fun g ↦
    Matrix.of ![![ΔR * aR g, ΔR * xR g h₀], ![xR g₀ g, ΔR * dR g]]
  have hP_spec : ∀ (lam : ArithSpec p R (PadicAlgCl p)), lam ∉ Sbad_spec →
      ∃ S : GL (Fin 2) (PadicAlgCl p),
        S * oddReflectionGL2 (PadicAlgCl p) * S⁻¹ = oddReflectionGL2 (PadicAlgCl p) ∧
        ∀ g, (P g).map lam.1.toRingHom =
          (2 * lam.1 ΔR) • (conjRep S (ρ' lam) g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) := by
    intro lam hlam
    have hΔlam : lam.1 ΔR ≠ 0 := hlam
    rw [hlam_x lam g₀ h₀] at hΔlam
    have hB0 : (ρ' lam g₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) 0 1 ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul hΔlam)
    have hC0 : (ρ' lam h₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) 1 0 ≠ 0 :=
      right_ne_zero_of_mul (right_ne_zero_of_mul hΔlam)
    let s : PadicAlgCl p := 2 * (ρ' lam h₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) 1 0
    have hs : s ≠ 0 := mul_ne_zero two_ne_zero hC0
    let S : GL (Fin 2) (PadicAlgCl p) :=
      ⟨Matrix.diagonal ![s, 1], Matrix.diagonal ![s⁻¹, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hs],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [hs]⟩
    refine ⟨S, Units.ext ?_, fun g ↦ ?_⟩
    · ext i j
      change (Matrix.diagonal ![s, 1] * (oddReflectionGL2 (PadicAlgCl p) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) * Matrix.diagonal ![s⁻¹, 1]) i j = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, oddReflectionGL2_def]
      fin_cases i <;> fin_cases j <;> simp [hs]
    · ext i j
      change lam.1 (P g i j) = (2 * lam.1 ΔR) *
        ((Matrix.diagonal ![s, 1] * (ρ' lam g : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) *
          Matrix.diagonal ![s⁻¹, 1]) i j)
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, P, Matrix.of_apply, Matrix.cons_val_zero, map_mul, hlam_a,
          hlam_x, s, ΔR]
        field_simp [hC0]
      · simp only [Fin.zero_eta, Fin.mk_one, P, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_mul, hlam_x, s, ΔR, mul_one]
        ring
      · simp only [Fin.zero_eta, Fin.mk_one, P, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hlam_x, s, ΔR, one_mul]
        field_simp [hC0, hB0]
      · simp only [Fin.mk_one, P, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          map_mul, hlam_d, hlam_x, ΔR, one_mul, mul_one]
        ring
  have hP_entry_eq : ∀ (A B : Matrix (Fin 2) (Fin 2) R),
      (∀ lam : ArithSpec p R (PadicAlgCl p), lam ∉ Sbad_spec →
        A.map lam.1.toRingHom = B.map lam.1.toRingHom) → A = B := fun A B hAB ↦ by
    ext i j
    apply sub_eq_zero.mp
    refine eq_zero_of_cofinite_arithSpec p hSbad_spec_fin fun lam hlam ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrFun (hAB lam hlam) i) j
  have hP_one : P 1 = (2 * ΔR) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    refine hP_entry_eq _ _ fun lam hlam ↦ ?_
    obtain ⟨S, -, hS⟩ := hP_spec lam hlam
    rw [hS 1, map_one, Units.val_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [map_ofNat]
  have hP_mul : ∀ g h, (2 * ΔR) • P (g * h) = P g * P h := fun g h ↦ by
    refine hP_entry_eq _ _ fun lam hlam ↦ ?_
    obtain ⟨S, -, hS⟩ := hP_spec lam hlam
    have hL : ((2 * ΔR) • P (g * h)).map lam.1.toRingHom =
        (2 * lam.1 ΔR) • (P (g * h)).map lam.1.toRingHom := by
      ext i j; simp [map_mul, map_ofNat]
    rw [hL, Matrix.map_mul, hS (g * h), hS g, hS h, map_mul, Units.val_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hP_c : P c = (2 * ΔR) • (oddReflectionGL2 R : Matrix (Fin 2) (Fin 2) R) := by
    refine hP_entry_eq _ _ fun lam hlam ↦ ?_
    obtain ⟨S, hSc, hS⟩ := hP_spec lam hlam
    rw [hS c, show conjRep S (ρ' lam) c = oddReflectionGL2 (PadicAlgCl p) by
      rw [conjRep_apply, hρ'_c lam, hSc]]
    ext i j; fin_cases i <;> fin_cases j <;> simp [oddReflectionGL2_def, map_ofNat]
  have hP_odd : ∀ c' : {c' // AlgebraicClosure.IsArchimedeanConj c'},
      (P c'.1).det = -((2 * ΔR) ^ 2) := fun c' ↦ by
    apply sub_eq_zero.mp
    refine eq_zero_of_cofinite_arithSpec p hSbad_spec_fin fun lam hlam ↦ ?_
    obtain ⟨S, -, hS⟩ := hP_spec lam hlam
    rw [map_sub, sub_eq_zero]
    have hdet : lam.1 (P c'.1).det = ((P c'.1).map lam.1.toRingHom).det := by
      simpa [RingHom.mapMatrix_apply] using RingHom.map_det lam.1.toRingHom (P c'.1)
    rw [hdet, hS c'.1, Matrix.det_smul, Fintype.card_fin,
      (isTotallyOddRep_conjRep_iff _ S (ρ' lam)).mpr (hρ'_odd lam) c']
    simp [map_pow, map_mul, map_neg, map_ofNat]
  have hP_inertia : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N * p →
      ∀ (Q_id : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q_id.IsPrime]
        [Q_id.LiesOver (Ideal.span {(ℓ : ℤ)})]
        (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        τ ∈ Q_id.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →
        P τ = (2 * ΔR) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    intro ℓ hℓ hℓNp Q_id _ _ τ hτ
    refine hP_entry_eq _ _ fun lam hlam ↦ ?_
    obtain ⟨S, -, hS⟩ := hP_spec lam hlam
    have hker : conjRep S (ρ' lam) τ = 1 :=
      MonoidHom.mem_ker.mp ((hρ'_ur lam).conjRep S ℓ hℓ hℓNp Q_id hτ)
    rw [hS τ, hker, Units.val_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [map_ofNat]
  -- Pass from `P` over `R` to `M` over `Q` by dividing by `2 * algebraMap R Q ΔR`.
  let ι : R →+* Q := algebraMap R Q
  have hι_inj : Function.Injective ι := IsFractionRing.injective R Q
  have hΔQ : ι ΔR ≠ 0 := fun h0 ↦ hΔR_ne (hι_inj (h0.trans (map_zero ι).symm))
  have h2ΔQ : (2 : Q) * ι ΔR ≠ 0 := mul_ne_zero two_ne_zero hΔQ
  let M : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → Matrix (Fin 2) (Fin 2) Q :=
    fun g ↦ ((2 : Q) * ι ΔR)⁻¹ • (P g).map ι
  have hmap_scale : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ((2 * ΔR) • A).map ι = ((2 : Q) * ι ΔR) • A.map ι := fun A ↦ by
    ext i j; simp [map_mul, map_ofNat]
  have hM_one : M 1 = 1 := by
    dsimp [M]
    rw [hP_one, hmap_scale, Matrix.map_one ι (map_zero ι) (map_one ι), smul_smul,
      inv_mul_cancel₀ h2ΔQ, one_smul]
  have hM_mul : ∀ g h, M (g * h) = M g * M h := fun g h ↦ by
    dsimp [M]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, ← hP_mul g h, hmap_scale,
      smul_smul, mul_assoc, inv_mul_cancel₀ h2ΔQ, mul_one]
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) Q :=
    { toFun := fun g ↦
        ⟨M g, M g⁻¹,
          by rw [← hM_mul, mul_inv_cancel, hM_one],
          by rw [← hM_mul, inv_mul_cancel, hM_one]⟩
      map_one' := Units.ext hM_one
      map_mul' := fun g h ↦ Units.ext (hM_mul g h) }
  refine ⟨ρ, tr, ?_, ?_, ?_, ?_, htr_frob, fun sp hsp f hf ρ_f hρ_f g ↦
    htr_spec g sp hsp f hf ρ_f hρ_f⟩
  · intro c'
    change (M c'.1).det = -1
    dsimp [M]
    have hdet : ((P c'.1).map ι).det = ι (P c'.1).det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det ι (P c'.1)).symm
    rw [Matrix.det_smul, Fintype.card_fin, hdet, hP_odd c', map_neg, map_pow, map_mul, map_ofNat]
    field_simp [h2ΔQ]
  · have hρc : (ρ c : Matrix (Fin 2) (Fin 2) Q) = oddReflectionGL2 Q := by
      change M c = oddReflectionGL2 Q
      dsimp [M]
      rw [hP_c, hmap_scale, smul_smul, inv_mul_cancel₀ h2ΔQ, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [oddReflectionGL2_def]
    have hρg₀ : (ρ g₀ : Matrix (Fin 2) (Fin 2) Q) 0 1 ≠ 0 := by
      change ((2 : Q) * ι ΔR)⁻¹ * ι (ΔR * ΔR) ≠ 0
      rw [map_mul]
      exact mul_ne_zero (inv_ne_zero h2ΔQ) (mul_ne_zero hΔQ hΔQ)
    have hρh₀ : (ρ h₀ : Matrix (Fin 2) (Fin 2) Q) 1 0 ≠ 0 := by
      change ((2 : Q) * ι ΔR)⁻¹ * ι ΔR ≠ 0
      exact mul_ne_zero (inv_ne_zero h2ΔQ) hΔQ
    exact isAbsIrreducible_of_oddReflection_and_offdiag hρc hρg₀ hρh₀
  · intro ℓ hℓ hℓNp Q_id _ _ τ hτ
    rw [MonoidHom.mem_ker]
    refine Units.ext ?_
    change M τ = 1
    dsimp [M]
    rw [hP_inertia ℓ hℓ hℓNp Q_id τ hτ, hmap_scale, Matrix.map_one ι (map_zero ι) (map_one ι),
      smul_smul, inv_mul_cancel₀ h2ΔQ, one_smul]
  · intro g
    have htr_eq : (ρ g : Matrix (Fin 2) (Fin 2) Q).trace =
        ((2 : Q) * ι ΔR)⁻¹ * ι (ΔR * aR g) + ((2 : Q) * ι ΔR)⁻¹ * ι (ΔR * dR g) := by
      rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
      change M g 0 0 + M g 1 1 = _
      simp [M, P]
    have htr_sum : ι (ΔR * aR g) + ι (ΔR * dR g) = (2 : Q) * ι ΔR * ι (tr g) := by
      have hr : ΔR * aR g + ΔR * dR g = (2 * ΔR) * tr g := by
        dsimp only [aR, dR]; ring
      rw [← map_add, hr, map_mul, map_mul, map_ofNat]
    change ι (tr g) = (ρ g : Matrix (Fin 2) (Fin 2) Q).trace
    rw [htr_eq, ← mul_add, htr_sum, ← mul_assoc, inv_mul_cancel₀ h2ΔQ, one_mul]

/-- Ergonomic interface for `exists_bigGaloisRep` with `[𝔞.IsPrime]` supplied via typeclass
inference. -/
@[megatheorem_corollary]
theorem exists_isBigGaloisRep (p N : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    [NeZero N] (hpN : ¬ p ∣ N)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {𝔞 : Ideal (hOrd p N)} (h𝔞 : 𝔞 ∈ minimalPrimes (hOrd p N)) :
    have _ : 𝔞.IsPrime := h𝔞.1.1
    ∃ (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          GL (Fin 2) (HidaFractionField (hOrd p N) 𝔞))
      (tr : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → HidaQuotient (hOrd p N) 𝔞),
      IsBigGaloisRep p N i_inf i_p 𝔞 ρ tr :=
  exists_bigGaloisRep p N hp hpN i_inf i_p h𝔞

/-- **Uniqueness up to $\mathrm{GL}_2(Q(\mathfrak{a}))$-conjugation of Hida's big Galois
representation**: any two big Galois representations $(\rho_1, \mathrm{tr}_1)$ and
$(\rho_2, \mathrm{tr}_2)$ with $\mathrm{tr}_1 = \mathrm{tr}_2$ are conjugate in
$\mathrm{GL}_2(Q(\mathfrak{a}))$. -/
@[megatheorem_corollary]
theorem IsBigGaloisRep.areConjugate {p N : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    [NeZero N] (hpN : ¬ p ∣ N)
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {𝔞 : Ideal (hOrd p N)} (h𝔞 : 𝔞 ∈ minimalPrimes (hOrd p N)) :
    let _ : 𝔞.IsPrime := h𝔞.1.1
    ∀ {ρ₁ ρ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          GL (Fin 2) (HidaFractionField (hOrd p N) 𝔞)}
      {tr : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → HidaQuotient (hOrd p N) 𝔞},
      IsBigGaloisRep p N i_inf i_p 𝔞 ρ₁ tr →
      IsBigGaloisRep p N i_inf i_p 𝔞 ρ₂ tr →
      ∃ u : GL (Fin 2) (HidaFractionField (hOrd p N) 𝔞), ρ₂ = conjRep u ρ₁ := by
  let _ : 𝔞.IsPrime := h𝔞.1.1
  have _ : CharZero (HidaFractionField (hOrd p N) 𝔞) :=
    charZero_hidaFractionField_hOrd p N hp hpN h𝔞
  dsimp only
  intro ρ₁ ρ₂ tr h₁ h₂
  refine areConjugate_galoisRep_of_trace_eq h₁.1 h₂.1 h₁.2.1 fun g ↦ ?_
  rw [← h₁.2.2.2.1 g, ← h₂.2.2.2.1 g]

/-! ### 5. Intended-Domain $(N = 1, p = 11)$ Non-Vacuity Corollaries -/

/-- **Existence of a weight-$12$ arithmetic specialization of `hOrd 11 1` matching $\Delta$**:
under Hida's control theorem, the $11$-stabilization `discriminantOrdinaryEigenform` of
$\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$ arises from a unique weight-$12$ arithmetic
specialization of `hOrd 11 1`. -/
@[megatheorem_corollary]
theorem exists_discriminantArithSpec
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11) :
    ∃ sp : ArithSpec 11 (hOrd 11 1) (PadicAlgCl 11),
      arithmeticWeight sp = 12 ∧
      IsControlSpec 11 1 i_inf i_11 sp (discriminantOrdinaryEigenform i_inf i_11) := by
  obtain ⟨e, he⟩ := exists_controlEquiv 11 1 (by decide) (by decide) i_inf i_11
  refine ⟨e.symm (discriminantOrdinaryEigenform i_inf i_11), ?_, ?_⟩
  · rw [(he _).1, Equiv.apply_symm_apply, discriminantOrdinaryEigenform_weight]
  · simpa only [Equiv.apply_symm_apply] using he (e.symm (discriminantOrdinaryEigenform i_inf i_11))

/-- **Nontriviality of Hida's level-one $11$-adic ordinary Hecke algebra `hOrd 11 1`**, witnessed
by the $11$-ordinary modular discriminant $\Delta$. -/
@[megatheorem_corollary]
theorem nontrivial_hOrd_eleven_one : Nontrivial (hOrd 11 1) := by
  let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11 := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨sp, -⟩ := exists_discriminantArithSpec i_inf i_11
  refine ⟨0, 1, fun h01 ↦ zero_ne_one (α := PadicAlgCl 11) ?_⟩
  simpa using congrArg sp.1 h01

/-- **Nonemptiness of `minimalPrimes (hOrd 11 1)`**: `hOrd 11 1` admits at least one minimal prime
ideal (contained in the kernel of a weight-$12$ specialization matching $\Delta$). -/
@[megatheorem_corollary]
theorem nonempty_minimalPrimes_hOrd_eleven_one : (minimalPrimes (hOrd 11 1)).Nonempty := by
  let i_inf : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let i_11 : AlgebraicClosure ℚ →+* PadicAlgCl 11 := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨sp, -⟩ := exists_discriminantArithSpec i_inf i_11
  have _ : (RingHom.ker sp.1.toRingHom).IsPrime := RingHom.ker_isPrime sp.1.toRingHom
  obtain ⟨𝔞, h𝔞_min, -⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker sp.1.toRingHom) bot_le
  exact ⟨𝔞, h𝔞_min⟩

/-- **Infinitude of `ArithSpec 11 (hOrd 11 1) (PadicAlgCl 11)`**: the level-$1$ $11$-adic ordinary
Hecke algebra admits infinitely many arithmetic specializations (at least one in every weight
$k \ge 2$). -/
@[megatheorem_corollary]
theorem infinite_arithSpec_hOrd_eleven_one :
    Infinite (ArithSpec 11 (hOrd 11 1) (PadicAlgCl 11)) := by
  obtain ⟨𝔞, h𝔞⟩ := nonempty_minimalPrimes_hOrd_eleven_one
  let _ : 𝔞.IsPrime := h𝔞.1.1
  have _ : Module.Finite (PowerSeries ℤ_[11]) (hOrd 11 1) :=
    moduleFinite_hOrd 11 1 (by decide) (by decide)
  have _ : Module.IsTorsionFree (PowerSeries ℤ_[11]) (hOrd 11 1) :=
    moduleIsTorsionFree_hOrd 11 1 (by decide) (by decide)
  have _ : Module.Finite (PowerSeries ℤ_[11]) (HidaQuotient (hOrd 11 1) 𝔞) :=
    moduleFinite_hidaQuotient 11 (hOrd 11 1) 𝔞
  have _ : FaithfulSMul (PowerSeries ℤ_[11]) (HidaQuotient (hOrd 11 1) 𝔞) :=
    faithfulSMul_hidaQuotient_of_mem_minimalPrimes 11 (hOrd 11 1) h𝔞
  have _ : Infinite (ArithSpec 11 (HidaQuotient (hOrd 11 1) 𝔞) (PadicAlgCl 11)) :=
    infinite_arithSpec 11 (HidaQuotient (hOrd 11 1) 𝔞) (PadicAlgCl 11)
  let liftSpec : ArithSpec 11 (HidaQuotient (hOrd 11 1) 𝔞) (PadicAlgCl 11) →
      ArithSpec 11 (hOrd 11 1) (PadicAlgCl 11) := fun sp ↦
    ⟨sp.1.comp (Ideal.Quotient.mkₐ ℤ_[11] 𝔞),
      let ⟨k, hk⟩ := sp.2
      ⟨k, hk.1, let ⟨r, hr, hzero⟩ := hk.2; ⟨r, hr, by
        change sp.1 (Ideal.Quotient.mk 𝔞 _) = 0
        exact hzero⟩⟩⟩
  refine Infinite.of_injective liftSpec fun sp₁ sp₂ h ↦ Subtype.ext <| AlgHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun (congrArg Subtype.val h) y

end HidaFamily
