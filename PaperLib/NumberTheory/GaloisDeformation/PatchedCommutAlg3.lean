module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
public import TauCeti.RingTheory.Depth.WeaklyRegular
public import TauCeti.RingTheory.KrullDimension.Quotient

import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Patched Commutative Algebra, Auslander–Buchsbaum Depth, and Reduced Deformation Isomorphisms

This module develops the commutative-algebraic core of the Clozel–Harris–Taylor and
Taylor–Wiles–Thorne patching method for Galois deformation rings and Hecke algebras, following
L. Clozel, M. Harris, and R. Taylor (2008), *Automorphy for some $\ell$-adic lifts of automorphic
mod $\ell$ Galois representations*, Publ. Math. IHÉS **108**, 1–181, Theorem 3.5.1, and
J. Thorne (2012), *On the automorphy of $\ell$-adic Galois representations with small residual
image*, J. Inst. Math. Jussieu **11**, 855–920, Theorem 6.8.

It establishes nilpotent-kernel reduced ring isomorphisms $R_{\mathrm{red}} \simeq T_{\mathrm{red}}$
and $R_{\mathrm{red}} \simeq T$, prime-spectrum pullbacks and reduced-point bijections,
equidimensional minimal-prime covering and annihilator nilpotency, framed diamond-algebra depth
transfer and Auslander–Buchsbaum patched freeness, coinvariant augmentation specialization and
$R_{\mathrm{red}} \simeq \mathbb{T}$ descent, Taylor–Wiles auxiliary transition compatibility and
Samuel multiplicity additivity, six closed ground realizations, and four sharpness counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.PatchedCommutAlg3

open CategoryTheory Ideal IsLocalRing Polynomial PrimeSpectrum RingTheory.Sequence

universe u v w

/-! ### 1. Nilpotent-Kernel Surjections and Canonical Reduced Ring Isomorphisms -/

/-- The quotient of any commutative ring by its nilradical is a reduced ring. -/
theorem isReduced_quotient_nilradical (R : Type u) [CommRing R] :
    IsReduced (R ⧸ nilradical R) := by
  have hrad : (RingHom.ker (Ideal.Quotient.mk (nilradical R))).IsRadical := by
    rw [Ideal.mk_ker]
    exact Ideal.radical_isRadical (⊥ : Ideal R)
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective
    (f := Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective).mp hrad

/-- Scoped reduced-ring instance on `R ⧸ nilradical R`. -/
scoped instance instIsReducedQuotNilradical (R : Type u) [CommRing R] :
    IsReduced (R ⧸ nilradical R) := isReduced_quotient_nilradical R

section NilpotentKernel
variable {R : Type u} {T : Type v} {U : Type w} [CommRing R] [CommRing T] [CommRing U]

/-- Surjective ring homomorphism `φ : R →+* T` with `RingHom.ker φ ≤ nilradical R`. -/
def HasNilpotentKer (φ : R →+* T) : Prop := Function.Surjective φ ∧ RingHom.ker φ ≤ nilradical R

/-- Elementwise nilpotency characterization of `HasNilpotentKer`. -/
theorem hasNilpotentKer_iff_forall (φ : R →+* T) :
    HasNilpotentKer φ ↔ Function.Surjective φ ∧ ∀ x ∈ RingHom.ker φ, IsNilpotent x :=
  ⟨fun hφ ↦ ⟨hφ.1, fun _ hx ↦ mem_nilradical.mp (hφ.2 hx)⟩,
    fun hφ ↦ ⟨hφ.1, fun x hx ↦ mem_nilradical.mpr (hφ.2 x hx)⟩⟩

/-- Every ring homomorphism into a reduced commutative ring kills the nilradical. -/
theorem nilradical_le_ker_of_isReduced [IsReduced T] (ψ : R →+* T) :
    nilradical R ≤ RingHom.ker ψ := by
  intro x hx
  rcases mem_nilradical.mp hx with ⟨n, hn⟩
  have hpow : (ψ x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
  exact RingHom.mem_ker.mpr (isNilpotent_iff_eq_zero.mp ⟨n, hpow⟩)

/-- Under `HasNilpotentKer φ`, pulling back `nilradical T` along `φ` recovers `nilradical R`. -/
theorem nilradical_comap_eq_of_nilpotentKer {φ : R →+* T} (hφ : HasNilpotentKer φ) :
    (nilradical T).comap φ = nilradical R := by
  apply le_antisymm
  · intro x hx
    rcases mem_nilradical.mp hx with ⟨m, hm⟩
    have hker : x ^ m ∈ RingHom.ker φ := by rwa [RingHom.mem_ker, map_pow]
    rcases mem_nilradical.mp (hφ.2 hker) with ⟨k, hk⟩
    exact mem_nilradical.mpr ⟨m * k, by rw [pow_mul, hk]⟩
  · intro x hx
    rcases mem_nilradical.mp hx with ⟨n, hn⟩
    exact mem_nilradical.mpr ⟨n, by rw [← map_pow, hn, map_zero]⟩

/-- Under `HasNilpotentKer φ`, pushing forward `nilradical R` along `φ` yields `nilradical T`. -/
theorem nilradical_map_eq_of_nilpotentKer {φ : R →+* T} (hφ : HasNilpotentKer φ) :
    (nilradical R).map φ = nilradical T := by
  rw [← nilradical_comap_eq_of_nilpotentKer hφ]
  exact Ideal.map_comap_of_surjective φ hφ.1 (nilradical T)

/-- When `T` is reduced and `HasNilpotentKer φ` holds, `RingHom.ker φ = nilradical R`. -/
theorem ker_eq_nilradical_of_isReduced [IsReduced T] {φ : R →+* T} (hφ : HasNilpotentKer φ) :
    RingHom.ker φ = nilradical R := le_antisymm hφ.2 (nilradical_le_ker_of_isReduced φ)

/-- Composition of nilpotent-kernel surjections is a nilpotent-kernel surjection. -/
theorem hasNilpotentKer_comp {φ : R →+* T} {ψ : T →+* U}
    (hφ : HasNilpotentKer φ) (hψ : HasNilpotentKer ψ) : HasNilpotentKer (ψ.comp φ) := by
  refine ⟨hψ.1.comp hφ.1, fun x hx ↦ ?_⟩
  have hcomap : x ∈ (nilradical T).comap φ := hψ.2 (RingHom.mem_ker.mp hx)
  rwa [nilradical_comap_eq_of_nilpotentKer hφ] at hcomap

/-- Canonical ring isomorphism `(R ⧸ nilradical R) ≃+* (T ⧸ nilradical T)` induced by `φ`. -/
noncomputable def reducedQuotientEquiv (φ : R →+* T) (hφ : HasNilpotentKer φ) :
    (R ⧸ nilradical R) ≃+* (T ⧸ nilradical T) := by
  let f : R →+* T ⧸ nilradical T := (Ideal.Quotient.mk (nilradical T)).comp φ
  have hle : nilradical R ≤ RingHom.ker f := fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hc : x ∈ (nilradical T).comap φ := by rwa [nilradical_comap_eq_of_nilpotentKer hφ]
    exact hc
  refine RingEquiv.ofBijective (Ideal.Quotient.lift (nilradical R) f hle) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk (nilradical T) (φ ra) = Ideal.Quotient.mk (nilradical T) (φ rb) at hab
    rw [Ideal.Quotient.eq] at hab ⊢
    have hcomap : ra - rb ∈ (nilradical T).comap φ := by rwa [Ideal.mem_comap, map_sub]
    rwa [nilradical_comap_eq_of_nilpotentKer hφ] at hcomap
  · intro y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hφ.1 t
    exact ⟨Ideal.Quotient.mk (nilradical R) r, rfl⟩

/-- Evaluation of `reducedQuotientEquiv` on residue classes modulo `nilradical R`. -/
@[scoped simp]
theorem reducedQuotientEquiv_mk (φ : R →+* T) (hφ : HasNilpotentKer φ) (r : R) :
    reducedQuotientEquiv φ hφ (Ideal.Quotient.mk (nilradical R) r) =
      Ideal.Quotient.mk (nilradical T) (φ r) := rfl

/-- Inverse evaluation of `reducedQuotientEquiv` on residue classes of `φ r`. -/
theorem reducedQuotientEquiv_symm_mk (φ : R →+* T) (hφ : HasNilpotentKer φ) (r : R) :
    (reducedQuotientEquiv φ hφ).symm (Ideal.Quotient.mk (nilradical T) (φ r)) =
      Ideal.Quotient.mk (nilradical R) r := by
  apply (reducedQuotientEquiv φ hφ).injective
  rw [RingEquiv.apply_symm_apply, reducedQuotientEquiv_mk]

/-- Canonical reduced-ring isomorphism `(R ⧸ nilradical R) ≃+* T` when `T` is reduced. -/
noncomputable def reducedTargetEquiv [IsReduced T] (φ : R →+* T) (hφ : HasNilpotentKer φ) :
    (R ⧸ nilradical R) ≃+* T :=
  (Ideal.quotEquivOfEq (ker_eq_nilradical_of_isReduced hφ).symm).trans
    (RingHom.quotientKerEquivOfSurjective hφ.1)

/-- Evaluation of `reducedTargetEquiv` on residue classes modulo `nilradical R`. -/
@[scoped simp]
theorem reducedTargetEquiv_mk [IsReduced T] (φ : R →+* T) (hφ : HasNilpotentKer φ) (r : R) :
    reducedTargetEquiv φ hφ (Ideal.Quotient.mk (nilradical R) r) = φ r := rfl

/-- Nilpotent-kernel surjections preserve Krull dimension. -/
theorem ringKrullDim_eq_of_nilpotentKer {φ : R →+* T} (hφ : HasNilpotentKer φ) :
    ringKrullDim R = ringKrullDim T := by
  rw [← TauCeti.ringKrullDim_quotient_nilradical R, ← TauCeti.ringKrullDim_quotient_nilradical T]
  exact RingEquiv.ringKrullDim (reducedQuotientEquiv φ hφ)

/-! ### 2. Prime Spectrum Pullbacks and Reduced-Point Factoring -/

/-- Order isomorphism `PrimeSpectrum T ≃o PrimeSpectrum R` induced by `HasNilpotentKer φ`. -/
noncomputable def primePullbackOrderIso (φ : R →+* T) (hφ : HasNilpotentKer φ) :
    PrimeSpectrum T ≃o PrimeSpectrum R where
  toFun := PrimeSpectrum.comap φ
  invFun p := ⟨Ideal.map φ p.asIdeal,
    Ideal.map_isPrime_of_surjective hφ.1 (hφ.2.trans (nilradical_le_prime p.asIdeal))⟩
  left_inv q := PrimeSpectrum.ext (Ideal.map_comap_of_surjective φ hφ.1 q.asIdeal)
  right_inv p := by
    apply PrimeSpectrum.ext
    change Ideal.comap φ (Ideal.map φ p.asIdeal) = p.asIdeal
    rw [Ideal.comap_map_of_surjective φ hφ.1]
    exact sup_eq_left.mpr (hφ.2.trans (nilradical_le_prime p.asIdeal))
  map_rel_iff' {q₁ q₂} := Ideal.comap_le_comap_iff_of_surjective φ hφ.1 q₁.asIdeal q₂.asIdeal

/-- Underlying prime pullback action of `primePullbackOrderIso`. -/
@[scoped simp]
theorem primePullbackOrderIso_apply (φ : R →+* T) (hφ : HasNilpotentKer φ) (p : PrimeSpectrum T) :
    primePullbackOrderIso φ hφ p = PrimeSpectrum.comap φ p := rfl

/-- Minimal primes correspond bijectively under pullback along a nilpotent-kernel surjection. -/
theorem comap_mem_minimalPrimes_iff {φ : R →+* T} (hφ : HasNilpotentKer φ) (p : Ideal T) :
    Ideal.comap φ p ∈ minimalPrimes R ↔ p ∈ minimalPrimes T := by
  constructor
  · intro hpR
    have hpR_prime : (Ideal.comap φ p).IsPrime := hpR.1.1
    have hpT_prime : p.IsPrime := by
      rw [← Ideal.map_comap_of_surjective φ hφ.1 p]
      have hker := hφ.2.trans (@nilradical_le_prime R _ (Ideal.comap φ p) hpR_prime)
      exact @Ideal.map_isPrime_of_surjective R T _ _ _ _ _ φ hφ.1 (Ideal.comap φ p) hpR_prime hker
    refine ⟨⟨hpT_prime, bot_le⟩, fun q hq hqp ↦ ?_⟩
    have hqP : q.IsPrime := hq.1
    have hle_comap := hpR.2 ⟨Ideal.IsPrime.comap φ, bot_le⟩ (Ideal.comap_mono hqp)
    exact (Ideal.comap_le_comap_iff_of_surjective φ hφ.1 p q).mp hle_comap
  · intro hpT
    have hpP : p.IsPrime := hpT.1.1
    refine ⟨⟨Ideal.IsPrime.comap φ, bot_le⟩, fun q hq hqp ↦ ?_⟩
    have hqP : q.IsPrime := hq.1
    have hkerq : RingHom.ker φ ≤ q := hφ.2.trans (nilradical_le_prime q)
    have hmap_prime : (Ideal.map φ q).IsPrime := Ideal.map_isPrime_of_surjective hφ.1 hkerq
    have hp_le_map := hpT.2 ⟨hmap_prime, bot_le⟩ (Ideal.map_le_iff_le_comap.mpr hqp)
    have hcomap_le := Ideal.comap_mono (f := φ) hp_le_map
    have hkerq' : Ideal.comap φ ⊥ ≤ q := hkerq
    rwa [Ideal.comap_map_of_surjective φ hφ.1, sup_eq_left.mpr hkerq'] at hcomap_le

/-- Maximal ideals correspond bijectively under pullback along a nilpotent-kernel surjection. -/
theorem isMaximal_comap_iff_of_nilpotentKer {φ : R →+* T} (hφ : HasNilpotentKer φ) (p : Ideal T) :
    (Ideal.comap φ p).IsMaximal ↔ p.IsMaximal := by
  refine ⟨fun hmax ↦ ?_, fun hmax ↦ Ideal.comap_isMaximal_of_surjective φ hφ.1⟩
  rw [Ideal.isMaximal_iff] at hmax ⊢
  refine ⟨fun h1T ↦ hmax.1 (by rwa [Ideal.mem_comap, map_one]), fun J x hJp hxnot hxJ ↦ ?_⟩
  obtain ⟨rx, rfl⟩ := hφ.1 x
  have h1_mem := hmax.2 (Ideal.comap φ J) rx (Ideal.comap_mono hJp) hxnot hxJ
  rwa [Ideal.mem_comap, map_one] at h1_mem

/-- Canonical factorization `T →+* U` of `ψ : R →+* U` into a reduced commutative ring `U`. -/
noncomputable def factorReducedHom [IsReduced U]
    (φ : R →+* T) (hφ : HasNilpotentKer φ) (ψ : R →+* U) : T →+* U :=
  (Ideal.Quotient.lift (RingHom.ker φ) ψ (hφ.2.trans (nilradical_le_ker_of_isReduced ψ))).comp
    (RingHom.quotientKerEquivOfSurjective hφ.1).symm.toRingHom

/-- Pointwise evaluation of `factorReducedHom` on elements `φ r`. -/
@[scoped simp]
theorem factorReducedHom_apply [IsReduced U]
    (φ : R →+* T) (hφ : HasNilpotentKer φ) (ψ : R →+* U) (r : R) :
    factorReducedHom φ hφ ψ (φ r) = ψ r := by
  unfold factorReducedHom
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have hsymm : (RingHom.quotientKerEquivOfSurjective hφ.1).symm (φ r) =
      Ideal.Quotient.mk (RingHom.ker φ) r :=
    (RingHom.quotientKerEquivOfSurjective hφ.1).injective (RingEquiv.apply_symm_apply _ _)
  rw [hsymm]
  rfl

/-- Composition of `factorReducedHom φ hφ ψ` with `φ` recovers `ψ`. -/
@[scoped simp]
theorem factorReducedHom_comp [IsReduced U]
    (φ : R →+* T) (hφ : HasNilpotentKer φ) (ψ : R →+* U) :
    (factorReducedHom φ hφ ψ).comp φ = ψ := RingHom.ext fun r ↦ factorReducedHom_apply φ hφ ψ r

/-- Uniqueness of the factored reduced-valued point `T →+* U`. -/
theorem factorReducedHom_unique [IsReduced U]
    {φ : R →+* T} (hφ : HasNilpotentKer φ) {ψ : R →+* U} {η : T →+* U} (hη : η.comp φ = ψ) :
    η = factorReducedHom φ hφ ψ := by
  ext t
  obtain ⟨r, rfl⟩ := hφ.1 t
  rw [factorReducedHom_apply, ← hη]
  rfl

/-- Canonical bijection `(T →+* K) ≃ (R →+* K)` of `K`-valued points for reduced `K`. -/
noncomputable def reducedPointEquiv (K : Type w) [CommRing K] [IsReduced K]
    (φ : R →+* T) (hφ : HasNilpotentKer φ) : (T →+* K) ≃ (R →+* K) where
  toFun η := η.comp φ
  invFun ψ := factorReducedHom φ hφ ψ
  left_inv η := (factorReducedHom_unique (η := η) hφ rfl).symm
  right_inv ψ := factorReducedHom_comp φ hφ ψ

/-- Forward evaluation of `reducedPointEquiv` is precomposition by `φ`. -/
@[scoped simp]
theorem reducedPointEquiv_apply (K : Type w) [CommRing K] [IsReduced K]
    (φ : R →+* T) (hφ : HasNilpotentKer φ) (η : T →+* K) :
    reducedPointEquiv K φ hφ η = η.comp φ := rfl

/-- Inverse evaluation of `reducedPointEquiv` is `factorReducedHom`. -/
@[scoped simp]
theorem reducedPointEquiv_symm_apply (K : Type w) [CommRing K] [IsReduced K]
    (φ : R →+* T) (hφ : HasNilpotentKer φ) (ψ : R →+* K) :
    (reducedPointEquiv K φ hφ).symm ψ = factorReducedHom φ hφ ψ := rfl

end NilpotentKernel

/-! ### 3. Equidimensional Minimal-Prime Covering and Annihilator Nilpotency -/

section EquidimSupport
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- An `A`-module `N` *covers minimal primes* when `minimalPrimes A ⊆ Module.support A N`. -/
def CoversMinimalPrimes (A : Type u) [CommRing A] (N : Type v) [AddCommGroup N]
    [Module A N] : Prop :=
  ∀ p ∈ minimalPrimes A, ∃ hp : p.IsPrime, (⟨p, hp⟩ : PrimeSpectrum A) ∈ Module.support A N

/-- A commutative ring `A` is *equidimensional of finite Krull dimension `d`*. -/
def IsEquidimOfDim (A : Type u) [CommRing A] (d : ℕ) : Prop :=
  ringKrullDim A = d ∧ ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = d

/-- Minimal-prime covering forces `Module.annihilator R M ≤ nilradical R`. -/
theorem annihilator_le_nilradical_of_covers (hcov : CoversMinimalPrimes R M) :
    Module.annihilator R M ≤ nilradical R := by
  have hsInf : sInf (minimalPrimes R) = nilradical R := Ideal.sInf_minimalPrimes
  rw [← hsInf, le_sInf_iff]
  intro p hp
  rcases hcov p hp with ⟨_, hmem⟩
  exact Module.annihilator_le_of_mem_support hmem

/-- Every element of `Module.annihilator R M` is nilpotent under `CoversMinimalPrimes R M`. -/
theorem isNilpotent_of_mem_annihilator (hcov : CoversMinimalPrimes R M)
    {x : R} (hx : x ∈ Module.annihilator R M) : IsNilpotent x :=
  mem_nilradical.mp (annihilator_le_nilradical_of_covers hcov hx)

/-- For finite `M`, `Module.annihilator R M ≤ nilradical R` implies full prime support. -/
theorem support_eq_univ_of_annihilator_le [Module.Finite R M]
    (hann : Module.annihilator R M ≤ nilradical R) : Module.support R M = Set.univ := by
  rw [Module.support_eq_zeroLocus]
  ext p
  simp only [Set.mem_univ, iff_true, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  exact hann.trans (nilradical_le_prime p.asIdeal)

/-- For finite `M`, `CoversMinimalPrimes R M` is equivalent to `Ann_R(M) ≤ nilradical R`. -/
theorem coversMinimalPrimes_iff_annihilator [Module.Finite R M] :
    CoversMinimalPrimes R M ↔ Module.annihilator R M ≤ nilradical R := by
  refine ⟨annihilator_le_nilradical_of_covers, fun hann p hp ↦ ⟨hp.1.1, ?_⟩⟩
  rw [support_eq_univ_of_annihilator_le hann]
  exact Set.mem_univ _

/-- Nested ideals `p ≤ q` with `p` prime and equal finite quotient Krull dimension `d` coincide. -/
theorem prime_eq_of_le_of_quotient_dim_eq {p q : Ideal R} [p.IsPrime]
    {d : ℕ} (hle : p ≤ q) (hp : ringKrullDim (R ⧸ p) = d) (hq : ringKrullDim (R ⧸ q) = d) :
    p = q := by
  by_contra hne
  have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_of_ne hle hne)
  rw [hp, hq] at hstep
  have hnat : d + 1 ≤ d := by exact_mod_cast hstep
  omega

/-- Every prime `q` with `ringKrullDim (R ⧸ q) = d` in `IsEquidimOfDim R d` is minimal. -/
theorem mem_minimalPrimes_of_isEquidim {d : ℕ} (heq : IsEquidimOfDim R d)
    {q : Ideal R} [q.IsPrime] (hq : ringKrullDim (R ⧸ q) = d) : q ∈ minimalPrimes R := by
  obtain ⟨p, hpmin, hpq⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ q)
  have hpP : p.IsPrime := hpmin.1.1
  have hpeq : p = q := @prime_eq_of_le_of_quotient_dim_eq R _ p q hpP d hpq (heq.2 p hpmin) hq
  rwa [← hpeq]

/-- Equidimensional component-union criterion for `CoversMinimalPrimes R M`. -/
theorem coversMinimalPrimes_of_equidim_comp {d : ℕ} (heq : IsEquidimOfDim R d)
    (hcomp : ∀ p ∈ minimalPrimes R, ∃ q : PrimeSpectrum R,
      p ≤ q.asIdeal ∧ ringKrullDim (R ⧸ q.asIdeal) = d ∧ q ∈ Module.support R M) :
    CoversMinimalPrimes R M := by
  intro p hp
  obtain ⟨q, hpq, hqdim, hqsupp⟩ := hcomp p hp
  have hpP : p.IsPrime := hp.1.1
  have hpeq : p = q.asIdeal :=
    @prime_eq_of_le_of_quotient_dim_eq R _ p q.asIdeal hpP d hpq (heq.2 p hp) hqdim
  have hspec : (⟨p, hpP⟩ : PrimeSpectrum R) = q := PrimeSpectrum.ext hpeq
  exact ⟨hpP, hspec.symm ▸ hqsupp⟩

/-- Over a domain `R` of finite Krull dimension `d`, `supportDim R M = d` forces `Ann_R(M) = ⊥`. -/
theorem annihilator_eq_bot_of_domain_dim_eq [IsDomain R] [Module.Finite R M] {d : ℕ}
    (hR : ringKrullDim R = d) (hM : Module.supportDim R M = d) :
    Module.annihilator R M = ⊥ := by
  by_contra hne
  have hstep :=
    TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_of_ne bot_le (Ne.symm hne))
  have hbot : ringKrullDim (R ⧸ (⊥ : Ideal R)) = ringKrullDim R :=
    RingEquiv.ringKrullDim (RingEquiv.quotientBot R)
  rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator R M, hM, hbot, hR] at hstep
  have hnat : d + 1 ≤ d := by exact_mod_cast hstep
  omega

end EquidimSupport

/-! ### 4. Framed Diamond Patch Algebras and Auslander–Buchsbaum Depth -/

/-- Algebraic framing and diamond-variable structure `(S, R, M)` with `q` diamond generators
and `S`-free framing of rank `r`. -/
structure DiamondPatchAlgebra (q r : ℕ) (S R M : Type u)
    [CommRing S] [CommRing R] [AddCommGroup M] [Module S M] [Module R M] where
  /-- The diamond ring homomorphism `σ : S →+* R`. -/
  diamondHom : S →+* R
  /-- The `q` diamond augmentation generators `y₁, …, y_q ∈ S`. -/
  augSeq : Fin q → S
  /-- The `S`-linear framing map `(Fin r → S) →ₗ[S] M`. -/
  basisMap : (Fin r → S) →ₗ[S] M
  /-- The `S`-linear coordinate map `M →ₗ[S] (Fin r → S)`. -/
  coordMap : M →ₗ[S] (Fin r → S)

section DiamondPatch
variable {q r : ℕ} {S R M : Type u}
  [CommRing S] [CommRing R] [AddCommGroup M] [Module S M] [Module R M]

/-- Extensionality for `DiamondPatchAlgebra`. -/
@[scoped ext]
theorem diamondPatchAlgebra_ext {P₁ P₂ : DiamondPatchAlgebra q r S R M}
    (h₁ : P₁.diamondHom = P₂.diamondHom) (h₂ : P₁.augSeq = P₂.augSeq)
    (h₃ : P₁.basisMap = P₂.basisMap) (h₄ : P₁.coordMap = P₂.coordMap) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

/-- The diamond augmentation ideal `𝔞 = (y₁, …, y_q) ⊆ S` of a `DiamondPatchAlgebra`. -/
def augIdeal (P : DiamondPatchAlgebra q r S R M) : Ideal S := Ideal.span (Set.range P.augSeq)

/-- Every generator `P.augSeq i` belongs to `augIdeal P`. -/
@[scoped simp]
theorem mem_augIdeal_augSeq (P : DiamondPatchAlgebra q r S R M) (i : Fin q) :
    P.augSeq i ∈ augIdeal P := Ideal.subset_span ⟨i, rfl⟩

/-- The pushed-forward diamond augmentation ideal `𝔞 R ⊆ R` along `P.diamondHom`. -/
def pushedAugIdeal (P : DiamondPatchAlgebra q r S R M) : Ideal R :=
  (augIdeal P).map P.diamondHom

/-- Images of diamond generators under `P.diamondHom` belong to `pushedAugIdeal P`. -/
@[scoped simp]
theorem mem_pushedAugIdeal_diamondHom (P : DiamondPatchAlgebra q r S R M) (i : Fin q) :
    P.diamondHom (P.augSeq i) ∈ pushedAugIdeal P :=
  Ideal.mem_map_of_mem P.diamondHom (mem_augIdeal_augSeq P i)

/-- Positive-rank `S`-free framing and compatible `(S, R)` scalar actions on `M`. -/
def IsFramedDiamondPatch (P : DiamondPatchAlgebra q r S R M) : Prop := 1 ≤ r ∧
    Function.LeftInverse P.coordMap P.basisMap ∧
    Function.RightInverse P.coordMap P.basisMap ∧
    ∀ (s : S) (m : M), P.diamondHom s • m = s • m

/-- Canonical `S`-linear equivalence `(Fin r → S) ≃ₗ[S] M` induced by `IsFramedDiamondPatch`. -/
def patchFreeEquiv (P : DiamondPatchAlgebra q r S R M) (hP : IsFramedDiamondPatch P) :
    (Fin r → S) ≃ₗ[S] M :=
  LinearEquiv.ofLinearMap P.basisMap P.coordMap (LinearMap.ext hP.2.2.1) (LinearMap.ext hP.2.1)

/-- Forward evaluation of `patchFreeEquiv` agrees with `P.basisMap`. -/
@[scoped simp]
theorem patchFreeEquiv_apply (P : DiamondPatchAlgebra q r S R M) (hP : IsFramedDiamondPatch P)
    (v : Fin r → S) : patchFreeEquiv P hP v = P.basisMap v := rfl

/-- Inverse evaluation of `patchFreeEquiv` agrees with `P.coordMap`. -/
@[scoped simp]
theorem patchFreeEquiv_symm_apply (P : DiamondPatchAlgebra q r S R M)
    (hP : IsFramedDiamondPatch P) (m : M) : (patchFreeEquiv P hP).symm m = P.coordMap m := rfl

/-- Over nontrivial `S`, a framed diamond patch module `M` is nontrivial, free, and finite. -/
theorem nontrivial_and_free_of_framed [Nontrivial S]
    {P : DiamondPatchAlgebra q r S R M} (hP : IsFramedDiamondPatch P) :
    Nontrivial M ∧ Module.Free S M ∧ Module.Finite S M := by
  have : Nonempty (Fin r) := ⟨⟨0, hP.1⟩⟩
  let e := patchFreeEquiv P hP
  exact ⟨e.injective.nontrivial, Module.Free.of_equiv e, Module.Finite.equiv e⟩

private theorem forall₂_diamondHom_smul {P : DiamondPatchAlgebra q r S R M}
    (hP : IsFramedDiamondPatch P) (rs : List S) :
    List.Forall₂
      (fun (s : S) (t : R) ↦ ∀ x : M, (AddEquiv.refl M) (s • x) = t • (AddEquiv.refl M) x)
      rs (rs.map P.diamondHom) := by
  induction rs with
  | nil => exact List.Forall₂.nil
  | cons a tail ih => exact List.Forall₂.cons (fun x ↦ (hP.2.2.2 a x).symm) ih

/-- Weakly `M`-regular sequences in `S` map under `P.diamondHom` to weakly `M`-regular
sequences in `R`. -/
theorem isWeaklyRegular_map_diamondHom {P : DiamondPatchAlgebra q r S R M}
    (hP : IsFramedDiamondPatch P) {rs : List S} (hrs : IsWeaklyRegular M rs) :
    IsWeaklyRegular M (rs.map P.diamondHom) :=
  (AddEquiv.isWeaklyRegular_congr (e := AddEquiv.refl M) (forall₂_diamondHom_smul hP rs)).mp hrs

/-- Over a local ring `S`, `M` has projective dimension `0` and depth equal to `depth S`. -/
theorem depth_over_base_eq_ring_depth [IsLocalRing S]
    {P : DiamondPatchAlgebra q r S R M} (hP : IsFramedDiamondPatch P) :
    IsLocalRing.depth (ModuleCat.of S M) = IsLocalRing.depth (ModuleCat.of S S) ∧
      CategoryTheory.projectiveDimension (ModuleCat.of S M) = 0 := by
  obtain ⟨hnt, hfree, hfin⟩ := nontrivial_and_free_of_framed hP
  have hdepth : IsLocalRing.depth (ModuleCat.of S M) = IsLocalRing.depth (ModuleCat.of S S) :=
    @IsLocalRing.depth_eq_depth_self_of_free S _ _ _ M _ _ hfree hfin hnt
  have : Module.Free S M := hfree
  have hprojCat : CategoryTheory.Projective (ModuleCat.of S M) :=
    (IsProjective.iff_projective M).mp Module.Projective.of_free
  have hnotZero : ¬ CategoryTheory.Limits.IsZero (ModuleCat.of S M) :=
    fun hz ↦ @not_subsingleton M hnt (ModuleCat.subsingleton_of_isZero hz)
  exact ⟨hdepth, (CategoryTheory.projectiveDimension_eq_zero_iff _).mpr ⟨hprojCat, hnotZero⟩⟩

/-- Along a local homomorphism `P.diamondHom : S →+* R` of Noetherian local rings,
`depth_S(S) ≤ depth_R(M)`. -/
theorem depth_patched_ge_base_depth [IsLocalRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    {P : DiamondPatchAlgebra q r S R M} (hP : IsFramedDiamondPatch P)
    (hloc : IsLocalHom P.diamondHom) :
    IsLocalRing.depth (ModuleCat.of S S) ≤ IsLocalRing.depth (ModuleCat.of R M) := by
  obtain ⟨hnt, _, hfinS⟩ := nontrivial_and_free_of_framed hP
  have hdepthS := (depth_over_base_eq_ring_depth hP).1
  have hneTop : IsLocalRing.depth (ModuleCat.of S M) ≠ ⊤ := fun htop ↦
    @not_subsingleton M hnt ((@IsLocalRing.depth_eq_top_iff S _ _ _ _
      (ModuleCat.of S M) hfinS).mp htop)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hneTop
  rw [← hdepthS, ← hd]
  obtain ⟨rs, hlen, hmemS, hregS⟩ := @IsLocalRing.exists_isWeaklyRegular_of_le_depth S _ _ _ _
    (ModuleCat.of S M) hfinS d (le_of_eq hd)
  have hmemR : ∀ t ∈ rs.map P.diamondHom, t ∈ maximalIdeal R := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    have hsMax : s ∈ maximalIdeal S := hmemS s hs
    rw [mem_maximalIdeal] at hsMax ⊢
    exact fun hu ↦ hsMax (hloc.map_nonunit s hu)
  rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular (ModuleCat.of R M)]
  refine le_sSup ⟨rs.map P.diamondHom, isWeaklyRegular_map_diamondHom hP hregS, hmemR, ?_⟩
  rw [List.length_map, hlen]

/-- **Diamond Depth Sandwich**: when `depth S = d` and `ringKrullDim R = d`, both `depth_R(M)`
and `Module.supportDim R M` equal `d`. -/
theorem patched_depth_and_supportDim_eq {d : ℕ} [IsLocalRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    {P : DiamondPatchAlgebra q r S R M} (hP : IsFramedDiamondPatch P)
    (hloc : IsLocalHom P.diamondHom) (hdepthS : IsLocalRing.depth (ModuleCat.of S S) = d)
    (hdimR : ringKrullDim R = d) :
    IsLocalRing.depth (ModuleCat.of R M) = d ∧ Module.supportDim R M = d := by
  obtain ⟨hnt, _, _⟩ := nontrivial_and_free_of_framed hP
  have hlow : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R M) :=
    hdepthS ▸ depth_patched_ge_base_depth hP hloc
  have hmid : (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ Module.supportDim R M :=
    @IsLocalRing.depth_le_supportDim R _ _ _ M _ _ _ _ hnt
  have hhigh0 : Module.supportDim R M ≤ ringKrullDim R := Module.supportDim_le_ringKrullDim R M
  have hhigh : Module.supportDim R M ≤ ((d : ℕ∞) : WithBot ℕ∞) := by rwa [hdimR] at hhigh0
  have hlow_wb : ((d : ℕ∞) : WithBot ℕ∞) ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr hlow
  have hsupp_eq : Module.supportDim R M = d := le_antisymm hhigh (hlow_wb.trans hmid)
  have hdepth_wb : (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ((d : ℕ∞) : WithBot ℕ∞) :=
    le_antisymm (by rwa [hsupp_eq] at hmid) hlow_wb
  exact ⟨WithBot.coe_inj.mp hdepth_wb, hsupp_eq⟩

/-- **Auslander–Buchsbaum Patched Freeness**: under finite projective dimension over `R`,
`depth S = depth R = ringKrullDim R = d` forces `projectiveDimension M = 0` and `Free R M`. -/
theorem projectiveDim_zero_and_free_patched {d : ℕ} [IsLocalRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    {P : DiamondPatchAlgebra q r S R M} (hP : IsFramedDiamondPatch P)
    (hloc : IsLocalHom P.diamondHom) (hdepthS : IsLocalRing.depth (ModuleCat.of S S) = d)
    (hdepthR : IsLocalRing.depth (ModuleCat.of R R) = d) (hdimR : ringKrullDim R = d)
    (hpdFin : CategoryTheory.projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    CategoryTheory.projectiveDimension (ModuleCat.of R M) = 0 ∧ Module.Free R M := by
  obtain ⟨hnt, _, _⟩ := nontrivial_and_free_of_framed hP
  have hdepthM := (patched_depth_and_supportDim_eq hP hloc hdepthS hdimR).1
  have hab := @ModuleCat.projectiveDimension_add_depth_eq_depth R _ _ _ _
    (ModuleCat.of R M) inferInstance hnt hpdFin
  rw [hdepthM, hdepthR] at hab
  have hbot : CategoryTheory.projectiveDimension (ModuleCat.of R M) ≠ ⊥ := by
    rw [ne_eq, CategoryTheory.projectiveDimension_eq_bot_iff]
    exact fun hz ↦ @not_subsingleton M hnt (ModuleCat.subsingleton_of_isZero hz)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hetop : e ≠ ⊤ := fun ht ↦ hpdFin (he ▸ ht ▸ rfl)
  obtain ⟨p, rfl⟩ := ENat.ne_top_iff_exists.mp hetop
  rw [← he] at hab
  have hp_add : p + d = d := by exact_mod_cast hab
  have hp0 : p = 0 := by omega
  have hpd0 : CategoryTheory.projectiveDimension (ModuleCat.of R M) = 0 := he ▸ hp0 ▸ rfl
  have hprojCat : CategoryTheory.Projective (ModuleCat.of R M) :=
    ((CategoryTheory.projectiveDimension_eq_zero_iff (ModuleCat.of R M)).mp hpd0).1
  have : Module.Projective R M := (IsProjective.iff_projective M).mpr hprojCat
  exact ⟨hpd0, Module.free_of_flat_of_isLocalRing⟩

/-- Over a domain patched ring `R` of dimension `d = depth S`, `Module.annihilator R M = ⊥`. -/
theorem annihilator_patched_eq_bot_of_domain {d : ℕ} [IsLocalRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Module.Finite R M]
    {P : DiamondPatchAlgebra q r S R M} (hP : IsFramedDiamondPatch P)
    (hloc : IsLocalHom P.diamondHom)
    (hdepthS : IsLocalRing.depth (ModuleCat.of S S) = d) (hdimR : ringKrullDim R = d) :
    Module.annihilator R M = ⊥ := annihilator_eq_bot_of_domain_dim_eq hdimR
    (patched_depth_and_supportDim_eq hP hloc hdepthS hdimR).2

end DiamondPatch

/-! ### 5. Augmentation Specialization and Patched $R_{\mathrm{red}} \simeq \mathbb{T}$ Descent -/

/-- Support-quotient radical law: when `Ann_R(M) ≤ nilradical R`, `Ann_R(M ⧸ I M) ≤ √I`. -/
theorem annihilator_quotSMul_le_radical {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R)
    (hann : Module.annihilator R M ≤ nilradical R) :
    Module.annihilator R (M ⧸ (I • ⊤ : Submodule R M)) ≤ I.radical := by
  have hsuppQ :
      Module.support R (M ⧸ (I • ⊤ : Submodule R M)) = PrimeSpectrum.zeroLocus (I : Set R) := by
    rw [Module.support_quotient, support_eq_univ_of_annihilator_le hann, Set.univ_inter]
  rw [Module.support_eq_zeroLocus] at hsuppQ
  exact (PrimeSpectrum.zeroLocus_eq_iff.mp hsuppQ) ▸ Ideal.le_radical

/-- Specialization homomorphism structure connecting `(S, R, M)` to `(R₀, T₀, M₀)`. -/
structure PatchedSpecializationHom (q r : ℕ) (S R M R₀ T₀ M₀ : Type u)
    [CommRing S] [CommRing R] [AddCommGroup M] [Module S M] [Module R M]
    [CommRing R₀] [CommRing T₀] [AddCommGroup M₀] [Module R₀ M₀] [Module T₀ M₀] where
  /-- Underlying patched diamond algebra `(S, R, M)`. -/
  patch : DiamondPatchAlgebra q r S R M
  /-- Surjective deformation specialization `R →+* R₀`. -/
  ringSpec : R →+* R₀
  /-- Coinvariant specialization `M →+ M₀`. -/
  modSpec : M →+ M₀
  /-- Galois-to-Hecke ring homomorphism `R₀ →+* T₀`. -/
  heckeQuot : R₀ →+* T₀

section SpecializationDescent
variable {q r : ℕ} {S R M R₀ T₀ M₀ : Type u}
  [CommRing S] [CommRing R] [AddCommGroup M] [Module S M] [Module R M]
  [CommRing R₀] [CommRing T₀] [AddCommGroup M₀] [Module R₀ M₀] [Module T₀ M₀]

/-- Extensionality for `PatchedSpecializationHom`. -/
@[scoped ext]
theorem patchedSpecializationHom_ext {Φ₁ Φ₂ : PatchedSpecializationHom q r S R M R₀ T₀ M₀}
    (h₁ : Φ₁.patch = Φ₂.patch) (h₂ : Φ₁.ringSpec = Φ₂.ringSpec)
    (h₃ : Φ₁.modSpec = Φ₂.modSpec) (h₄ : Φ₁.heckeQuot = Φ₂.heckeQuot) : Φ₁ = Φ₂ := by
  cases Φ₁
  cases Φ₂
  congr

/-- Augmentation-coinvariant specialization law on `Φ`. -/
def IsAugmentationSpec (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀) : Prop :=
  Function.Surjective Φ.ringSpec ∧
    pushedAugIdeal Φ.patch ≤ RingHom.ker Φ.ringSpec ∧
    Function.Surjective Φ.modSpec ∧
    ∀ m : M, Φ.modSpec m = 0 ↔ m ∈ (pushedAugIdeal Φ.patch • ⊤ : Submodule R M)

/-- Equivariant Hecke-factorization law on `Φ`. -/
def IsEquivariantHeckeSpec (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀) : Prop :=
  (∀ (x : R) (m : M), Φ.modSpec (x • m) = Φ.ringSpec x • Φ.modSpec m) ∧
    Function.Surjective Φ.heckeQuot ∧
    ∀ (r₀ : R₀) (m₀ : M₀), r₀ • m₀ = Φ.heckeQuot r₀ • m₀

/-- Canonical additive coinvariant isomorphism `M ⧸ (𝔞 R • ⊤) ≃+ M₀`. -/
noncomputable def coinvariantAddEquiv (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀)
    (hAug : IsAugmentationSpec Φ) :
    (M ⧸ (pushedAugIdeal Φ.patch • ⊤ : Submodule R M)) ≃+ M₀ := by
  let N : Submodule R M := (pushedAugIdeal Φ.patch • ⊤ : Submodule R M)
  have hle : N.toAddSubgroup ≤ Φ.modSpec.ker := fun m hm ↦ (hAug.2.2.2 m).mpr hm
  refine AddEquiv.ofBijective (QuotientAddGroup.lift N.toAddSubgroup Φ.modSpec hle) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨ma, rfl⟩ := Submodule.Quotient.mk_surjective N a
    obtain ⟨mb, rfl⟩ := Submodule.Quotient.mk_surjective N b
    change Φ.modSpec ma = Φ.modSpec mb at hab
    rw [Submodule.Quotient.eq]
    exact (hAug.2.2.2 (ma - mb)).mp (by rw [map_sub, hab, sub_self])
  · intro m₀
    obtain ⟨m, rfl⟩ := hAug.2.2.1 m₀
    exact ⟨Submodule.Quotient.mk m, rfl⟩

/-- Evaluation of `coinvariantAddEquiv` on quotient classes. -/
@[scoped simp]
theorem coinvariantAddEquiv_mk (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀)
    (hAug : IsAugmentationSpec Φ) (m : M) :
    coinvariantAddEquiv Φ hAug (Submodule.Quotient.mk m) = Φ.modSpec m := rfl

/-- Canonical quotient ring homomorphism `(R ⧸ pushedAugIdeal Φ.patch) →+* R₀`. -/
noncomputable def quotientAugRingHom (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀)
    (hAug : IsAugmentationSpec Φ) : (R ⧸ pushedAugIdeal Φ.patch) →+* R₀ :=
  Ideal.Quotient.lift (pushedAugIdeal Φ.patch) Φ.ringSpec hAug.2.1

/-- Evaluation of `quotientAugRingHom` on quotient classes. -/
@[scoped simp]
theorem quotientAugRingHom_mk (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀)
    (hAug : IsAugmentationSpec Φ) (x : R) :
    quotientAugRingHom Φ hAug (Ideal.Quotient.mk (pushedAugIdeal Φ.patch) x) = Φ.ringSpec x :=
  rfl

/-- Elements of `R` annihilating `M₀` upon specialization lie in the radical of
`pushedAugIdeal Φ.patch`. -/
theorem mem_radical_pushedAug_of_ann_base [Module.Finite R M]
    {Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀} (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) {x : R}
    (hx : Φ.ringSpec x ∈ Module.annihilator R₀ M₀) : x ∈ (pushedAugIdeal Φ.patch).radical := by
  have hxQ : x ∈ Module.annihilator R (M ⧸ (pushedAugIdeal Φ.patch • ⊤ : Submodule R M)) := by
    rw [Module.mem_annihilator]
    intro qm
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ qm
    change Submodule.Quotient.mk (x • m) = (0 : M ⧸ (pushedAugIdeal Φ.patch • ⊤ : Submodule R M))
    rw [Submodule.Quotient.mk_eq_zero, ← hAug.2.2.2 (x • m), hEqv.1 x m]
    exact Module.mem_annihilator.mp hx (Φ.modSpec m)
  exact annihilator_quotSMul_le_radical (pushedAugIdeal Φ.patch)
    (annihilator_le_nilradical_of_covers hcov) hxQ

/-- The map `quotientAugRingHom Φ hAug : R ⧸ 𝔞 R →+* R₀` is a nilpotent-kernel surjection. -/
theorem hasNilpotentKer_quotientAugRingHom [Module.Finite R M]
    {Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀} (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) :
    HasNilpotentKer (quotientAugRingHom Φ hAug) := by
  refine ⟨fun r₀ ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hAug.1 r₀
    exact ⟨Ideal.Quotient.mk (pushedAugIdeal Φ.patch) x, rfl⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, quotientAugRingHom_mk] at hz
    have hzero_ann : Φ.ringSpec x ∈ Module.annihilator R₀ M₀ := hz.symm ▸ zero_mem _
    rcases mem_radical_pushedAug_of_ann_base hcov hAug hEqv hzero_ann with ⟨n, hxn⟩
    exact mem_nilradical.mpr ⟨n, by rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem]⟩

/-- Specialization descent of faithfulness: `Module.annihilator R₀ M₀ ≤ nilradical R₀`. -/
theorem annihilator_base_le_nilradical [Module.Finite R M]
    {Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀} (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) :
    Module.annihilator R₀ M₀ ≤ nilradical R₀ := by
  intro r₀ hr₀
  obtain ⟨x, rfl⟩ := hAug.1 r₀
  rcases mem_radical_pushedAug_of_ann_base hcov hAug hEqv hr₀ with ⟨n, hxn⟩
  exact mem_nilradical.mpr ⟨n, (map_pow Φ.ringSpec x n).symm.trans (hAug.2.1 hxn)⟩

/-- **Patched Nilpotent Galois-to-Hecke Kernel Theorem** (CHT 2008, Thm. 3.5.1, and Thorne
2012, Thm. 6.8): `Φ.heckeQuot : R₀ →+* T₀` is a nilpotent-kernel surjection. -/
theorem hasNilpotentKer_heckeQuot [Module.Finite R M]
    {Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀} (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) :
    HasNilpotentKer Φ.heckeQuot := by
  refine ⟨hEqv.2.1, le_trans (fun r₀ hr₀ ↦ ?_) (annihilator_base_le_nilradical hcov hAug hEqv)⟩
  rw [Module.mem_annihilator]
  intro m₀
  rw [hEqv.2.2 r₀ m₀, RingHom.mem_ker.mp hr₀, zero_smul]

/-- **Patched Reduced Deformation–Hecke Isomorphism**
`(R₀ ⧸ nilradical R₀) ≃+* (T₀ ⧸ nilradical T₀)` from specialization. -/
noncomputable def baseReducedHeckeEquiv [Module.Finite R M]
    (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀) (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) :
    (R₀ ⧸ nilradical R₀) ≃+* (T₀ ⧸ nilradical T₀) :=
  reducedQuotientEquiv Φ.heckeQuot (hasNilpotentKer_heckeQuot hcov hAug hEqv)

/-- Evaluation of `baseReducedHeckeEquiv` on residue classes modulo `nilradical R₀`. -/
@[scoped simp]
theorem baseReducedHeckeEquiv_mk [Module.Finite R M]
    (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀) (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) (r₀ : R₀) :
    baseReducedHeckeEquiv Φ hcov hAug hEqv (Ideal.Quotient.mk (nilradical R₀) r₀) =
      Ideal.Quotient.mk (nilradical T₀) (Φ.heckeQuot r₀) := rfl

/-- **Patched $R_{\mathrm{red}} \simeq \mathbb{T}$ Isomorphism** when `T₀` is reduced. -/
noncomputable def baseReducedTargetEquiv [Module.Finite R M] [IsReduced T₀]
    (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀) (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) :
    (R₀ ⧸ nilradical R₀) ≃+* T₀ :=
  reducedTargetEquiv Φ.heckeQuot (hasNilpotentKer_heckeQuot hcov hAug hEqv)

/-- Evaluation of `baseReducedTargetEquiv` on residue classes modulo `nilradical R₀`. -/
@[scoped simp]
theorem baseReducedTargetEquiv_mk [Module.Finite R M] [IsReduced T₀]
    (Φ : PatchedSpecializationHom q r S R M R₀ T₀ M₀) (hcov : CoversMinimalPrimes R M)
    (hAug : IsAugmentationSpec Φ) (hEqv : IsEquivariantHeckeSpec Φ) (r₀ : R₀) :
    baseReducedTargetEquiv Φ hcov hAug hEqv (Ideal.Quotient.mk (nilradical R₀) r₀) =
      Φ.heckeQuot r₀ := rfl

end SpecializationDescent

/-! ### 6. Taylor–Wiles Auxiliary Prime Compatibility and Samuel Multiplicity Additivity -/

/-- Commutative square of deformation and Hecke transition maps from `Q_N` to base level. -/
structure AuxiliaryPrimeStepHom (R_N T_N R₀ T₀ : Type u)
    [CommRing R_N] [CommRing T_N] [CommRing R₀] [CommRing T₀] where
  /-- Auxiliary-level Galois-to-Hecke homomorphism `R_N →+* T_N`. -/
  levelHecke : R_N →+* T_N
  /-- Base-level Galois-to-Hecke homomorphism `R₀ →+* T₀`. -/
  baseHecke : R₀ →+* T₀
  /-- Auxiliary-to-base deformation specialization `R_N →+* R₀`. -/
  deformProj : R_N →+* R₀
  /-- Auxiliary-to-base Hecke specialization `T_N →+* T₀`. -/
  heckeProj : T_N →+* T₀

section AuxiliaryStepAndSamuel
variable {R_N T_N R₀ T₀ : Type u} [CommRing R_N] [CommRing T_N] [CommRing R₀] [CommRing T₀]

/-- Extensionality for `AuxiliaryPrimeStepHom`. -/
@[scoped ext]
theorem auxiliaryPrimeStepHom_ext {Ψ₁ Ψ₂ : AuxiliaryPrimeStepHom R_N T_N R₀ T₀}
    (h₁ : Ψ₁.levelHecke = Ψ₂.levelHecke) (h₂ : Ψ₁.baseHecke = Ψ₂.baseHecke)
    (h₃ : Ψ₁.deformProj = Ψ₂.deformProj) (h₄ : Ψ₁.heckeProj = Ψ₂.heckeProj) : Ψ₁ = Ψ₂ := by
  cases Ψ₁
  cases Ψ₂
  congr

/-- Commutativity and vertical surjectivity of a Taylor–Wiles auxiliary transition step. -/
def IsCompatibleAuxStep (Ψ : AuxiliaryPrimeStepHom R_N T_N R₀ T₀) : Prop :=
  Ψ.heckeProj.comp Ψ.levelHecke = Ψ.baseHecke.comp Ψ.deformProj ∧
    Function.Surjective Ψ.deformProj ∧
    Function.Surjective Ψ.heckeProj

/-- Descent of `HasNilpotentKer` along a compatible Taylor–Wiles auxiliary prime step. -/
theorem hasNilpotentKer_base_of_auxStep {Ψ : AuxiliaryPrimeStepHom R_N T_N R₀ T₀}
    (hcomp : IsCompatibleAuxStep Ψ) (hlvl : HasNilpotentKer Ψ.levelHecke)
    (hkerProj : RingHom.ker Ψ.heckeProj ≤
      (RingHom.ker Ψ.deformProj).map Ψ.levelHecke ⊔ nilradical T_N) :
    HasNilpotentKer Ψ.baseHecke := by
  refine ⟨fun t₀ ↦ ?_, fun r₀ hr₀ ↦ ?_⟩
  · obtain ⟨tN, rfl⟩ := hcomp.2.2 t₀
    obtain ⟨rN, rfl⟩ := hlvl.1 tN
    exact ⟨Ψ.deformProj rN, (RingHom.congr_fun hcomp.1 rN).symm⟩
  · obtain ⟨rN, rfl⟩ := hcomp.2.1 r₀
    have hcomm : Ψ.heckeProj (Ψ.levelHecke rN) = Ψ.baseHecke (Ψ.deformProj rN) :=
      RingHom.congr_fun hcomp.1 rN
    have hmemKer : Ψ.levelHecke rN ∈ RingHom.ker Ψ.heckeProj :=
      RingHom.mem_ker.mpr (hcomm.trans (RingHom.mem_ker.mp hr₀))
    have hmapNil : nilradical T_N = (nilradical R_N).map Ψ.levelHecke :=
      (nilradical_map_eq_of_nilpotentKer hlvl).symm
    have hinComap : rN ∈ Ideal.comap Ψ.levelHecke
        ((RingHom.ker Ψ.deformProj ⊔ nilradical R_N).map Ψ.levelHecke) := by
      change Ψ.levelHecke rN ∈ (RingHom.ker Ψ.deformProj ⊔ nilradical R_N).map Ψ.levelHecke
      rw [Ideal.map_sup, ← hmapNil]
      exact hkerProj hmemKer
    rw [Ideal.comap_map_of_surjective Ψ.levelHecke hlvl.1] at hinComap
    have hkerLe : Ideal.comap Ψ.levelHecke ⊥ ≤ RingHom.ker Ψ.deformProj ⊔ nilradical R_N :=
      hlvl.2.trans le_sup_right
    rw [sup_eq_left.mpr hkerLe] at hinComap
    rcases Submodule.mem_sup.mp hinComap with ⟨k, hk, n, hn, rfl⟩
    rw [map_add, RingHom.mem_ker.mp hk, zero_add, mem_nilradical]
    rcases mem_nilradical.mp hn with ⟨m, hm⟩
    exact ⟨m, by rw [← map_pow, hm, map_zero]⟩

end AuxiliaryStepAndSamuel

/-- Exact additivity of `Module.length` on binary product modules `M₁ × M₂`. -/
theorem module_length_prod {R : Type u} [CommRing R]
    (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    Module.length R (M₁ × M₂) = Module.length R M₁ + Module.length R M₂ :=
  Module.length_eq_add_of_exact (LinearMap.inl R M₁ M₂) (LinearMap.snd R M₁ M₂)
    LinearMap.inl_injective LinearMap.snd_surjective
    (fun x ↦ ⟨fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨_, h⟩ ↦ congr_arg Prod.snd h.symm⟩)

/-- Associativity-formula component Samuel multiplicity sum `∑ i : Fin m, len i * mult i`. -/
def componentSamuelMult (m : ℕ) (len mult : Fin m → ℕ) : ℕ := ∑ i : Fin m, len i * mult i

/-- Additivity of `componentSamuelMult` in the localized Artinian length weights. -/
@[scoped simp]
theorem componentSamuelMult_add_left (m : ℕ) (len₁ len₂ mult : Fin m → ℕ) :
    componentSamuelMult m (fun i ↦ len₁ i + len₂ i) mult =
      componentSamuelMult m len₁ mult + componentSamuelMult m len₂ mult := by
  unfold componentSamuelMult
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.add_mul (len₁ i) (len₂ i) (mult i)

/-- Lower bound `m ≤ componentSamuelMult m len mult` when `1 ≤ len i` and `1 ≤ mult i`. -/
theorem componentSamuelMult_ge_card_of_pos {m : ℕ} {len mult : Fin m → ℕ}
    (hlen : ∀ i, 1 ≤ len i) (hmult : ∀ i, 1 ≤ mult i) : m ≤ componentSamuelMult m len mult := by
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, len i * mult i := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (hlen i) (hmult i)

/-- Rational free-rank-normalized Samuel multiplicity `(componentSamuelMult m len mult : ℚ) / r`. -/
def ratNormalizedMult (r m : ℕ) (len mult : Fin m → ℕ) : ℚ :=
  (componentSamuelMult m len mult : ℚ) / (r : ℚ)

/-- Normalizing `componentSamuelMult m len mult = r * e₀` by `1 ≤ r` recovers `(e₀ : ℚ)`. -/
theorem ratNormalizedMult_eq_of_free_rank {r m e₀ : ℕ} (hr : 1 ≤ r)
    (len mult : Fin m → ℕ) (htot : componentSamuelMult m len mult = r * e₀) :
    ratNormalizedMult r m len mult = (e₀ : ℚ) := by
  unfold ratNormalizedMult
  have hrne : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rw [htot, Nat.cast_mul, mul_div_cancel_left₀ (e₀ : ℚ) hrne]

/-! ### 7. Closed Concrete Ground Realizations -/

private theorem vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Ground Realization 1: dual-number deformation projection `DualNumber ℚ →+* ℚ`. -/
def dualToRatHom : DualNumber ℚ →+* ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

/-- Closed ground witness that `dualToRatHom` is a nilpotent-kernel surjection. -/
theorem hasNilpotentKer_dualToRat : HasNilpotentKer dualToRatHom := by
  refine ⟨fun q ↦ ⟨TrivSqZeroExt.inl q, rfl⟩, fun x hx ↦ ?_⟩
  change x.fst = 0 at hx
  rw [mem_nilradical, TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst, hx]
  exact IsNilpotent.zero

/-- Ground verification of `dualToRatHom` and its reduced isomorphism onto `ℚ`. -/
theorem dualToRatHom_ground_eval : dualToRatHom (TrivSqZeroExt.inl 5 + DualNumber.eps) = 5 ∧
      (DualNumber.eps : DualNumber ℚ) ≠ 0 ∧
      reducedTargetEquiv dualToRatHom hasNilpotentKer_dualToRat
        (Ideal.Quotient.mk (nilradical (DualNumber ℚ))
          (TrivSqZeroExt.inl 5 + DualNumber.eps)) = 5 := by
  have hev : dualToRatHom (TrivSqZeroExt.inl 5 + DualNumber.eps) = 5 := by
    change (TrivSqZeroExt.inl (5 : ℚ) + DualNumber.eps).fst = 5
    simp
  exact ⟨hev, DualNumber.eps_ne_zero, hev⟩

/-- Closed ground witness that `DualNumber ℚ` is equidimensional of Krull dimension `0`. -/
theorem isEquidimOfDim_dualRat : IsEquidimOfDim (DualNumber ℚ) 0 := by
  have hdim0 : ringKrullDim (DualNumber ℚ) = ((0 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_nilpotentKer hasNilpotentKer_dualToRat]
    simp [ringKrullDim_eq_zero_of_field]
  refine ⟨hdim0, fun p hp ↦ ?_⟩
  have hpP : p.IsPrime := hp.1.1
  have hker_le : RingHom.ker dualToRatHom ≤ p :=
    hasNilpotentKer_dualToRat.2.trans (nilradical_le_prime p)
  have hmapP : (Ideal.map dualToRatHom p).IsPrime :=
    Ideal.map_isPrime_of_surjective hasNilpotentKer_dualToRat.1 hker_le
  have hmap_bot : Ideal.map dualToRatHom p = ⊥ :=
    (Ideal.eq_bot_or_top (Ideal.map dualToRatHom p)).resolve_right hmapP.ne_top
  have hp_eq : p = RingHom.ker dualToRatHom := by
    have hcomap := Ideal.comap_map_of_surjective dualToRatHom hasNilpotentKer_dualToRat.1 p
    have hker_le' : Ideal.comap dualToRatHom ⊥ ≤ p := hker_le
    rw [hmap_bot, sup_eq_left.mpr hker_le'] at hcomap
    exact hcomap.symm
  let e : (DualNumber ℚ ⧸ p) ≃+* ℚ := (Ideal.quotEquivOfEq hp_eq).trans
      (RingHom.quotientKerEquivOfSurjective hasNilpotentKer_dualToRat.1)
  rw [RingEquiv.ringKrullDim e]
  simp [ringKrullDim_eq_zero_of_field]

/-- Ground Realization 2: modular nilpotent-kernel surjection `ZMod 4 →+* ZMod 2`. -/
def zmodFourToTwoHom : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- Closed ground witness that `zmodFourToTwoHom : ZMod 4 →+* ZMod 2` has nilpotent kernel. -/
theorem hasNilpotentKer_zmodFourToTwo : HasNilpotentKer zmodFourToTwoHom := by
  refine ⟨fun y ↦ ⟨y.val, by simp [zmodFourToTwoHom]⟩, fun x hx ↦ mem_nilradical.mpr ⟨2, ?_⟩⟩
  exact (by decide : ∀ z : ZMod 4, zmodFourToTwoHom z = 0 → z ^ 2 = 0) x hx

/-- Ground verification of `zmodFourToTwoHom` on `2 : ZMod 4` and its reduced quotient map. -/
theorem zmodFourToTwoHom_ground_eval : zmodFourToTwoHom 2 = 0 ∧
      (2 : ZMod 4) ≠ 0 ∧
      reducedQuotientEquiv zmodFourToTwoHom hasNilpotentKer_zmodFourToTwo
        (Ideal.Quotient.mk (nilradical (ZMod 4)) 3) =
          Ideal.Quotient.mk (nilradical (ZMod 2)) 1 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [reducedQuotientEquiv_mk]
  exact congr_arg (Ideal.Quotient.mk _) (by decide : zmodFourToTwoHom 3 = 1)

/-- Ground Realization 3: `Polynomial ℚ` is equidimensional of positive Krull dimension `1`. -/
theorem isEquidimOfDim_polyRat : IsEquidimOfDim (Polynomial ℚ) 1 := by
  have hdim1 : ringKrullDim (Polynomial ℚ) = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℚ]
    rfl
  refine ⟨hdim1, fun p hp ↦ ?_⟩
  rw [IsDomain.minimalPrimes_eq_singleton_bot (Polynomial ℚ), Set.mem_singleton_iff] at hp
  rw [hp, RingEquiv.ringKrullDim (RingEquiv.quotientBot (Polynomial ℚ))]
  exact hdim1

/-- Closed ground witness that `Polynomial ℚ` covers its own minimal primes as a module. -/
theorem coversMinimalPrimes_polyRat : CoversMinimalPrimes (Polynomial ℚ) (Polynomial ℚ) := by
  rw [coversMinimalPrimes_iff_annihilator]
  intro x hx
  have h0 : x = 0 := by simpa using Module.mem_annihilator.mp hx 1
  simp [h0]

/-- Ground Realization 4: the two-component product ring `ℚ × ℚ` covers its minimal primes. -/
theorem coversMinimalPrimes_prodRat : CoversMinimalPrimes (ℚ × ℚ) (ℚ × ℚ) := by
  rw [coversMinimalPrimes_iff_annihilator]
  intro x hx
  have h0 : x = 0 := by simpa using Module.mem_annihilator.mp hx 1
  simp [h0]

private theorem isMaximal_of_isPrime_prodRat (p : Ideal (ℚ × ℚ)) [p.IsPrime] : p.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨Ideal.IsPrime.one_notMem ‹_›, fun J x hpJ hxnot hxJ ↦ ?_⟩
  have hzero : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 := Prod.ext (by norm_num) (by norm_num)
  have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) ∈ p := hzero.symm ▸ zero_mem p
  have h1 : (1 : ℚ × ℚ) = ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), (1 : ℚ)) :=
    Prod.ext (by norm_num) (by norm_num)
  rcases Ideal.IsPrime.mem_or_mem ‹_› hmul with h10 | h01
  · have hx2 : x.2 ≠ 0 := fun hx2_zero ↦ hxnot (by
      have hxe : x = (x.1, 0) * ((1 : ℚ), (0 : ℚ)) := Prod.ext (by simp) (by simp [hx2_zero])
      exact hxe ▸ Ideal.mul_mem_left p _ h10)
    have hid : ((0 : ℚ), (1 : ℚ)) = ((0 : ℚ), x.2⁻¹) * x :=
      Prod.ext (by simp) (inv_mul_cancel₀ hx2).symm
    exact h1 ▸ add_mem (hpJ h10) (hid ▸ Ideal.mul_mem_left J _ hxJ)
  · have hx1 : x.1 ≠ 0 := fun hx1_zero ↦ hxnot (by
      have hxe : x = (0, x.2) * ((0 : ℚ), (1 : ℚ)) := Prod.ext (by simp [hx1_zero]) (by simp)
      exact hxe ▸ Ideal.mul_mem_left p _ h01)
    have hid : ((1 : ℚ), (0 : ℚ)) = (x.1⁻¹, (0 : ℚ)) * x :=
      Prod.ext (inv_mul_cancel₀ hx1).symm (by simp)
    exact h1 ▸ add_mem (hid ▸ Ideal.mul_mem_left J _ hxJ) (hpJ h01)

/-- Closed ground witness that `ℚ × ℚ` is equidimensional of Krull dimension `0`. -/
theorem isEquidimOfDim_prodRat : IsEquidimOfDim (ℚ × ℚ) 0 := by
  have hdim0 : ringKrullDim (ℚ × ℚ) = ((0 : ℕ) : WithBot ℕ∞) := by
    refine le_antisymm (iSup_le fun l ↦ ?_) ringKrullDim_nonneg_of_nontrivial
    have hlen0 : l.length = 0 := by
      by_contra hne
      have hpos : 0 < l.length := Nat.pos_of_ne_zero hne
      let p₀ : PrimeSpectrum (ℚ × ℚ) := l ⟨0, Nat.zero_lt_succ l.length⟩
      let p₁ : PrimeSpectrum (ℚ × ℚ) := l ⟨1, Nat.succ_lt_succ hpos⟩
      have hlt : p₀.asIdeal < p₁.asIdeal := l.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      exact hlt.ne ((isMaximal_of_isPrime_prodRat p₀.asIdeal).eq_of_le p₁.isPrime.ne_top hlt.le)
    simp [hlen0]
  refine ⟨hdim0, fun p hp ↦ ?_⟩
  have hpMax : p.IsMaximal := @isMaximal_of_isPrime_prodRat p hp.1.1
  let instF : Field ((ℚ × ℚ) ⧸ p) := @Ideal.Quotient.field _ _ p hpMax
  exact (@ringKrullDim_eq_zero_of_field ((ℚ × ℚ) ⧸ p) instF).trans rfl

/-- Ground Realization 5: rank-`2` framed `DiamondPatchAlgebra` over `Polynomial ℚ` with
patched ring `DualNumber (Polynomial ℚ)`. -/
noncomputable def rankTwoPolyPatch :
    DiamondPatchAlgebra 2 2 (Polynomial ℚ) (DualNumber (Polynomial ℚ))
      (DualNumber (Polynomial ℚ)) where
  diamondHom := TrivSqZeroExt.inlHom (Polynomial ℚ) (Polynomial ℚ)
  augSeq := ![Polynomial.X, Polynomial.X ^ 2 + Polynomial.X]
  basisMap :=
    { toFun := fun v ↦ TrivSqZeroExt.inl (v 0) + TrivSqZeroExt.inr (v 1)
      map_add' := fun _ _ ↦ TrivSqZeroExt.ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ TrivSqZeroExt.ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul]) }
  coordMap :=
    { toFun := fun z ↦ ![z.fst, z.snd]
      map_add' := fun _ _ ↦ by
        ext i
        fin_cases i
        · simp
        · simp
      map_smul' := fun _ _ ↦ by
        ext i
        fin_cases i
        · simp [smul_eq_mul]
        · simp [smul_eq_mul] }

/-- Closed ground witness that `rankTwoPolyPatch` satisfies `IsFramedDiamondPatch`. -/
theorem isFramedDiamondPatch_rankTwo : IsFramedDiamondPatch rankTwoPolyPatch :=
  ⟨by decide,
    fun _ ↦ vec2_ext (by simp [rankTwoPolyPatch]) (by simp [rankTwoPolyPatch]),
    fun _ ↦ TrivSqZeroExt.ext (by simp [rankTwoPolyPatch]) (by simp [rankTwoPolyPatch]),
    fun _ _ ↦ TrivSqZeroExt.ext
      (by simp [rankTwoPolyPatch, smul_eq_mul]) (by simp [rankTwoPolyPatch, smul_eq_mul])⟩

/-- Ground verification exercising all four fields of `rankTwoPolyPatch`. -/
theorem rankTwoPolyPatch_ground_fields :
    rankTwoPolyPatch.diamondHom Polynomial.X = TrivSqZeroExt.inl Polynomial.X ∧
      rankTwoPolyPatch.augSeq 0 = Polynomial.X ∧
      rankTwoPolyPatch.augSeq 1 = Polynomial.X ^ 2 + Polynomial.X ∧
      patchFreeEquiv rankTwoPolyPatch isFramedDiamondPatch_rankTwo ![1, Polynomial.X] =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr Polynomial.X :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Rank-`2` polynomial specialization onto the reduced base Hecke field `ℚ`. -/
noncomputable def polyReducedSpecGround :
    PatchedSpecializationHom 2 2 (Polynomial ℚ) (Polynomial ℚ)
      (Polynomial ℚ × Polynomial ℚ) ℚ ℚ (ℚ × ℚ) where
  patch :=
    { diamondHom := RingHom.id (Polynomial ℚ)
      augSeq := ![Polynomial.X, Polynomial.X ^ 2 + Polynomial.X]
      basisMap := { toFun := fun v ↦ (v 0, v 1), map_add' := fun _ _ ↦ rfl,
                    map_smul' := fun _ _ ↦ rfl }
      coordMap :=
        { toFun := fun p ↦ ![p.1, p.2]
          map_add' := fun _ _ ↦ by
            ext i
            fin_cases i
            · rfl
            · rfl
          map_smul' := fun _ _ ↦ by
            ext i
            fin_cases i
            · rfl
            · rfl } }
  ringSpec := Polynomial.evalRingHom 0
  modSpec :=
    { toFun := fun p ↦ (p.1.eval 0, p.2.eval 0)
      map_zero' := Prod.ext (by simp) (by simp)
      map_add' := fun _ _ ↦ Prod.ext (by simp [Polynomial.eval_add])
        (by simp [Polynomial.eval_add]) }
  heckeQuot := RingHom.id ℚ

/-- Closed ground witness of `IsAugmentationSpec polyReducedSpecGround`. -/
theorem isAugmentationSpec_polyReduced : IsAugmentationSpec polyReducedSpecGround := by
  have hpushed : pushedAugIdeal polyReducedSpecGround.patch = Ideal.span {Polynomial.X} := by
    unfold pushedAugIdeal augIdeal
    change Ideal.map (RingHom.id (Polynomial ℚ))
      (Ideal.span (Set.range polyReducedSpecGround.patch.augSeq)) = Ideal.span {Polynomial.X}
    rw [Ideal.map_id]
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro p ⟨i, rfl⟩
      fin_cases i
      · exact Ideal.subset_span (Set.mem_singleton Polynomial.X)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨Polynomial.X + 1, ?_⟩
        change Polynomial.X ^ 2 + Polynomial.X = Polynomial.X * (Polynomial.X + 1)
        ring
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨0, rfl⟩
  refine ⟨fun q ↦ ⟨Polynomial.C q, by simp [polyReducedSpecGround]⟩, ?_,
    fun q ↦ ⟨(Polynomial.C q.1, Polynomial.C q.2), Prod.ext (by simp [polyReducedSpecGround])
      (by simp [polyReducedSpecGround])⟩, fun p ↦ ?_⟩
  · rw [hpushed, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [polyReducedSpecGround]
  · rw [hpushed]
    refine ⟨fun hp0 ↦ ?_, fun hp_mem ↦ Submodule.smul_induction_on hp_mem ?_ ?_⟩
    · obtain ⟨g₁, hg₁⟩ := Polynomial.dvd_iff_isRoot.mpr (congr_arg Prod.fst hp0)
      obtain ⟨g₂, hg₂⟩ := Polynomial.dvd_iff_isRoot.mpr (congr_arg Prod.snd hp0)
      simp only [map_zero, sub_zero] at hg₁ hg₂
      have hpeq : p = (Polynomial.X : Polynomial ℚ) • (g₁, g₂) :=
        Prod.ext (by simp [smul_eq_mul, ← hg₁]) (by simp [smul_eq_mul, ← hg₂])
      exact hpeq ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
    · intro r hr n _
      rcases Ideal.mem_span_singleton.mp hr with ⟨w, rfl⟩
      exact Prod.ext (by simp [polyReducedSpecGround, Polynomial.eval_mul])
        (by simp [polyReducedSpecGround, Polynomial.eval_mul])
    · intro u v hu hv
      change polyReducedSpecGround.modSpec (u + v) = 0
      rw [map_add, hu, hv, add_zero]

/-- Closed ground witness of `IsEquivariantHeckeSpec polyReducedSpecGround`. -/
theorem isEquivariantHeckeSpec_polyReduced : IsEquivariantHeckeSpec polyReducedSpecGround :=
  ⟨fun _ _ ↦ Prod.ext (by simp [polyReducedSpecGround, Polynomial.eval_mul])
    (by simp [polyReducedSpecGround, Polynomial.eval_mul]),
    Function.surjective_id, fun _ _ ↦ rfl⟩

/-- Closed ground witness that `Polynomial ℚ × Polynomial ℚ` covers minimal primes of
`Polynomial ℚ`. -/
theorem coversMinimalPrimes_polyProd :
    CoversMinimalPrimes (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) := by
  rw [coversMinimalPrimes_iff_annihilator]
  intro x hx
  have h0 : x = 0 := by simpa using congr_arg Prod.fst (Module.mem_annihilator.mp hx (1, 0))
  simp [h0]

/-- Ground verification exercising all fields of `polyReducedSpecGround`,
`baseReducedHeckeEquiv`, and `baseReducedTargetEquiv`. -/
theorem polyReducedSpec_descent_eval : HasNilpotentKer polyReducedSpecGround.heckeQuot ∧
      polyReducedSpecGround.ringSpec (Polynomial.X + 7) = 7 ∧
      baseReducedHeckeEquiv polyReducedSpecGround coversMinimalPrimes_polyProd
        isAugmentationSpec_polyReduced isEquivariantHeckeSpec_polyReduced
        (Ideal.Quotient.mk (nilradical ℚ) 7) = Ideal.Quotient.mk (nilradical ℚ) 7 ∧
      baseReducedTargetEquiv polyReducedSpecGround coversMinimalPrimes_polyProd
        isAugmentationSpec_polyReduced isEquivariantHeckeSpec_polyReduced
        (Ideal.Quotient.mk (nilradical ℚ) 11) = 11 := by
  refine ⟨hasNilpotentKer_heckeQuot coversMinimalPrimes_polyProd
    isAugmentationSpec_polyReduced isEquivariantHeckeSpec_polyReduced, ?_, rfl, rfl⟩
  change Polynomial.eval 0 (Polynomial.X + 7 : Polynomial ℚ) = 7
  simp

/-- Evaluation at `X = 0` as a ring homomorphism `DualNumber (Polynomial ℚ) →+* DualNumber ℚ`. -/
noncomputable def evalZeroDualHom : DualNumber (Polynomial ℚ) →+* DualNumber ℚ where
  toFun z := TrivSqZeroExt.inl (z.fst.eval 0) + TrivSqZeroExt.inr (z.snd.eval 0)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' _ _ := TrivSqZeroExt.ext (by simp [Polynomial.eval_mul])
    (by simp [Polynomial.eval_add, Polynomial.eval_mul])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' _ _ := TrivSqZeroExt.ext (by simp [Polynomial.eval_add]) (by simp [Polynomial.eval_add])

/-- Ground Realization 6: concrete Taylor–Wiles auxiliary transition square
`AuxiliaryPrimeStepHom` from `(DualNumber (Polynomial ℚ), Polynomial ℚ)` to `(DualNumber ℚ, ℚ)`. -/
noncomputable def auxPrimeStepGround :
    AuxiliaryPrimeStepHom (DualNumber (Polynomial ℚ)) (Polynomial ℚ) (DualNumber ℚ) ℚ where
  levelHecke := (TrivSqZeroExt.fstHom (Polynomial ℚ) (Polynomial ℚ) (Polynomial ℚ)).toRingHom
  baseHecke := dualToRatHom
  deformProj := evalZeroDualHom
  heckeProj := Polynomial.evalRingHom 0

/-- Closed ground witness of `IsCompatibleAuxStep auxPrimeStepGround`. -/
theorem isCompatibleAuxStep_ground : IsCompatibleAuxStep auxPrimeStepGround := by
  refine ⟨RingHom.ext fun z ↦ by simp [auxPrimeStepGround, evalZeroDualHom, dualToRatHom], ?_,
    fun q ↦ ⟨Polynomial.C q, by simp [auxPrimeStepGround]⟩⟩
  intro z₀
  refine ⟨TrivSqZeroExt.inl (Polynomial.C z₀.fst) + TrivSqZeroExt.inr (Polynomial.C z₀.snd), ?_⟩
  exact TrivSqZeroExt.ext (by simp [auxPrimeStepGround, evalZeroDualHom])
    (by simp [auxPrimeStepGround, evalZeroDualHom])

/-- Ground verification of `auxPrimeStepGround`, `evalZeroDualHom`, `componentSamuelMult`,
and `ratNormalizedMult`. -/
theorem auxStep_and_samuel_ground_eval : evalZeroDualHom (TrivSqZeroExt.inl Polynomial.X) = 0 ∧
      auxPrimeStepGround.heckeProj (auxPrimeStepGround.levelHecke (TrivSqZeroExt.inl 9)) = 9 ∧
      componentSamuelMult 2 ![2, 4] ![1, 1] = 6 ∧
      ratNormalizedMult 2 2 ![2, 4] ![1, 1] = 3 := by
  have hmult : componentSamuelMult 2 ![2, 4] ![1, 1] = 6 := by
    simp [componentSamuelMult, Fin.sum_univ_two]
  refine ⟨TrivSqZeroExt.ext (by simp [evalZeroDualHom]) (by simp [evalZeroDualHom]), ?_, hmult,
    ratNormalizedMult_eq_of_free_rank (e₀ := 3) (by decide) ![2, 4] ![1, 1] hmult⟩
  change Polynomial.eval 0 (9 : Polynomial ℚ) = 9
  simp

/-! ### 8. Concrete Sharpness Counterexamples -/

/-- Embedded-prime counterexample ideal `(X₀ X₁, X₁²)` in `ℚ[X₀, X₁]`. -/
noncomputable def embPrimeIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}

/-- Sharpness Counterexample 1 (Embedded Prime When $\mathrm{depth} < \dim$): in
`R = ℚ[X₀, X₁] ⧸ (X₀ X₁, X₁²)`, `y = X₁` is a nonzero nilpotent killed by `x = X₀`, yet `x`
is non-nilpotent in the kernel of `R →+* R ⧸ (x)`. -/
theorem sharpness_embedded_prime_non_nilpotent :
    let x : MvPolynomial (Fin 2) ℚ ⧸ embPrimeIdeal :=
      Ideal.Quotient.mk embPrimeIdeal (MvPolynomial.X 0)
    let y : MvPolynomial (Fin 2) ℚ ⧸ embPrimeIdeal :=
      Ideal.Quotient.mk embPrimeIdeal (MvPolynomial.X 1)
    x * y = 0 ∧ y ^ 2 = 0 ∧ y ≠ 0 ∧ ¬ IsNilpotent x := by
  intro x y
  have hxy : x * y = 0 := by
    change Ideal.Quotient.mk embPrimeIdeal (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy2 : y ^ 2 = 0 := by
    change Ideal.Quotient.mk embPrimeIdeal (MvPolynomial.X 1 ^ 2) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy_ne : y ≠ 0 := by
    intro hy0
    let toDual : MvPolynomial (Fin 2) ℚ →+* DualNumber ℚ :=
      MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) ![0, DualNumber.eps]
    have hkerD : embPrimeIdeal ≤ RingHom.ker toDual := Ideal.span_le.mpr
      (Set.insert_subset_iff.mpr
        ⟨by simp [toDual], Set.singleton_subset_iff.mpr (by simp [toDual])⟩)
    let liftD := Ideal.Quotient.lift embPrimeIdeal toDual hkerD
    have hyeps : liftD y = DualNumber.eps := by
      change toDual (MvPolynomial.X 1) = DualNumber.eps
      simp [toDual]
    rw [hy0, map_zero] at hyeps
    exact DualNumber.eps_ne_zero hyeps.symm
  have hx_not_nil : ¬ IsNilpotent x := by
    rintro ⟨n, hxn⟩
    let toPoly : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
    have hkerP : embPrimeIdeal ≤ RingHom.ker toPoly := Ideal.span_le.mpr
      (Set.insert_subset_iff.mpr
        ⟨by simp [toPoly], Set.singleton_subset_iff.mpr (by simp [toPoly])⟩)
    let liftP := Ideal.Quotient.lift embPrimeIdeal toPoly hkerP
    have hxX : liftP x = Polynomial.X := by
      change toPoly (MvPolynomial.X 0) = Polynomial.X
      simp [toPoly]
    have hpow : (Polynomial.X : Polynomial ℚ) ^ n = 0 := by rw [← hxX, ← map_pow, hxn, map_zero]
    exact pow_ne_zero n Polynomial.X_ne_zero hpow
  exact ⟨hxy, hy2, hy_ne, hx_not_nil⟩

/-- Sharpness Counterexample 2 (Non-Equidimensional Reducible Ring): `Polynomial ℚ × ℚ`
fails `IsEquidimOfDim _ 1`, and projection onto `Polynomial ℚ` has non-nilpotent kernel
idempotent `(0, 1)`. -/
theorem sharpness_non_equidim_missed_component : ¬ IsEquidimOfDim (Polynomial ℚ × ℚ) 1 ∧
      ¬ HasNilpotentKer (RingHom.fst (Polynomial ℚ) ℚ) ∧
      ((0 : Polynomial ℚ), (1 : ℚ)) ∈ RingHom.ker (RingHom.fst (Polynomial ℚ) ℚ) ∧
      ¬ IsNilpotent ((0 : Polynomial ℚ), (1 : ℚ)) := by
  let p : Ideal (Polynomial ℚ × ℚ) := Ideal.prod ⊤ ⊥
  have hp_eq : p = RingHom.ker (RingHom.snd (Polynomial ℚ) ℚ) := by
    ext z
    simp [p, Ideal.mem_prod]
  have hp_min : p ∈ minimalPrimes (Polynomial ℚ × ℚ) := by
    have hpP : p.IsPrime := hp_eq ▸ RingHom.ker_isPrime (RingHom.snd (Polynomial ℚ) ℚ)
    refine ⟨⟨hpP, bot_le⟩, fun q hq hqp z hz ↦ ?_⟩
    have h0 : ((1 : Polynomial ℚ), (0 : ℚ)) * ((0 : Polynomial ℚ), (1 : ℚ)) = 0 :=
      Prod.ext (mul_zero 1) (zero_mul 1)
    rcases Ideal.IsPrime.mem_or_mem hq.1 (h0.symm ▸ zero_mem q) with h10 | h01
    · have hz2 : z.2 = 0 := by rwa [hp_eq, RingHom.mem_ker] at hz
      have hzeq : z = (z.1, (1 : ℚ)) * ((1 : Polynomial ℚ), (0 : ℚ)) :=
        Prod.ext (mul_one z.1).symm (hz2.trans (mul_zero 1).symm)
      exact hzeq ▸ Ideal.mul_mem_left q _ h10
    · exfalso
      have h01_p : ((0 : Polynomial ℚ), (1 : ℚ)) ∈ p := hqp h01
      rw [hp_eq, RingHom.mem_ker] at h01_p
      exact one_ne_zero h01_p
  have hnot_eqdim : ¬ IsEquidimOfDim (Polynomial ℚ × ℚ) 1 := fun heq ↦ by
    have hqdim := heq.2 p hp_min
    let e : ((Polynomial ℚ × ℚ) ⧸ p) ≃+* ℚ := (Ideal.quotEquivOfEq hp_eq).trans
        (RingHom.quotientKerEquivOfSurjective Prod.snd_surjective)
    rw [RingEquiv.ringKrullDim e, ringKrullDim_eq_zero_of_field ℚ] at hqdim
    have h01 : (0 : ℕ) = 1 := by exact_mod_cast hqdim
    omega
  have hmem_ker :
      ((0 : Polynomial ℚ), (1 : ℚ)) ∈ RingHom.ker (RingHom.fst (Polynomial ℚ) ℚ) := rfl
  have hsnd_pow : ∀ k : ℕ, (((0 : Polynomial ℚ), (1 : ℚ)) ^ k).2 = 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      exact (congr_arg (· * 1) ih).trans (mul_one 1)
  have hnot_nil : ¬ IsNilpotent ((0 : Polynomial ℚ), (1 : ℚ)) := fun ⟨n, hn⟩ ↦
    one_ne_zero ((hsnd_pow n).symm.trans (congr_arg Prod.snd hn))
  exact ⟨hnot_eqdim, fun hnk ↦ hnot_nil (mem_nilradical.mp (hnk.2 hmem_ker)), hmem_ker, hnot_nil⟩

/-- Modular nilpotent-kernel surjection `ZMod 8 →+* ZMod 4` onto a non-reduced target. -/
def zmodEightToFourHom : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)

/-- Closed ground witness that `zmodEightToFourHom` has nilpotent kernel. -/
theorem hasNilpotentKer_zmodEightToFour : HasNilpotentKer zmodEightToFourHom := by
  refine ⟨fun y ↦ ⟨y.val, by simp [zmodEightToFourHom]⟩, fun x hx ↦ mem_nilradical.mpr ⟨2, ?_⟩⟩
  exact (by decide : ∀ z : ZMod 8, zmodEightToFourHom z = 0 → z ^ 2 = 0) x hx

/-- Sharpness Counterexample 3 (Non-Reduced Hecke Target): `ZMod 8 →+* ZMod 4` has nilpotent
kernel, yet `(ZMod 8)_{\mathrm{red}} \not\simeq+* ZMod 4` because `ZMod 4` is not reduced. -/
theorem sharpness_non_reduced_hecke_target : HasNilpotentKer zmodEightToFourHom ∧
      ¬ IsReduced (ZMod 4) ∧
      IsEmpty ((ZMod 8 ⧸ nilradical (ZMod 8)) ≃+* ZMod 4) := by
  have hnot_red : ¬ IsReduced (ZMod 4) := fun hred ↦
    absurd (hred.eq_zero 2 ⟨2, by decide⟩) (by decide)
  refine ⟨hasNilpotentKer_zmodEightToFour, hnot_red, ⟨fun e ↦ hnot_red ⟨fun y hy ↦ ?_⟩⟩⟩
  rcases hy with ⟨n, hyn⟩
  have hsymm_nil : IsNilpotent (e.symm y) := ⟨n, by rw [← map_pow, hyn, map_zero]⟩
  have hsymm_zero : e.symm y = 0 := isNilpotent_iff_eq_zero.mp hsymm_nil
  have hy_zero : e (e.symm y) = 0 := by rw [hsymm_zero, map_zero]
  rwa [RingEquiv.apply_symm_apply] at hy_zero

/-- Shifted augmentation ideal `Ideal.span {X - 1}` in `Polynomial ℚ`. -/
noncomputable def shiftedAugIdeal : Ideal (Polynomial ℚ) :=
  Ideal.span {(Polynomial.X - 1 : Polynomial ℚ)}

/-- Evaluation showing `Polynomial.X - 1` lies in `shiftedAugIdeal`. -/
@[scoped simp]
theorem mem_shiftedAugIdeal_self : Polynomial.X - 1 ∈ shiftedAugIdeal := Ideal.subset_span rfl

/-- Sharpness Counterexample 4 (Non-Flat Torsion Module Collapsing Under Specialization):
`Polynomial ℚ ⧸ Ideal.span {X}` fails `CoversMinimalPrimes` and collapses to `0` modulo
`shiftedAugIdeal`. -/
theorem sharpness_torsion_module_collapses :
    Nontrivial (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) ∧
      ¬ CoversMinimalPrimes (Polynomial ℚ)
          (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) ∧
      Subsingleton ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) ⧸
        (shiftedAugIdeal • ⊤ :
          Submodule (Polynomial ℚ)
            (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}))) := by
  let IX : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ)}
  have hnt : Nontrivial (Polynomial ℚ ⧸ IX) := ⟨⟨Ideal.Quotient.mk IX 1, Ideal.Quotient.mk IX 0,
    fun h10 ↦ by
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h10
      have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h10 (Polynomial.eval_X (x := 0))
      simp at hev⟩⟩
  have hnot_cov : ¬ CoversMinimalPrimes (Polynomial ℚ) (Polynomial ℚ ⧸ IX) := fun hcov ↦ by
    have hx_ann : Polynomial.X ∈ Module.annihilator (Polynomial ℚ) (Polynomial ℚ ⧸ IX) := by
      rw [Module.mem_annihilator]
      intro m
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective m
      change Ideal.Quotient.mk IX (Polynomial.X * p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ p))
    rcases isNilpotent_of_mem_annihilator hcov hx_ann with ⟨n, hxn⟩
    exact pow_ne_zero n Polynomial.X_ne_zero hxn
  have hsub : Subsingleton ((Polynomial ℚ ⧸ IX) ⧸
      (shiftedAugIdeal • ⊤ : Submodule (Polynomial ℚ) (Polynomial ℚ ⧸ IX))) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    intro m _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective m
    have h_unit_act : Ideal.Quotient.mk IX p =
        (Polynomial.X - 1 : Polynomial ℚ) • Ideal.Quotient.mk IX (-p) := by
      change Ideal.Quotient.mk IX p = Ideal.Quotient.mk IX ((Polynomial.X - 1) * (-p))
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨p, by ring⟩)
    exact h_unit_act ▸ Submodule.smul_mem_smul mem_shiftedAugIdeal_self Submodule.mem_top
  exact ⟨hnt, hnot_cov, hsub⟩

end NumberTheory.GaloisDeformation.PatchedCommutAlg3
