module

public import Mathlib.RingTheory.Support

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cosupport and Attached Primes of Modules

Foundational theory of module cosupport and attached primes over commutative rings, dual to
module support and associated primes:

1. **Cosupport** (`Module.cosupport`): Zariski zero locus
   $\mathrm{Cosupp}_R(M) = \mathcal{V}(\mathrm{Ann}_R(M)) \subseteq \mathrm{Spec}(R)$, with
   coincidence with `Module.support` for finitely generated modules (`Module.cosupport_eq_support`),
   cyclic quotients, empty/nonempty criteria, functoriality under injections and surjections,
   exact-sequence bounds (`Module.cosupport_of_exact`, `Module.cosupport_eq_union_of_shortExact`),
   and finite product formulas.
2. **Attached primes** (`Module.IsAttachedPrime`, `Module.attachedPrimes`,
   `Module.attachedPrimeSpectrum`): primes realized as $\mathrm{Ann}_R(M / N)$ for submodules
   $N \le M$, with containment in $\mathrm{Cosupp}_R(M)$, contravariance under surjections,
   linear-equivalence invariance, and quotient formulas for $M / I M$, $M / x M$, and
   $(R / I) \otimes_R M$.

## Main declarations

- `Module.cosupport`, `Module.cosupport_def`, `Module.mem_cosupport_iff`,
  `Module.cosupport_eq_support`, `Module.cosupport_quotient_ideal`,
  `Module.mem_cosupport_quotient_ideal_iff`, `Module.cosupport_eq_empty_iff`,
  `Module.nonempty_cosupport_iff`, `Module.cosupport_subsingleton`,
  `Module.cosupport_subset_zeroLocus_of_le`, `Module.cosupport_subset_of_injective`,
  `Module.cosupport_subset_of_surjective`, `LinearEquiv.cosupport_eq`,
  `Module.cosupport_of_exact`, `Module.cosupport_eq_union_of_shortExact`,
  `Module.cosupport_smul_subset`, `Module.cosupport_quotient_smul_top_subset`,
  `Module.cosupport_prod`, `Module.cosupport_pi`
- `Module.IsAttachedPrime`, `Module.isAttachedPrime_def`, `Module.attachedPrimes`,
  `Module.mem_attachedPrimes_iff`, `Module.attachedPrimeSpectrum`,
  `Module.mem_attachedPrimeSpectrum_iff`, `Module.IsAttachedPrime.isPrime`,
  `Module.instIsPrimeAttachedPrimes`, `Module.attachedPrimes_subset_cosupport`,
  `Module.attachedPrimeSpectrum_subset_cosupport`, `Module.attachedPrimes_surjective_subset`,
  `LinearEquiv.attachedPrimes_eq`, `LinearEquiv.attachedPrimeSpectrum_eq`,
  `Module.attachedPrimes_subsingleton`, `Module.attachedPrimeSpectrum_subsingleton`,
  `Module.attachedPrimes_quotient_ideal_smul_top`,
  `Module.attachedPrimes_quotientSMulTop_singleton`,
  `Module.attachedPrimes_quotient_ideal_tensorProduct`
-/

public section

open scoped Pointwise TensorProduct

section AddCommMonoid

namespace Module

variable (R : Type*) (M : Type*) [CommRing R] [AddCommMonoid M] [Module R M]

/-- The cosupport of an $R$-module $M$ over a commutative ring $R$, defined as the Zariski zero
locus $\mathcal{V}(\mathrm{Ann}_R(M)) \subseteq \mathrm{Spec}(R)$ of its annihilator. -/
def cosupport : Set (PrimeSpectrum R) :=
  PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R)

/-- Definitional unfolding of `Module.cosupport`. -/
theorem cosupport_def :
    cosupport R M = PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) := by
  unfold cosupport; rfl

variable {R M}

/-- A prime ideal $\mathfrak{p} \in \mathrm{Spec}(R)$ belongs to $\mathrm{Cosupp}_R(M)$ if and
only if $\mathrm{Ann}_R(M) \subseteq \mathfrak{p}$. -/
@[simp, grind =]
theorem mem_cosupport_iff {p : PrimeSpectrum R} :
    p ∈ cosupport R M ↔ Module.annihilator R M ≤ p.asIdeal := Iff.rfl

/-- For a cyclic quotient module $R / I$, $\mathrm{Cosupp}_R(R / I) = \mathcal{V}(I)$. -/
theorem cosupport_quotient_ideal (I : Ideal R) :
    cosupport R (R ⧸ I) = PrimeSpectrum.zeroLocus (I : Set R) := by
  rw [cosupport_def, Ideal.annihilator_quotient]

/-- Membership in $\mathrm{Cosupp}_R(R / I)$ is equivalent to $I \subseteq \mathfrak{p}$. -/
theorem mem_cosupport_quotient_ideal_iff (I : Ideal R) {p : PrimeSpectrum R} :
    p ∈ cosupport R (R ⧸ I) ↔ I ≤ p.asIdeal := by
  rw [cosupport_quotient_ideal, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

/-- The cosupport $\mathrm{Cosupp}_R(M)$ is empty if and only if $M$ is a subsingleton. -/
theorem cosupport_eq_empty_iff : cosupport R M = ∅ ↔ Subsingleton M := by
  rw [cosupport_def, PrimeSpectrum.zeroLocus_empty_iff_eq_top, Module.annihilator_eq_top_iff]

/-- The cosupport $\mathrm{Cosupp}_R(M)$ is nonempty if and only if $M$ is nontrivial. -/
theorem nonempty_cosupport_iff : (cosupport R M).Nonempty ↔ Nontrivial M := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, cosupport_eq_empty_iff, not_subsingleton_iff_nontrivial]

/-- Every subsingleton $R$-module has empty cosupport. -/
@[simp]
theorem cosupport_subsingleton [Subsingleton M] : cosupport R M = ∅ :=
  cosupport_eq_empty_iff.mpr inferInstance

/-- If $I \subseteq \mathrm{Ann}_R(M)$, then $\mathrm{Cosupp}_R(M) \subseteq \mathcal{V}(I)$. -/
theorem cosupport_subset_zeroLocus_of_le {I : Ideal R} (hI : I ≤ Module.annihilator R M) :
    cosupport R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) :=
  PrimeSpectrum.zeroLocus_anti_mono_ideal hI

variable {N P : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- An injective $R$-linear map $f : M \to N$ induces $\mathrm{Cosupp}_R(M) \subseteq
\mathrm{Cosupp}_R(N)$. -/
theorem cosupport_subset_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    cosupport R M ⊆ cosupport R N :=
  PrimeSpectrum.zeroLocus_anti_mono_ideal (f.annihilator_le_of_injective hf)

/-- A surjective $R$-linear map $f : M \to N$ induces $\mathrm{Cosupp}_R(N) \subseteq
\mathrm{Cosupp}_R(M)$. -/
theorem cosupport_subset_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    cosupport R N ⊆ cosupport R M :=
  PrimeSpectrum.zeroLocus_anti_mono_ideal (f.annihilator_le_of_surjective hf)

end Module

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Linearly equivalent $R$-modules have equal cosupport. -/
theorem cosupport_eq (e : M ≃ₗ[R] N) : Module.cosupport R M = Module.cosupport R N :=
  (Module.cosupport_subset_of_injective e.toLinearMap e.injective).antisymm
    (Module.cosupport_subset_of_surjective e.toLinearMap e.surjective)

end LinearEquiv

namespace Module

variable {R M N P : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- For any middle-exact sequence $M \xrightarrow{f} N \xrightarrow{g} P$ of $R$-modules,
$\mathrm{Cosupp}_R(N) \subseteq \mathrm{Cosupp}_R(M) \cup \mathrm{Cosupp}_R(P)$. -/
theorem cosupport_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Function.Exact f g) :
    cosupport R N ⊆ cosupport R M ∪ cosupport R P := by
  intro p hp
  by_contra hnot
  rw [Set.mem_union, not_or, mem_cosupport_iff, mem_cosupport_iff] at hnot
  obtain ⟨a, ha, ha_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
  obtain ⟨b, hb, hb_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
  have hab : a * b ∈ Module.annihilator R N := by
    rw [Module.mem_annihilator]
    intro n
    have hgn : b • n ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_smul, Module.mem_annihilator.mp hb (g n)]
    rw [hfg.linearMap_ker_eq] at hgn
    obtain ⟨m, hm⟩ := hgn
    rw [mul_smul, ← hm, ← map_smul, Module.mem_annihilator.mp ha m, map_zero]
  rcases p.isPrime.mem_or_mem (hp hab) with ha_mem | hb_mem
  · exact ha_not ha_mem
  · exact hb_not hb_mem

/-- For a short exact sequence $0 \to M \xrightarrow{f} N \xrightarrow{g} P \to 0$ of $R$-modules,
$\mathrm{Cosupp}_R(N) = \mathrm{Cosupp}_R(M) \cup \mathrm{Cosupp}_R(P)$. -/
theorem cosupport_eq_union_of_shortExact {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    cosupport R N = cosupport R M ∪ cosupport R P :=
  (cosupport_of_exact hfg).antisymm
    (Set.union_subset (cosupport_subset_of_injective f hf)
      (cosupport_subset_of_surjective g hg))

/-- For any $x \in R$, the submodule $x M \le M$ satisfies
$\mathrm{Cosupp}_R(x M) \subseteq \mathrm{Cosupp}_R(M)$. -/
theorem cosupport_smul_subset (x : R) :
    cosupport R ↥(x • (⊤ : Submodule R M)) ⊆ cosupport R M :=
  cosupport_subset_of_injective (x • (⊤ : Submodule R M)).subtype Subtype.val_injective

/-- Cosupport distributes over binary products:
$\mathrm{Cosupp}_R(M \times N) = \mathrm{Cosupp}_R(M) \cup \mathrm{Cosupp}_R(N)$. -/
theorem cosupport_prod : cosupport R (M × N) = cosupport R M ∪ cosupport R N := by
  ext p
  simp only [mem_cosupport_iff, Module.annihilator_prod, p.isPrime.inf_le, Set.mem_union]

/-- Cosupport distributes over finite products:
$\mathrm{Cosupp}_R(\prod_i M_i) = \bigcup_i \mathrm{Cosupp}_R(M_i)$. -/
theorem cosupport_pi {ι : Type*} [Finite ι] (F : ι → Type*)
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)] :
    cosupport R (∀ i, F i) = ⋃ i, cosupport R (F i) := by
  cases isEmpty_or_nonempty ι
  · ext p; simp [cosupport_subsingleton]
  · have := Fintype.ofFinite ι
    ext p
    rw [mem_cosupport_iff, Module.annihilator_pi, ← Finset.inf_univ_eq_iInf, p.isPrime.inf_le']
    simp

end Module

end AddCommMonoid

section AddCommGroup

namespace Module

/-- For a finitely generated module $M$ over a commutative ring $R$,
$\mathrm{Cosupp}_R(M) = \mathrm{Supp}_R(M)$. -/
theorem cosupport_eq_support (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : cosupport R M = support R M :=
  (support_eq_zeroLocus (R := R) (M := M)).symm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any ideal $I \le R$, $\mathrm{Cosupp}_R(M / I M) \subseteq
\mathcal{V}(I) \cap \mathrm{Cosupp}_R(M)$. -/
theorem cosupport_quotient_smul_top_subset (I : Ideal R) :
    cosupport R (M ⧸ (I • (⊤ : Submodule R M))) ⊆
      PrimeSpectrum.zeroLocus (I : Set R) ∩ cosupport R M := by
  refine Set.subset_inter (cosupport_subset_zeroLocus_of_le fun r hr ↦ ?_)
    (cosupport_subset_of_surjective _ (Submodule.mkQ_surjective _))
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

end Module

end AddCommGroup

section AttachedPrimes

namespace Module

variable {R : Type*} [CommRing R]

/-- A prime ideal $\mathfrak{p}$ of $R$ is an *attached prime* of an $R$-module $M$ if
$\mathfrak{p} = \mathrm{Ann}_R(M / N)$ for some submodule $N \le M$. -/
def IsAttachedPrime (p : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  p.IsPrime ∧ ∃ N : Submodule R M, p = Module.annihilator R (M ⧸ N)

/-- Definitional unfolding of `Module.IsAttachedPrime`. -/
theorem isAttachedPrime_def {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] :
    IsAttachedPrime p M ↔ p.IsPrime ∧ ∃ N : Submodule R M, p = Module.annihilator R (M ⧸ N) :=
  Iff.rfl

/-- If `Module.IsAttachedPrime p M`, then `p` is a prime ideal. -/
theorem IsAttachedPrime.isPrime {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hp : IsAttachedPrime p M) : p.IsPrime := hp.1

variable (R) in
/-- The set of attached prime ideals of an $R$-module $M$. -/
def attachedPrimes (M : Type*) [AddCommGroup M] [Module R M] : Set (Ideal R) :=
  {p | IsAttachedPrime p M}

/-- Membership in `Module.attachedPrimes R M` is equivalent to `Module.IsAttachedPrime p M`. -/
@[simp, grind =]
theorem mem_attachedPrimes_iff {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] :
    p ∈ attachedPrimes R M ↔ IsAttachedPrime p M := Iff.rfl

instance instIsPrimeAttachedPrimes {M : Type*} [AddCommGroup M] [Module R M]
    (p : attachedPrimes R M) : p.1.IsPrime :=
  IsAttachedPrime.isPrime (mem_attachedPrimes_iff.mp p.2)

variable (R) in
/-- The prime-spectrum locus of attached primes of an $R$-module $M$. -/
def attachedPrimeSpectrum (M : Type*) [AddCommGroup M] [Module R M] : Set (PrimeSpectrum R) :=
  {p | p.asIdeal ∈ attachedPrimes R M}

/-- Membership in `Module.attachedPrimeSpectrum R M` is equivalent to
`p.asIdeal ∈ Module.attachedPrimes R M`. -/
@[simp, grind =]
theorem mem_attachedPrimeSpectrum_iff {M : Type*} [AddCommGroup M] [Module R M]
    {p : PrimeSpectrum R} :
    p ∈ attachedPrimeSpectrum R M ↔ p.asIdeal ∈ attachedPrimes R M := Iff.rfl

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Every attached prime of $M$ belongs to $\mathrm{Cosupp}_R(M)$. -/
theorem attachedPrimes_subset_cosupport {p : Ideal R} (hp : p ∈ attachedPrimes R M) :
    ∃ hprime : p.IsPrime, ⟨p, hprime⟩ ∈ cosupport R M := by
  rw [mem_attachedPrimes_iff, isAttachedPrime_def] at hp
  obtain ⟨hprime, K, rfl⟩ := hp
  exact ⟨hprime, K.mkQ.annihilator_le_of_surjective (Submodule.mkQ_surjective K)⟩

/-- As subsets of $\mathrm{Spec}(R)$, $\mathrm{Att}_R(M) \subseteq \mathrm{Cosupp}_R(M)$. -/
theorem attachedPrimeSpectrum_subset_cosupport : attachedPrimeSpectrum R M ⊆ cosupport R M := by
  intro p hp
  obtain ⟨_, hmem⟩ := attachedPrimes_subset_cosupport hp
  exact hmem

/-- A surjective $R$-linear map $f : M \to N$ induces
$\mathrm{Att}_R(N) \subseteq \mathrm{Att}_R(M)$. -/
theorem attachedPrimes_surjective_subset (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    attachedPrimes R N ⊆ attachedPrimes R M := by
  intro p hp
  rw [mem_attachedPrimes_iff, isAttachedPrime_def] at hp ⊢
  obtain ⟨hprime, K, rfl⟩ := hp
  have hsurj : Function.Surjective (K.mkQ ∘ₗ f) := (Submodule.mkQ_surjective K).comp hf
  exact ⟨hprime, LinearMap.ker (K.mkQ ∘ₗ f),
    (LinearMap.quotKerEquivOfSurjective (K.mkQ ∘ₗ f) hsurj).annihilator_eq.symm⟩

end Module

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Linearly equivalent $R$-modules have identical attached primes. -/
theorem attachedPrimes_eq (e : M ≃ₗ[R] N) :
    Module.attachedPrimes R M = Module.attachedPrimes R N :=
  (Module.attachedPrimes_surjective_subset e.symm.toLinearMap e.symm.surjective).antisymm
    (Module.attachedPrimes_surjective_subset e.toLinearMap e.surjective)

/-- Linearly equivalent $R$-modules have identical attached prime spectra. -/
theorem attachedPrimeSpectrum_eq (e : M ≃ₗ[R] N) :
    Module.attachedPrimeSpectrum R M = Module.attachedPrimeSpectrum R N := by
  ext p; simp [e.attachedPrimes_eq]

end LinearEquiv

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every subsingleton $R$-module has no attached primes. -/
@[simp]
theorem attachedPrimes_subsingleton [Subsingleton M] : attachedPrimes R M = ∅ := by
  ext p
  simp only [mem_attachedPrimes_iff, isAttachedPrime_def, Set.mem_empty_iff_false, iff_false,
    not_and, not_exists]
  intro hp K heq
  exact hp.ne_top (heq.trans (Module.annihilator_eq_top_iff.mpr inferInstance))

/-- Every subsingleton $R$-module has empty attached prime spectrum. -/
@[simp]
theorem attachedPrimeSpectrum_subsingleton [Subsingleton M] : attachedPrimeSpectrum R M = ∅ := by
  ext p; simp

/-- For any ideal $I \le R$, $\mathrm{Att}_R(M / I M) = \{\mathfrak{p} \in \mathrm{Att}_R(M) \mid
I \subseteq \mathfrak{p}\}$. -/
theorem attachedPrimes_quotient_ideal_smul_top (I : Ideal R) :
    attachedPrimes R (M ⧸ (I • (⊤ : Submodule R M))) =
      {p ∈ attachedPrimes R M | I ≤ p} := by
  ext p
  rw [Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ⟨attachedPrimes_surjective_subset _ (Submodule.mkQ_surjective _) hp, ?_⟩,
    fun ⟨hp, hIp⟩ ↦ ?_⟩
  · obtain ⟨_, hmem⟩ := attachedPrimes_subset_cosupport hp
    exact (cosupport_quotient_smul_top_subset I hmem).1
  · change p ∈ attachedPrimes R (M ⧸ (I • (⊤ : Submodule R M)))
    rw [mem_attachedPrimes_iff, isAttachedPrime_def] at hp ⊢
    obtain ⟨hprime, N, hpN⟩ := hp
    have hle : I • (⊤ : Submodule R M) ≤ N := by
      rw [Submodule.smul_le]
      intro r hr m _
      rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp (hpN ▸ hIp hr) (Submodule.Quotient.mk m)
    exact ⟨hprime, N.map (I • (⊤ : Submodule R M)).mkQ, hpN.trans
      (Submodule.quotientQuotientEquivQuotient (I • (⊤ : Submodule R M)) N hle).symm.annihilator_eq⟩

/-- For any $x \in R$, $\mathrm{Att}_R(M / x M) = \{\mathfrak{p} \in \mathrm{Att}_R(M) \mid
x \in \mathfrak{p}\}$. -/
theorem attachedPrimes_quotientSMulTop_singleton (x : R) :
    attachedPrimes R (M ⧸ (x • (⊤ : Submodule R M))) =
      {p ∈ attachedPrimes R M | x ∈ p} := by
  have hspan : (Ideal.span {x} : Ideal R) • (⊤ : Submodule R M) = x • (⊤ : Submodule R M) :=
    Submodule.ideal_span_singleton_smul x ⊤
  rw [(Submodule.quotEquivOfEq _ _ hspan.symm).attachedPrimes_eq,
    attachedPrimes_quotient_ideal_smul_top]
  simp

/-- For any ideal $I \le R$, $\mathrm{Att}_R((R / I) \otimes_R M) =
\{\mathfrak{p} \in \mathrm{Att}_R(M) \mid I \subseteq \mathfrak{p}\}$. -/
theorem attachedPrimes_quotient_ideal_tensorProduct (I : Ideal R) :
    attachedPrimes R ((R ⧸ I) ⊗[R] M) = {p ∈ attachedPrimes R M | I ≤ p} := by
  rw [LinearEquiv.attachedPrimes_eq (TensorProduct.quotTensorEquivQuotSMul M I),
    attachedPrimes_quotient_ideal_smul_top]

end Module

end AttachedPrimes
