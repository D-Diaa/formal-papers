module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Kummer–Bockstein Exact Sequence and Nakayama Generation on S-Integers

For a number field $F$, a finite set $S$ of non-archimedean places of $F$ containing all primes
dividing a prime $\ell$, and a Borel–Soulé Tate twist weight $i \ge 2$, the Kummer exact sequence
of pro-sheaves $0 \to \mathbb{Z}_\ell(i) \xrightarrow{\times \ell^r} \mathbb{Z}_\ell(i) \to
\mu_{\ell^r}^{\otimes i} \to 0$ on the étale site of $\mathcal{O}_{F,S}$ induces a long exact
sequence relating continuous $\ell$-adic étale cohomology to finite coefficient étale cohomology at
every level $r \ge 1$. Following Jannsen (1988) and Tate (1976), this module develops the
continuous Kummer–Bockstein sequence, its finite order invariants, the top-degree isomorphism under
odd-prime cohomological dimension two, the topological $\ell$-adic Nakayama generation theorem, and
concrete non-scalar ground realizations alongside the dyadic real-archimedean counterexample:

1. **Coinvariant quotients, torsion subgroups, and level transitions**: multiple subgroups
   $\ell^r M$, coinvariant quotients $M / \ell^r M$, torsion subgroups $M[\ell^r]$, and transition
   homomorphisms from $r + 1$ to $r$.
2. **Universal Kummer–Bockstein short exact sequence**: descended mod-$\ell^r$ injections into
   $H^k_{\mathrm{\acute{e}t}}$ and corestricted Bockstein surjections onto
   $H^{k+1}_{\mathrm{cont}}[\ell^r]$ for $k \in \{1, 2\}$, compatible with level transitions.
3. **Finite order multiplicativity and Herbrand quotient equality**: exact cardinality
   factorization $|E| = |Q| \cdot |T|$ on finite short exact sequences, divisibility corollaries,
   and $|M[\ell^r]| = |M / \ell^r M|$ on finite abelian groups.
4. **Odd-prime cohomological dimension two and top-degree Tate–Jannsen isomorphism**: invertibility
   of $2 \in \mathbb{Z}_\ell^\times$ for odd $\ell \ge 3$ forces $2$-torsion $\mathbb{Z}_\ell$
   obstructions to vanish, yielding $H^2_{\mathrm{cont}} / \ell^r \xrightarrow{\sim}
   H^2_{\mathrm{\acute{e}t}}$, degree-zero twisted vanishing for $i \ge 2$, and the degree-one
   torsion-freeness criterion.
5. **Algebraic and topological $\ell$-adic Nakayama finite generation**: coherent mod-$\ell^r$
   lifting, $|M / \ell^r M| \le \ell^{r d}$, Cauchy lifting in $\mathbb{Z}_\ell$ under Hausdorff
   $\ell$-adic separation, and finite $\mathbb{Z}_\ell$-generation of $H^1_{\mathrm{cont}}$ and
   $H^2_{\mathrm{cont}}$.
6. **Non-scalar ground realizations and dyadic sharpness**: non-scalar realizations over
   $\mathbb{Q}$ at $(\ell, i) = (3, 2)$ and $(5, 4)$, plus a dyadic $(\ell, i) = (2, 3)$
   realization with $H^3_{\mathrm{cont}} \cong \mathbb{Z}/2\mathbb{Z}$ breaking top-degree
   surjectivity.
-/

namespace AlgebraicGeometry.EtaleCohomology.ContinuousBocksteinIso

@[expose] public section

open scoped NumberField

/-! ### 1. Coinvariant Quotients, Torsion Subgroups, and Level Transitions -/

/-- Multiplication by the prime power `l ^ r` as an additive endomorphism of `M`. -/
def powMulHom (l r : ℕ) (M : Type*) [AddCommGroup M] : M →+ M where
  toFun y := (l ^ r) • y
  map_zero' := smul_zero (l ^ r)
  map_add' x y := smul_add (l ^ r) x y

@[scoped simp]
theorem powMulHom_apply (l r : ℕ) {M : Type*} [AddCommGroup M] (y : M) :
    powMulHom l r M y = (l ^ r) • y := rfl

/-- The `l ^ r`-multiple subgroup `l ^ r • M = {x : M | ∃ y : M, (l ^ r) • y = x}` of `M`. -/
def powSubgroup (l r : ℕ) (M : Type*) [AddCommGroup M] : AddSubgroup M := (powMulHom l r M).range

@[scoped simp] theorem mem_powSubgroup_iff {l r : ℕ} {M : Type*} [AddCommGroup M] {x : M} :
    x ∈ powSubgroup l r M ↔ ∃ y : M, (l ^ r) • y = x := Iff.rfl

@[scoped simp] theorem pow_smul_mem_powSubgroup (l r : ℕ) {M : Type*} [AddCommGroup M] (y : M) :
    (l ^ r) • y ∈ powSubgroup l r M := ⟨y, rfl⟩

theorem powSubgroup_zero (l : ℕ) (M : Type*) [AddCommGroup M] : powSubgroup l 0 M = ⊤ := by
  ext x
  simp only [mem_powSubgroup_iff, pow_zero, one_smul, AddSubgroup.mem_top, iff_true]
  exact ⟨x, rfl⟩

theorem powSubgroup_antitone {l r s : ℕ} (M : Type*) [AddCommGroup M] (hrs : r ≤ s) :
    powSubgroup l s M ≤ powSubgroup l r M := by
  rintro x ⟨y, hy⟩
  rw [powMulHom_apply] at hy
  subst hy
  refine ⟨(l ^ (s - r)) • y, ?_⟩
  rw [powMulHom_apply, ← mul_smul, ← pow_add, Nat.add_sub_of_le hrs]

/-- The genuine mod-`l ^ r` coinvariant quotient `M / (l ^ r • M)` of an abelian group `M`. -/
def ModPowQuot (l r : ℕ) (M : Type*) [AddCommGroup M] : Type _ := M ⧸ powSubgroup l r M

/-- Additive commutative group structure on the mod-`l ^ r` coinvariant quotient. -/
scoped instance instAddGroupModPow (l r : ℕ) (M : Type*) [AddCommGroup M] :
    AddCommGroup (ModPowQuot l r M) := QuotientAddGroup.Quotient.addCommGroup (powSubgroup l r M)

/-- Canonical quotient projection `M →+ M / (l ^ r • M)` onto the mod-`l ^ r` coinvariants. -/
def mkModPow (l r : ℕ) (M : Type*) [AddCommGroup M] : M →+ ModPowQuot l r M :=
  QuotientAddGroup.mk' (powSubgroup l r M)

theorem mkModPow_surjective (l r : ℕ) (M : Type*) [AddCommGroup M] :
    Function.Surjective (mkModPow l r M) := QuotientAddGroup.mk'_surjective (powSubgroup l r M)

/-- Finiteness of the mod-`l ^ r` coinvariant quotient for any finite abelian group `M`. -/
scoped instance instFiniteModPow (l r : ℕ) (M : Type*) [AddCommGroup M] [Finite M] :
    Finite (ModPowQuot l r M) := Finite.of_surjective (mkModPow l r M) (mkModPow_surjective l r M)

theorem ker_mkModPow (l r : ℕ) (M : Type*) [AddCommGroup M] :
    (mkModPow l r M).ker = powSubgroup l r M := QuotientAddGroup.ker_mk' (powSubgroup l r M)

@[scoped simp] theorem mkModPow_eq_zero_iff {l r : ℕ} {M : Type*} [AddCommGroup M] {x : M} :
    mkModPow l r M x = 0 ↔ x ∈ powSubgroup l r M := by
  rw [← AddMonoidHom.mem_ker, ker_mkModPow]

@[scoped simp] theorem mkModPow_pow_smul (l r : ℕ) {M : Type*} [AddCommGroup M] (y : M) :
    mkModPow l r M ((l ^ r) • y) = 0 :=
  mkModPow_eq_zero_iff.mpr (pow_smul_mem_powSubgroup l r y)

theorem mkModPow_eq_iff_sub_mem {l r : ℕ} {M : Type*} [AddCommGroup M] {x y : M} :
    mkModPow l r M x = mkModPow l r M y ↔ x - y ∈ powSubgroup l r M := by
  rw [← sub_eq_zero, ← map_sub, mkModPow_eq_zero_iff]

/-- Natural level-transition quotient homomorphism `M / l^{r+1} M →+ M / l^r M`. -/
def quotTransMap (l r : ℕ) (M : Type*) [AddCommGroup M] :
    ModPowQuot l (r + 1) M →+ ModPowQuot l r M :=
  QuotientAddGroup.lift (powSubgroup l (r + 1) M) (mkModPow l r M)
    (fun x hx ↦ (mkModPow_eq_zero_iff (x := x)).mpr
      (powSubgroup_antitone M (Nat.le_succ r) hx))

@[scoped simp] theorem quotTransMap_mk (l r : ℕ) {M : Type*} [AddCommGroup M] (x : M) :
    quotTransMap l r M (mkModPow l (r + 1) M x) = mkModPow l r M x := rfl

theorem quotTransMap_surjective (l r : ℕ) (M : Type*) [AddCommGroup M] :
    Function.Surjective (quotTransMap l r M) := by
  intro q
  obtain ⟨x, rfl⟩ := mkModPow_surjective l r M q
  exact ⟨mkModPow l (r + 1) M x, rfl⟩

/-- The genuine `l ^ r`-torsion subgroup `N[l ^ r] = {y : N | (l ^ r) • y = 0}` of `N`. -/
def PowTorsion (l r : ℕ) (N : Type*) [AddCommGroup N] : AddSubgroup N := (powMulHom l r N).ker

@[scoped simp] theorem mem_powTorsion_iff {l r : ℕ} {N : Type*} [AddCommGroup N] {y : N} :
    y ∈ PowTorsion l r N ↔ (l ^ r) • y = 0 := Iff.rfl

theorem powTorsion_zero (l : ℕ) (N : Type*) [AddCommGroup N] : PowTorsion l 0 N = ⊥ := by
  ext y
  simp only [mem_powTorsion_iff, pow_zero, one_smul, AddSubgroup.mem_bot]

theorem powTorsion_mono {l r s : ℕ} (N : Type*) [AddCommGroup N] (hrs : r ≤ s) :
    PowTorsion l r N ≤ PowTorsion l s N := by
  intro y hy
  rw [mem_powTorsion_iff] at hy ⊢
  have hsplit : l ^ s = l ^ (s - r) * l ^ r := by rw [← pow_add, Nat.sub_add_cancel hrs]
  rw [hsplit, mul_smul, hy, smul_zero]

theorem subsingleton_powTorsion (l r : ℕ) (N : Type*) [AddCommGroup N] [Subsingleton N] :
    Subsingleton (PowTorsion l r N) := inferInstance

/-- Level-transition homomorphism `N[l^{r+1}] →+ N[l^r]` given by multiplication by `l`. -/
def torsionMulMap (l r : ℕ) (N : Type*) [AddCommGroup N] :
    PowTorsion l (r + 1) N →+ PowTorsion l r N where
  toFun y := ⟨l • (y : N), by
    rw [mem_powTorsion_iff, ← mul_smul, ← pow_succ]
    exact y.2⟩
  map_zero' := Subtype.ext (smul_zero l)
  map_add' x y := Subtype.ext (smul_add l (x : N) (y : N))

@[scoped simp]
theorem coe_torsionMulMap (l r : ℕ) {N : Type*} [AddCommGroup N] (y : PowTorsion l (r + 1) N) :
    ((torsionMulMap l r N y : PowTorsion l r N) : N) = l • (y : N) := rfl

private theorem padic_pow_smul_eq (l r : ℕ) [Fact (Nat.Prime l)] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] (y : M) :
    ((l : ℤ_[l]) ^ r) • y = (l ^ r) • y := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem mem_powSubgroup_padic_iff {l r : ℕ} [Fact (Nat.Prime l)] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] {x : M} :
    x ∈ powSubgroup l r M ↔ ∃ y : M, ((l : ℤ_[l]) ^ r) • y = x := by
  simp only [mem_powSubgroup_iff, padic_pow_smul_eq]

/-! ### 2. Continuous Kummer–Bockstein Sequences on S-Integers and Exactness -/

/-- Four-term Kummer long-exactness predicate for `red : M →+ E` and `bock : E →+ N`. -/
def IsExactPair (l r : ℕ) {M E N : Type*} [AddCommGroup M] [AddCommGroup E] [AddCommGroup N]
    (red : M →+ E) (bock : E →+ N) : Prop :=
  Function.Exact (powMulHom l r M) red ∧
    Function.Exact red bock ∧
    Function.Exact bock (powMulHom l r N)

/-- Descended mod-`l^r` reduction homomorphism `M / l^r M →+ E` for an exact Kummer pair. -/
def descendPair {l r : ℕ} {M E N : Type*} [AddCommGroup M] [AddCommGroup E] [AddCommGroup N]
    (red : M →+ E) (bock : E →+ N) (hEx : IsExactPair l r red bock) :
    ModPowQuot l r M →+ E :=
  QuotientAddGroup.lift (powSubgroup l r M) red (fun x hx ↦ (hEx.1 x).mpr hx)

@[scoped simp]
theorem descendPair_mk {l r : ℕ} {M E N : Type*} [AddCommGroup M] [AddCommGroup E] [AddCommGroup N]
    (red : M →+ E) (bock : E →+ N) (hEx : IsExactPair l r red bock) (x : M) :
    descendPair red bock hEx (mkModPow l r M x) = red x := rfl

/-- Corestricted Bockstein homomorphism `E →+ N[l^r]` onto the `l^r`-torsion subgroup. -/
def bocksteinPair {l r : ℕ} {M E N : Type*} [AddCommGroup M] [AddCommGroup E] [AddCommGroup N]
    (red : M →+ E) (bock : E →+ N) (hEx : IsExactPair l r red bock) :
    E →+ PowTorsion l r N :=
  bock.codRestrict (PowTorsion l r N) (fun y ↦ by
    rw [mem_powTorsion_iff, ← powMulHom_apply]
    exact (hEx.2.2 (bock y)).mpr ⟨y, rfl⟩)

@[scoped simp]
theorem coe_bocksteinPair {l r : ℕ} {M E N : Type*} [AddCommGroup M] [AddCommGroup E]
    [AddCommGroup N] (red : M →+ E) (bock : E →+ N) (hEx : IsExactPair l r red bock) (y : E) :
    ((bocksteinPair red bock hEx y : PowTorsion l r N) : N) = bock y := rfl

theorem injective_descendPair {l r : ℕ} {M E N : Type*} [AddCommGroup M] [AddCommGroup E]
    [AddCommGroup N] (red : M →+ E) (bock : E →+ N) (hEx : IsExactPair l r red bock) :
    Function.Injective (descendPair red bock hEx) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := mkModPow_surjective l r M q
  rw [AddMonoidHom.mem_ker, descendPair_mk] at hq
  exact (AddSubgroup.mem_bot.mpr (mkModPow_eq_zero_iff.mpr ((hEx.1 x).mp hq)))

theorem surjective_bocksteinPair {l r : ℕ} {M E N : Type*} [AddCommGroup M] [AddCommGroup E]
    [AddCommGroup N] (red : M →+ E) (bock : E →+ N) (hEx : IsExactPair l r red bock) :
    Function.Surjective (bocksteinPair red bock hEx) := by
  rintro ⟨z, hz⟩
  rw [mem_powTorsion_iff, ← powMulHom_apply] at hz
  obtain ⟨y, hy⟩ := (hEx.2.2 z).mp hz
  exact ⟨y, Subtype.ext hy⟩

theorem exact_descendPair_bockstein {l r : ℕ} {M E N : Type*} [AddCommGroup M] [AddCommGroup E]
    [AddCommGroup N] (red : M →+ E) (bock : E →+ N) (hEx : IsExactPair l r red bock) :
    Function.Exact (descendPair red bock hEx) (bocksteinPair red bock hEx) := by
  intro y
  constructor
  · intro hy
    have hzero : bock y = 0 := by
      simpa only [Subtype.ext_iff, coe_bocksteinPair, ZeroMemClass.coe_zero] using hy
    obtain ⟨x, hx⟩ := (hEx.2.1 y).mp hzero
    exact ⟨mkModPow l r M x, hx⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := mkModPow_surjective l r M q
    exact Subtype.ext ((hEx.2.1 (red x)).mpr ⟨x, rfl⟩)

/-- A rational prime `l` is inverted in `𝒪_{F,S}` when every height-one prime containing `l`
lies in `S`. -/
def PrimeInverted (F : Type*) [Field F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (l : ℕ) : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v ∈ S

/-- Continuous Kummer–Bockstein cohomological sequence on `Spec 𝒪_{F,S}` at prime `l` across
degrees `k ∈ {0, 1, 2, 3}`, packaging the Borel–Soulé Tate twist weight, Kummer reduction and
Bockstein maps, étale level-transition maps, and the `S`-prime Gysin residue map. -/
structure KummerBocksteinSeq (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (l : ℕ) [Fact (Nat.Prime l)]
    (H0 H1 H2 H3 : Type*) [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
    [Module ℤ_[l] H0] [Module ℤ_[l] H1] [Module ℤ_[l] H2] [Module ℤ_[l] H3]
    (Het1 Het2 : ℕ → Type*) [∀ r, AddCommGroup (Het1 r)] [∀ r, AddCommGroup (Het2 r)] where
  /-- Borel–Soulé Tate twist weight `i` of the pro-sheaf `ℤ_l(i)`. -/
  twistWeight : ℕ
  /-- Degree-`0` global cyclotomic invariant operator on `H^0_cont`. -/
  invEndo : H0 →ₗ[ℤ_[l]] H0
  /-- Degree-`1` mod-`l^r` Kummer reduction `H^1_cont →+ H^1_et(μ_{l^r}^{⊗ i})`. -/
  red1 : ∀ r : ℕ, H1 →+ Het1 r
  /-- Degree-`1` Bockstein connecting map `H^1_et(μ_{l^r}^{⊗ i}) →+ H^2_cont`. -/
  bockstein1 : ∀ r : ℕ, Het1 r →+ H2
  /-- Degree-`2` mod-`l^r` Kummer reduction `H^2_cont →+ H^2_et(μ_{l^r}^{⊗ i})`. -/
  red2 : ∀ r : ℕ, H2 →+ Het2 r
  /-- Degree-`2` Bockstein connecting map `H^2_et(μ_{l^r}^{⊗ i}) →+ H^3_cont`. -/
  bockstein2 : ∀ r : ℕ, Het2 r →+ H3
  /-- Degree-`1` étale level transition `H^1_et(r + 1) →+ H^1_et(r)`. -/
  trans1 : ∀ r : ℕ, Het1 (r + 1) →+ Het1 r
  /-- Degree-`2` étale level transition `H^2_et(r + 1) →+ H^2_et(r)`. -/
  trans2 : ∀ r : ℕ, Het2 (r + 1) →+ Het2 r
  /-- Local `S`-prime Gysin residue homomorphism `H^1_cont →ₗ[ℤ_[l]] (↥S → ℤ_[l])`. -/
  localResidue : H1 →ₗ[ℤ_[l]] (↥S → ℤ_[l])

section KummerSeq

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (l : ℕ) [Fact (Nat.Prime l)]
  {H0 H1 H2 H3 : Type*} [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
  [Module ℤ_[l] H0] [Module ℤ_[l] H1] [Module ℤ_[l] H2] [Module ℤ_[l] H3]
  {Het1 Het2 : ℕ → Type*} [∀ r, AddCommGroup (Het1 r)] [∀ r, AddCommGroup (Het2 r)]

/-- Simultaneous Kummer long-exactness in degrees `k = 1` and `k = 2` at level `r`. -/
def IsKummerExact (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ) : Prop :=
  IsExactPair l r (B.red1 r) (B.bockstein1 r) ∧
    IsExactPair l r (B.red2 r) (B.bockstein2 r)

/-- Degree-`1` descended mod-`l^r` Kummer reduction `H^1_cont / l^r →+ H^1_et`. -/
def descendRed1 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) : ModPowQuot l r H1 →+ Het1 r :=
  descendPair (B.red1 r) (B.bockstein1 r) hEx.1

/-- Degree-`1` corestricted Bockstein homomorphism `H^1_et →+ H^2_cont[l^r]`. -/
def torsionBock1 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) : Het1 r →+ PowTorsion l r H2 :=
  bocksteinPair (B.red1 r) (B.bockstein1 r) hEx.1

/-- Degree-`2` descended mod-`l^r` Kummer reduction `H^2_cont / l^r →+ H^2_et`. -/
def descendRed2 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) : ModPowQuot l r H2 →+ Het2 r :=
  descendPair (B.red2 r) (B.bockstein2 r) hEx.2

/-- Degree-`2` corestricted Bockstein homomorphism `H^2_et →+ H^3_cont[l^r]`. -/
def torsionBock2 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) : Het2 r →+ PowTorsion l r H3 :=
  bocksteinPair (B.red2 r) (B.bockstein2 r) hEx.2

@[scoped simp]
theorem descendRed1_mk (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) (x : H1) :
    descendRed1 l B r hEx (mkModPow l r H1 x) = B.red1 r x := rfl

@[scoped simp]
theorem descendRed2_mk (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) (x : H2) :
    descendRed2 l B r hEx (mkModPow l r H2 x) = B.red2 r x := rfl

@[scoped simp]
theorem coe_torsionBock1 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) (y : Het1 r) :
    ((torsionBock1 l B r hEx y : PowTorsion l r H2) : H2) = B.bockstein1 r y := rfl

@[scoped simp]
theorem coe_torsionBock2 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) (y : Het2 r) :
    ((torsionBock2 l B r hEx y : PowTorsion l r H3) : H3) = B.bockstein2 r y := rfl

/-- **Universal Kummer–Bockstein Short Exact Sequence (Degree `k = 1`)**: at every level `r`,
`0 → H^1_cont / l^r → H^1_et(μ_{l^r}^{⊗ i}) → H^2_cont[l^r] → 0` is short exact. -/
theorem exact_kummer_bockstein_deg1 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) :
    Function.Injective (descendRed1 l B r hEx) ∧
      Function.Exact (descendRed1 l B r hEx) (torsionBock1 l B r hEx) ∧
      Function.Surjective (torsionBock1 l B r hEx) :=
  ⟨injective_descendPair (B.red1 r) (B.bockstein1 r) hEx.1,
    exact_descendPair_bockstein (B.red1 r) (B.bockstein1 r) hEx.1,
    surjective_bocksteinPair (B.red1 r) (B.bockstein1 r) hEx.1⟩

/-- **Universal Kummer–Bockstein Short Exact Sequence (Degree `k = 2`)**: at every level `r`,
`0 → H^2_cont / l^r → H^2_et(μ_{l^r}^{⊗ i}) → H^3_cont[l^r] → 0` is short exact. -/
theorem exact_kummer_bockstein_short_seq (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2)
    (r : ℕ) (hEx : IsKummerExact l B r) :
    Function.Injective (descendRed2 l B r hEx) ∧
      Function.Exact (descendRed2 l B r hEx) (torsionBock2 l B r hEx) ∧
      Function.Surjective (torsionBock2 l B r hEx) :=
  ⟨injective_descendPair (B.red2 r) (B.bockstein2 r) hEx.2,
    exact_descendPair_bockstein (B.red2 r) (B.bockstein2 r) hEx.2,
    surjective_bocksteinPair (B.red2 r) (B.bockstein2 r) hEx.2⟩

/-- Compatibility of `B.trans1` and `B.trans2` with mod-`l^r` reduction on continuous cohomology
and multiplication by `l` on Bockstein classes across level transitions `r + 1 → r`. -/
def IsLevelCompat (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ) : Prop :=
  (∀ x : H1, B.trans1 r (B.red1 (r + 1) x) = B.red1 r x) ∧
    (∀ y : Het1 (r + 1), B.bockstein1 r (B.trans1 r y) = l • B.bockstein1 (r + 1) y) ∧
    (∀ x : H2, B.trans2 r (B.red2 (r + 1) x) = B.red2 r x) ∧
    (∀ y : Het2 (r + 1), B.bockstein2 r (B.trans2 r y) = l • B.bockstein2 (r + 1) y)

theorem levelCompat_deg1 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx0 : IsKummerExact l B r) (hEx1 : IsKummerExact l B (r + 1))
    (hCompat : IsLevelCompat l B r) :
    (∀ q : ModPowQuot l (r + 1) H1,
      B.trans1 r (descendRed1 l B (r + 1) hEx1 q) =
        descendRed1 l B r hEx0 (quotTransMap l r H1 q)) ∧
      (∀ y : Het1 (r + 1),
        torsionBock1 l B r hEx0 (B.trans1 r y) =
          torsionMulMap l r H2 (torsionBock1 l B (r + 1) hEx1 y)) := by
  refine ⟨fun q ↦ ?_, fun y ↦ Subtype.ext (hCompat.2.1 y)⟩
  obtain ⟨x, rfl⟩ := mkModPow_surjective l (r + 1) H1 q
  exact hCompat.1 x

theorem levelCompat_deg2 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx0 : IsKummerExact l B r) (hEx1 : IsKummerExact l B (r + 1))
    (hCompat : IsLevelCompat l B r) :
    (∀ q : ModPowQuot l (r + 1) H2,
      B.trans2 r (descendRed2 l B (r + 1) hEx1 q) =
        descendRed2 l B r hEx0 (quotTransMap l r H2 q)) ∧
      (∀ y : Het2 (r + 1),
        torsionBock2 l B r hEx0 (B.trans2 r y) =
          torsionMulMap l r H3 (torsionBock2 l B (r + 1) hEx1 y)) := by
  refine ⟨fun q ↦ ?_, fun y ↦ Subtype.ext (hCompat.2.2.2 y)⟩
  obtain ⟨x, rfl⟩ := mkModPow_surjective l (r + 1) H2 q
  exact hCompat.2.2.1 x

end KummerSeq

/-! ### 3. Finite Order Multiplicativity and Herbrand Quotient Equality -/

/-- For any short exact sequence `0 → Q --ι--> E --π--> T → 0` of finite additive commutative
groups, `|E| = |Q| * |T|`. -/
theorem card_eq_mul_of_shortExact {Q E T : Type*} [AddCommGroup Q] [AddCommGroup E]
    [AddCommGroup T] [Finite Q] [Finite E] [Finite T]
    (ι : Q →+ E) (π : E →+ T)
    (hι : Function.Injective ι) (hEx : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nat.card E = Nat.card Q * Nat.card T := by
  let fq : Fintype Q := Fintype.ofFinite Q
  let fe : Fintype E := Fintype.ofFinite E
  let ft : Fintype T := Fintype.ofFinite T
  rw [@Nat.card_eq_fintype_card Q fq, @Nat.card_eq_fintype_card E fe,
    @Nat.card_eq_fintype_card T ft]
  have hcoset : Nat.card E = Nat.card (E ⧸ π.ker) * Nat.card π.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  have hquot : Nat.card (E ⧸ π.ker) = @Fintype.card T ft := by
    rw [← @Nat.card_eq_fintype_card T ft]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  have hker : π.ker = ι.range := SetLike.ext hEx
  let ιKer : Q →+ π.ker := ι.codRestrict π.ker (fun q ↦ hker.symm ▸ ⟨q, rfl⟩)
  have hbij : Function.Bijective ιKer := by
    refine ⟨fun q₁ q₂ hq ↦ hι (congrArg Subtype.val hq), ?_⟩
    rintro ⟨e, he⟩
    rcases hker ▸ he with ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  have hsub : @Fintype.card Q fq = Nat.card π.ker := by
    rw [← @Nat.card_eq_fintype_card Q fq]
    exact Nat.card_congr (Equiv.ofBijective ιKer hbij)
  rw [← @Nat.card_eq_fintype_card E fe, hcoset, hquot, ← hsub, mul_comm]

/-- Vanishing of the multiplicative Herbrand quotient on any finite abelian group `M`:
the `l^r`-torsion subgroup and mod-`l^r` coinvariant quotient have equal cardinality. -/
theorem card_powTorsion_eq_modPow (l r : ℕ) (M : Type*) [AddCommGroup M] [Finite M] :
    Nat.card (PowTorsion l r M) = Nat.card (ModPowQuot l r M) := by
  have hker : Nat.card M = Nat.card (M ⧸ PowTorsion l r M) * Nat.card (PowTorsion l r M) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (PowTorsion l r M)
  have hquot : Nat.card (M ⧸ PowTorsion l r M) = Nat.card (powSubgroup l r M) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (powMulHom l r M)).toEquiv
  have hsub : Nat.card M = Nat.card (ModPowQuot l r M) * Nat.card (powSubgroup l r M) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (powSubgroup l r M)
  apply Nat.mul_left_cancel (Nat.card_pos (α := powSubgroup l r M))
  calc
    Nat.card (powSubgroup l r M) * Nat.card (PowTorsion l r M) = Nat.card M := by
      rw [← hquot, ← hker]
    _ = Nat.card (powSubgroup l r M) * Nat.card (ModPowQuot l r M) := by
      rw [hsub, mul_comm]

section KummerCard

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (l : ℕ) [Fact (Nat.Prime l)]
  {H0 H1 H2 H3 : Type*} [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
  [Module ℤ_[l] H0] [Module ℤ_[l] H1] [Module ℤ_[l] H2] [Module ℤ_[l] H3]
  {Het1 Het2 : ℕ → Type*} [∀ r, AddCommGroup (Het1 r)] [∀ r, AddCommGroup (Het2 r)]

theorem finite_modPow1_of_etale (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Finite (Het1 r)] : Finite (ModPowQuot l r H1) :=
  Finite.of_injective (descendRed1 l B r hEx) (exact_kummer_bockstein_deg1 l B r hEx).1

theorem finite_modPow2_of_etale (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Finite (Het2 r)] : Finite (ModPowQuot l r H2) :=
  Finite.of_injective (descendRed2 l B r hEx) (exact_kummer_bockstein_short_seq l B r hEx).1

theorem finite_torsion2_of_etale (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Finite (Het1 r)] : Finite (PowTorsion l r H2) :=
  Finite.of_surjective (torsionBock1 l B r hEx) (exact_kummer_bockstein_deg1 l B r hEx).2.2

theorem finite_torsion3_of_etale (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Finite (Het2 r)] : Finite (PowTorsion l r H3) :=
  Finite.of_surjective (torsionBock2 l B r hEx) (exact_kummer_bockstein_short_seq l B r hEx).2.2

/-- Exact finite cardinality factorization of degree-`1` finite coefficient étale cohomology. -/
theorem card_etale1_eq_mul (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r)
    [Finite (Het1 r)] [Finite (ModPowQuot l r H1)] [Finite (PowTorsion l r H2)] :
    Nat.card (Het1 r) = Nat.card (ModPowQuot l r H1) * Nat.card (PowTorsion l r H2) :=
  card_eq_mul_of_shortExact (descendRed1 l B r hEx) (torsionBock1 l B r hEx)
    (exact_kummer_bockstein_deg1 l B r hEx).1 (exact_kummer_bockstein_deg1 l B r hEx).2.1
    (exact_kummer_bockstein_deg1 l B r hEx).2.2

/-- Exact finite cardinality factorization of degree-`2` finite coefficient étale cohomology. -/
theorem card_etale2_eq_mul (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r)
    [Finite (Het2 r)] [Finite (ModPowQuot l r H2)] [Finite (PowTorsion l r H3)] :
    Nat.card (Het2 r) = Nat.card (ModPowQuot l r H2) * Nat.card (PowTorsion l r H3) :=
  card_eq_mul_of_shortExact (descendRed2 l B r hEx) (torsionBock2 l B r hEx)
    (exact_kummer_bockstein_short_seq l B r hEx).1
    (exact_kummer_bockstein_short_seq l B r hEx).2.1
    (exact_kummer_bockstein_short_seq l B r hEx).2.2

theorem card_dvd_etale1 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r)
    [Finite (Het1 r)] [Finite (ModPowQuot l r H1)] [Finite (PowTorsion l r H2)] :
    Nat.card (ModPowQuot l r H1) ∣ Nat.card (Het1 r) ∧
      Nat.card (PowTorsion l r H2) ∣ Nat.card (Het1 r) :=
  (card_etale1_eq_mul l B r hEx) ▸ ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩

theorem card_dvd_etale2 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r)
    [Finite (Het2 r)] [Finite (ModPowQuot l r H2)] [Finite (PowTorsion l r H3)] :
    Nat.card (ModPowQuot l r H2) ∣ Nat.card (Het2 r) ∧
      Nat.card (PowTorsion l r H3) ∣ Nat.card (Het2 r) :=
  (card_etale2_eq_mul l B r hEx) ▸ ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩

end KummerCard

/-! ### 4. Odd-Prime Cohomological Dimension Two and Top-Degree Tate–Jannsen Isomorphism -/

/-- Predicate expressing that an abelian group `M` is annihilated by `2`. -/
def IsTwoTorsion (M : Type*) [AddCommGroup M] : Prop := ∀ x : M, (2 : ℕ) • x = 0

/-- For every odd prime `l ≥ 3`, `2` is a unit in the ring of `l`-adic integers `ℤ_[l]`. -/
theorem isUnit_two_padicInt (l : ℕ) [Fact (Nat.Prime l)] (hl : 3 ≤ l) : IsUnit (2 : ℤ_[l]) := by
  rw [PadicInt.isUnit_iff]
  have hnotdvd : ¬ ((l : ℤ) ∣ ((2 : ℕ) : ℤ)) := fun hdvd ↦
    absurd (Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd)) (by omega)
  have hle1 : ‖((2 : ℤ) : ℤ_[l])‖ ≤ 1 := PadicInt.norm_le_one _
  have hnlt : ¬ (‖((2 : ℤ) : ℤ_[l])‖ < 1) :=
    fun hlt ↦ hnotdvd ((PadicInt.norm_int_lt_one_iff_dvd 2).mp hlt)
  simpa using le_antisymm hle1 (not_lt.mp hnlt)

/-- Every `2`-torsion `ℤ_[l]`-module vanishes identically whenever `l ≥ 3` is an odd prime. -/
theorem subsingleton_of_twoTorsion_odd (l : ℕ) [Fact (Nat.Prime l)] (hl : 3 ≤ l)
    (M : Type*) [AddCommGroup M] [Module ℤ_[l] M] (h2 : IsTwoTorsion M) : Subsingleton M := by
  refine Subsingleton.intro (fun x y ↦ ?_)
  suffices hzero : ∀ z : M, z = 0 by rw [hzero x, hzero y]
  intro z
  obtain ⟨u, hu⟩ := isUnit_two_padicInt l hl
  have hsmul : (2 : ℤ_[l]) • z = 0 := by
    have hcast : (2 : ℤ_[l]) = ((2 : ℕ) : ℤ_[l]) := rfl
    rw [hcast, Nat.cast_smul_eq_nsmul]
    exact h2 z
  calc
    z = (1 : ℤ_[l]) • z := (one_smul ℤ_[l] z).symm
    _ = ((↑u⁻¹ : ℤ_[l]) * (↑u : ℤ_[l])) • z := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : ℤ_[l]) • ((2 : ℤ_[l]) • z) := by rw [mul_smul, hu]
    _ = 0 := by rw [hsmul, smul_zero]

/-- Cyclotomic Soulé–Tate twist eigenvalue `(1 + l)^i - 1 ∈ ℤ_[l]` for prime `l` and weight `i`. -/
noncomputable def tateTwistEigen (l i : ℕ) [Fact (Nat.Prime l)] : ℤ_[l] :=
  (1 + (l : ℤ_[l])) ^ i - 1

theorem tateTwistEigen_ne_zero (l i : ℕ) [Fact (Nat.Prime l)] (hl : 3 ≤ l) (hi : 2 ≤ i) :
    tateTwistEigen l i ≠ 0 := by
  intro hzero
  have hnat : (((1 + l) ^ i : ℕ) : ℤ_[l]) = ((1 : ℕ) : ℤ_[l]) := by
    simpa [tateTwistEigen, Nat.cast_pow, Nat.cast_add] using sub_eq_zero.mp hzero
  have hinj : (1 + l) ^ i = 1 := Nat.cast_injective hnat
  have hsq : 1 < (1 + l) ^ 2 := by nlinarith
  have hmono : (1 + l) ^ 2 ≤ (1 + l) ^ i := Nat.pow_le_pow_right (by omega) hi
  omega

theorem card_powTorsion_eq_one (l r : ℕ) (N : Type*) [AddCommGroup N]
    [Subsingleton N] [Finite (PowTorsion l r N)] :
    Nat.card (PowTorsion l r N) = 1 := by
  let fn : Fintype (PowTorsion l r N) := Fintype.ofFinite (PowTorsion l r N)
  rw [@Nat.card_eq_fintype_card _ fn, @Fintype.card_eq_one_iff _ fn]
  exact ⟨0, fun x ↦ Subsingleton.elim x 0⟩

section TopDegreeIso

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (l : ℕ) [Fact (Nat.Prime l)]
  {H0 H1 H2 H3 : Type*} [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
  [Module ℤ_[l] H0] [Module ℤ_[l] H1] [Module ℤ_[l] H2] [Module ℤ_[l] H3]
  {Het1 Het2 : ℕ → Type*} [∀ r, AddCommGroup (Het1 r)] [∀ r, AddCommGroup (Het2 r)]

/-- For Borel–Soulé weight `i ≥ 2` and odd prime `l ≥ 3`, any `ℤ_[l]`-torsion-free degree-zero
module on which `B.invEndo` acts as `(1 + l)^i - 1` and vanishes is trivial. -/
theorem subsingleton_h0_of_weight (hl : 3 ≤ l)
    (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2)
    (hi : 2 ≤ B.twistWeight) [NoZeroSMulDivisors ℤ_[l] H0]
    (heigen : ∀ x : H0, B.invEndo x = tateTwistEigen l B.twistWeight • x)
    (hker : ∀ x : H0, B.invEndo x = 0) : Subsingleton H0 := by
  refine Subsingleton.intro (fun x y ↦ ?_)
  have hne : tateTwistEigen l B.twistWeight ≠ 0 := tateTwistEigen_ne_zero l B.twistWeight hl hi
  have hx : x = 0 := (smul_eq_zero.mp ((heigen x).symm.trans (hker x))).resolve_left hne
  have hy : y = 0 := (smul_eq_zero.mp ((heigen y).symm.trans (hker y))).resolve_left hne
  rw [hx, hy]

theorem torsionBock2_eq_zero (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Subsingleton H3] : torsionBock2 l B r hEx = 0 :=
  AddMonoidHom.ext (fun _ ↦ Subsingleton.elim _ _)

theorem bijective_descendRed2 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Subsingleton H3] : Function.Bijective (descendRed2 l B r hEx) :=
  ⟨(exact_kummer_bockstein_short_seq l B r hEx).1,
    fun y ↦ ((exact_kummer_bockstein_short_seq l B r hEx).2.1 y).mp (Subsingleton.elim _ _)⟩

/-- **Top-Degree Continuous Bockstein Isomorphism** (Tate 1976 / Jannsen 1988). -/
noncomputable def topBocksteinEquiv (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2)
    (r : ℕ) (hEx : IsKummerExact l B r) [Subsingleton H3] : ModPowQuot l r H2 ≃+ Het2 r :=
  AddEquiv.ofBijective (descendRed2 l B r hEx) (bijective_descendRed2 l B r hEx)

@[scoped simp]
theorem topBocksteinEquiv_mk (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Subsingleton H3] (x : H2) :
    topBocksteinEquiv l B r hEx (mkModPow l r H2 x) = B.red2 r x := rfl

theorem topBocksteinEquiv_level (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx0 : IsKummerExact l B r) (hEx1 : IsKummerExact l B (r + 1))
    (hCompat : IsLevelCompat l B r) [Subsingleton H3] (q : ModPowQuot l (r + 1) H2) :
    B.trans2 r (topBocksteinEquiv l B (r + 1) hEx1 q) =
      topBocksteinEquiv l B r hEx0 (quotTransMap l r H2 q) :=
  (levelCompat_deg2 l B r hEx0 hEx1 hCompat).1 q

/-- Odd-prime (`l ≥ 3`) top-degree continuous Bockstein isomorphism from `IsTwoTorsion H3`. -/
noncomputable def oddTopEquiv (hl : 3 ≤ l) (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2)
    (r : ℕ) (hEx : IsKummerExact l B r) (h2 : IsTwoTorsion H3) : ModPowQuot l r H2 ≃+ Het2 r := by
  have hsub : Subsingleton H3 := subsingleton_of_twoTorsion_odd l hl H3 h2
  exact topBocksteinEquiv l B r hEx

@[scoped simp]
theorem oddTopEquiv_mk (hl : 3 ≤ l) (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) (h2 : IsTwoTorsion H3) (x : H2) :
    oddTopEquiv l hl B r hEx h2 (mkModPow l r H2 x) = B.red2 r x := rfl

theorem card_modPow2_eq_etale2 (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Subsingleton H3]
    [Finite (ModPowQuot l r H2)] [Finite (Het2 r)] :
    Nat.card (ModPowQuot l r H2) = Nat.card (Het2 r) := by
  let fq : Fintype (ModPowQuot l r H2) := Fintype.ofFinite (ModPowQuot l r H2)
  let fe : Fintype (Het2 r) := Fintype.ofFinite (Het2 r)
  rw [@Nat.card_eq_fintype_card _ fq, @Nat.card_eq_fintype_card _ fe]
  exact @Fintype.card_congr _ _ fq fe (topBocksteinEquiv l B r hEx).toEquiv

/-- Degree-`1` torsion-freeness criterion: `H^1_cont / l^r →+ H^1_et` is bijective iff
`H^2_cont[l^r]` is trivial. -/
theorem bijective_descendRed1_iff (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) :
    Function.Bijective (descendRed1 l B r hEx) ↔ Subsingleton (PowTorsion l r H2) := by
  constructor
  · intro hbij
    refine Subsingleton.intro (fun t₁ t₂ ↦ ?_)
    suffices hzero : ∀ t : PowTorsion l r H2, t = 0 by rw [hzero t₁, hzero t₂]
    intro t
    obtain ⟨y, rfl⟩ := (exact_kummer_bockstein_deg1 l B r hEx).2.2 t
    obtain ⟨q, rfl⟩ := hbij.2 y
    exact ((exact_kummer_bockstein_deg1 l B r hEx).2.1 _).mpr ⟨q, rfl⟩
  · intro hsub
    exact ⟨(exact_kummer_bockstein_deg1 l B r hEx).1,
      fun y ↦ ((exact_kummer_bockstein_deg1 l B r hEx).2.1 y).mp (Subsingleton.elim _ _)⟩

/-- Low-degree (`k = 1`) Kummer–Bockstein isomorphism when `H^2_cont[l^r]` is trivial. -/
noncomputable def lowBocksteinEquiv (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2)
    (r : ℕ) (hEx : IsKummerExact l B r) [Subsingleton (PowTorsion l r H2)] :
    ModPowQuot l r H1 ≃+ Het1 r :=
  AddEquiv.ofBijective (descendRed1 l B r hEx)
    ((bijective_descendRed1_iff l B r hEx).mpr inferInstance)

@[scoped simp]
theorem lowBocksteinEquiv_mk (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2) (r : ℕ)
    (hEx : IsKummerExact l B r) [Subsingleton (PowTorsion l r H2)] (x : H1) :
    lowBocksteinEquiv l B r hEx (mkModPow l r H1 x) = B.red1 r x := rfl

end TopDegreeIso

/-! ### 5. Algebraic and Topological l-Adic Nakayama Finite Generation -/

/-- A `d`-tuple `g : Fin d → M` generates `M` modulo `l • M` with natural coefficients `< l`. -/
def ModPrimeSpan (l : ℕ) {M : Type*} [AddCommGroup M] {d : ℕ} (g : Fin d → M) : Prop :=
  ∀ x : M, ∃ c : Fin d → Fin l, x - ∑ j : Fin d, (c j : ℕ) • g j ∈ powSubgroup l 1 M

/-- Coherent Nakayama lifting step: from `x - ∑ c_j g_j = l^r • y`, produces `c'` and `z` with
`x - ∑ c'_j g_j = l^{r+1} • z` and `c'_j ≡ c_j (mod l^r)`. -/
theorem exists_modPow_step {l : ℕ} {M : Type*} [AddCommGroup M]
    {d : ℕ} {g : Fin d → M} (hgen : ModPrimeSpan l g) (x : M) (r : ℕ)
    (c : Fin d → Fin (l ^ r)) (y : M)
    (hy : x - ∑ j : Fin d, (c j : ℕ) • g j = (l ^ r) • y) :
    ∃ (c' : Fin d → Fin (l ^ (r + 1))) (z : M),
      x - ∑ j : Fin d, (c' j : ℕ) • g j = (l ^ (r + 1)) • z ∧
        ∀ j : Fin d, (l : ℤ) ^ r ∣ (c' j : ℤ) - (c j : ℤ) := by
  obtain ⟨e, z, hz⟩ := hgen y
  rw [powMulHom_apply, pow_one] at hz
  have hbound : ∀ j : Fin d, (c j : ℕ) + l ^ r * (e j : ℕ) < l ^ (r + 1) := by
    intro j
    calc
      (c j : ℕ) + l ^ r * (e j : ℕ) < l ^ r + l ^ r * (e j : ℕ) :=
        Nat.add_lt_add_right (c j).isLt _
      _ = l ^ r * ((e j : ℕ) + 1) := by ring
      _ ≤ l ^ r * l := Nat.mul_le_mul_left (l ^ r) (Nat.succ_le_of_lt (e j).isLt)
      _ = l ^ (r + 1) := (pow_succ l r).symm
  let c' : Fin d → Fin (l ^ (r + 1)) := fun j ↦ ⟨(c j : ℕ) + l ^ r * (e j : ℕ), hbound j⟩
  refine ⟨c', z, ?_, fun j ↦ ⟨(e j : ℤ), ?_⟩⟩
  · have hsum : ∑ j : Fin d, (c' j : ℕ) • g j =
        (∑ j : Fin d, (c j : ℕ) • g j) + (l ^ r) • (∑ j : Fin d, (e j : ℕ) • g j) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      change ((c j : ℕ) + l ^ r * (e j : ℕ)) • g j =
        (c j : ℕ) • g j + (l ^ r) • ((e j : ℕ) • g j)
      rw [add_smul, mul_smul]
    rw [hsum, sub_add_eq_sub_sub, hy, eq_add_of_sub_eq' hz.symm,
      smul_add, add_sub_cancel_left, ← mul_smul, ← pow_succ]
  · change (((c j : ℕ) + l ^ r * (e j : ℕ) : ℕ) : ℤ) - (c j : ℤ) = (l : ℤ) ^ r * (e j : ℤ)
    push_cast
    ring

/-- **Algebraic Mod-`l^r` Nakayama Lifting**: if `g : Fin d → M` generates `M` modulo `l • M`,
then by genuine induction on `r`, `g` generates `M` modulo `l^r • M` for every `r : ℕ`. -/
theorem span_eq_top_modPow_of_modPrime {l : ℕ} {M : Type*} [AddCommGroup M]
    {d : ℕ} {g : Fin d → M} (hgen : ModPrimeSpan l g) (r : ℕ) (x : M) :
    ∃ c : Fin d → Fin (l ^ r), x - ∑ j : Fin d, (c j : ℕ) • g j ∈ powSubgroup l r M := by
  induction r with
  | zero => exact ⟨fun _ ↦ ⟨0, by simp⟩, x, by simp⟩
  | succ r ih =>
    obtain ⟨c, y, hy⟩ := ih
    rw [powMulHom_apply] at hy
    obtain ⟨c', z, hz, _⟩ := exists_modPow_step hgen x r c y hy.symm
    exact ⟨c', z, (powMulHom_apply l (r + 1) z).trans hz.symm⟩

private theorem surjective_modPowRep {l : ℕ} {M : Type*} [AddCommGroup M]
    {d : ℕ} {g : Fin d → M} (hgen : ModPrimeSpan l g) (r : ℕ) :
    Function.Surjective
      (fun c : Fin d → Fin (l ^ r) ↦ mkModPow l r M (∑ j : Fin d, (c j : ℕ) • g j)) := by
  intro q
  obtain ⟨x, rfl⟩ := mkModPow_surjective l r M q
  obtain ⟨c, hc⟩ := span_eq_top_modPow_of_modPrime hgen r x
  exact ⟨c, (mkModPow_eq_iff_sub_mem.mpr hc).symm⟩

/-- Finiteness of every mod-`l^r` coinvariant quotient `M / l^r M` from `d` mod-`l` generators. -/
theorem finite_modPow_of_modPrime {l : ℕ} {M : Type*} [AddCommGroup M]
    {d : ℕ} {g : Fin d → M} (hgen : ModPrimeSpan l g) (r : ℕ) : Finite (ModPowQuot l r M) :=
  Finite.of_surjective _ (surjective_modPowRep hgen r)

/-- Explicit cardinality bound `|M / l^r M| ≤ (l^r)^d` from `d` mod-`l` generators. -/
theorem card_modPow_le_of_modPrime {l : ℕ} {M : Type*} [AddCommGroup M]
    {d : ℕ} {g : Fin d → M} (hgen : ModPrimeSpan l g) (r : ℕ) [Finite (ModPowQuot l r M)] :
    Nat.card (ModPowQuot l r M) ≤ (l ^ r) ^ d := by
  let fq : Fintype (ModPowQuot l r M) := Fintype.ofFinite (ModPowQuot l r M)
  rw [@Nat.card_eq_fintype_card _ fq]
  have hle := @Fintype.card_le_of_surjective _ _ inferInstance fq _ (surjective_modPowRep hgen r)
  simpa using hle

/-- Hausdorff `l`-adic separation `⋂_{r ≥ 0} l^r M = {0}` of an abelian group `M`. -/
def IsPadicSeparated (l : ℕ) (M : Type*) [AddCommGroup M] : Prop :=
  ∀ x : M, (∀ r : ℕ, x ∈ powSubgroup l r M) → x = 0

theorem isPadicSeparated_padicInt (l : ℕ) [Fact (Nat.Prime l)] : IsPadicSeparated l ℤ_[l] := by
  intro x hx
  by_contra hne
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l (norm_pos_iff.mpr hne)
  obtain ⟨y, hy⟩ := hx n
  rw [powMulHom_apply] at hy
  subst hy
  have hmem : ((l ^ n) • y : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ n} :=
    Ideal.mem_span_singleton.mpr ⟨y, by rw [nsmul_eq_mul, Nat.cast_pow]⟩
  exact lt_irrefl _ (lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hmem) hn)

theorem isPadicSeparated_zmodPow (l n : ℕ) : IsPadicSeparated l (ZMod (l ^ n)) := by
  intro x hx
  obtain ⟨y, hy⟩ := hx n
  rw [powMulHom_apply] at hy
  rw [← hy, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem isPadicSeparated_prod {l : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsPadicSeparated l A) (hB : IsPadicSeparated l B) :
    IsPadicSeparated l (A × B) := by
  intro x hx
  refine Prod.ext (hA x.1 (fun r ↦ ?_)) (hB x.2 (fun r ↦ ?_))
  · obtain ⟨y, hy⟩ := hx r
    exact ⟨y.1, congrArg Prod.fst hy⟩
  · obtain ⟨y, hy⟩ := hx r
    exact ⟨y.2, congrArg Prod.snd hy⟩

/-- The `ℤ_[l]`-linear evaluation `(Fin d → ℤ_[l]) →ₗ[ℤ_[l]] M` sending `α ↦ ∑ j, α_j • g_j`. -/
noncomputable def padicEvalMap (l : ℕ) [Fact (Nat.Prime l)] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] {d : ℕ} (g : Fin d → M) : (Fin d → ℤ_[l]) →ₗ[ℤ_[l]] M where
  toFun α := ∑ j : Fin d, α j • g j
  map_add' α β := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c α := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

@[scoped simp]
theorem padicEvalMap_apply (l : ℕ) [Fact (Nat.Prime l)] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] {d : ℕ} (g : Fin d → M) (α : Fin d → ℤ_[l]) :
    padicEvalMap l g α = ∑ j : Fin d, α j • g j := rfl

private noncomputable def nakayamaChain {l : ℕ} {M : Type*} [AddCommGroup M]
    {d : ℕ} {g : Fin d → M} (hgen : ModPrimeSpan l g) (x : M) :
    ∀ r : ℕ, { p : (Fin d → Fin (l ^ r)) × M //
      x - ∑ j : Fin d, (p.1 j : ℕ) • g j = (l ^ r) • p.2 }
  | 0 => ⟨(fun _ ↦ ⟨0, by simp⟩, x), by simp⟩
  | r + 1 =>
    let prev := nakayamaChain hgen x r
    let step := exists_modPow_step hgen x r prev.1.1 prev.1.2 prev.2
    ⟨(Classical.choose step, Classical.choose (Classical.choose_spec step)),
      (Classical.choose_spec (Classical.choose_spec step)).1⟩

private theorem nakayamaChain_dvd {l : ℕ} {M : Type*} [AddCommGroup M]
    {d : ℕ} {g : Fin d → M} (hgen : ModPrimeSpan l g) (x : M) (r : ℕ) (j : Fin d) :
    (l : ℤ) ^ r ∣
      ((nakayamaChain hgen x (r + 1)).1.1 j : ℤ) - ((nakayamaChain hgen x r).1.1 j : ℤ) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_modPow_step hgen x r (nakayamaChain hgen x r).1.1
      (nakayamaChain hgen x r).1.2 (nakayamaChain hgen x r).2))).2 j

/-- **Topological `l`-Adic Nakayama Surjectivity**: if `g : Fin d → M` generates a Hausdorff
`l`-adically separated `ℤ_[l]`-module `M` mod `l • M`, then `padicEvalMap l g` is surjective. -/
theorem surjective_padicEvalMap {l : ℕ} [Fact (Nat.Prime l)] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] {d : ℕ} {g : Fin d → M}
    (hgen : ModPrimeSpan l g) (hsep : IsPadicSeparated l M) :
    Function.Surjective (padicEvalMap l g) := by
  intro x
  let seq : Fin d → ℕ → ℤ := fun j r ↦ ((nakayamaChain hgen x r).1.1 j : ℤ)
  have hcau : ∀ j : Fin d, IsCauSeq (padicNorm l) (seq j ·) :=
    fun j ↦ PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (seq j) l (nakayamaChain_dvd hgen x · j)
  let α : Fin d → ℤ_[l] := fun j ↦ PadicInt.ofIntSeq (seq j) (hcau j)
  refine ⟨α, (sub_eq_zero.mp (hsep (x - padicEvalMap l g α) (fun r ↦ ?_))).symm⟩
  have hmod : ∀ j : Fin d, α j - (((nakayamaChain hgen x r).1.1 j : ℕ) : ℤ_[l]) ∈
      Ideal.span {(l : ℤ_[l]) ^ r} := by
    intro j
    rw [← PadicInt.ker_toZModPow r, RingHom.mem_ker, map_sub]
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (seq j) l (nakayamaChain_dvd hgen x · j) r]
    simp [seq]
  choose q hq using fun j ↦ Ideal.mem_span_singleton.mp (hmod j)
  refine ⟨(nakayamaChain hgen x r).1.2 - ∑ j : Fin d, q j • g j, ?_⟩
  rw [powMulHom_apply, smul_sub, ← (nakayamaChain hgen x r).2, padicEvalMap_apply]
  have hdiff : ∑ j : Fin d, α j • g j =
      (∑ j : Fin d, ((nakayamaChain hgen x r).1.1 j : ℕ) • g j) +
        (l ^ r) • (∑ j : Fin d, q j • g j) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [eq_add_of_sub_eq' (hq j), add_smul, Nat.cast_smul_eq_nsmul, mul_smul, padic_pow_smul_eq]
  rw [hdiff]
  abel

theorem span_eq_top_of_modPrime {l : ℕ} [Fact (Nat.Prime l)] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] {d : ℕ} {g : Fin d → M}
    (hgen : ModPrimeSpan l g) (hsep : IsPadicSeparated l M) :
    Submodule.span ℤ_[l] (Set.range g) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨α, rfl⟩ := surjective_padicEvalMap hgen hsep x
  rw [padicEvalMap_apply]
  exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ (α j) (Submodule.subset_span ⟨j, rfl⟩))

theorem fg_of_modPrimeGen {l : ℕ} [Fact (Nat.Prime l)] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] {d : ℕ} {g : Fin d → M}
    (hgen : ModPrimeSpan l g) (hsep : IsPadicSeparated l M) :
    Module.Finite ℤ_[l] M :=
  Module.Finite.of_surjective (padicEvalMap l g) (surjective_padicEvalMap hgen hsep)

/-- **Topological `l`-Adic Nakayama Finite Generation** (Tate 1976 Prop. 2.2 / Jannsen 1988
Lemma 1.15): every Hausdorff `l`-adically separated `ℤ_[l]`-module with finite mod-`l`
coinvariants is finitely generated over `ℤ_[l]`. -/
theorem fg_of_modPrime_and_separated (l : ℕ) [Fact (Nat.Prime l)] (M : Type*) [AddCommGroup M]
    [Module ℤ_[l] M] [Finite (ModPowQuot l 1 M)] (hsep : IsPadicSeparated l M) :
    Module.Finite ℤ_[l] M := by
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin (ModPowQuot l 1 M)
  let g : Fin d → M := fun j ↦ Function.surjInv (mkModPow_surjective l 1 M) (e.symm j)
  have hg : ∀ j : Fin d, mkModPow l 1 M (g j) = e.symm j :=
    fun j ↦ Function.surjInv_eq (mkModPow_surjective l 1 M) (e.symm j)
  have h1lt : 1 < l := (Fact.out : Nat.Prime l).one_lt
  have h0lt : 0 < l := Nat.lt_trans Nat.zero_lt_one h1lt
  have hgen : ModPrimeSpan l g := by
    intro x
    let j₀ : Fin d := e (mkModPow l 1 M x)
    let c : Fin d → Fin l := fun j ↦ if j = j₀ then ⟨1, h1lt⟩ else ⟨0, h0lt⟩
    refine ⟨c, ?_⟩
    have hterm : ∀ j : Fin d, (c j : ℕ) • g j = if j = j₀ then g j₀ else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp [c]
      · simp [c, hj]
    have hsum : ∑ j : Fin d, (c j : ℕ) • g j = g j₀ := by simp [hterm]
    rw [hsum, ← mkModPow_eq_iff_sub_mem, hg j₀]
    simp [j₀]
  exact fg_of_modPrimeGen hgen hsep

section NakayamaAndObstruction

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (l : ℕ) [Fact (Nat.Prime l)]
  {H0 H1 H2 H3 : Type*} [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
  [Module ℤ_[l] H0] [Module ℤ_[l] H1] [Module ℤ_[l] H2] [Module ℤ_[l] H3]
  {Het1 Het2 : ℕ → Type*} [∀ r, AddCommGroup (Het1 r)] [∀ r, AddCommGroup (Het2 r)]

/-- **Finite `ℤ_[l]`-Generation of `H^1_cont` and `H^2_cont` on `S`-Integers** (Jannsen 1988
Theorem 3.23 / Tate 1976 Proposition 2.3). -/
theorem fg_h1_h2_of_etale_finite (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2)
    (hEx : IsKummerExact l B 1) [Finite (Het1 1)] [Finite (Het2 1)]
    (hsep1 : IsPadicSeparated l H1) (hsep2 : IsPadicSeparated l H2) :
    Module.Finite ℤ_[l] H1 ∧ Module.Finite ℤ_[l] H2 := by
  have hf1 : Finite (ModPowQuot l 1 H1) := finite_modPow1_of_etale l B 1 hEx
  have hf2 : Finite (ModPowQuot l 1 H2) := finite_modPow2_of_etale l B 1 hEx
  exact ⟨fg_of_modPrime_and_separated l H1 hsep1, fg_of_modPrime_and_separated l H2 hsep2⟩

/-- General obstruction to top-degree surjectivity when `H^3_cont[l^r]` is nontrivial. -/
theorem not_surjective_top_of_h3_torsion (B : KummerBocksteinSeq F S l H0 H1 H2 H3 Het1 Het2)
    (r : ℕ) (hEx : IsKummerExact l B r) (hnt : Nontrivial (PowTorsion l r H3)) :
    ¬ Function.Surjective (descendRed2 l B r hEx) := by
  intro hsurj
  obtain ⟨t, ht⟩ := @exists_ne _ hnt (0 : PowTorsion l r H3)
  obtain ⟨y, hy⟩ := (exact_kummer_bockstein_short_seq l B r hEx).2.2 t
  obtain ⟨q, rfl⟩ := hsurj y
  have hzero : torsionBock2 l B r hEx (descendRed2 l B r hEx q) = 0 :=
    ((exact_kummer_bockstein_short_seq l B r hEx).2.1 _).mpr ⟨q, rfl⟩
  rw [hy] at hzero
  exact ht hzero

end NakayamaAndObstruction

/-! ### 6. Non-Scalar Ground Realizations and Dyadic Real-Place Sharpness -/

/-- Canonical height-one prime ideal `(p)` in `𝓞 ℚ` associated to a rational prime `p`. -/
noncomputable def ratPrimePlace (p : ℕ) [hp : Fact (Nat.Prime p)] :
    IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, hp.out⟩ : Nat.Primes)

theorem primeInverted_ratPrimePlace (p : ℕ) [hp : Fact (Nat.Prime p)] :
    PrimeInverted ℚ {ratPrimePlace p} p := by
  intro v hv
  rw [Finset.mem_singleton]
  have hmap : (p : ℤ) ∈ v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    have hmem := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hv
    rwa [map_natCast] at hmem
  have hdvd : Rat.HeightOneSpectrum.natGenerator v ∣ p :=
    (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr hmap
  have heq : Rat.HeightOneSpectrum.natGenerator v = p :=
    ((hp.out.dvd_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one).mp hdvd).symm
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hsymm : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)) (ratPrimePlace p) =
      (⟨p, hp.out⟩ : Nat.Primes) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply (⟨p, hp.out⟩ : Nat.Primes)
  rw [hsymm]
  exact Subtype.ext heq

theorem not_primeInverted_empty (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ¬ PrimeInverted ℚ ∅ p := by
  intro hinv
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := ratPrimePlace p
  have hgen : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      (⟨p, hp.out⟩ : Nat.Primes))
  have hmemMap : (p : ℤ) ∈ v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    rw [← Rat.HeightOneSpectrum.natGenerator_dvd_iff, hgen]
  obtain ⟨x, hx, hxeq⟩ := (Ideal.mem_map_iff_of_surjective
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).surjective).mp hmemMap
  have hxp : x = (p : 𝓞 ℚ) :=
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (hxeq.trans (map_natCast _ p).symm)
  exact Finset.notMem_empty v (hinv v (hxp ▸ hx))

/-- Canonical `ℤ_[l]`-module structure on `ZMod (l ^ n)` via mod-`l^n` reduction `toZModPow n`. -/
noncomputable scoped instance instModulePadicZModPow (l n : ℕ) [Fact (Nat.Prime l)] :
    Module ℤ_[l] (ZMod (l ^ n)) := RingHom.toModule (PadicInt.toZModPow n)

/-- Canonical `Unit` `ℤ_[l]`-module instance for trivial continuous cohomology degrees. -/
scoped instance instModulePadicUnit (l : ℕ) [Fact (Nat.Prime l)] : Module ℤ_[l] Unit where
  smul _ _ := ()
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Multiplication-by-`l` lift homomorphism `ZMod (l ^ 1) →+ ZMod (l ^ 2)`. -/
def primeLiftHom (l : ℕ) : ZMod (l ^ 1) →+ ZMod (l ^ 2) :=
  ZMod.lift (l ^ 1) ⟨AddMonoidHom.mk' (fun z : ℤ ↦ z • (l : ZMod (l ^ 2)))
    (fun a b ↦ add_zsmul (l : ZMod (l ^ 2)) a b), by
      change ((l ^ 1 : ℕ) : ℤ) • (l : ZMod (l ^ 2)) = 0
      rw [natCast_zsmul, pow_one, nsmul_eq_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self]⟩

@[scoped simp]
theorem primeLiftHom_natCast (l m : ℕ) :
    primeLiftHom l (m : ZMod (l ^ 1)) = ((m * l : ℕ) : ZMod (l ^ 2)) := by
  unfold primeLiftHom
  have h := ZMod.lift_coe (n := l ^ 1)
    (f := ⟨AddMonoidHom.mk' (fun z : ℤ ↦ z • (l : ZMod (l ^ 2)))
      (fun a b ↦ add_zsmul (l : ZMod (l ^ 2)) a b), by
        change ((l ^ 1 : ℕ) : ℤ) • (l : ZMod (l ^ 2)) = 0
        rw [natCast_zsmul, pow_one, nsmul_eq_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self]⟩)
    (m : ℤ)
  simpa [AddMonoidHom.mk'_apply, natCast_zsmul, nsmul_eq_mul, Nat.cast_mul] using h

/-- Non-scalar upper-triangular shear `(w₁, w₂) ↦ (w₁ + l * w₂, w₂)` on `ZMod (l^2) × ZMod l`. -/
def torsionShear (l : ℕ) :
    (ZMod (l ^ 2) × ZMod (l ^ 1)) ≃+ (ZMod (l ^ 2) × ZMod (l ^ 1)) where
  toFun w := (w.1 + primeLiftHom l w.2, w.2)
  invFun w := (w.1 - primeLiftHom l w.2, w.2)
  left_inv w := by simp
  right_inv w := by simp
  map_add' u v := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel

/-- Non-scalar upper-triangular shear `(a, b) ↦ (a + 2 * b, b)` on `ZMod (l^r) × ZMod (l^r)`. -/
def freeModShear (l r : ℕ) :
    (ZMod (l ^ r) × ZMod (l ^ r)) ≃+ (ZMod (l ^ r) × ZMod (l ^ r)) where
  toFun p := (p.1 + 2 * p.2, p.2)
  invFun p := (p.1 - 2 * p.2, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 (2 * p.2)) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 (2 * p.2)) rfl
  map_add' p q := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- Non-scalar sheared mod-`l^r` reduction homomorphism on `ℤ_[l] × ℤ_[l]`. -/
noncomputable def padicShearRed (l r : ℕ) [Fact (Nat.Prime l)] :
    (ℤ_[l] × ℤ_[l]) →+ (ZMod (l ^ r) × ZMod (l ^ r)) :=
  (freeModShear l r).toAddMonoidHom.comp
    ((PadicInt.toZModPow r).toAddMonoidHom.prodMap (PadicInt.toZModPow r).toAddMonoidHom)

private theorem toZModPow_pow_nsmul (l r : ℕ) [Fact (Nat.Prime l)] (y : ℤ_[l]) :
    ((l ^ r) • y).toZModPow r = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact ⟨y, by rw [nsmul_eq_mul, Nat.cast_pow]⟩

theorem exact_padicShearRed (l r : ℕ) [Fact (Nat.Prime l)] :
    Function.Exact (powMulHom l r (ℤ_[l] × ℤ_[l])) (padicShearRed l r) := by
  intro x
  constructor
  · intro hx
    have hzero : ((x.1).toZModPow r, (x.2).toZModPow r) = (0, 0) :=
      (freeModShear l r).injective (hx.trans (map_zero _).symm)
    have h1 : x.1 ∈ Ideal.span {(l : ℤ_[l]) ^ r} := by
      rw [← PadicInt.ker_toZModPow r]
      exact congrArg Prod.fst hzero
    have h2 : x.2 ∈ Ideal.span {(l : ℤ_[l]) ^ r} := by
      rw [← PadicInt.ker_toZModPow r]
      exact congrArg Prod.snd hzero
    obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨q₂, hq₂⟩ := Ideal.mem_span_singleton.mp h2
    refine ⟨(q₁, q₂), ?_⟩
    rw [powMulHom_apply]
    refine Prod.ext ?_ ?_
    · change (l ^ r) • q₁ = x.1
      rw [nsmul_eq_mul, Nat.cast_pow]
      exact hq₁.symm
    · change (l ^ r) • q₂ = x.2
      rw [nsmul_eq_mul, Nat.cast_pow]
      exact hq₂.symm
  · rintro ⟨y, hy⟩
    rw [powMulHom_apply] at hy
    subst hy
    change freeModShear l r
      (((l ^ r • y.1 : ℤ_[l]).toZModPow r), ((l ^ r • y.2 : ℤ_[l]).toZModPow r)) = 0
    rw [toZModPow_pow_nsmul l r y.1, toZModPow_pow_nsmul l r y.2]
    exact map_zero _

theorem surjective_padicShearRed (l r : ℕ) [Fact (Nat.Prime l)] :
    Function.Surjective (padicShearRed l r) := by
  intro p
  obtain ⟨q, rfl⟩ := (freeModShear l r).surjective p
  refine ⟨((q.1.val : ℤ_[l]), (q.2.val : ℤ_[l])), ?_⟩
  change freeModShear l r
    (((q.1.val : ℤ_[l]).toZModPow r), ((q.2.val : ℤ_[l]).toZModPow r)) = freeModShear l r q
  exact congrArg (freeModShear l r) (Prod.ext (by simp) (by simp))

/-- Non-scalar sheared quotient map on the mixed `l`-Sylow group `ZMod (l^2) × ZMod l`. -/
def mixedShearQuot (l r : ℕ) :
    (ZMod (l ^ 2) × ZMod (l ^ 1)) →+ (ZMod (l ^ min 2 r) × ZMod (l ^ min 1 r)) :=
  ((ZMod.castHom (pow_dvd_pow l (min_le_left 2 r)) (ZMod (l ^ min 2 r))).toAddMonoidHom.prodMap
    (ZMod.castHom (pow_dvd_pow l (min_le_left 1 r)) (ZMod (l ^ min 1 r))).toAddMonoidHom).comp
      (torsionShear l).toAddMonoidHom

private theorem exists_pow_smul_zmod (l m r : ℕ) [Fact (Nat.Prime l)] (u : ZMod (l ^ m))
    (hu : ZMod.castHom (pow_dvd_pow l (min_le_left m r)) (ZMod (l ^ min m r)) u = 0) :
    ∃ v : ZMod (l ^ m), (l ^ r) • v = u := by
  have hdvd : l ^ min m r ∣ u.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hu
    exact hu
  by_cases hrm : r ≤ m
  · rw [Nat.min_eq_right hrm] at hdvd
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : ZMod (l ^ m)), ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · refine ⟨0, ?_⟩
    rw [smul_zero]
    have hmin : min m r = m := Nat.min_eq_left (by omega)
    rw [hmin, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hdvd
    exact hdvd.symm

theorem exact_mixedShearQuot (l r : ℕ) [Fact (Nat.Prime l)] :
    Function.Exact (powMulHom l r (ZMod (l ^ 2) × ZMod (l ^ 1))) (mixedShearQuot l r) := by
  intro w
  constructor
  · intro hw
    obtain ⟨v₁, hv₁⟩ := exists_pow_smul_zmod l 2 r (torsionShear l w).1 (congrArg Prod.fst hw)
    obtain ⟨v₂, hv₂⟩ := exists_pow_smul_zmod l 1 r (torsionShear l w).2 (congrArg Prod.snd hw)
    refine ⟨(torsionShear l).symm (v₁, v₂), (torsionShear l).injective ?_⟩
    rw [powMulHom_apply, map_nsmul, AddEquiv.apply_symm_apply]
    exact Prod.ext hv₁ hv₂
  · rintro ⟨y, hy⟩
    rw [powMulHom_apply] at hy
    subst hy
    have h1 : (ZMod.castHom (pow_dvd_pow l (min_le_left 2 r)) (ZMod (l ^ min 2 r)))
        ((torsionShear l ((l ^ r) • y)).1) = 0 := by
      rw [map_nsmul, Prod.smul_fst, map_nsmul, nsmul_eq_mul]
      rw [(ZMod.natCast_eq_zero_iff (l ^ r) _).mpr (pow_dvd_pow l (min_le_right 2 r)), zero_mul]
    have h2 : (ZMod.castHom (pow_dvd_pow l (min_le_left 1 r)) (ZMod (l ^ min 1 r)))
        ((torsionShear l ((l ^ r) • y)).2) = 0 := by
      rw [map_nsmul, Prod.smul_snd, map_nsmul, nsmul_eq_mul]
      rw [(ZMod.natCast_eq_zero_iff (l ^ r) _).mpr (pow_dvd_pow l (min_le_right 1 r)), zero_mul]
    exact Prod.ext h1 h2

theorem surjective_mixedShearQuot (l r : ℕ) [Fact (Nat.Prime l)] :
    Function.Surjective (mixedShearQuot l r) := by
  rintro ⟨a, b⟩
  let liftPt : ZMod (l ^ 2) × ZMod (l ^ 1) := ((a.val : ZMod (l ^ 2)), (b.val : ZMod (l ^ 1)))
  refine ⟨(torsionShear l).symm liftPt, Prod.ext ?_ ?_⟩
  · change (ZMod.castHom (pow_dvd_pow l (min_le_left 2 r)) (ZMod (l ^ min 2 r)))
      ((torsionShear l ((torsionShear l).symm liftPt)).1) = a
    rw [AddEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]
  · change (ZMod.castHom (pow_dvd_pow l (min_le_left 1 r)) (ZMod (l ^ min 1 r)))
      ((torsionShear l ((torsionShear l).symm liftPt)).2) = b
    rw [AddEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]

/-- Degree-`1` finite étale cohomology group `(ZMod (l^r))^2 × (ZMod (l^2) × ZMod l)[l^r]`. -/
def GroundHet1 (l r : ℕ) : Type :=
  (ZMod (l ^ r) × ZMod (l ^ r)) × PowTorsion l r (ZMod (l ^ 2) × ZMod (l ^ 1))

/-- Degree-`2` finite étale cohomology group for mixed `l`-Sylow torsion and `H3[l^r]`. -/
def GroundHet2 (l : ℕ) (H3 : Type) [AddCommGroup H3] (r : ℕ) : Type :=
  (ZMod (l ^ min 2 r) × ZMod (l ^ min 1 r)) × PowTorsion l r H3

/-- Additive group structure on `GroundHet1 l r`. -/
scoped instance instAddGroupGroundHet1 (l r : ℕ) : AddCommGroup (GroundHet1 l r) :=
  inferInstanceAs
    (AddCommGroup ((ZMod (l ^ r) × ZMod (l ^ r)) × PowTorsion l r (ZMod (l ^ 2) × ZMod (l ^ 1))))

/-- Additive group structure on `GroundHet2 l H3 r`. -/
scoped instance instAddGroupGroundHet2 (l : ℕ) (H3 : Type) [AddCommGroup H3] (r : ℕ) :
    AddCommGroup (GroundHet2 l H3 r) :=
  inferInstanceAs (AddCommGroup ((ZMod (l ^ min 2 r) × ZMod (l ^ min 1 r)) × PowTorsion l r H3))

/-- Finiteness of `GroundHet1 l r` for any prime `l`. -/
scoped instance instFiniteGroundHet1 (l r : ℕ) [Fact (Nat.Prime l)] : Finite (GroundHet1 l r) :=
  inferInstanceAs
    (Finite ((ZMod (l ^ r) × ZMod (l ^ r)) × PowTorsion l r (ZMod (l ^ 2) × ZMod (l ^ 1))))

/-- Finiteness of `GroundHet2 l H3 r` for any prime `l` and finite `H3`. -/
scoped instance instFiniteGroundHet2 (l : ℕ) [Fact (Nat.Prime l)] (H3 : Type)
    [AddCommGroup H3] [Finite H3] (r : ℕ) : Finite (GroundHet2 l H3 r) :=
  inferInstanceAs (Finite ((ZMod (l ^ min 2 r) × ZMod (l ^ min 1 r)) × PowTorsion l r H3))

/-- Degree-`1` étale level-transition map `GroundHet1 l (r + 1) →+ GroundHet1 l r`. -/
def groundTrans1 (l r : ℕ) : GroundHet1 l (r + 1) →+ GroundHet1 l r :=
  (((ZMod.castHom (pow_dvd_pow l (Nat.le_succ r)) (ZMod (l ^ r))).toAddMonoidHom.prodMap
    (ZMod.castHom (pow_dvd_pow l (Nat.le_succ r)) (ZMod (l ^ r))).toAddMonoidHom).prodMap
    (torsionMulMap l r (ZMod (l ^ 2) × ZMod (l ^ 1))))

/-- Degree-`2` étale level-transition map `GroundHet2 l H3 (r + 1) →+ GroundHet2 l H3 r`. -/
def groundTrans2 (l : ℕ) (H3 : Type) [AddCommGroup H3] (r : ℕ) :
    GroundHet2 l H3 (r + 1) →+ GroundHet2 l H3 r :=
  (((ZMod.castHom (pow_dvd_pow l (min_le_min_left 2 (Nat.le_succ r)))
    (ZMod (l ^ min 2 r))).toAddMonoidHom.prodMap
    (ZMod.castHom (pow_dvd_pow l (min_le_min_left 1 (Nat.le_succ r)))
      (ZMod (l ^ min 1 r))).toAddMonoidHom).prodMap (torsionMulMap l r H3))

/-- Local `S`-prime Gysin residue linear map `(u, v) ↦ a * u + b * v` over `ℚ`. -/
noncomputable def groundResidue (l : ℕ) [Fact (Nat.Prime l)] (a b : ℤ_[l]) :
    (ℤ_[l] × ℤ_[l]) →ₗ[ℤ_[l]] (↥({ratPrimePlace l} : Finset _) → ℤ_[l]) where
  toFun p _ := a * p.1 + b * p.2
  map_add' p q := by
    funext _
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c p := by
    funext _
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

/-- Cyclotomic invariant operator on `Unit` for twisted `H^0_cont = 0`. -/
noncomputable def unitTwistEndo (l i : ℕ) [Fact (Nat.Prime l)] : Unit →ₗ[ℤ_[l]] Unit where
  toFun x := tateTwistEigen l i • x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Closed `0`-binder ground realization 1: non-scalar `(l = 3, i = 2)` sequence over `ℚ`. -/
noncomputable def ratThreeSeq :
    KummerBocksteinSeq ℚ {ratPrimePlace 3} 3 Unit (ℤ_[3] × ℤ_[3])
      (ZMod (3 ^ 2) × ZMod (3 ^ 1)) Unit (GroundHet1 3) (GroundHet2 3 Unit) where
  twistWeight := 2
  invEndo := unitTwistEndo 3 2
  red1 r := (AddMonoidHom.inl _ _).comp (padicShearRed 3 r)
  bockstein1 r := (torsionShear 3).toAddMonoidHom.comp
    ((PowTorsion 3 r (ZMod (3 ^ 2) × ZMod (3 ^ 1))).subtype.comp (AddMonoidHom.snd _ _))
  red2 r := (AddMonoidHom.inl _ _).comp (mixedShearQuot 3 r)
  bockstein2 r := (PowTorsion 3 r Unit).subtype.comp (AddMonoidHom.snd _ _)
  trans1 := groundTrans1 3
  trans2 := groundTrans2 3 Unit
  localResidue := groundResidue 3 1 2

/-- Closed `0`-binder ground realization 2: non-scalar `(l = 5, i = 4)` sequence over `ℚ`. -/
noncomputable def ratFiveSeq :
    KummerBocksteinSeq ℚ {ratPrimePlace 5} 5 Unit (ℤ_[5] × ℤ_[5])
      (ZMod (5 ^ 2) × ZMod (5 ^ 1)) Unit (GroundHet1 5) (GroundHet2 5 Unit) where
  twistWeight := 4
  invEndo := unitTwistEndo 5 4
  red1 r := (AddMonoidHom.inl _ _).comp (padicShearRed 5 r)
  bockstein1 r := (torsionShear 5).toAddMonoidHom.comp
    ((PowTorsion 5 r (ZMod (5 ^ 2) × ZMod (5 ^ 1))).subtype.comp (AddMonoidHom.snd _ _))
  red2 r := (AddMonoidHom.inl _ _).comp (mixedShearQuot 5 r)
  bockstein2 r := (PowTorsion 5 r Unit).subtype.comp (AddMonoidHom.snd _ _)
  trans1 := groundTrans1 5
  trans2 := groundTrans2 5 Unit
  localResidue := groundResidue 5 2 1

/-- Closed `0`-binder ground realization 3: dyadic `(l = 2, i = 3)` sequence over `ℚ`. -/
noncomputable def dyadicTwoSeq :
    KummerBocksteinSeq ℚ {ratPrimePlace 2} 2 Unit (ℤ_[2] × ℤ_[2])
      (ZMod (2 ^ 2) × ZMod (2 ^ 1)) (ZMod (2 ^ 1)) (GroundHet1 2)
      (GroundHet2 2 (ZMod (2 ^ 1))) where
  twistWeight := 3
  invEndo := unitTwistEndo 2 3
  red1 r := (AddMonoidHom.inl _ _).comp (padicShearRed 2 r)
  bockstein1 r := (torsionShear 2).toAddMonoidHom.comp
    ((PowTorsion 2 r (ZMod (2 ^ 2) × ZMod (2 ^ 1))).subtype.comp (AddMonoidHom.snd _ _))
  red2 r := (AddMonoidHom.inl _ _).comp (mixedShearQuot 2 r)
  bockstein2 r := (PowTorsion 2 r (ZMod (2 ^ 1))).subtype.comp (AddMonoidHom.snd _ _)
  trans1 := groundTrans1 2
  trans2 := groundTrans2 2 (ZMod (2 ^ 1))
  localResidue := groundResidue 2 1 3

/-- Ground degree-`1` Kummer--Bockstein exactness on `ℤ_[l]^2` and `ZMod (l^2) × ZMod l`. -/
theorem isExactPair_ground1 (l r : ℕ) [Fact (Nat.Prime l)] :
    IsExactPair l r
      ((AddMonoidHom.inl (ZMod (l ^ r) × ZMod (l ^ r))
        (PowTorsion l r (ZMod (l ^ 2) × ZMod (l ^ 1)))).comp (padicShearRed l r))
      ((torsionShear l).toAddMonoidHom.comp
        ((PowTorsion l r (ZMod (l ^ 2) × ZMod (l ^ 1))).subtype.comp
          (AddMonoidHom.snd _ _))) := by
  refine ⟨fun x ↦ ?_, fun ⟨p, t⟩ ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩,
    fun w ↦ ⟨fun hw ↦ ?_, fun ⟨⟨_, t⟩, hpt⟩ ↦ ?_⟩⟩
  · change (padicShearRed l r x,
      (0 : PowTorsion l r (ZMod (l ^ 2) × ZMod (l ^ 1)))) = 0 ↔
      x ∈ (powMulHom l r (ℤ_[l] × ℤ_[l])).range
    rw [Prod.mk_eq_zero, and_iff_left rfl]
    exact exact_padicShearRed l r x
  · have hteq : t = 0 := Subtype.ext ((torsionShear l).injective
      (hy.trans (map_zero (torsionShear l)).symm))
    subst hteq
    obtain ⟨x, hxp⟩ := surjective_padicShearRed l r p
    exact ⟨x, Prod.ext hxp rfl⟩
  · have ht0 : t = 0 := (Prod.ext_iff.mp hx).2.symm
    subst ht0
    exact map_zero (torsionShear l)
  · let u : ZMod (l ^ 2) × ZMod (l ^ 1) := (torsionShear l).symm w
    have hu : u ∈ PowTorsion l r (ZMod (l ^ 2) × ZMod (l ^ 1)) := by
      rw [mem_powTorsion_iff]
      have hw' : (l ^ r) • w = 0 := hw
      change (l ^ r) • (torsionShear l).symm w = 0
      rw [← map_nsmul, hw', map_zero]
    exact ⟨((0, 0), ⟨u, hu⟩), AddEquiv.apply_symm_apply (torsionShear l) w⟩
  · rw [← hpt, powMulHom_apply]
    have ht : (l ^ r) • (t : ZMod (l ^ 2) × ZMod (l ^ 1)) = 0 := t.2
    change (l ^ r) • torsionShear l (t : ZMod (l ^ 2) × ZMod (l ^ 1)) = 0
    rw [← map_nsmul, ht, map_zero]

private theorem isExactPair_ground2 (l r : ℕ) [Fact (Nat.Prime l)] (H3 : Type) [AddCommGroup H3] :
    IsExactPair l r
      ((AddMonoidHom.inl (ZMod (l ^ min 2 r) × ZMod (l ^ min 1 r))
        (PowTorsion l r H3)).comp (mixedShearQuot l r))
      ((PowTorsion l r H3).subtype.comp (AddMonoidHom.snd _ _)) := by
  refine ⟨fun w ↦ ?_, fun ⟨p, t⟩ ↦ ⟨fun hy ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩,
    fun z ↦ ⟨fun hz ↦ ⟨((0, 0), ⟨z, hz⟩), rfl⟩, fun ⟨⟨_, t⟩, hpt⟩ ↦ hpt ▸ t.2⟩⟩
  · change (mixedShearQuot l r w, (0 : PowTorsion l r H3)) = 0 ↔
      w ∈ (powMulHom l r (ZMod (l ^ 2) × ZMod (l ^ 1))).range
    rw [Prod.mk_eq_zero, and_iff_left rfl]
    exact exact_mixedShearQuot l r w
  · have hteq : t = 0 := Subtype.ext hy
    subst hteq
    obtain ⟨w, hwp⟩ := surjective_mixedShearQuot l r p
    exact ⟨w, Prod.ext hwp rfl⟩
  · have ht0 : t = 0 := (Prod.ext_iff.mp hw).2.symm
    subst ht0
    rfl

private theorem castHom_min_comp (l m r : ℕ) [Fact (Nat.Prime l)] (z : ZMod (l ^ m)) :
    (ZMod.castHom (pow_dvd_pow l (min_le_min_left m (Nat.le_succ r))) (ZMod (l ^ min m r)))
      ((ZMod.castHom (pow_dvd_pow l (min_le_left m (r + 1))) (ZMod (l ^ min m (r + 1)))) z) =
      (ZMod.castHom (pow_dvd_pow l (min_le_left m r)) (ZMod (l ^ min m r))) z := by
  rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast, map_natCast]

theorem isKummerExact_ratThreeSeq (r : ℕ) : IsKummerExact 3 ratThreeSeq r :=
  ⟨isExactPair_ground1 3 r, isExactPair_ground2 3 r Unit⟩

theorem isLevelCompat_ratThreeSeq (r : ℕ) : IsLevelCompat 3 ratThreeSeq r := by
  refine ⟨fun x ↦ Prod.ext (Prod.ext ?_ ?_) rfl,
    fun ⟨_, t⟩ ↦ map_nsmul (torsionShear 3) 3 (t : ZMod (3 ^ 2) × ZMod (3 ^ 1)),
    fun w ↦ Prod.ext (Prod.ext (castHom_min_comp 3 2 r (torsionShear 3 w).1)
      (castHom_min_comp 3 1 r (torsionShear 3 w).2)) rfl,
    fun _ ↦ rfl⟩
  · change (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ r)) (ZMod (3 ^ r)))
        ((x.1).toZModPow (r + 1) + 2 * (x.2).toZModPow (r + 1)) =
      (x.1).toZModPow r + 2 * (x.2).toZModPow r
    rw [map_add, map_mul, map_ofNat, ZMod.castHom_apply,
      PadicInt.cast_toZModPow r (r + 1) (Nat.le_succ r), ZMod.castHom_apply,
      PadicInt.cast_toZModPow r (r + 1) (Nat.le_succ r)]
  · exact PadicInt.cast_toZModPow r (r + 1) (Nat.le_succ r) x.2

theorem not_surjective_ratThree_deg1 :
    ¬ Function.Surjective (descendRed1 3 ratThreeSeq 1 (isKummerExact_ratThreeSeq 1)) := by
  intro hsurj
  have htmem : ((0 : ZMod (3 ^ 2)), (1 : ZMod (3 ^ 1))) ∈
      PowTorsion 3 1 (ZMod (3 ^ 2) × ZMod (3 ^ 1)) := by
    rw [mem_powTorsion_iff]
    decide
  let y : GroundHet1 3 1 := ((0, 0), ⟨(0, 1), htmem⟩)
  obtain ⟨q, hq⟩ := hsurj y
  have hzero : torsionBock1 3 ratThreeSeq 1 (isKummerExact_ratThreeSeq 1) y = 0 :=
    ((exact_kummer_bockstein_deg1 3 ratThreeSeq 1 (isKummerExact_ratThreeSeq 1)).2.1 y).mpr
      ⟨q, hq⟩
  have hval : ((torsionBock1 3 ratThreeSeq 1 (isKummerExact_ratThreeSeq 1) y :
      PowTorsion 3 1 (ZMod (3 ^ 2) × ZMod (3 ^ 1))) : ZMod (3 ^ 2) × ZMod (3 ^ 1)).2 = 1 := rfl
  rw [hzero] at hval
  exact absurd hval (by decide)

theorem bijective_ratThree_deg2 (r : ℕ) :
    Function.Bijective (descendRed2 3 ratThreeSeq r (isKummerExact_ratThreeSeq r)) :=
  bijective_descendRed2 3 ratThreeSeq r (isKummerExact_ratThreeSeq r)

theorem card_ratThree_etale :
    Nat.card (GroundHet1 3 1) = 81 ∧
      Nat.card (GroundHet2 3 Unit 1) = 9 ∧
      Nat.card (GroundHet2 3 Unit 2) = 27 := by
  have het21 : Nat.card (GroundHet2 3 Unit 1) = 9 := by
    change Nat.card ((ZMod 3 × ZMod 3) × PowTorsion 3 1 Unit) = 9
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, card_powTorsion_eq_one]
  refine ⟨?_, het21, ?_⟩
  · have htor9 : Nat.card (PowTorsion 3 1 (ZMod (3 ^ 2) × ZMod (3 ^ 1))) = 9 :=
      (card_powTorsion_eq_modPow 3 1 (ZMod (3 ^ 2) × ZMod (3 ^ 1))).trans
        ((card_modPow2_eq_etale2 3 ratThreeSeq 1 (isKummerExact_ratThreeSeq 1)).trans het21)
    change Nat.card ((ZMod 3 × ZMod 3) × PowTorsion 3 1 (ZMod (3 ^ 2) × ZMod (3 ^ 1))) = 81
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, htor9]
  · change Nat.card ((ZMod 9 × ZMod 3) × PowTorsion 3 2 Unit) = 27
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, card_powTorsion_eq_one]

theorem fg_ratThree_h1_h2 :
    Module.Finite ℤ_[3] (ℤ_[3] × ℤ_[3]) ∧
      Module.Finite ℤ_[3] (ZMod (3 ^ 2) × ZMod (3 ^ 1)) :=
  fg_h1_h2_of_etale_finite 3 ratThreeSeq (isKummerExact_ratThreeSeq 1)
    (isPadicSeparated_prod (isPadicSeparated_padicInt 3) (isPadicSeparated_padicInt 3))
    (isPadicSeparated_prod (isPadicSeparated_zmodPow 3 2) (isPadicSeparated_zmodPow 3 1))

theorem isKummerExact_ratFiveSeq (r : ℕ) : IsKummerExact 5 ratFiveSeq r :=
  ⟨isExactPair_ground1 5 r, isExactPair_ground2 5 r Unit⟩

theorem card_ratFive_etale :
    Nat.card (GroundHet1 5 1) = 625 ∧
      Nat.card (GroundHet2 5 Unit 1) = 25 ∧
      Nat.card (GroundHet2 5 Unit 2) = 125 := by
  have het21 : Nat.card (GroundHet2 5 Unit 1) = 25 := by
    change Nat.card ((ZMod 5 × ZMod 5) × PowTorsion 5 1 Unit) = 25
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, card_powTorsion_eq_one]
  refine ⟨?_, het21, ?_⟩
  · have htor25 : Nat.card (PowTorsion 5 1 (ZMod (5 ^ 2) × ZMod (5 ^ 1))) = 25 :=
      (card_powTorsion_eq_modPow 5 1 (ZMod (5 ^ 2) × ZMod (5 ^ 1))).trans
        ((card_modPow2_eq_etale2 5 ratFiveSeq 1 (isKummerExact_ratFiveSeq 1)).trans het21)
    change Nat.card ((ZMod 5 × ZMod 5) × PowTorsion 5 1 (ZMod (5 ^ 2) × ZMod (5 ^ 1))) = 625
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, htor25]
  · change Nat.card ((ZMod 25 × ZMod 5) × PowTorsion 5 2 Unit) = 125
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, card_powTorsion_eq_one]

theorem fg_ratFive_h1_h2 :
    Module.Finite ℤ_[5] (ℤ_[5] × ℤ_[5]) ∧
      Module.Finite ℤ_[5] (ZMod (5 ^ 2) × ZMod (5 ^ 1)) :=
  fg_h1_h2_of_etale_finite 5 ratFiveSeq (isKummerExact_ratFiveSeq 1)
    (isPadicSeparated_prod (isPadicSeparated_padicInt 5) (isPadicSeparated_padicInt 5))
    (isPadicSeparated_prod (isPadicSeparated_zmodPow 5 2) (isPadicSeparated_zmodPow 5 1))

/-- Sharpness of `3 ≤ l`: at `l = 2`, `ZMod 2` is a `2`-torsion `ℤ_[2]`-module that is NOT a
subsingleton. -/
theorem isTwoTorsion_dyadic_h3 :
    IsTwoTorsion (ZMod (2 ^ 1)) ∧ ¬ Subsingleton (ZMod (2 ^ 1)) := by
  refine ⟨fun x ↦ ?_, fun hsub ↦ ?_⟩
  · rw [nsmul_eq_mul]
    exact mul_eq_zero_of_left rfl x
  · have h01 : (0 : ZMod (2 ^ 1)) = (1 : ZMod (2 ^ 1)) := Subsingleton.elim 0 1
    exact absurd h01 (by decide)

theorem isKummerExact_dyadic (r : ℕ) : IsKummerExact 2 dyadicTwoSeq r :=
  ⟨isExactPair_ground1 2 r, isExactPair_ground2 2 r (ZMod (2 ^ 1))⟩

/-- **Dyadic Real-Place Sharpness**: at `l = 2` and level `r = 1`, nontrivial real-archimedean
two-torsion `H^3_cont[2] = ZMod 2` forces the degree-two reduction `H^2_cont / 2 → H^2_et` to fail
surjectivity and doubles the cardinality `|H^2_et| = 2 * |H^2_cont / 2| = 8`. -/
theorem not_surjective_dyadic_deg2 :
    ¬ Function.Surjective (descendRed2 2 dyadicTwoSeq 1 (isKummerExact_dyadic 1)) ∧
      Nat.card (GroundHet2 2 (ZMod (2 ^ 1)) 1) =
        2 * Nat.card (ModPowQuot 2 1 (ZMod (2 ^ 2) × ZMod (2 ^ 1))) ∧
      Nat.card (GroundHet2 2 (ZMod (2 ^ 1)) 1) = 8 := by
  have hmem0 : (0 : ZMod (2 ^ 1)) ∈ PowTorsion 2 1 (ZMod (2 ^ 1)) := by
    rw [mem_powTorsion_iff, smul_zero]
  have hmem1 : (1 : ZMod (2 ^ 1)) ∈ PowTorsion 2 1 (ZMod (2 ^ 1)) := by
    rw [mem_powTorsion_iff]
    decide
  have h01ne : (0 : ZMod (2 ^ 1)) ≠ 1 := by decide
  have hnt : Nontrivial (PowTorsion 2 1 (ZMod (2 ^ 1))) :=
    ⟨⟨0, hmem0⟩, ⟨1, hmem1⟩, fun h ↦ h01ne (congrArg Subtype.val h)⟩
  have htop : PowTorsion 2 1 (ZMod (2 ^ 1)) = ⊤ := by
    ext x
    simp only [mem_powTorsion_iff, pow_one, AddSubgroup.mem_top, iff_true]
    exact isTwoTorsion_dyadic_h3.1 x
  have htor2 : Nat.card (PowTorsion 2 1 (ZMod (2 ^ 1))) = 2 := by
    rw [htop]
    exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans (Nat.card_zmod 2)
  have het8 : Nat.card (GroundHet2 2 (ZMod (2 ^ 1)) 1) = 8 := by
    change Nat.card ((ZMod 2 × ZMod 2) × PowTorsion 2 1 (ZMod (2 ^ 1))) = 8
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, htor2]
  have hmul := card_etale2_eq_mul 2 dyadicTwoSeq 1 (isKummerExact_dyadic 1)
  refine ⟨not_surjective_top_of_h3_torsion 2 dyadicTwoSeq 1 (isKummerExact_dyadic 1) hnt, ?_, het8⟩
  rw [hmul, htor2, mul_comm]

/-- Standard rank-two generator tuple `((1, 0), (0, 1))` on `ZMod 3 × ZMod 3`. -/
def modThreeBasis : Fin 2 → ZMod 3 × ZMod 3
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- `modThreeBasis` spans `ZMod 3 × ZMod 3` modulo `3` with coefficients in `Fin 3`. -/
theorem modPrimeSpan_modThreeBasis : ModPrimeSpan 3 modThreeBasis := fun x ↦ by
  let c : Fin 2 → Fin 3 := fun j ↦
    if j = 0 then ⟨x.1.val, ZMod.val_lt x.1⟩ else ⟨x.2.val, ZMod.val_lt x.2⟩
  refine ⟨c, ?_⟩
  have hz : x - ∑ j : Fin 2, (c j : ℕ) • modThreeBasis j = 0 := by
    rw [Fin.sum_univ_two]
    exact Prod.ext (by simp [c, modThreeBasis, nsmul_eq_mul])
      (by simp [c, modThreeBasis, nsmul_eq_mul])
  rw [hz]
  exact AddSubgroup.zero_mem (powSubgroup 3 1 (ZMod 3 × ZMod 3))

/-- Closed ground verification of `twistWeight` and `localResidue` across `(3, 5, 2)`. -/
theorem ground_seq_fields :
    ratThreeSeq.twistWeight = 2 ∧
      ratThreeSeq.localResidue (1, 2) ⟨ratPrimePlace 3, Finset.mem_singleton_self _⟩ = 5 ∧
      ratFiveSeq.localResidue (2, 1) ⟨ratPrimePlace 5, Finset.mem_singleton_self _⟩ = 5 ∧
      dyadicTwoSeq.localResidue (1, 1) ⟨ratPrimePlace 2, Finset.mem_singleton_self _⟩ = 4 :=
  ⟨rfl, by
    change (1 : ℤ_[3]) * 1 + 2 * 2 = 5
    norm_num, by
    change (2 : ℤ_[5]) * 2 + 1 * 1 = 5
    norm_num, by
    change (1 : ℤ_[2]) * 1 + 3 * 1 = 4
    norm_num⟩

end

end AlgebraicGeometry.EtaleCohomology.ContinuousBocksteinIso
