module

public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.Defs
public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.PermutationIso
public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.SubmoduleLattice
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Support

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# $p$-Power Torsion Modules, Fixed-Point Support, Localized Length, and Thick Closure

This module develops uniformly $p$-power torsion additive commutative monoids and $G$-invariant
submodules with induced submodule and quotient actions, proves nonvanishing $p$-group fixed points
and prime support equality $\mathrm{Supp}_R(M^G) = \mathrm{Supp}_R(M)$, establishes finiteness and
strict localized composition-length decrease at minimal support primes for finitely generated
Noetherian modules, and proves that every $G$-invariant submodule of a uniformly $p$-power torsion
Noetherian $R[G]$-module over a finite $p$-group belongs to the trivial-action thick closure,
together with explicit $\mathfrak{S}_2$ positive and negative witnesses.

## Main declarations

- `MulAction.IsPPowerTorsionModule`, `MulAction.isPPowerTorsionModule_congr`,
  `MulAction.IsPPowerTorsionModule.submodule`, `MulAction.IsPPowerTorsionModule.quotient`,
  `MulAction.IsPPowerTorsionModule.pi`, `MulAction.isPPowerTorsionModule_zmod`,
  `MulAction.not_isPPowerTorsionModule_int`.
- `MulAction.IsGInvariantSubmodule`, `MulAction.IsGInvariantSubmodule.submoduleDistribMulAction`,
  `MulAction.IsGInvariantSubmodule.quotientDistribMulAction`,
  `MulAction.IsGInvariantSubmodule.quotient_smulCommClass`.
- `MulAction.exists_ne_zero_mem_fixedPoints_of_prime_smul_eq_zero`,
  `MulAction.exists_ne_zero_mem_fixedPoints_of_prime_pow_smul_eq_zero`,
  `MulAction.fixedPointsSubmodule_ne_bot_of_isPPowerTorsionModule`,
  `MulAction.support_fixedPointsSubmodule_eq`.
- `MulAction.IsMinimalSupportPrime`, `MulAction.localizedLength`,
  `MulAction.localizedLength_lt_top_of_minimal_support`,
  `MulAction.localizedLength_quotient_lt_of_mem_support`,
  `MulAction.localizedLength_quotient_fixedPointsSubmodule_lt`,
  `MulAction.localizedLength_quotient_fixedPointsSubmodule_lt_and_lt_top`.
- `MulAction.InTrivialActionThickClosure`, `MulAction.trivialActionStepSubmodule`,
  `MulAction.IsGInvariantSubmodule.inTrivialActionThickClosure_of_isPPowerTorsion`,
  `MulAction.IsGInvariantSubmodule.inTrivialActionThickClosure_of_isNoetherianRing`,
  `MulAction.inTrivialActionThickClosure_top_perm_fin_two_zmod_two`,
  `MulAction.not_inTrivialActionThickClosure_top_perm_fin_two_zmod_three`.
-/

@[expose] public section

namespace MulAction

section PPowerTorsionFixedPointsAndSupport
section PPowerTorsion
/-- An additive commutative monoid $M$ is uniformly $p$-power torsion if $\exists n \in \mathbb{N}$
such that $p^n \cdot m = 0$ for all $m \in M$. -/
def IsPPowerTorsionModule (p : ℕ) (M : Type*) [AddCommMonoid M] : Prop :=
  ∃ n : ℕ, ∀ m : M, (p ^ n) • m = 0

/-- Unfolding equivalence for `MulAction.IsPPowerTorsionModule`. -/
@[simp, grind =] lemma isPPowerTorsionModule_iff (p : ℕ) (M : Type*) [AddCommMonoid M] :
    IsPPowerTorsionModule p M ↔ ∃ n : ℕ, ∀ m : M, (p ^ n) • m = 0 := Iff.rfl

/-- Additive equivalence preserves `MulAction.IsPPowerTorsionModule`. -/
theorem isPPowerTorsionModule_congr {p : ℕ} {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) : IsPPowerTorsionModule p M ↔ IsPPowerTorsionModule p N :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun y ↦ by rw [← e.apply_symm_apply y, ← map_nsmul, hn, map_zero]⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, fun x ↦ e.injective (by rw [map_nsmul, hn, map_zero])⟩⟩

/-- Submodules of uniformly $p$-power torsion modules are uniformly $p$-power torsion. -/
theorem IsPPowerTorsionModule.submodule {p : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (hM : IsPPowerTorsionModule p M) (N : Submodule R M) :
    IsPPowerTorsionModule p N := let ⟨n, hn⟩ := hM; ⟨n, fun x ↦ Subtype.ext (hn x.1)⟩

/-- Quotients of uniformly $p$-power torsion modules are uniformly $p$-power torsion. -/
theorem IsPPowerTorsionModule.quotient {p : ℕ} {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (hM : IsPPowerTorsionModule p M) (N : Submodule R M) :
    IsPPowerTorsionModule p (M ⧸ N) :=
  let ⟨n, hn⟩ := hM
  ⟨n, fun y ↦ Submodule.Quotient.induction_on N y fun x ↦ by
    rw [← Submodule.Quotient.mk_smul, hn x, Submodule.Quotient.mk_zero]⟩

/-- Finite products of uniformly $p$-power torsion monoids are uniformly $p$-power torsion. -/
theorem IsPPowerTorsionModule.pi {p : ℕ} {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] (h : ∀ i, IsPPowerTorsionModule p (M i)) :
    IsPPowerTorsionModule p ((i : ι) → M i) := by
  cases nonempty_fintype ι; choose n hn using h
  refine ⟨Finset.univ.sup n, fun f ↦ funext fun i ↦ ?_⟩
  rw [Pi.smul_apply, Pi.zero_apply, ← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i)),
    pow_add, mul_smul, hn i, smul_zero]

/-- For any $p \in \mathbb{N}$, $\mathbb{Z}/p\mathbb{Z}$ is uniformly $p$-power torsion. -/
theorem isPPowerTorsionModule_zmod (p : ℕ) : IsPPowerTorsionModule p (ZMod p) :=
  ⟨1, fun _ ↦ by simp [CharP.cast_eq_zero]⟩

/-- For any prime $p$, $\mathbb{Z}$ is not uniformly $p$-power torsion. -/
theorem not_isPPowerTorsionModule_int {p : ℕ} (hp : p.Prime) : ¬ IsPPowerTorsionModule p ℤ := by
  rintro ⟨n, hn⟩; have h1 := hn (1 : ℤ); rw [nsmul_one] at h1
  exact pow_ne_zero n hp.ne_zero (Int.natCast_eq_zero.mp h1)
end PPowerTorsion

section InvariantSubmodule
/-- An $R$-submodule $N \le M$ is $G$-invariant if $\forall g \in G,\, \forall x \in N,\,
g \cdot x \in N$. -/
def IsGInvariantSubmodule (G : Type*) [Monoid G] {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [DistribMulAction G M] (N : Submodule R M) : Prop :=
  ∀ (g : G), ∀ x ∈ N, g • x ∈ N

@[simp, grind =] lemma isGInvariantSubmodule_iff {G R M : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] {N : Submodule R M} :
    IsGInvariantSubmodule G N ↔ ∀ (g : G), ∀ x ∈ N, g • x ∈ N := Iff.rfl

/-- The zero submodule $\bot \le M$ is $G$-invariant. -/
theorem IsGInvariantSubmodule.bot {G R M : Type*} [Monoid G] [Semiring R] [AddCommMonoid M]
    [Module R M] [DistribMulAction G M] : IsGInvariantSubmodule G (⊥ : Submodule R M) := by
  intro g x hx; rw [Submodule.mem_bot] at hx ⊢; rw [hx, smul_zero]

/-- The ambient submodule $\top \le M$ is $G$-invariant. -/
theorem IsGInvariantSubmodule.top {G R M : Type*} [Monoid G] [Semiring R] [AddCommMonoid M]
    [Module R M] [DistribMulAction G M] : IsGInvariantSubmodule G (⊤ : Submodule R M) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The intersection of two $G$-invariant submodules is $G$-invariant. -/
theorem IsGInvariantSubmodule.inf {G R M : Type*} [Monoid G] [Semiring R] [AddCommMonoid M]
    [Module R M] [DistribMulAction G M] {N₁ N₂ : Submodule R M}
    (h₁ : IsGInvariantSubmodule G N₁) (h₂ : IsGInvariantSubmodule G N₂) :
    IsGInvariantSubmodule G (N₁ ⊓ N₂) := fun g x ⟨hx₁, hx₂⟩ ↦ ⟨h₁ g x hx₁, h₂ g x hx₂⟩

/-- Restricted distributive $G$-action on a $G$-invariant submodule $N \le M$. -/
@[instance_reducible]
def IsGInvariantSubmodule.submoduleDistribMulAction {G R M : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid M] [Module R M] [DistribMulAction G M] {N : Submodule R M}
    (hN : IsGInvariantSubmodule G N) : DistribMulAction G N where
  smul g x := ⟨g • x.1, hN g x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x₁ x₂ := Subtype.ext (smul_add g x₁.1 x₂.1)

/-- Quotient distributive $G$-action on $M / N$ for a $G$-invariant submodule $N \le M$. -/
@[instance_reducible]
def IsGInvariantSubmodule.quotientDistribMulAction {G R M : Type*} [Group G] [Ring R]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] {N : Submodule R M}
    (hN : IsGInvariantSubmodule G N) : DistribMulAction G (M ⧸ N) where
  smul g := QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup
    (DistribMulAction.toAddMonoidEnd G M g) (hN g)
  one_smul := Quotient.ind' fun x ↦ congrArg Submodule.Quotient.mk (one_smul G x)
  mul_smul g₁ g₂ := Quotient.ind' fun x ↦ congrArg Submodule.Quotient.mk (mul_smul g₁ g₂ x)
  smul_zero g := map_zero (QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup
    (DistribMulAction.toAddMonoidEnd G M g) (hN g))
  smul_add g := map_add (QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup
    (DistribMulAction.toAddMonoidEnd G M g) (hN g))

/-- Quotient $G$-action and $R$-scalar multiplication commute on $M / N$. -/
theorem IsGInvariantSubmodule.quotient_smulCommClass {G R M : Type*} [Group G] [Ring R]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    {N : Submodule R M} (hN : IsGInvariantSubmodule G N) :
    @SMulCommClass G R (M ⧸ N) hN.quotientDistribMulAction.toSMul inferInstance :=
  @SMulCommClass.mk G R (M ⧸ N) hN.quotientDistribMulAction.toSMul inferInstance
    fun g r ↦ Quotient.ind' fun x ↦ congrArg Submodule.Quotient.mk (smul_comm g r x)
end InvariantSubmodule

section PGroupFixedPoints
variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
/-- If a finite $p$-group $G$ acts additively on $M$ and $0 \neq y \in M$ satisfies $p \cdot y = 0$,
then $M$ contains a nonzero $G$-fixed element. -/
theorem exists_ne_zero_mem_fixedPoints_of_prime_smul_eq_zero [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) {y : M} (hy : y ≠ 0) (hpy : p • y = 0) :
    ∃ z : M, (∀ g : G, g • z = z) ∧ z ≠ 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩; cases nonempty_fintype G
  have hpy_orbit (g : G) : p • (g • y) = 0 := by rw [← smul_comm, hpy, smul_zero]
  have hmod_smul (a b : ZMod p) (g : G) :
      (a + b).val • (g • y) = a.val • (g • y) + b.val • (g • y) := by
    have h := congrArg (· • (g • y)) (Nat.div_add_mod (a.val + b.val) p)
    rw [add_smul, mul_smul, smul_comm p, hpy_orbit g, smul_zero, zero_add, add_smul] at h
    rw [ZMod.val_add, h]
  let φ : (G → ZMod p) →+ M :=
    { toFun := fun f ↦ ∑ g : G, (f g).val • (g • y), map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, hmod_smul, Finset.sum_add_distrib] }
  let H : AddSubgroup M := φ.range
  have hH_inv (h : G) {z : M} (hz : z ∈ H) : h • z ∈ H := by
    rcases hz with ⟨f, rfl⟩; refine ⟨fun g ↦ f (h⁻¹ * g), ?_⟩
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_bij (fun g _ ↦ h⁻¹ * g) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ mul_left_cancel heq)
      (fun g _ ↦ ⟨h * g, Finset.mem_univ _, inv_mul_cancel_left h g⟩) fun g _ ↦ ?_
    rw [smul_comm h, ← mul_smul, mul_inv_cancel_left]
  let : MulAction G H :=
    { smul := fun g z ↦ ⟨g • z.1, hH_inv g z.2⟩, one_smul := fun z ↦ Subtype.ext (one_smul G z.1)
      mul_smul := fun g₁ g₂ z ↦ Subtype.ext (mul_smul g₁ g₂ z.1) }
  have hyH : y ∈ H := ⟨Pi.single 1 1, by
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [Finset.sum_eq_single (1 : G)]
    · simp [ZMod.val_one]
    · intro g _ hg; simp [Pi.single_eq_of_ne hg]
    · exact fun h ↦ (h (Finset.mem_univ 1)).elim⟩
  have hdvd_card : Nat.card H ∣ p ^ Fintype.card G := by
    have heq : Nat.card H = φ.ker.index := by
      rw [AddSubgroup.index, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
    rw [heq]; simpa [Nat.card_pi, ZMod.card] using AddSubgroup.index_dvd_card φ.ker
  have hnt : Nontrivial H := ⟨⟨0, H.zero_mem⟩, ⟨y, hyH⟩, fun h ↦ hy (congrArg Subtype.val h).symm⟩
  have hp_dvd : p ∣ Nat.card H := by
    obtain ⟨q, hq_prime, hq_dvd_H⟩ :=
      Nat.exists_prime_and_dvd (Finite.one_lt_card_iff_nontrivial.mpr hnt).ne'
    exact ((Nat.dvd_prime hp).mp (hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd_H hdvd_card))
      |>.resolve_left hq_prime.ne_one) ▸ hq_dvd_H
  obtain ⟨b, hb_fix, hb_ne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point H hp_dvd
    (show (0 : H) ∈ fixedPoints G H from fun g ↦ Subtype.ext (smul_zero g))
  exact ⟨b.1, fun g ↦ congrArg Subtype.val (hb_fix g), fun h0 ↦ hb_ne (Subtype.ext h0.symm)⟩

/-- If a finite $p$-group $G$ acts additively on $M$ and $0 \neq x \in M$ satisfies
$p^n \cdot x = 0$, then $M$ contains a nonzero $G$-fixed element. -/
theorem exists_ne_zero_mem_fixedPoints_of_prime_pow_smul_eq_zero [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) {n : ℕ} {x : M} (hx : x ≠ 0) (hpx : (p ^ n) • x = 0) :
    ∃ z : M, (∀ g : G, g • z = z) ∧ z ≠ 0 := by
  induction n with
  | zero => rw [pow_zero, one_smul] at hpx; exact (hx hpx).elim
  | succ n ih =>
    by_cases hpn : (p ^ n) • x = 0
    · exact ih hpn
    · exact exists_ne_zero_mem_fixedPoints_of_prime_smul_eq_zero hp hG hpn
        (by rw [← mul_smul, ← pow_succ', hpx])
end PGroupFixedPoints

section PGroupFixedPointSupport
variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]
/-- For any nontrivial uniformly $p$-power torsion $R[G]$-module $M$ over a finite $p$-group $G$,
the $G$-fixed submodule $M^G$ is nonzero. -/
theorem fixedPointsSubmodule_ne_bot_of_isPPowerTorsionModule [Finite G] [Nontrivial M] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (htors : IsPPowerTorsionModule p M) :
    fixedPointsSubmodule R M (⊤ : Subgroup G) ≠ ⊥ := by
  rcases htors with ⟨n, hn⟩; obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨z, hz_fix, hz_ne⟩ :=
    exists_ne_zero_mem_fixedPoints_of_prime_pow_smul_eq_zero hp hG hx (hn x)
  intro hbot
  have hz_mem : z ∈ fixedPointsSubmodule R M (⊤ : Subgroup G) :=
    mem_fixedPointsSubmodule_iff.mpr fun g ↦ hz_fix g.1
  rw [hbot, Submodule.mem_bot] at hz_mem; exact hz_ne hz_mem

/-- For any uniformly $p$-power torsion $R[G]$-module $M$ over a finite $p$-group $G$,
$\mathrm{Supp}_R(M^G) = \mathrm{Supp}_R(M)$. -/
theorem support_fixedPointsSubmodule_eq [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (htors : IsPPowerTorsionModule p M) :
    Module.support R (fixedPointsSubmodule R M (⊤ : Subgroup G)) = Module.support R M := by
  classical
  cases nonempty_fintype G
  refine Set.Subset.antisymm
    (Module.support_subset_of_injective (fixedPointsSubmodule R M (⊤ : Subgroup G)).subtype
      (Submodule.subtype_injective _)) fun q hq ↦ ?_
  let S := q.asIdeal.primeCompl
  let K : Submodule R M := LinearMap.ker (LocalizedModule.mkLinearMap S M)
  have hK_mem (x : M) : x ∈ K ↔ ∃ s ∈ S, s • x = 0 :=
    LocalizedModule.mem_ker_mkLinearMap_iff (S := S) (M := M) (m := x)
  have hK_inv : IsGInvariantSubmodule G K := fun g x hx ↦ by
    rcases (hK_mem x).mp hx with ⟨s, hs, hsx⟩
    exact (hK_mem _).mpr ⟨s, hs, by rw [← smul_comm, hsx, smul_zero]⟩
  let : DistribMulAction G (M ⧸ K) := hK_inv.quotientDistribMulAction
  let : SMulCommClass G R (M ⧸ K) := hK_inv.quotient_smulCommClass
  obtain ⟨m₀, hm₀⟩ := Module.mem_support_iff'.mp hq
  have hmk_ne : (Submodule.Quotient.mk m₀ : M ⧸ K) ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, hK_mem]; rintro ⟨s, hs, hs0⟩; exact hm₀ s hs hs0
  obtain ⟨n, hn⟩ := htors.quotient K
  obtain ⟨z, hz_fix, hz_ne⟩ :=
    exists_ne_zero_mem_fixedPoints_of_prime_pow_smul_eq_zero hp hG hmk_ne (hn _)
  obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective K z
  have hm₁_not_K : m₁ ∉ K := by rwa [ne_eq, Submodule.Quotient.mk_eq_zero] at hz_ne
  have hdiff (g : G) : ∃ s : S, (s : R) • (g • m₁ - m₁) = 0 := by
    rcases (hK_mem _).mp ((Submodule.Quotient.eq K).mp (hz_fix g)) with ⟨s, hs, hs0⟩
    exact ⟨⟨s, hs⟩, hs0⟩
  choose u hu using hdiff; let U : S := ∏ g : G, u g
  have hU_fix (g : G) : g • ((U : R) • m₁) = (U : R) • m₁ := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ g)
    have hU_val : (U : R) = (c : R) * (u g : R) := by exact_mod_cast hc.trans (mul_comm _ _)
    have hsub : (U : R) • (g • m₁ - m₁) = 0 := by rw [hU_val, mul_smul, hu g, smul_zero]
    rwa [smul_sub, ← smul_comm, sub_eq_zero] at hsub
  refine Module.mem_support_iff'.mpr ⟨⟨(U : R) • m₁,
    mem_fixedPointsSubmodule_iff.mpr fun g ↦ hU_fix g.1⟩, fun r hr hrm ↦ ?_⟩
  exact hm₁_not_K ((hK_mem m₁).mpr ⟨r * (U : R), S.mul_mem hr U.2,
    by simpa [mul_smul] using congrArg Subtype.val hrm⟩)
end PGroupFixedPointSupport

section LocalizedLength
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (R M) in
/-- A prime ideal $\mathfrak{p} \in \mathrm{Spec}(R)$ is minimal in $\mathrm{Supp}_R(M)$ if
$\mathfrak{p} \in \mathrm{Supp}_R(M)$ and every $\mathfrak{q} \in \mathrm{Supp}_R(M)$ with
$\mathfrak{q} \le \mathfrak{p}$ satisfies $\mathfrak{p} \le \mathfrak{q}$. -/
def IsMinimalSupportPrime (p : PrimeSpectrum R) : Prop :=
  p ∈ Module.support R M ∧ ∀ q ∈ Module.support R M, q ≤ p → p ≤ q

@[simp, grind =] lemma isMinimalSupportPrime_iff (p : PrimeSpectrum R) :
    IsMinimalSupportPrime R M p ↔
      p ∈ Module.support R M ∧ ∀ q ∈ Module.support R M, q ≤ p → p ≤ q := Iff.rfl

/-- Characterization of `MulAction.IsMinimalSupportPrime` via order-theoretic `Minimal`. -/
theorem isMinimalSupportPrime_iff_minimal (p : PrimeSpectrum R) :
    IsMinimalSupportPrime R M p ↔ Minimal (· ∈ Module.support R M) p := Iff.rfl

/-- Any prime $q \in \mathrm{Supp}_R(M)$ contained in a minimal support prime $p$ equals $p$. -/
theorem IsMinimalSupportPrime.eq_of_le {p q : PrimeSpectrum R}
    (hp : IsMinimalSupportPrime R M p) (hq : q ∈ Module.support R M) (hle : q ≤ p) : q = p :=
  le_antisymm hle (hp.2 q hq hle)

/-- Positive witness: $\bot \in \mathrm{Spec}(\mathbb{Z})$ is minimal in
$\mathrm{Supp}_{\mathbb{Z}}(\mathbb{Z})$. -/
theorem isMinimalSupportPrime_bot_int : IsMinimalSupportPrime ℤ ℤ ⊥ :=
  ⟨Module.mem_support_iff'.mpr ⟨(1 : ℤ), fun r hr h ↦ hr (by simpa using h)⟩, fun _ _ _ ↦ bot_le⟩

/-- Negative witness: $\mathrm{Supp}_{\mathbb{Z}}(\mathbb{Z})$ has a non-minimal prime. -/
theorem exists_mem_support_not_isMinimalSupportPrime_int :
    ∃ p : PrimeSpectrum ℤ, p ∈ Module.support ℤ ℤ ∧ ¬ IsMinimalSupportPrime ℤ ℤ p := by
  let p₂ : PrimeSpectrum ℤ :=
    ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two⟩
  refine ⟨p₂, Module.mem_support_iff'.mpr ⟨(1 : ℤ), fun r hr h ↦ hr ?_⟩, fun h ↦ ?_⟩
  · rw [smul_eq_mul, mul_one] at h; rw [h]; exact Ideal.zero_mem _
  · have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) :=
      h.2 ⊥ isMinimalSupportPrime_bot_int.1 bot_le (Ideal.mem_span_singleton_self 2)
    simp at h2

variable (R M) in
/-- Localized composition length $\mathrm{length}_{R_{\mathfrak{p}}}(M_{\mathfrak{p}}) \in
\mathbb{N}_\infty$. -/
noncomputable def localizedLength (p : PrimeSpectrum R) : ℕ∞ :=
  Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M)

@[simp, grind =] lemma localizedLength_eq (p : PrimeSpectrum R) : localizedLength R M p =
    Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) := rfl

/-- For a finitely generated module $M$ over a Noetherian commutative ring $R$ and any minimal
prime $\mathfrak{p}$ of $\mathrm{Supp}_R(M)$, $\mathrm{length}_{R_{\mathfrak{p}}}(M_{\mathfrak{p}})
< \infty$. -/
theorem localizedLength_lt_top_of_minimal_support [IsNoetherianRing R] [Module.Finite R M]
    {p : PrimeSpectrum R} (hmin : IsMinimalSupportPrime R M p) : localizedLength R M p < ⊤ := by
  rw [lt_top_iff_ne_top]
  let Rₚ := Localization.AtPrime p.asIdeal; let Mₚ := LocalizedModule p.asIdeal.primeCompl M
  let I : Ideal Rₚ := Module.annihilator Rₚ Mₚ
  let : Module (Rₚ ⧸ I) Mₚ :=
    ((Module.isTorsionBySet_iff_subset_annihilator Rₚ Mₚ).mpr Set.Subset.rfl).module
  have hkrull : Ring.KrullDimLE 0 (Rₚ ⧸ I) := by
    rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]; intro Q hQ
    let qR := IsLocalization.orderIsoOfPrime p.asIdeal.primeCompl Rₚ ⟨Q, hQ.1.1⟩
    have hq_le : qR.val ≤ p.asIdeal := fun x hx ↦ by
      by_contra hxp; exact Set.disjoint_left.mp qR.prop.2 hxp hx
    have hq_supp : (⟨qR.val, qR.prop.1⟩ : PrimeSpectrum R) ∈ Module.support R M := by
      rw [Module.mem_support_iff_of_finite]; intro r hr
      refine hQ.1.2 ?_
      rw [Module.mem_annihilator]; intro x; rw [IsScalarTower.algebraMap_smul Rₚ r x]
      induction x using LocalizedModule.induction_on with
      | h m s =>
        rw [LocalizedModule.smul'_mk, Module.mem_annihilator.mp hr m, LocalizedModule.zero_mk]
    have hm_eq : qR = IsLocalization.orderIsoOfPrime p.asIdeal.primeCompl Rₚ
        ⟨IsLocalRing.maximalIdeal Rₚ, inferInstance⟩ :=
      Subtype.ext ((congrArg PrimeSpectrum.asIdeal (hmin.eq_of_le hq_supp hq_le)).trans
        (Localization.AtPrime.under_maximalIdeal (I := p.asIdeal)).symm)
    have hQ_eq : Q = IsLocalRing.maximalIdeal Rₚ :=
      congrArg Subtype.val
        ((IsLocalization.orderIsoOfPrime p.asIdeal.primeCompl Rₚ).injective hm_eq)
    exact hQ_eq ▸ IsLocalRing.maximalIdeal.isMaximal Rₚ
  have : IsNoetherianRing (Rₚ ⧸ I) :=
    isNoetherianRing_of_surjective Rₚ (Rₚ ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (Rₚ ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : Module.Finite (Rₚ ⧸ I) Mₚ := Module.Finite.of_restrictScalars_finite Rₚ (Rₚ ⧸ I) Mₚ
  rw [localizedLength_eq,
    Module.length_eq_of_surjective (R := Rₚ ⧸ I) (S := Rₚ) (M := Mₚ) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

/-- If $\mathfrak{p} \in \mathrm{Supp}_R(N)$ and $M_{\mathfrak{p}}$ has finite length, then
$\mathrm{length}_{R_{\mathfrak{p}}}((M / N)_{\mathfrak{p}}) <
\mathrm{length}_{R_{\mathfrak{p}}}(M_{\mathfrak{p}})$. -/
theorem localizedLength_quotient_lt_of_mem_support (N : Submodule R M)
    {p : PrimeSpectrum R} (hpN : p ∈ Module.support R N) (hfin : localizedLength R M p < ⊤) :
    localizedLength R (M ⧸ N) p < localizedLength R M p := by
  let S := p.asIdeal.primeCompl
  have hadd : localizedLength R M p = localizedLength R N p + localizedLength R (M ⧸ N) p :=
    Module.length_eq_add_of_exact (LocalizedModule.map S N.subtype) (LocalizedModule.map S N.mkQ)
      (LocalizedModule.map_injective S N.subtype N.injective_subtype)
      (LocalizedModule.map_surjective S N.mkQ N.mkQ_surjective)
      (LocalizedModule.map_exact S N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N))
  have : Nontrivial (LocalizedModule S N) := Module.mem_support_iff.mp hpN
  rw [hadd]; exact ENat.lt_add_left (fun htop ↦ hfin.ne (by rw [hadd, htop, add_top]))
    Module.length_pos

/-- Strict localized length decrease upon quotienting by $M^G$ at minimal support primes. -/
theorem localizedLength_quotient_fixedPointsSubmodule_lt {G : Type*} [Group G]
    [DistribMulAction G M] [SMulCommClass G R M] [IsNoetherianRing R] [Module.Finite R M]
    [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (htors : IsPPowerTorsionModule p M)
    {q : PrimeSpectrum R} (hmin : IsMinimalSupportPrime R M q) :
    localizedLength R (M ⧸ fixedPointsSubmodule R M (⊤ : Subgroup G)) q <
      localizedLength R M q := by
  have hsupp : q ∈ Module.support R (fixedPointsSubmodule R M (⊤ : Subgroup G)) := by
    rw [support_fixedPointsSubmodule_eq hp hG htors]; exact hmin.1
  exact localizedLength_quotient_lt_of_mem_support (fixedPointsSubmodule R M (⊤ : Subgroup G))
    hsupp (localizedLength_lt_top_of_minimal_support hmin)

/-- Combined strict localized length decrease and finiteness at minimal primes of
$\mathrm{Supp}_R(M)$. -/
theorem localizedLength_quotient_fixedPointsSubmodule_lt_and_lt_top {G : Type*} [Group G]
    [DistribMulAction G M] [SMulCommClass G R M] [IsNoetherianRing R] [Module.Finite R M]
    [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (htors : IsPPowerTorsionModule p M)
    {q : PrimeSpectrum R} (hmin : IsMinimalSupportPrime R M q) :
    localizedLength R (M ⧸ fixedPointsSubmodule R M (⊤ : Subgroup G)) q <
      localizedLength R M q ∧ localizedLength R M q < ⊤ :=
  ⟨localizedLength_quotient_fixedPointsSubmodule_lt hp hG htors hmin,
    localizedLength_lt_top_of_minimal_support hmin⟩
end LocalizedLength

section TrivialActionThickClosure
/-- Smallest extension-closed family of $G$-invariant submodules generated from $\bot$ by
trivial-action subquotients $F_2 / F_1$. -/
inductive InTrivialActionThickClosure (G : Type*) [Group G] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] : Submodule R M → Prop
  /-- The zero submodule $\bot \le M$ belongs to the trivial-action thick closure. -/
  | bot : InTrivialActionThickClosure G ⊥
  /-- Extension step: if $F_1$ belongs to the closure, $F_1 \le F_2$, and $G$ acts trivially on
  $F_2 / F_1$, then $F_2$ belongs to the closure. -/
  | step {F₁ F₂ : Submodule R M} (h₁ : InTrivialActionThickClosure G F₁) (hle : F₁ ≤ F₂)
      (htriv : ∀ (g : G), ∀ x ∈ F₂, g • x - x ∈ F₁) : InTrivialActionThickClosure G F₂

section BasicThickClosure
variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M]
/-- Every submodule in `MulAction.InTrivialActionThickClosure` is $G$-invariant. -/
theorem InTrivialActionThickClosure.isGInvariantSubmodule {F : Submodule R M}
    (hF : InTrivialActionThickClosure G F) : IsGInvariantSubmodule G F := by
  induction hF with
  | bot => exact IsGInvariantSubmodule.bot
  | step _ hle htriv _ =>
    intro g x hx; rw [(sub_add_cancel (g • x) x).symm]
    exact Submodule.add_mem _ (hle (htriv g x hx)) hx

/-- Obstruction criterion for `MulAction.InTrivialActionThickClosure`. -/
theorem InTrivialActionThickClosure.le_of_closed_step {P : Submodule R M}
    (hstep : ∀ (x : M), (∀ g : G, g • x - x ∈ P) → x ∈ P)
    {F : Submodule R M} (hF : InTrivialActionThickClosure G F) : F ≤ P := by
  induction hF with
  | bot => exact bot_le
  | step _ _ htriv ih => exact fun x hx ↦ hstep x fun g ↦ ih (htriv g x hx)

section Noetherian
variable [SMulCommClass G R M]
variable (G) in
/-- Submodule $\{x \in M \mid \forall g \in G,\; g \cdot x - x \in F\}$ of elements with trivial
$G$-action modulo $F$. -/
def trivialActionStepSubmodule (F : Submodule R M) : Submodule R M where
  carrier := {x : M | ∀ g : G, g • x - x ∈ F}
  add_mem' {a b} ha hb g :=
    ((congrArg (· - (a + b)) (smul_add g a b)).trans
      (add_sub_add_comm (g • a) (g • b) a b)).symm ▸ F.add_mem (ha g) (hb g)
  zero_mem' g := (sub_eq_zero.mpr (smul_zero g : g • (0 : M) = 0)).symm ▸ F.zero_mem
  smul_mem' r {a} ha g :=
    ((congrArg (· - r • a) (smul_comm g r a)).trans (smul_sub r (g • a) a).symm).symm ▸
      F.smul_mem r (ha g)

@[simp, grind =] lemma mem_trivialActionStepSubmodule_iff {F : Submodule R M} {x : M} :
    x ∈ trivialActionStepSubmodule G F ↔ ∀ g : G, g • x - x ∈ F := Iff.rfl

/-- Every $G$-invariant $R$-submodule of a uniformly $p$-power torsion Noetherian $R[G]$-module
over a finite $p$-group $G$ belongs to `MulAction.InTrivialActionThickClosure`. -/
theorem IsGInvariantSubmodule.inTrivialActionThickClosure_of_isPPowerTorsion [IsNoetherian R M]
    [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (htors : IsPPowerTorsionModule p M)
    {N : Submodule R M} (hN : IsGInvariantSubmodule G N) :
    InTrivialActionThickClosure G N := by
  suffices ∀ F ≤ N, IsGInvariantSubmodule G F → InTrivialActionThickClosure G F →
      InTrivialActionThickClosure G N from
    this ⊥ bot_le IsGInvariantSubmodule.bot InTrivialActionThickClosure.bot
  intro F₀
  refine WellFounded.induction (C := fun F ↦ F ≤ N → IsGInvariantSubmodule G F →
      InTrivialActionThickClosure G F → InTrivialActionThickClosure G N)
    (wellFounded_gt (α := Submodule R M)) F₀ fun F ih hFN hFinv hF ↦ ?_
  by_cases hFG : F = N
  · exact hFG ▸ hF
  · let : DistribMulAction G N := hN.submoduleDistribMulAction
    let FN : Submodule R N := F.comap N.subtype
    have hFN_inv : IsGInvariantSubmodule G FN := fun g x hx ↦ hFinv g x.1 hx
    let : DistribMulAction G (N ⧸ FN) := hFN_inv.quotientDistribMulAction
    have hFN_ne_top : FN ≠ ⊤ := fun htop ↦
      hFG (le_antisymm hFN fun x hx ↦ (htop ▸ Submodule.mem_top : (⟨x, hx⟩ : N) ∈ FN))
    have : Nontrivial (N ⧸ FN) := Submodule.Quotient.nontrivial_iff.mpr hFN_ne_top
    obtain ⟨y, hy⟩ := exists_ne (0 : N ⧸ FN)
    obtain ⟨n, hn⟩ := (htors.submodule N).quotient FN
    obtain ⟨z, hz_fix, hz_ne⟩ :=
      exists_ne_zero_mem_fixedPoints_of_prime_pow_smul_eq_zero hp hG hy (hn y)
    obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective FN z
    let F' : Submodule R M := N ⊓ trivialActionStepSubmodule G F
    have hFF' : F ≤ F' := fun x hx ↦
      ⟨hFN hx, mem_trivialActionStepSubmodule_iff.mpr fun g ↦ F.sub_mem (hFinv g x hx) hx⟩
    have hm₁_F' : m₁.1 ∈ F' := ⟨m₁.2,
      mem_trivialActionStepSubmodule_iff.mpr fun g ↦ (Submodule.Quotient.eq FN).mp (hz_fix g)⟩
    have hm₁_not_F : m₁.1 ∉ F := by rwa [ne_eq, Submodule.Quotient.mk_eq_zero] at hz_ne
    have hStep_inv : IsGInvariantSubmodule G (trivialActionStepSubmodule G F) := fun h x hx g ↦ by
      have heq : g • (h • x) - h • x = ((g * h) • x - x) - (h • x - x) := by rw [mul_smul]; abel
      rw [heq]; exact F.sub_mem (hx (g * h)) (hx h)
    exact ih F' (lt_of_le_of_ne hFF' fun heq ↦ hm₁_not_F (heq ▸ hm₁_F')) inf_le_left
      (hN.inf hStep_inv) (InTrivialActionThickClosure.step hF hFF' fun g _ hx ↦ hx.2 g)

/-- Specialization of `IsGInvariantSubmodule.inTrivialActionThickClosure_of_isPPowerTorsion` to
finitely generated modules over Noetherian commutative rings. -/
theorem IsGInvariantSubmodule.inTrivialActionThickClosure_of_isNoetherianRing
    [IsNoetherianRing R] [Module.Finite R M] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (htors : IsPPowerTorsionModule p M) {N : Submodule R M}
    (hN : IsGInvariantSubmodule G N) : InTrivialActionThickClosure G N :=
  hN.inTrivialActionThickClosure_of_isPPowerTorsion hp hG htors
end Noetherian
end BasicThickClosure

section ThickClosureWitnesses
open scoped MulAction.PermFun
/-- Non-tautology witness for `MulAction.IsGInvariantSubmodule` on $\mathrm{Fin}\,2 \to R$. -/
theorem not_isGInvariantSubmodule_range_single_perm_fin_two (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsGInvariantSubmodule (Equiv.Perm (Fin 2))
      (LinearMap.range (LinearMap.single R (fun _ : Fin 2 ↦ R) (0 : Fin 2))) := by
  intro hinv; rcases hinv (Equiv.swap 0 1) _ ⟨1, rfl⟩ with ⟨r, hr⟩
  have h1 := congrFun hr 1
  simp only [LinearMap.single_apply, permFun_smul_apply, Equiv.Perm.smul_def, Equiv.swap_inv,
    Equiv.swap_apply_right, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
  exact zero_ne_one h1

/-- Positive witness for `MulAction.InTrivialActionThickClosure` on $\mathrm{Fin}\,2 \to
\mathbb{Z}/2\mathbb{Z}$ under $\mathfrak{S}_2$. -/
theorem inTrivialActionThickClosure_top_perm_fin_two_zmod_two :
    InTrivialActionThickClosure (Equiv.Perm (Fin 2))
      (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
  have hcard : Nat.card (Equiv.Perm (Fin 2)) = 2 ^ 1 := by rw [Nat.card_eq_fintype_card]; decide
  exact IsGInvariantSubmodule.top.inTrivialActionThickClosure_of_isNoetherianRing Nat.prime_two
    (IsPGroup.of_card hcard) (IsPPowerTorsionModule.pi fun _ ↦ isPPowerTorsionModule_zmod 2)

/-- Negative witness for `MulAction.InTrivialActionThickClosure` on $\mathrm{Fin}\,2 \to
\mathbb{Z}/3\mathbb{Z}$ under $\mathfrak{S}_2$. -/
theorem not_inTrivialActionThickClosure_top_perm_fin_two_zmod_three :
    ¬ InTrivialActionThickClosure (Equiv.Perm (Fin 2))
      (⊤ : Submodule (ZMod 3) (Fin 2 → ZMod 3)) := by
  intro htop
  let P : Submodule (ZMod 3) (Fin 2 → ZMod 3) :=
    LinearMap.ker (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) 0 -
      LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) 1)
  have hstep (f : Fin 2 → ZMod 3) (hf : ∀ σ : Equiv.Perm (Fin 2), σ • f - f ∈ P) : f ∈ P := by
    have hswap := hf (Equiv.swap 0 1)
    simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, Pi.sub_apply,
      permFun_smul_apply, Equiv.Perm.smul_def, Equiv.swap_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at hswap ⊢
    have h4 : (4 : ZMod 3) = 1 := by decide
    calc f 0 - f 1 = (4 : ZMod 3) * (f 0 - f 1) := by rw [h4, one_mul]
      _ = -(2 * (f 1 - f 0 - (f 0 - f 1))) := by ring
      _ = 0 := by rw [hswap, mul_zero, neg_zero]
  have hmem : Pi.single (0 : Fin 2) (1 : ZMod 3) ∈ P :=
    htop.le_of_closed_step hstep Submodule.mem_top
  simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hmem
  exact one_ne_zero hmem
end ThickClosureWitnesses
end TrivialActionThickClosure
end PPowerTorsionFixedPointsAndSupport

end MulAction
