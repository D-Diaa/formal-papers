module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import TauCeti.Algebra.Module.Torsion.EulerQuotient
public import TauCeti.RingTheory.Iwasawa.PseudoNull

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.NumberTheory.Multiplicity
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.GroupTheory.Index.Exact
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.CyclotomicGrowth
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Projective-Limit Coinvariant Descent and Torsion Stabilization in Iwasawa Towers

In Jannsen's continuous étale cohomology and Tate's Hochschild–Serre spectral sequence for a
$\mathbb{Z}_p$-tower $K_\infty / K$ with Galois group $\Gamma \cong \mathbb{Z}_p$ and level-$n$ open
subgroups $\Gamma_n = p^n \mathbb{Z}_p$, passing from an Iwasawa module $Y$ over
$\Lambda = \mathcal{O}\llbracket X \rrbracket$ to the level-$n$ cohomology groups $H_n$ yields exact
coinvariant–torsion sequences relating $Y / \omega_{p, n} Y$ and $H_n$ with the level-$n$
$\omega_{p, n}$-torsion $N[\omega_{p, n}]$ of the next-degree Iwasawa module $N$. When $Y$ sits in a
short exact modification $0 \to E \to Y \to M \to 0$ (or $0 \to M \to Y \to E \to 0$) with finite
(pseudo-null) defect $E$, the snake lemma produces four-term coinvariant descent sequences
$K_n \to M / \omega_{p, n} M \to H_n \to N[\omega_{p, n}] \to 0$ with uniformly bounded kernels and
cokernels across all levels $n \in \mathbb{N}$.

Following J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields* (2nd ed.,
Springer, 2008, §5.3, Proposition 5.3.19, and §11.1, Proposition 11.1.4 and Theorem 11.1.8) and
C. Soulé, *Perfect forms and the Vandiver conjecture* (J. Reine Angew. Math. **517**, 1999,
Proposition 1.5 and §2.1), this module establishes:

1. **Cyclotomic $\omega_{p, n}$-torsion filtrations and Noetherian stabilization**: monotonicity
   $N[\omega_{p, m}] \le N[\omega_{p, n}]$ for $m \le n$, directed union identification of the tower
   torsion supremum $\bigsqcup_n N[\omega_{p, n}]$, stabilization at a finite index $n_0$ for any
   Noetherian $\Lambda$-module $N$, uniform cardinality stabilization and divisibility when every
   $N[\omega_{p, n}]$ is finite, and pseudo-nullity / finiteness of $N[\omega_{p, n}]$ whenever $N$
   avoids cyclotomic height-one primes in $\mathrm{Supp}_\Lambda(N)$.
2. **Six-term snake-lemma exact sequences and coinvariant comparisons**: the six-term exact sequence
   $0 \to E[\theta] \to Y[\theta] \to M[\theta] \to E / \theta E \to Y / \theta Y \to M / \theta M
   \to 0$ for multiplication by $\theta \in R$ (and $\omega_{p, n} \in \Lambda$), together with
   kernel/cokernel cardinality divisibilities and uniform $p$-adic valuation bounds when $E$ is
   finite.
3. **Four-term projective-limit coinvariant descent control**: canonical cokernel equivalence
   $H_n / \mathrm{im}(f_n) \simeq N[\omega_{p, n}]$, exact multiplicative counting identity
   $\lvert H_n \rvert \cdot \lvert \ker(f_n) \rvert = \lvert M / \omega_{p, n} M \rvert \cdot
   \lvert N[\omega_{p, n}] \rvert$, uniform upper bounds on $\lvert \ker(f_n) \rvert$,
   $\lvert \mathrm{coker}(f_n) \rvert$, and $\lvert v_p(\lvert H_n \rvert) -
   v_p(\lvert M / \omega_{p, n} M \rvert) \rvert$ across all $n \in \mathbb{N}$, transfer of
   Iwasawa's asymptotic $(\mu, \lambda, \nu)$ growth formula to $H_n$, and promotion of $f_n$ to an
   exact $\Lambda$-linear isomorphism when $E = 0$ and $N$ has no nonzero finite
   $\Lambda$-submodules.
4. **Concrete non-vacuity witnesses and sharpness counterexample**: a non-split extension over
   $\mathbb{Z}_3\llbracket X \rrbracket$ with constant nonzero coinvariant kernel of order $3$
   across all $n \in \mathbb{N}$, a degree-$2$ Eisenstein module
   $\mathbb{Z}_5\llbracket X \rrbracket / (X^2 + 5 X + 5)$ with zero finite submodules and trivial
   $\omega_{5, n}$-torsion at all levels, and the cyclotomic quotient
   $\mathbb{Z}_3\llbracket X \rrbracket / (\omega_{3, 1}(X))$ whose infinite $\omega_{3, 1}$-torsion
   demonstrates sharpness of the non-cyclotomic-support hypothesis.

## Main declarations

* `EtaleCohomology.TowerDescent.omegaTorsion`,
  `EtaleCohomology.TowerDescent.omegaTorsionSup`,
  `EtaleCohomology.TowerDescent.AvoidsCyclotomicSupport`: level-$n$ $\omega_{p, n}$-torsion, tower
  supremum, and non-cyclotomic height-one support predicate.
* `EtaleCohomology.TowerDescent.omegaTorsion_le_of_le`,
  `EtaleCohomology.TowerDescent.monotone_omegaTorsion`,
  `EtaleCohomology.TowerDescent.coe_omegaTorsionSup`,
  `EtaleCohomology.TowerDescent.exists_omegaTorsion_stabilizes`,
  `EtaleCohomology.TowerDescent.exists_omegaTorsion_eq_omegaTorsionSup`,
  `EtaleCohomology.TowerDescent.exists_natCard_omegaTorsion_stabilizes`,
  `EtaleCohomology.TowerDescent.isPseudoNull_omegaTorsion_of_avoidsCyclotomicSupport`,
  `EtaleCohomology.TowerDescent.finite_omegaTorsion_of_avoidsCyclotomicSupport`: monotonicity,
  Noetherian stabilization, uniform cardinality bounds, and cyclotomic support criteria.
* `EtaleCohomology.TowerDescent.snake_six_term_exact`,
  `EtaleCohomology.TowerDescent.omega_snake_six_term_exact`,
  `EtaleCohomology.TowerDescent.natCard_ker_quotSMulTop_map_right_le`,
  `EtaleCohomology.TowerDescent.natCard_ker_quotSMulTop_map_left_le`,
  `EtaleCohomology.TowerDescent.abs_padicValNat_quotSMulTop_sub_le_of_finite_left`: six-term snake
  exactness and finite-defect coinvariant bounds.
* `EtaleCohomology.TowerDescent.cokerEquivOfExact`,
  `EtaleCohomology.TowerDescent.natCard_mul_ker_eq_natCard_mul_coker_of_exact₄`,
  `EtaleCohomology.TowerDescent.abs_padicValNat_sub_le_of_exact₄`,
  `EtaleCohomology.TowerDescent.descentEquivOfSubsingleton`,
  `EtaleCohomology.TowerDescent.exists_uniform_ker_coker_bounds_of_descent`,
  `EtaleCohomology.TowerDescent.exists_uniform_padicValNat_bound_of_descent`,
  `EtaleCohomology.TowerDescent.exists_padicValNat_growth_of_shortExact_descent`,
  `EtaleCohomology.TowerDescent.descentEquivOfNoFiniteSubmodules`: four-term descent control,
  asymptotic valuation transfer, and exact isomorphism theorem.
* `EtaleCohomology.TowerDescent.eq_bot_of_finite_submodule_weierstrass_quotient`,
  `EtaleCohomology.TowerDescent.nonSplit_extension_constant_kernel_witness`,
  `EtaleCohomology.TowerDescent.eisenstein_degree_two_zero_torsion_witness`,
  `EtaleCohomology.TowerDescent.cyclotomic_quotient_infinite_omegaTorsion_counterexample`: concrete
  realizations and sharpness counterexample.
-/

@[expose] public section

open Function IsLocalRing Polynomial PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

/-! ### 1. Cyclotomic $\omega_{p, n}$-Torsion Filtrations and Noetherian Stabilization -/

section Definitions

/-- The level-$n$ cyclotomic $\omega_{p, n}$-torsion submodule $N[\omega_{p, n}]$ of an
$\mathcal{O}\llbracket X \rrbracket$-module $N$, consisting of all $x \in N$ annihilated by
`Iwasawa.omegaSeries p O n`. -/
noncomputable def omegaTorsion (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] (n : ℕ) : Submodule O⟦X⟧ N :=
  Submodule.torsionBy O⟦X⟧ N (Iwasawa.omegaSeries p O n)

/-- The tower $\omega_p$-torsion supremum $\bigsqcup_{n \in \mathbb{N}} N[\omega_{p, n}]$ inside an
$\mathcal{O}\llbracket X \rrbracket$-module $N$. -/
noncomputable def omegaTorsionSup (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] : Submodule O⟦X⟧ N :=
  ⨆ n : ℕ, omegaTorsion p O N n

/-- An $\mathcal{O}\llbracket X \rrbracket$-module $N$ *avoids cyclotomic height-one support* at $p$
if for every level $n \in \mathbb{N}$ and every prime ideal $\mathfrak{p}$ in
$\mathrm{Supp}_{\mathcal{O}\llbracket X \rrbracket}(N)$ of height at most $1$, the series
$\omega_{p, n}(X)$ does not belong to $\mathfrak{p}$. -/
def AvoidsCyclotomicSupport (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] : Prop :=
  ∀ (n : ℕ), ∀ 𝔭 ∈ Module.support O⟦X⟧ N,
    𝔭.asIdeal.height ≤ 1 → Iwasawa.omegaSeries p O n ∉ 𝔭.asIdeal

/-- Definitional expansion of `EtaleCohomology.TowerDescent.omegaTorsion`. -/
theorem omegaTorsion_def (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] (n : ℕ) :
    omegaTorsion p O N n = Submodule.torsionBy O⟦X⟧ N (Iwasawa.omegaSeries p O n) :=
  (rfl)

/-- Definitional expansion of `EtaleCohomology.TowerDescent.omegaTorsionSup`. -/
theorem omegaTorsionSup_def (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] :
    omegaTorsionSup p O N = ⨆ n : ℕ, omegaTorsion p O N n :=
  (rfl)

/-- Definitional expansion of `EtaleCohomology.TowerDescent.AvoidsCyclotomicSupport`. -/
theorem avoidsCyclotomicSupport_iff (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] :
    AvoidsCyclotomicSupport p O N ↔
      ∀ (n : ℕ), ∀ 𝔭 ∈ Module.support O⟦X⟧ N,
        𝔭.asIdeal.height ≤ 1 → Iwasawa.omegaSeries p O n ∉ 𝔭.asIdeal :=
  Iff.rfl

@[scoped simp]
theorem mem_omegaTorsion_iff {p : ℕ} {O : Type*} [CommRing O] {N : Type*} [AddCommGroup N]
    [Module O⟦X⟧ N] {n : ℕ} {x : N} :
    x ∈ omegaTorsion p O N n ↔ Iwasawa.omegaSeries p O n • x = 0 :=
  Submodule.mem_torsionBy_iff _ _

/-- At level $0$, `omegaTorsion p O N 0` coincides with the $X$-torsion submodule $N[X]$. -/
theorem omegaTorsion_zero (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] :
    omegaTorsion p O N 0 = Submodule.torsionBy O⟦X⟧ N (PowerSeries.X : O⟦X⟧) := by
  rw [omegaTorsion_def, Iwasawa.omegaSeries_zero]

/-- `omegaTorsion p O N n = ⊤` if and only if $\omega_{p, n}$ annihilates every element of $N$. -/
theorem omegaTorsion_eq_top_iff {p : ℕ} {O : Type*} [CommRing O] {N : Type*} [AddCommGroup N]
    [Module O⟦X⟧ N] {n : ℕ} :
    omegaTorsion p O N n = ⊤ ↔ ∀ x : N, Iwasawa.omegaSeries p O n • x = 0 := by
  rw [eq_top_iff]
  refine ⟨fun h x ↦ mem_omegaTorsion_iff.mp (h Submodule.mem_top), fun h x _ ↦ ?_⟩
  exact mem_omegaTorsion_iff.mpr (h x)

/-- `omegaTorsion p O N n = ⊥` if and only if multiplication by $\omega_{p, n}$ on $N$ has trivial
kernel. -/
theorem omegaTorsion_eq_bot_iff {p : ℕ} {O : Type*} [CommRing O] {N : Type*} [AddCommGroup N]
    [Module O⟦X⟧ N] {n : ℕ} :
    omegaTorsion p O N n = ⊥ ↔ ∀ x : N, Iwasawa.omegaSeries p O n • x = 0 → x = 0 := by
  rw [eq_bot_iff]
  refine ⟨fun h x hx ↦ (Submodule.mem_bot O⟦X⟧).mp (h (mem_omegaTorsion_iff.mpr hx)),
    fun h x hx ↦ ?_⟩
  rw [Submodule.mem_bot]
  exact h x (mem_omegaTorsion_iff.mp hx)

/-- Every level-$n$ torsion submodule $N[\omega_{p, n}]$ is contained in `omegaTorsionSup p O N`. -/
theorem le_omegaTorsionSup (p : ℕ) (O : Type*) [CommRing O] (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] (n : ℕ) :
    omegaTorsion p O N n ≤ omegaTorsionSup p O N :=
  le_iSup (fun k : ℕ ↦ omegaTorsion p O N k) n

/-- The canonical annihilator of `omegaTorsion p O N n` contains $\omega_{p, n}$. -/
theorem omegaSeries_mem_annihilator_omegaTorsion (p : ℕ) (O : Type*) [CommRing O] (N : Type*)
    [AddCommGroup N] [Module O⟦X⟧ N] (n : ℕ) :
    Iwasawa.omegaSeries p O n ∈ Module.annihilator O⟦X⟧ (omegaTorsion p O N n) := by
  rw [Module.mem_annihilator]
  intro y
  exact Subtype.ext (mem_omegaTorsion_iff.mp y.2)

end Definitions

section ChainAndStabilization

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] {N : Type*} [AddCommGroup N]
  [Module O⟦X⟧ N]

/-- **Ascending $\omega_{p, n}$-torsion inclusion.** For $m \le n$, the relative-norm factorization
$\nu_{p, m, n} \omega_{p, m} = \omega_{p, n}$ implies $N[\omega_{p, m}] \le N[\omega_{p, n}]$. -/
theorem omegaTorsion_le_of_le {m n : ℕ} (hmn : m ≤ n) :
    omegaTorsion p O N m ≤ omegaTorsion p O N n := by
  intro x hx
  rw [mem_omegaTorsion_iff] at hx ⊢
  rw [← Iwasawa.nuSeries_mul_omegaSeries p O hmn, mul_smul, hx, smul_zero]

variable (p O N) in
/-- The level-$n$ $\omega_{p, n}$-torsion filtration $n \mapsto N[\omega_{p, n}]$ is monotone. -/
theorem monotone_omegaTorsion :
    Monotone (omegaTorsion p O N) :=
  fun _ _ hmn ↦ omegaTorsion_le_of_le hmn

/-- Relative-norm transition on $\omega_{p, n}$-torsion: for $m \le n$, multiplying any
$x \in N[\omega_{p, n}]$ by $\nu_{p, m, n}$ lands in $N[\omega_{p, m}]$. -/
theorem nuSeries_smul_mem_omegaTorsion {m n : ℕ} (hmn : m ≤ n) {x : N}
    (hx : x ∈ omegaTorsion p O N n) :
    Iwasawa.nuSeries p O m n • x ∈ omegaTorsion p O N m := by
  rw [mem_omegaTorsion_iff] at hx ⊢
  rw [← mul_smul, mul_comm, Iwasawa.nuSeries_mul_omegaSeries p O hmn, hx]

/-- Membership in the tower supremum `omegaTorsionSup p O N` is equivalent to membership in
`omegaTorsion p O N n` at some finite level $n \in \mathbb{N}$. -/
theorem mem_omegaTorsionSup_iff {x : N} :
    x ∈ omegaTorsionSup p O N ↔ ∃ n : ℕ, x ∈ omegaTorsion p O N n := by
  rw [omegaTorsionSup_def,
    Submodule.mem_iSup_of_directed _ (monotone_omegaTorsion p O N).directed_le]

variable (p O N) in
/-- The underlying set of `omegaTorsionSup p O N` equals the ascending union
$\bigcup_{n \in \mathbb{N}} N[\omega_{p, n}]$. -/
theorem coe_omegaTorsionSup :
    (omegaTorsionSup p O N : Set N) = ⋃ n : ℕ, (omegaTorsion p O N n : Set N) := by
  ext x
  rw [SetLike.mem_coe, mem_omegaTorsionSup_iff, Set.mem_iUnion]
  rfl

/-- For $m \le n$, if $N[\omega_{p, n}]$ is finite, then $N[\omega_{p, m}]$ is finite and its
cardinality divides $\lvert N[\omega_{p, n}] \rvert$. -/
theorem natCard_omegaTorsion_dvd_of_le {m n : ℕ} (hmn : m ≤ n) [Finite (omegaTorsion p O N n)] :
    Finite (omegaTorsion p O N m) ∧
      Nat.card (omegaTorsion p O N m) ∣ Nat.card (omegaTorsion p O N n) := by
  have hle := omegaTorsion_le_of_le (p := p) (O := O) (N := N) hmn
  have hfin : Finite (omegaTorsion p O N m) :=
    Finite.of_injective _ (Submodule.inclusion_injective hle)
  have hdvd : Nat.card (omegaTorsion p O N m) ∣ Nat.card (omegaTorsion p O N n) :=
    AddSubgroup.card_dvd_of_le (show (omegaTorsion p O N m).toAddSubgroup ≤
      (omegaTorsion p O N n).toAddSubgroup from hle)
  exact ⟨hfin, hdvd⟩

/-- **Noetherian $\omega_{p, n}$-torsion stabilization.** If $N$ is a Noetherian
$\mathcal{O}\llbracket X \rrbracket$-module, the ascending chain $n \mapsto N[\omega_{p, n}]$
stabilizes at some finite index $n_0 \in \mathbb{N}$. -/
theorem exists_omegaTorsion_stabilizes [IsNoetherian O⟦X⟧ N] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, omegaTorsion p O N n = omegaTorsion p O N n₀ := by
  obtain ⟨n₀, hn₀⟩ :=
    WellFoundedGT.monotone_chain_condition ⟨omegaTorsion p O N, monotone_omegaTorsion p O N⟩
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).symm⟩

/-- **Noetherian stabilization of the tower union.** If $N$ is a Noetherian
$\mathcal{O}\llbracket X \rrbracket$-module, there exists $n_0 \in \mathbb{N}$ such that
`omegaTorsionSup p O N = omegaTorsion p O N n₀`, `omegaTorsion p O N n = omegaTorsion p O N n₀` for
all $n \ge n_0$, and `omegaTorsion p O N n ≤ omegaTorsion p O N n₀` for all $n \in \mathbb{N}$. -/
theorem exists_omegaTorsion_eq_omegaTorsionSup [IsNoetherian O⟦X⟧ N] :
    ∃ n₀ : ℕ,
      omegaTorsionSup p O N = omegaTorsion p O N n₀ ∧
      (∀ n ≥ n₀, omegaTorsion p O N n = omegaTorsion p O N n₀) ∧
      (∀ n : ℕ, omegaTorsion p O N n ≤ omegaTorsion p O N n₀) := by
  obtain ⟨n₀, hn₀⟩ := exists_omegaTorsion_stabilizes (p := p) (O := O) (N := N)
  have hle_all : ∀ n : ℕ, omegaTorsion p O N n ≤ omegaTorsion p O N n₀ := fun n ↦ by
    obtain hle | hge := le_total n n₀
    · exact omegaTorsion_le_of_le hle
    · rw [hn₀ n hge]
  have hsup : omegaTorsionSup p O N = omegaTorsion p O N n₀ :=
    le_antisymm (iSup_le hle_all) (le_omegaTorsionSup p O N n₀)
  exact ⟨n₀, hsup, hn₀, hle_all⟩

/-- Finitely generated modules over $\mathcal{O}\llbracket X \rrbracket$ with $\mathcal{O}$
Noetherian satisfy $\omega_{p, n}$-torsion stabilization. -/
theorem exists_omegaTorsion_stabilizes_of_module_finite [IsNoetherianRing O]
    [Module.Finite O⟦X⟧ N] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, omegaTorsion p O N n = omegaTorsion p O N n₀ :=
  exists_omegaTorsion_stabilizes

/-- **Uniform finite-cardinality stabilization of $N[\omega_{p, n}]$.** If $N$ is Noetherian over
$\mathcal{O}\llbracket X \rrbracket$ and every $N[\omega_{p, n}]$ is finite, then
$\bigsqcup_n N[\omega_{p, n}] = N[\omega_{p, n_0}]$ is finite of positive cardinality
$C_0 = \lvert N[\omega_{p, n_0}] \rvert$, with $\lvert N[\omega_{p, n}] \rvert = C_0$ for all
$n \ge n_0$ and $\lvert N[\omega_{p, n}] \rvert \mid C_0$ (hence $\le C_0$) for all
$n \in \mathbb{N}$. -/
theorem exists_natCard_omegaTorsion_stabilizes [IsNoetherian O⟦X⟧ N]
    (hfin : ∀ n : ℕ, Finite (omegaTorsion p O N n)) :
    ∃ n₀ : ℕ,
      Finite (omegaTorsionSup p O N) ∧
      omegaTorsionSup p O N = omegaTorsion p O N n₀ ∧
      0 < Nat.card (omegaTorsion p O N n₀) ∧
      (∀ n ≥ n₀, Nat.card (omegaTorsion p O N n) = Nat.card (omegaTorsion p O N n₀)) ∧
      (∀ n : ℕ, Nat.card (omegaTorsion p O N n) ∣ Nat.card (omegaTorsion p O N n₀) ∧
        Nat.card (omegaTorsion p O N n) ≤ Nat.card (omegaTorsion p O N n₀)) := by
  obtain ⟨n₀, hsup, hstab, hle_all⟩ := exists_omegaTorsion_eq_omegaTorsionSup (p := p) (O := O)
    (N := N)
  have hfin₀ : Finite (omegaTorsion p O N n₀) := hfin n₀
  have hfin_sup : Finite (omegaTorsionSup p O N) := by
    rw [hsup]
    exact hfin₀
  have hpos₀ : 0 < Nat.card (omegaTorsion p O N n₀) := Nat.card_pos
  refine ⟨n₀, hfin_sup, hsup, hpos₀, fun n hn ↦ by rw [hstab n hn], fun n ↦ ?_⟩
  have hdvd : Nat.card (omegaTorsion p O N n) ∣ Nat.card (omegaTorsion p O N n₀) :=
    AddSubgroup.card_dvd_of_le (show (omegaTorsion p O N n).toAddSubgroup ≤
      (omegaTorsion p O N n₀).toAddSubgroup from hle_all n)
  exact ⟨hdvd, Nat.le_of_dvd hpos₀ hdvd⟩

end ChainAndStabilization

section PseudoNullAndSupport

/-- For any finite $\mathcal{O}\llbracket X \rrbracket$-module $E$ and level $n \in \mathbb{N}$,
`omegaTorsion p O E n` is finite and its cardinality divides (so is at most) $\lvert E \rvert$. -/
theorem finite_omegaTorsion_and_card_le_of_finite (p : ℕ) (O : Type*) [CommRing O] (E : Type*)
    [AddCommGroup E] [Module O⟦X⟧ E] [Finite E] (n : ℕ) :
    Finite (omegaTorsion p O E n) ∧
      Nat.card (omegaTorsion p O E n) ∣ Nat.card E ∧
      Nat.card (omegaTorsion p O E n) ≤ Nat.card E := by
  have hfin : Finite (omegaTorsion p O E n) := inferInstance
  have hdvd : Nat.card (omegaTorsion p O E n) ∣ Nat.card E :=
    AddSubgroup.card_addSubgroup_dvd_card (omegaTorsion p O E n).toAddSubgroup
  exact ⟨hfin, hdvd, Nat.le_of_dvd Nat.card_pos hdvd⟩

/-- Over a discrete valuation ring $\mathcal{O}$ with finite residue field, any pseudo-null
$\mathcal{O}\llbracket X \rrbracket$-module $N$ is finite and so has finite $\omega_{p, n}$-torsion
at every level $n \in \mathbb{N}$. -/
theorem finite_omegaTorsion_of_isPseudoNull (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] {N : Type*} [AddCommGroup N]
    [Module O⟦X⟧ N] (hN : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) (n : ℕ) :
    Finite N ∧ Finite (omegaTorsion p O N n) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hfinN : Finite N := (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp hN
  exact ⟨hfinN, inferInstance⟩

/-- **Soulé–Neukirch–Schmidt–Wingberg cyclotomic-support criterion for pseudo-null torsion.** Over a
Noetherian coefficient ring $\mathcal{O}$, if $N$ is a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module satisfying `AvoidsCyclotomicSupport p O N`, then
`omegaTorsion p O N n` is a pseudo-null $\mathcal{O}\llbracket X \rrbracket$-module for every
$n \in \mathbb{N}$. -/
theorem isPseudoNull_omegaTorsion_of_avoidsCyclotomicSupport {p : ℕ} {O : Type*} [CommRing O]
    [IsNoetherianRing O] {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N]
    (havoid : AvoidsCyclotomicSupport p O N) (n : ℕ) :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (omegaTorsion p O N n) := by
  have hfg : Module.Finite O⟦X⟧ (omegaTorsion p O N n) :=
    Module.Finite.of_injective (omegaTorsion p O N n).subtype
      (omegaTorsion p O N n).injective_subtype
  exact TauCeti.Iwasawa.isPseudoNull_of_mem_annihilator (havoid n)
    (omegaSeries_mem_annihilator_omegaTorsion p O N n)
    (Module.support_subset_of_injective (omegaTorsion p O N n).subtype
      (omegaTorsion p O N n).injective_subtype)

/-- **Uniform finiteness of $\omega_{p, n}$-torsion away from cyclotomic primes.** Over a discrete
valuation ring $\mathcal{O}$ with finite residue field, if $N$ is a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module satisfying `AvoidsCyclotomicSupport p O N`, then
`omegaTorsion p O N n` is finite at every level $n \in \mathbb{N}$, and when $p$ is prime,
`omegaTorsionSup p O N` is pseudo-null and finite. -/
theorem finite_omegaTorsion_of_avoidsCyclotomicSupport {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)] {N : Type*}
    [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N]
    (havoid : AvoidsCyclotomicSupport p O N) :
    (∀ n : ℕ, Finite (omegaTorsion p O N n)) ∧
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (omegaTorsionSup p O N) ∧
      Finite (omegaTorsionSup p O N) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hpn : ∀ n : ℕ, TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (omegaTorsion p O N n) :=
    isPseudoNull_omegaTorsion_of_avoidsCyclotomicSupport havoid
  have hfin : ∀ n : ℕ, Finite (omegaTorsion p O N n) := fun n ↦
    (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp (hpn n)
  obtain ⟨n₀, hsup, _, _⟩ := exists_omegaTorsion_eq_omegaTorsionSup (p := p) (O := O) (N := N)
  have hfin_sup : Finite (omegaTorsionSup p O N) := by
    rw [hsup]
    exact hfin n₀
  have hpn_sup : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (omegaTorsionSup p O N) :=
    (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mpr hfin_sup
  exact ⟨hfin, hpn_sup, hfin_sup⟩

end PseudoNullAndSupport

/-! ### 2. Six-Term Snake-Lemma Sequence and Coinvariant Comparison -/

section SnakeComparison

private lemma padicValNat_mul_of_ne_zero {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private lemma padicValNat_le_of_dvd_of_pos {p a b : ℕ} [Fact p.Prime] (hb : 0 < b) (hdvd : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  obtain ⟨k, rfl⟩ := hdvd
  have ha : a ≠ 0 := left_ne_zero_of_mul hb.ne'
  have hk : k ≠ 0 := right_ne_zero_of_mul hb.ne'
  rw [padicValNat_mul_of_ne_zero ha hk]
  exact Nat.le_add_right _ _

/-- **Six-term scalar torsion–coinvariant snake exact sequence.** Given a short exact sequence
$0 \to E \xrightarrow{i} Y \xrightarrow{q} M \to 0$ of $R$-modules and a scalar $\theta \in R$,
multiplication by $\theta$ yields the exact six-term sequence
$0 \to E[\theta] \to Y[\theta] \to M[\theta] \xrightarrow{\delta_\theta} E / \theta E \to
Y / \theta Y \to M / \theta M \to 0$. -/
theorem snake_six_term_exact {R E Y M : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup Y] [Module R Y] [AddCommGroup M] [Module R M] (θ : R) {i : E →ₗ[R] Y}
    {q : Y →ₗ[R] M} (hi : Injective i) (hiq : Exact i q) (hq : Surjective q) :
    Injective (TauCeti.torsionByMap θ i) ∧
      Exact (TauCeti.torsionByMap θ i) (TauCeti.torsionByMap θ q) ∧
      Exact (TauCeti.torsionByMap θ q) (TauCeti.torsionByδ θ hiq hi hq) ∧
      Exact (TauCeti.torsionByδ θ hiq hi hq) (QuotSMulTop.map θ i) ∧
      Exact (QuotSMulTop.map θ i) (QuotSMulTop.map θ q) ∧
      Surjective (QuotSMulTop.map θ q) :=
  ⟨TauCeti.injective_torsionByMap hi,
    TauCeti.exact_torsionByMap hiq hi,
    TauCeti.exact_torsionByMap_torsionByδ hiq hi hq,
    TauCeti.exact_torsionByδ_quotSMulTop_map hiq hi hq,
    QuotSMulTop.map_exact θ hiq hq,
    QuotSMulTop.map_surjective θ hq⟩

/-- **Cyclotomic $\omega_{p, n}$ six-term snake exact sequence.** Specialization of
`snake_six_term_exact` to $\theta = \omega_{p, n}(X) \in \mathcal{O}\llbracket X \rrbracket$,
connecting `omegaTorsion` with `QuotSMulTop (omegaSeries p O n)` along any short exact sequence
$0 \to E \to Y \to M \to 0$ of $\mathcal{O}\llbracket X \rrbracket$-modules. -/
theorem omega_snake_six_term_exact (p : ℕ) (O : Type*) [CommRing O] {E Y M : Type*}
    [AddCommGroup E] [Module O⟦X⟧ E] [AddCommGroup Y] [Module O⟦X⟧ Y] [AddCommGroup M]
    [Module O⟦X⟧ M] (n : ℕ) {i : E →ₗ[O⟦X⟧] Y} {q : Y →ₗ[O⟦X⟧] M} (hi : Injective i)
    (hiq : Exact i q) (hq : Surjective q) :
    let θ := Iwasawa.omegaSeries p O n
    Injective (TauCeti.torsionByMap θ i : omegaTorsion p O E n →ₗ[O⟦X⟧] omegaTorsion p O Y n) ∧
      Exact (TauCeti.torsionByMap θ i) (TauCeti.torsionByMap θ q) ∧
      Exact (TauCeti.torsionByMap θ q) (TauCeti.torsionByδ θ hiq hi hq) ∧
      Exact (TauCeti.torsionByδ θ hiq hi hq) (QuotSMulTop.map θ i) ∧
      Exact (QuotSMulTop.map θ i) (QuotSMulTop.map θ q) ∧
      Surjective (QuotSMulTop.map θ q) :=
  snake_six_term_exact (Iwasawa.omegaSeries p O n) hi hiq hq

/-- In a short exact sequence $0 \to E \xrightarrow{i} Y \xrightarrow{q} M \to 0$ with $E$ finite,
the coinvariant surjection $\overline{q} : Y / \theta Y \twoheadrightarrow M / \theta M$ has finite
kernel whose cardinality divides $\lvert E[\theta] \rvert = \lvert E / \theta E \rvert$ and hence
is at most $\lvert E \rvert$. -/
theorem natCard_ker_quotSMulTop_map_right_le {R E Y M : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] [Finite E] [AddCommGroup Y] [Module R Y] [AddCommGroup M] [Module R M] (θ : R)
    {i : E →ₗ[R] Y} {q : Y →ₗ[R] M} (hiq : Exact i q) (hq : Surjective q) :
    Finite (LinearMap.ker (QuotSMulTop.map θ q)) ∧
      Nat.card (LinearMap.ker (QuotSMulTop.map θ q)) ∣ Nat.card (Submodule.torsionBy R E θ) ∧
      Nat.card (LinearMap.ker (QuotSMulTop.map θ q)) ≤ Nat.card E := by
  have hfin_quotE : Finite (QuotSMulTop θ E) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hex : Exact (QuotSMulTop.map θ i) (QuotSMulTop.map θ q) := QuotSMulTop.map_exact θ hiq hq
  have hker_eq : LinearMap.ker (QuotSMulTop.map θ q) = LinearMap.range (QuotSMulTop.map θ i) :=
    hex.linearMap_ker_eq
  have hfin_ker : Finite (LinearMap.ker (QuotSMulTop.map θ q)) := by
    rw [hker_eq]
    exact Finite.of_surjective _ (QuotSMulTop.map θ i).surjective_rangeRestrict
  have hdvd_quot : Nat.card (LinearMap.ker (QuotSMulTop.map θ q)) ∣ Nat.card (QuotSMulTop θ E) := by
    rw [hker_eq, LinearMap.card_eq_card_range_mul_card_ker (QuotSMulTop.map θ i)]
    exact dvd_mul_right _ _
  have hdvd_tors :
      Nat.card (LinearMap.ker (QuotSMulTop.map θ q)) ∣ Nat.card (Submodule.torsionBy R E θ) := by
    rwa [TauCeti.natCard_quotSMulTop_eq_natCard_torsionBy θ (M := E)] at hdvd_quot
  have hdvd_E : Nat.card (Submodule.torsionBy R E θ) ∣ Nat.card E :=
    AddSubgroup.card_addSubgroup_dvd_card (Submodule.torsionBy R E θ).toAddSubgroup
  exact ⟨hfin_ker, hdvd_tors, Nat.le_of_dvd Nat.card_pos (hdvd_tors.trans hdvd_E)⟩

/-- Dually, in a short exact sequence $0 \to M \xrightarrow{j} Y \xrightarrow{\pi} E \to 0$ with $E$
finite, the coinvariant map $\overline{j} : M / \theta M \to Y / \theta Y$ has finite kernel and
cokernel, each of cardinality dividing $\lvert E[\theta] \rvert = \lvert E / \theta E \rvert$ and at
most $\lvert E \rvert$. -/
theorem natCard_ker_quotSMulTop_map_left_le {R M Y E : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup Y] [Module R Y] [AddCommGroup E] [Module R E] [Finite E] (θ : R)
    {j : M →ₗ[R] Y} {π : Y →ₗ[R] E} (hj : Injective j) (hjπ : Exact j π) (hπ : Surjective π) :
    Finite (LinearMap.ker (QuotSMulTop.map θ j)) ∧
      Nat.card (LinearMap.ker (QuotSMulTop.map θ j)) ∣ Nat.card (Submodule.torsionBy R E θ) ∧
      Nat.card (LinearMap.ker (QuotSMulTop.map θ j)) ≤ Nat.card E ∧
      Nat.card (QuotSMulTop θ Y ⧸ LinearMap.range (QuotSMulTop.map θ j)) =
        Nat.card (Submodule.torsionBy R E θ) ∧
      Nat.card (QuotSMulTop θ Y ⧸ LinearMap.range (QuotSMulTop.map θ j)) ≤ Nat.card E := by
  have hexδ := TauCeti.exact_torsionByδ_quotSMulTop_map (r := θ) hjπ hj hπ
  have hker_eq :
      LinearMap.ker (QuotSMulTop.map θ j) =
        LinearMap.range (TauCeti.torsionByδ θ hjπ hj hπ) :=
    hexδ.linearMap_ker_eq
  have hfin_ker : Finite (LinearMap.ker (QuotSMulTop.map θ j)) := by
    rw [hker_eq]
    exact Finite.of_surjective _ (TauCeti.torsionByδ θ hjπ hj hπ).surjective_rangeRestrict
  have hdvd_tors :
      Nat.card (LinearMap.ker (QuotSMulTop.map θ j)) ∣ Nat.card (Submodule.torsionBy R E θ) := by
    rw [hker_eq, LinearMap.card_eq_card_range_mul_card_ker (TauCeti.torsionByδ θ hjπ hj hπ)]
    exact dvd_mul_right _ _
  have hdvd_E : Nat.card (Submodule.torsionBy R E θ) ∣ Nat.card E :=
    AddSubgroup.card_addSubgroup_dvd_card (Submodule.torsionBy R E θ).toAddSubgroup
  have hfin_quotE : Finite (QuotSMulTop θ E) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hex_q : Exact (QuotSMulTop.map θ j) (QuotSMulTop.map θ π) := QuotSMulTop.map_exact θ hjπ hπ
  have hsurj_q : Surjective (QuotSMulTop.map θ π) := QuotSMulTop.map_surjective θ hπ
  let ecoker : (QuotSMulTop θ Y ⧸ LinearMap.range (QuotSMulTop.map θ j)) ≃ₗ[R] QuotSMulTop θ E :=
    Submodule.quotEquivOfEq _ _ hex_q.linearMap_ker_eq.symm ≪≫ₗ
      (QuotSMulTop.map θ π).quotKerEquivOfSurjective hsurj_q
  have hcoker_eq : Nat.card (QuotSMulTop θ Y ⧸ LinearMap.range (QuotSMulTop.map θ j)) =
      Nat.card (Submodule.torsionBy R E θ) := by
    rw [Nat.card_congr ecoker.toEquiv, TauCeti.natCard_quotSMulTop_eq_natCard_torsionBy θ (M := E)]
  have hle_E : Nat.card (Submodule.torsionBy R E θ) ≤ Nat.card E :=
    Nat.le_of_dvd Nat.card_pos hdvd_E
  refine ⟨hfin_ker, hdvd_tors, Nat.le_of_dvd Nat.card_pos (hdvd_tors.trans hdvd_E), hcoker_eq, ?_⟩
  rw [hcoker_eq]
  exact hle_E

/-- In $0 \to E \xrightarrow{i} Y \xrightarrow{q} M \to 0$ with $E$ finite and $M / \theta M$
finite, $Y / \theta Y$ is finite and
$\lvert v_p(\lvert Y / \theta Y \rvert) - v_p(\lvert M / \theta M \rvert) \rvert \le
v_p(\lvert E \rvert)$ for every prime $p$. -/
theorem abs_padicValNat_quotSMulTop_sub_le_of_finite_left {p : ℕ} [Fact p.Prime] {R E Y M : Type*}
    [CommRing R] [AddCommGroup E] [Module R E] [Finite E] [AddCommGroup Y] [Module R Y]
    [AddCommGroup M] [Module R M] (θ : R) {i : E →ₗ[R] Y} {q : Y →ₗ[R] M} (hiq : Exact i q)
    (hq : Surjective q) [Finite (QuotSMulTop θ M)] :
    Finite (QuotSMulTop θ Y) ∧
      |(padicValNat p (Nat.card (QuotSMulTop θ Y)) : ℤ) -
        (padicValNat p (Nat.card (QuotSMulTop θ M)) : ℤ)| ≤
          (padicValNat p (Nat.card E) : ℤ) := by
  have hfinY : Finite (QuotSMulTop θ Y) :=
    (TauCeti.finite_quotSMulTop_iff_of_exact_of_finite_left θ hiq hq).mpr inferInstance
  obtain ⟨_, hdvd_tors, _⟩ := natCard_ker_quotSMulTop_map_right_le θ hiq hq
  have hdvd_E : Nat.card (Submodule.torsionBy R E θ) ∣ Nat.card E :=
    AddSubgroup.card_addSubgroup_dvd_card (Submodule.torsionBy R E θ).toAddSubgroup
  have hsurj : Surjective (QuotSMulTop.map θ q) := QuotSMulTop.map_surjective θ hq
  have hcard : Nat.card (QuotSMulTop θ Y) =
      Nat.card (QuotSMulTop θ M) * Nat.card (LinearMap.ker (QuotSMulTop.map θ q)) := by
    rw [LinearMap.card_eq_card_range_mul_card_ker (QuotSMulTop.map θ q),
      LinearMap.range_eq_top.mpr hsurj, Nat.card_congr Submodule.topEquiv.toEquiv]
  have hM_ne : Nat.card (QuotSMulTop θ M) ≠ 0 := Nat.card_pos.ne'
  have hker_dvd_E : Nat.card (LinearMap.ker (QuotSMulTop.map θ q)) ∣ Nat.card E :=
    hdvd_tors.trans hdvd_E
  have hker_ne : Nat.card (LinearMap.ker (QuotSMulTop.map θ q)) ≠ 0 :=
    ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hker_dvd_E
  have hval_mul : padicValNat p (Nat.card (QuotSMulTop θ Y)) =
      padicValNat p (Nat.card (QuotSMulTop θ M)) +
        padicValNat p (Nat.card (LinearMap.ker (QuotSMulTop.map θ q))) := by
    rw [hcard, padicValNat_mul_of_ne_zero hM_ne hker_ne]
  have hval_le : padicValNat p (Nat.card (LinearMap.ker (QuotSMulTop.map θ q))) ≤
      padicValNat p (Nat.card E) :=
    padicValNat_le_of_dvd_of_pos Nat.card_pos hker_dvd_E
  refine ⟨hfinY, ?_⟩
  rw [hval_mul, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Int.ofNat_le.mpr hval_le

end SnakeComparison

/-! ### 3. Four-Term Coinvariant Descent and Uniform Kernel/Cokernel Control -/

section GeneralExactFour

variable {R K Q H C : Type*} [CommRing R] [AddCommGroup K] [Module R K] [AddCommGroup Q]
  [Module R Q] [AddCommGroup H] [Module R H] [AddCommGroup C] [Module R C]

/-- Canonical $R$-linear isomorphism $H / \mathrm{im}(f) \simeq_R C$ induced by an exact pair
$Q \xrightarrow{f} H \xrightarrow{g} C \to 0$ with $g$ surjective. -/
noncomputable def cokerEquivOfExact {f : Q →ₗ[R] H} {g : H →ₗ[R] C} (hfg : Exact f g)
    (hg : Surjective g) : (H ⧸ LinearMap.range f) ≃ₗ[R] C :=
  Submodule.quotEquivOfEq (LinearMap.range f) (LinearMap.ker g) hfg.linearMap_ker_eq.symm ≪≫ₗ
    g.quotKerEquivOfSurjective hg

@[scoped simp]
theorem cokerEquivOfExact_mk {f : Q →ₗ[R] H} {g : H →ₗ[R] C} (hfg : Exact f g) (hg : Surjective g)
    (x : H) :
    cokerEquivOfExact hfg hg (Submodule.Quotient.mk x) = g x :=
  (rfl)

/-- When the outer terms $K$ and $C$ of an exact sequence $K \xrightarrow{\alpha} Q \xrightarrow{f}
H \xrightarrow{g} C \to 0$ are subsingletons, $f$ promotes to a canonical $R$-linear isomorphism
$Q \simeq_R H$. -/
noncomputable def descentEquivOfSubsingleton {α : K →ₗ[R] Q} {f : Q →ₗ[R] H} {g : H →ₗ[R] C}
    (hαf : Exact α f) (hfg : Exact f g) [Subsingleton K] [Subsingleton C] : Q ≃ₗ[R] H :=
  LinearEquiv.ofBijective f
    ⟨(injective_iff_map_eq_zero f).mpr fun q hq ↦ by
      obtain ⟨k, rfl⟩ := (hαf q).mp hq
      rw [Subsingleton.elim k 0, map_zero],
    fun x ↦ (hfg x).mp (Subsingleton.elim (g x) 0)⟩

@[scoped simp]
theorem descentEquivOfSubsingleton_apply {α : K →ₗ[R] Q} {f : Q →ₗ[R] H} {g : H →ₗ[R] C}
    (hαf : Exact α f) (hfg : Exact f g) [Subsingleton K] [Subsingleton C] (q : Q) :
    descentEquivOfSubsingleton hαf hfg q = f q :=
  (rfl)

/-- In an exact pair $K \xrightarrow{\alpha} Q \xrightarrow{f} H$ with $K$ finite, $\ker(f)$ is
finite and its cardinality divides (hence is at most) $\lvert K \rvert$. -/
theorem natCard_ker_dvd_of_exact₄ {α : K →ₗ[R] Q} {f : Q →ₗ[R] H} (hαf : Exact α f) [Finite K] :
    Finite (LinearMap.ker f) ∧
      Nat.card (LinearMap.ker f) ∣ Nat.card K ∧
      Nat.card (LinearMap.ker f) ≤ Nat.card K := by
  have hker : LinearMap.ker f = LinearMap.range α := hαf.linearMap_ker_eq
  have hfin : Finite (LinearMap.ker f) := by
    rw [hker]
    exact Finite.of_surjective _ α.surjective_rangeRestrict
  have hdvd : Nat.card (LinearMap.ker f) ∣ Nat.card K := by
    rw [hker, LinearMap.card_eq_card_range_mul_card_ker α]
    exact dvd_mul_right _ _
  exact ⟨hfin, hdvd, Nat.le_of_dvd Nat.card_pos hdvd⟩

/-- In an exact sequence $Q \xrightarrow{f} H \xrightarrow{g} C \to 0$, the cokernel
$H / \mathrm{im}(f)$ has the same cardinality and finiteness as $C$. -/
theorem natCard_coker_eq_of_exact₄ {f : Q →ₗ[R] H} {g : H →ₗ[R] C} (hfg : Exact f g)
    (hg : Surjective g) :
    Nat.card (H ⧸ LinearMap.range f) = Nat.card C ∧
      (Finite (H ⧸ LinearMap.range f) ↔ Finite C) := by
  let e := cokerEquivOfExact hfg hg
  exact ⟨Nat.card_congr e.toEquiv, ⟨fun _ ↦ Finite.of_equiv _ e.toEquiv,
    fun _ ↦ Finite.of_equiv _ e.symm.toEquiv⟩⟩

/-- In an exact sequence $K \xrightarrow{\alpha} Q \xrightarrow{f} H \xrightarrow{g} C$ with $K$
and $C$ finite, $H$ is finite if and only if $Q$ is finite. -/
theorem finite_iff_of_exact₄ {α : K →ₗ[R] Q} {f : Q →ₗ[R] H} {g : H →ₗ[R] C} (hαf : Exact α f)
    (hfg : Exact f g) [Finite K] [Finite C] :
    Finite H ↔ Finite Q := by
  obtain ⟨hfin_ker, _, _⟩ := natCard_ker_dvd_of_exact₄ hαf
  have hex_im : Exact (LinearMap.range f).subtype g := hfg.range_subtype
  refine ⟨fun hfinH ↦ ?_, fun hfinQ ↦ ?_⟩
  · have hfin_im : Finite (LinearMap.range f) := inferInstance
    exact f.exact_subtype_rangeRestrict.finite
  · have hfin_im : Finite (LinearMap.range f) :=
      Finite.of_surjective _ f.surjective_rangeRestrict
    exact hex_im.finite

/-- **Unconditional multiplicative cardinality identity.** Along any exact sequence
$Q \xrightarrow{f} H \xrightarrow{g} C \to 0$ of $R$-modules,
$\lvert H \rvert \cdot \lvert \ker(f) \rvert = \lvert Q \rvert \cdot \lvert C \rvert$. -/
theorem natCard_mul_ker_eq_natCard_mul_coker_of_exact₄ {f : Q →ₗ[R] H} {g : H →ₗ[R] C}
    (hfg : Exact f g) (hg : Surjective g) :
    Nat.card H * Nat.card (LinearMap.ker f) = Nat.card Q * Nat.card C := by
  have hQ : Nat.card Q = Nat.card (LinearMap.range f) * Nat.card (LinearMap.ker f) :=
    LinearMap.card_eq_card_range_mul_card_ker f
  have hH : Nat.card H = Nat.card C * Nat.card (LinearMap.range f) := by
    rw [LinearMap.card_eq_card_range_mul_card_ker g, LinearMap.range_eq_top.mpr hg,
      Nat.card_congr Submodule.topEquiv.toEquiv, hfg.linearMap_ker_eq]
  rw [hH, hQ]
  ring

/-- **Exact and bounded $p$-adic valuation comparison in a four-term exact sequence.** Along an
exact sequence $K \xrightarrow{\alpha} Q \xrightarrow{f} H \xrightarrow{g} C \to 0$ with $K$, $C$,
and $Q$ finite, for every prime $p$:
$v_p(\lvert H \rvert) - v_p(\lvert Q \rvert) = v_p(\lvert C \rvert) - v_p(\lvert \ker(f) \rvert)$
in $\mathbb{Z}$, and
$\lvert v_p(\lvert H \rvert) - v_p(\lvert Q \rvert) \rvert \le
\max(v_p(\lvert K \rvert), v_p(\lvert C \rvert))$. -/
theorem abs_padicValNat_sub_le_of_exact₄ {p : ℕ} [Fact p.Prime] {α : K →ₗ[R] Q} {f : Q →ₗ[R] H}
    {g : H →ₗ[R] C} (hαf : Exact α f) (hfg : Exact f g) (hg : Surjective g) [Finite K] [Finite C]
    [Finite Q] :
    (padicValNat p (Nat.card H) : ℤ) - (padicValNat p (Nat.card Q) : ℤ) =
        (padicValNat p (Nat.card C) : ℤ) - (padicValNat p (Nat.card (LinearMap.ker f)) : ℤ) ∧
      |(padicValNat p (Nat.card H) : ℤ) - (padicValNat p (Nat.card Q) : ℤ)| ≤
        max (padicValNat p (Nat.card K) : ℤ) (padicValNat p (Nat.card C) : ℤ) := by
  have hfinH : Finite H := (finite_iff_of_exact₄ hαf hfg).mpr inferInstance
  obtain ⟨hfin_ker, hdvd_K, _⟩ := natCard_ker_dvd_of_exact₄ hαf
  have hmul := natCard_mul_ker_eq_natCard_mul_coker_of_exact₄ hfg hg
  have hH_ne : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hker_ne : Nat.card (LinearMap.ker f) ≠ 0 := Nat.card_pos.ne'
  have hQ_ne : Nat.card Q ≠ 0 := Nat.card_pos.ne'
  have hC_ne : Nat.card C ≠ 0 := Nat.card_pos.ne'
  have hval_eq : padicValNat p (Nat.card H) + padicValNat p (Nat.card (LinearMap.ker f)) =
      padicValNat p (Nat.card Q) + padicValNat p (Nat.card C) := by
    rw [← padicValNat_mul_of_ne_zero hH_ne hker_ne, hmul, padicValNat_mul_of_ne_zero hQ_ne hC_ne]
  have hdiff : (padicValNat p (Nat.card H) : ℤ) - (padicValNat p (Nat.card Q) : ℤ) =
      (padicValNat p (Nat.card C) : ℤ) - (padicValNat p (Nat.card (LinearMap.ker f)) : ℤ) := by
    omega
  have hle_K : (padicValNat p (Nat.card (LinearMap.ker f)) : ℤ) ≤
      (padicValNat p (Nat.card K) : ℤ) :=
    Int.ofNat_le.mpr (padicValNat_le_of_dvd_of_pos Nat.card_pos hdvd_K)
  have hnonneg_C : (0 : ℤ) ≤ (padicValNat p (Nat.card C) : ℤ) := Nat.cast_nonneg _
  have hnonneg_ker : (0 : ℤ) ≤ (padicValNat p (Nat.card (LinearMap.ker f)) : ℤ) :=
    Nat.cast_nonneg _
  refine ⟨hdiff, ?_⟩
  rw [hdiff, abs_le]
  refine ⟨?_, ?_⟩
  · have hmax : (padicValNat p (Nat.card K) : ℤ) ≤
        max (padicValNat p (Nat.card K) : ℤ) (padicValNat p (Nat.card C) : ℤ) :=
      le_max_left _ _
    linarith
  · have hmax : (padicValNat p (Nat.card C) : ℤ) ≤
        max (padicValNat p (Nat.card K) : ℤ) (padicValNat p (Nat.card C) : ℤ) :=
      le_max_right _ _
    linarith

end GeneralExactFour

section TowerDescentControl

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] {E M N : Type*}
  [AddCommGroup E] [Module O⟦X⟧ E] [AddCommGroup M] [Module O⟦X⟧ M]
  [AddCommGroup N] [Module O⟦X⟧ N] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
  [∀ n, Module O⟦X⟧ (H n)]

/-- **Uniform finite-kernel and finite-cokernel bounds along a coinvariant descent tower.** Suppose
that at every level $n \in \mathbb{N}$ we have an exact descent sequence
$E[\omega_{p, n}] \xrightarrow{\alpha_n} M / \omega_{p, n} M \xrightarrow{f_n} H_n \xrightarrow{g_n}
N[\omega_{p, n}] \to 0$, where $E$ is finite and $N$ is Noetherian over
$\mathcal{O}\llbracket X \rrbracket$ with $N[\omega_{p, n}]$ finite for all $n \in \mathbb{N}$. Then
there exists $n_0 \in \mathbb{N}$ such that for every $n \in \mathbb{N}$, $\ker(f_n)$ and
$H_n / \mathrm{im}(f_n)$ are finite with $\lvert \ker(f_n) \rvert \le \lvert E \rvert$ and
$\lvert H_n / \mathrm{im}(f_n) \rvert \le \lvert N[\omega_{p, n_0}] \rvert$ (with equality for all
$n \ge n_0$). -/
theorem exists_uniform_ker_coker_bounds_of_descent [Finite E] [IsNoetherian O⟦X⟧ N]
    (hfinN : ∀ n : ℕ, Finite (omegaTorsion p O N n))
    {α : ∀ n, omegaTorsion p O E n →ₗ[O⟦X⟧] QuotSMulTop (Iwasawa.omegaSeries p O n) M}
    {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p O n) M →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hαf : ∀ n, Exact (α n) (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    ∃ n₀ : ℕ,
      (∀ n : ℕ,
        Finite (LinearMap.ker (f n)) ∧
        Nat.card (LinearMap.ker (f n)) ≤ Nat.card E ∧
        Finite (H n ⧸ LinearMap.range (f n)) ∧
        Nat.card (H n ⧸ LinearMap.range (f n)) ≤ Nat.card (omegaTorsion p O N n₀)) ∧
      (∀ n ≥ n₀,
        Nat.card (H n ⧸ LinearMap.range (f n)) = Nat.card (omegaTorsion p O N n₀)) := by
  obtain ⟨n₀, _, _, _, hstab_card, hbound_card⟩ :=
    exists_natCard_omegaTorsion_stabilizes (p := p) (O := O) (N := N) hfinN
  refine ⟨n₀, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hfinE_n, _, hleE_n⟩ := finite_omegaTorsion_and_card_le_of_finite p O E n
    obtain ⟨hfin_ker, _, hle_ker⟩ := natCard_ker_dvd_of_exact₄ (hαf n)
    have hfinN_n : Finite (omegaTorsion p O N n) := hfinN n
    obtain ⟨hcoker_card, hcoker_fin_iff⟩ := natCard_coker_eq_of_exact₄ (hfg n) (hg n)
    refine ⟨hfin_ker, hle_ker.trans hleE_n, hcoker_fin_iff.mpr hfinN_n, ?_⟩
    rw [hcoker_card]
    exact (hbound_card n).2
  · rw [(natCard_coker_eq_of_exact₄ (hfg n) (hg n)).1, hstab_card n hn]

/-- **Uniform $p$-adic valuation comparison along a coinvariant descent tower.** Under the
hypotheses of `exists_uniform_ker_coker_bounds_of_descent`, if $M / \omega_{p, n} M$ is finite for
every $n \in \mathbb{N}$, there exists $B \in \mathbb{Z}$ with $0 \le B$ such that at every level
$n \in \mathbb{N}$, $H_n$ is finite and
$\lvert v_p(\lvert H_n \rvert) - v_p(\lvert M / \omega_{p, n} M \rvert) \rvert \le B$. -/
theorem exists_uniform_padicValNat_bound_of_descent [Finite E] [IsNoetherian O⟦X⟧ N]
    (hfinN : ∀ n : ℕ, Finite (omegaTorsion p O N n))
    (hfinM : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M))
    {α : ∀ n, omegaTorsion p O E n →ₗ[O⟦X⟧] QuotSMulTop (Iwasawa.omegaSeries p O n) M}
    {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p O n) M →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hαf : ∀ n, Exact (α n) (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ n : ℕ,
      Finite (H n) ∧
      |(padicValNat p (Nat.card (H n)) : ℤ) -
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ)| ≤ B := by
  obtain ⟨n₀, _, _, hpos₀, _, hbound_card⟩ :=
    exists_natCard_omegaTorsion_stabilizes (p := p) (O := O) (N := N) hfinN
  set B : ℤ := max (padicValNat p (Nat.card E) : ℤ)
    (padicValNat p (Nat.card (omegaTorsion p O N n₀)) : ℤ)
  have hB_nonneg : 0 ≤ B := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  refine ⟨B, hB_nonneg, fun n ↦ ?_⟩
  obtain ⟨hfinE_n, hdvdE_n, _⟩ := finite_omegaTorsion_and_card_le_of_finite p O E n
  have hfinN_n : Finite (omegaTorsion p O N n) := hfinN n
  have hfinM_n : Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M) := hfinM n
  have hfinH_n : Finite (H n) := (finite_iff_of_exact₄ (hαf n) (hfg n)).mpr hfinM_n
  obtain ⟨_, habs_n⟩ := abs_padicValNat_sub_le_of_exact₄ (p := p) (hαf n) (hfg n) (hg n)
  have hvalE_le : (padicValNat p (Nat.card (omegaTorsion p O E n)) : ℤ) ≤
      (padicValNat p (Nat.card E) : ℤ) :=
    Int.ofNat_le.mpr (padicValNat_le_of_dvd_of_pos Nat.card_pos hdvdE_n)
  have hvalN_le : (padicValNat p (Nat.card (omegaTorsion p O N n)) : ℤ) ≤
      (padicValNat p (Nat.card (omegaTorsion p O N n₀)) : ℤ) :=
    Int.ofNat_le.mpr (padicValNat_le_of_dvd_of_pos hpos₀ (hbound_card n).1)
  exact ⟨hfinH_n, habs_n.trans (max_le_max hvalE_le hvalN_le)⟩

/-- **Asymptotic Iwasawa $(\mu, \lambda, \nu)$ valuation transfer along a Jannsen descent tower.**
Over a complete mixed-characteristic $(0, p)$ discrete valuation ring $\mathcal{O}$ with finite
residue field, suppose $M$ is a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module, $N$
is Noetherian over $\mathcal{O}\llbracket X \rrbracket$ with $N[\omega_{p, n}]$ finite for all
$n \in \mathbb{N}$, and at every level $n \in \mathbb{N}$ there is a short exact sequence
$0 \to M / \omega_{p, n} M \xrightarrow{f_n} H_n \xrightarrow{g_n} N[\omega_{p, n}] \to 0$ with
$H_n$ finite. Then $M$ is $\mathcal{O}\llbracket X \rrbracket$-torsion and there exist
$N_1 \in \mathbb{N}$ and $\nu_H \in \mathbb{Z}$ such that for every $n \ge N_1$,
$v_p(\lvert H_n \rvert) = f \mu_{\mathcal{O}}(M) p^n + f e \lambda_{\mathcal{O}}(M) n + \nu_H$. -/
theorem exists_padicValNat_growth_of_shortExact_descent [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [CharP (ResidueField O) p] [Module.Finite O⟦X⟧ M] [IsNoetherian O⟦X⟧ N]
    (hfinN : ∀ n : ℕ, Finite (omegaTorsion p O N n)) (hfinH : ∀ n : ℕ, Finite (H n))
    {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p O n) M →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hf : ∀ n, Injective (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    Module.IsTorsion O⟦X⟧ M ∧
      ∃ (N₁ : ℕ) (ν_H : ℤ), ∀ n ≥ N₁,
        0 < Nat.card (H n) ∧
        (padicValNat p (Nat.card (H n)) : ℤ) =
          (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ) * (p : ℤ) ^ n +
            (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
              (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + ν_H := by
  have hfinM : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M) := fun n ↦ by
    have := hfinH n
    exact Finite.of_injective (f n) (hf n)
  have hM_tors : Module.IsTorsion O⟦X⟧ M :=
    Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfinM
  obtain ⟨N₀, ν_M, hgrowthM⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfinM
  obtain ⟨n₀, _, _, hpos_coker, hstab_coker, _⟩ :=
    exists_natCard_omegaTorsion_stabilizes (p := p) (O := O) (N := N) hfinN
  refine ⟨hM_tors, max N₀ n₀,
    ν_M + (padicValNat p (Nat.card (omegaTorsion p O N n₀)) : ℤ), fun n hn ↦ ?_⟩
  have hN₀ : N₀ ≤ n := (le_max_left N₀ n₀).trans hn
  have hn₀ : n₀ ≤ n := (le_max_right N₀ n₀).trans hn
  have hfinH_n : Finite (H n) := hfinH n
  obtain ⟨hposM_n, hvalM_n⟩ := hgrowthM n hN₀
  have hker_sub : Subsingleton (LinearMap.ker (f n)) :=
    (LinearMap.ker_eq_bot.mpr (hf n)) ▸ inferInstance
  have hker_card : Nat.card (LinearMap.ker (f n)) = 1 := Nat.card_unique
  have hmul : Nat.card (H n) =
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M) *
        Nat.card (omegaTorsion p O N n₀) := by
    have h4 := natCard_mul_ker_eq_natCard_mul_coker_of_exact₄ (hfg n) (hg n)
    rw [hker_card, mul_one, hstab_coker n hn₀] at h4
    exact h4
  have hvalH : (padicValNat p (Nat.card (H n)) : ℤ) =
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) +
        (padicValNat p (Nat.card (omegaTorsion p O N n₀)) : ℤ) := by
    rw [hmul, padicValNat_mul_of_ne_zero hposM_n.ne' hpos_coker.ne', Nat.cast_add]
  refine ⟨Nat.card_pos, ?_⟩
  rw [hvalH, hvalM_n]
  ring

end TowerDescentControl

section ExactIsomorphism

variable {p : ℕ} {O : Type*} [CommRing O] {E M N : Type*}
  [AddCommGroup E] [Module O⟦X⟧ E] [AddCommGroup M] [Module O⟦X⟧ M]
  [AddCommGroup N] [Module O⟦X⟧ N] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
  [∀ n, Module O⟦X⟧ (H n)]

/-- If every finite $\mathcal{O}\llbracket X \rrbracket$-submodule of $N$ is trivial and
`omegaTorsion p O N n` is finite, then `omegaTorsion p O N n = ⊥`. -/
theorem omegaTorsion_eq_bot_of_no_finite_submodules {n : ℕ}
    (hfin : Finite (omegaTorsion p O N n))
    (hno_fin : ∀ F : Submodule O⟦X⟧ N, Finite F → F = ⊥) :
    omegaTorsion p O N n = ⊥ :=
  hno_fin (omegaTorsion p O N n) hfin

/-- **Exact coinvariant descent isomorphism in the absence of finite submodules.** Suppose $E$ is a
subsingleton, $N[\omega_{p, n}]$ is finite, and $N$ contains no nonzero finite
$\mathcal{O}\llbracket X \rrbracket$-submodules. Then in any exact descent sequence
$E[\omega_{p, n}] \xrightarrow{\alpha_n} M / \omega_{p, n} M \xrightarrow{f_n} H_n \xrightarrow{g_n}
N[\omega_{p, n}] \to 0$, the map $f_n$ promotes to an exact
$\mathcal{O}\llbracket X \rrbracket$-linear isomorphism
$M / \omega_{p, n} M \simeq_{\mathcal{O}\llbracket X \rrbracket} H_n$. -/
noncomputable def descentEquivOfNoFiniteSubmodules [Subsingleton E] (n : ℕ)
    (hfinN : Finite (omegaTorsion p O N n))
    (hno_fin : ∀ F : Submodule O⟦X⟧ N, Finite F → F = ⊥)
    {α : omegaTorsion p O E n →ₗ[O⟦X⟧] QuotSMulTop (Iwasawa.omegaSeries p O n) M}
    {f : QuotSMulTop (Iwasawa.omegaSeries p O n) M →ₗ[O⟦X⟧] H n}
    {g : H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hαf : Exact α f) (hfg : Exact f g) :
    QuotSMulTop (Iwasawa.omegaSeries p O n) M ≃ₗ[O⟦X⟧] H n := by
  have hsubN : Subsingleton (omegaTorsion p O N n) :=
    Submodule.subsingleton_iff_eq_bot.mpr
      (omegaTorsion_eq_bot_of_no_finite_submodules hfinN hno_fin)
  exact descentEquivOfSubsingleton hαf hfg

@[scoped simp]
theorem descentEquivOfNoFiniteSubmodules_apply [Subsingleton E] (n : ℕ)
    (hfinN : Finite (omegaTorsion p O N n))
    (hno_fin : ∀ F : Submodule O⟦X⟧ N, Finite F → F = ⊥)
    {α : omegaTorsion p O E n →ₗ[O⟦X⟧] QuotSMulTop (Iwasawa.omegaSeries p O n) M}
    {f : QuotSMulTop (Iwasawa.omegaSeries p O n) M →ₗ[O⟦X⟧] H n}
    {g : H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hαf : Exact α f) (hfg : Exact f g)
    (x : QuotSMulTop (Iwasawa.omegaSeries p O n) M) :
    descentEquivOfNoFiniteSubmodules n hfinN hno_fin hαf hfg x = f x :=
  (rfl)

end ExactIsomorphism

/-! ### 4. Concrete Non-Vacuity Witnesses and Cyclotomic Sharpness Counterexample -/

section WitnessesAndSharpness

/-- **Absence of nonzero finite submodules in horizontal Weierstrass quotients.** Over a complete
characteristic-$0$ integral domain $\mathcal{O}$ and an ideal $I \trianglelefteq \mathcal{O}$, if
$G \in \mathcal{O}[X]$ is distinguished at $I$, then $H = \mathcal{O}\llbracket X \rrbracket / (G)$
contains no nonzero finite $\mathcal{O}\llbracket X \rrbracket$-submodules. -/
theorem eq_bot_of_finite_submodule_weierstrass_quotient {O : Type*} [CommRing O] [IsDomain O]
    [CharZero O] {I : Ideal O} [IsAdicComplete I O] {G : O[X]} (hG : G.IsDistinguishedAt I)
    (F : Submodule O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})) (hF : Finite F) :
    F = ⊥ := by
  have H := hG.isWeierstrassFactorizationAt
  have hfree : Module.Free O (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}) := H.free_quotient
  have hcard_pos : 0 < Nat.card F := Nat.card_pos
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hnsmul_sub : Nat.card F • (⟨x, hx⟩ : F) = 0 := card_nsmul_eq_zero'
  have hnsmul : Nat.card F • x = 0 := congrArg Subtype.val hnsmul_sub
  have hsmulO : (Nat.card F : O) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hnsmul
  have hc_ne : (Nat.card F : O) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  exact (smul_eq_zero.mp hsmulO).resolve_left hc_ne

/-- **Concrete Witness 1: Non-split extension with constant nonzero coinvariant kernel of order
$3$.** Over $\Lambda_3 = \mathbb{Z}_3\llbracket X \rrbracket$, set
$J = (X - 3) \le \mathfrak{m} = \mathrm{maximalIdeal}(\Lambda_3)$, $Y = \Lambda_3 / J$,
$M = \mathfrak{m} / J \le Y$, and $E = \Lambda_3 / \mathfrak{m} \cong \mathbb{F}_3$. Then:
1. $0 \to M \xrightarrow{j} Y \xrightarrow{\pi} E \to 0$ is a non-split short exact sequence of
   finitely generated torsion $\Lambda_3$-modules with $\lvert E \rvert = 3$.
2. For every level $n \in \mathbb{N}$ (in particular every $n \ge 1$), the induced coinvariant map
   $\overline{j}_n : M / \omega_{3, n} M \to Y / \omega_{3, n} Y$ has kernel and cokernel of exact
   constant order $3$, while $\lvert Y / \omega_{3, n} Y \rvert = 3^{n + 1}$. -/
theorem nonSplit_extension_constant_kernel_witness :
    let J : Ideal ℤ_[3]⟦X⟧ :=
      Ideal.span {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}
    let 𝔪 : Ideal ℤ_[3]⟦X⟧ := maximalIdeal ℤ_[3]⟦X⟧
    let Y := ℤ_[3]⟦X⟧ ⧸ J
    let M : Submodule ℤ_[3]⟦X⟧ Y := Submodule.map J.mkQ 𝔪
    let E := ℤ_[3]⟦X⟧ ⧸ 𝔪
    have hJ𝔪 : J ≤ 𝔪 := Ideal.span_singleton_le_iff_mem _ |>.mpr <| by
      apply Iwasawa.mem_maximalIdeal_of_constantCoeff_mem
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, Ideal.neg_mem_iff, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self (3 : ℤ_[3])
    let j : M →ₗ[ℤ_[3]⟦X⟧] Y := M.subtype
    let π : Y →ₗ[ℤ_[3]⟦X⟧] E := Submodule.mapQ J 𝔪 LinearMap.id hJ𝔪
    (Injective j ∧ Exact j π ∧ Surjective π) ∧
      (¬ ∃ s : E →ₗ[ℤ_[3]⟦X⟧] Y, π.comp s = LinearMap.id) ∧
      (Finite E ∧ Nat.card E = 3) ∧
      ∀ n : ℕ,
        Nat.card (LinearMap.ker (QuotSMulTop.map (Iwasawa.omegaSeries 3 ℤ_[3] n) j)) = 3 ∧
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) Y ⧸
          LinearMap.range (QuotSMulTop.map (Iwasawa.omegaSeries 3 ℤ_[3] n) j)) = 3 ∧
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) Y) = 3 ^ (n + 1) := by
  intro J 𝔪 Y M E hJ𝔪 j π
  have hinj : Injective j := M.injective_subtype
  have hsurj : Surjective π := by
    intro y
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 y
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  have hex : Exact j π := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mapQ, Submodule.comap_id]
  have hcardE : Nat.card E = 3 := by
    change Nat.card (ResidueField ℤ_[3]⟦X⟧) = 3
    rw [Nat.card_congr TauCeti.PowerSeries.residueFieldEquiv.toEquiv, PadicInt.card_residueField 3]
  have hfinE : Finite E :=
    Nat.finite_of_card_ne_zero (hcardE.symm ▸ (by decide : (3 : ℕ) ≠ 0))
  have hG : (Polynomial.X - Polynomial.C (3 : ℤ_[3])).IsDistinguishedAt (maximalIdeal ℤ_[3]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hk
    subst hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      Ideal.neg_mem_iff, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (3 : ℤ_[3])
  have HY := hG.isWeierstrassFactorizationAt
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  obtain ⟨_, _, _, _, hgrowth⟩ := Iwasawa.padicInt_horizontal_growth_witness 3 hodd3
  have htorsY_bot : ∀ n : ℕ, omegaTorsion 3 ℤ_[3] Y n = ⊥ := fun n ↦ by
    rw [omegaTorsion_def]
    exact (HY.torsionBy_eq_bot_iff _).mpr ((HY.finite_quotSMulTop_iff _).mp (hgrowth n).1)
  have hcardY : ∀ n : ℕ,
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) Y) = 3 ^ (n + 1) :=
    fun n ↦ (hgrowth n).2.1
  have htorsE_top : ∀ n : ℕ, omegaTorsion 3 ℤ_[3] E n = ⊤ := fun n ↦ by
    rw [omegaTorsion_eq_top_iff]
    intro e
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective e
    have hmem_m : Iwasawa.omegaSeries 3 ℤ_[3] n ∈ 𝔪 :=
      Iwasawa.mem_maximalIdeal_of_constantCoeff_eq_zero
        (Iwasawa.constantCoeff_omegaSeries 3 ℤ_[3] n)
    change Ideal.Quotient.mk 𝔪 (Iwasawa.omegaSeries 3 ℤ_[3] n * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact 𝔪.mul_mem_right r hmem_m
  have hnonSplit : ¬ ∃ s : E →ₗ[ℤ_[3]⟦X⟧] Y, π.comp s = LinearMap.id := by
    rintro ⟨s, hs⟩
    let oneE : E := Ideal.Quotient.mk 𝔪 1
    have hX_oneE : Iwasawa.omegaSeries 3 ℤ_[3] 0 • oneE = 0 :=
      mem_omegaTorsion_iff.mp ((htorsE_top 0).symm ▸ Submodule.mem_top)
    have hs_mem : s oneE ∈ omegaTorsion 3 ℤ_[3] Y 0 := by
      rw [mem_omegaTorsion_iff, ← map_smul, hX_oneE, map_zero]
    have hs_zero : s oneE = 0 := (Submodule.mem_bot ℤ_[3]⟦X⟧).mp (htorsY_bot 0 ▸ hs_mem)
    have hpi_eq : π (s oneE) = oneE := DFunLike.congr_fun hs oneE
    rw [hs_zero, map_zero] at hpi_eq
    have hone_ne : oneE ≠ 0 := one_ne_zero
    exact hone_ne hpi_eq.symm
  refine ⟨⟨hinj, hex, hsurj⟩, hnonSplit, ⟨hfinE, hcardE⟩, fun n ↦ ?_⟩
  set θ := Iwasawa.omegaSeries 3 ℤ_[3] n
  have hregY : Injective (fun y : Y ↦ θ • y) := by
    intro y₁ y₂ hy
    dsimp only at hy
    have hsub : θ • (y₁ - y₂) = 0 := by
      rw [smul_sub, hy, sub_self]
    exact sub_eq_zero.mp ((omegaTorsion_eq_bot_iff.mp (htorsY_bot n)) (y₁ - y₂) hsub)
  have hinj_δ : Injective (TauCeti.torsionByδ θ hex hinj hsurj) :=
    TauCeti.injective_torsionByδ hex hinj hsurj hregY
  have hex_δ := TauCeti.exact_torsionByδ_quotSMulTop_map (r := θ) hex hinj hsurj
  have hker_card : Nat.card (LinearMap.ker (QuotSMulTop.map θ j)) = 3 := by
    rw [hex_δ.linearMap_ker_eq,
      ← Nat.card_congr (LinearEquiv.ofInjective _ hinj_δ).toEquiv]
    change Nat.card (omegaTorsion 3 ℤ_[3] E n) = 3
    rw [htorsE_top n, Nat.card_congr Submodule.topEquiv.toEquiv, hcardE]
  obtain ⟨_, _, _, hcoker_eq, _⟩ := natCard_ker_quotSMulTop_map_left_le θ hinj hex hsurj
  have hcoker_card :
      Nat.card (QuotSMulTop θ Y ⧸ LinearMap.range (QuotSMulTop.map θ j)) = 3 := by
    rw [hcoker_eq]
    change Nat.card (omegaTorsion 3 ℤ_[3] E n) = 3
    rw [htorsE_top n, Nat.card_congr Submodule.topEquiv.toEquiv, hcardE]
  exact ⟨hker_card, hcoker_card, hcardY n⟩

private lemma exists_pow_five_sub_one_eq_five_mul {R : Type*} [CommRing R] (x : R)
    (hx1 : ∃ w₀ : R, (1 + x) ^ 5 - 1 = 5 * w₀) (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : R, (1 + x) ^ 5 ^ k - 1 = 5 * w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    rw [Nat.add_zero, pow_one]
    exact hx1
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih (Nat.le_add_right 1 d)
    have hpow : (1 + x) ^ 5 ^ (1 + (d + 1)) = ((1 + x) ^ 5 ^ (1 + d)) ^ 5 := by
      rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ, pow_mul]
    have hz : (1 + x) ^ 5 ^ (1 + d) = 1 + 5 * w := eq_add_of_sub_eq' hw
    refine ⟨5 * w + 10 * 5 * w ^ 2 + 10 * 25 * w ^ 3 + 5 * 125 * w ^ 4 + 625 * w ^ 5, ?_⟩
    rw [hpow, hz]
    ring

/-- **Concrete Witness 2: Degree-$2$ Eisenstein module over $\mathbb{Z}_5\llbracket X \rrbracket$
with zero finite submodules and trivial $\omega_{5, n}$-torsion.** Let
$P(X) = X^2 + 5 X + 5 \in \mathbb{Z}_5[X]$ and
$M_5 = \mathbb{Z}_5\llbracket X \rrbracket / (P)$. Then $M_5$ is a nontrivial finitely generated
torsion $\mathbb{Z}_5\llbracket X \rrbracket$-module containing no nonzero finite submodules, and at
every level $n \in \mathbb{N}$ one has `omegaTorsion 5 ℤ_[5] M_5 n = ⊥` and
`Finite (QuotSMulTop (omegaSeries 5 ℤ_[5] n) M_5)`. -/
theorem eisenstein_degree_two_zero_torsion_witness :
    have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P : ℤ_[5][X] := Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
      Polynomial.C (5 : ℤ_[5])
    let M₅ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[5]⟦X⟧)}
    Nontrivial M₅ ∧
      Module.Finite ℤ_[5]⟦X⟧ M₅ ∧
      Module.IsTorsion ℤ_[5]⟦X⟧ M₅ ∧
      (∀ F : Submodule ℤ_[5]⟦X⟧ M₅, Finite F → F = ⊥) ∧
      (∀ n : ℕ, omegaTorsion 5 ℤ_[5] M₅ n = ⊥ ∧
        Finite (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) M₅)) := by
  intro hp5 P M₅
  have h5_mem : (5 : ℤ_[5]) ∈ maximalIdeal ℤ_[5] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (5 : ℤ_[5])
  have hEis : P.IsEisensteinAt (maximalIdeal ℤ_[5]) :=
    TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible h5_mem PadicInt.irreducible_p
      (by decide : 2 ≤ 2)
  have hmonic : P.Monic := by
    change (Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
      Polynomial.C (5 : ℤ_[5])).Monic
    rw [add_assoc]
    exact Polynomial.monic_X_pow_add
      (Polynomial.degree_linear_le.trans_lt (by decide : (1 : WithBot ℕ) < (2 : ℕ)))
  have hdeg : P.natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C_mul_X_add_C (5 : ℤ_[5]) (5 : ℤ_[5]) (by decide : 2 ≤ 2)
  have hDist : P.IsDistinguishedAt (maximalIdeal ℤ_[5]) := ⟨⟨fun {k} hk ↦ hEis.mem hk⟩, hmonic⟩
  have H := hDist.isWeierstrassFactorizationAt
  have hfree : Module.Free ℤ_[5] M₅ := H.free_quotient
  have hfinrank : Module.finrank ℤ_[5] M₅ = 2 := by
    rw [H.finrank_quotient, hdeg]
  have hnontriv : Nontrivial M₅ := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 : Module.finrank ℤ_[5] M₅ = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hno_fin : ∀ F : Submodule ℤ_[5]⟦X⟧ M₅, Finite F → F = ⊥ :=
    eq_bot_of_finite_submodule_weierstrass_quotient hDist
  set J : Ideal ℤ_[5]⟦X⟧ := Ideal.span {(P : ℤ_[5]⟦X⟧)}
  let x : M₅ := Ideal.Quotient.mk J PowerSeries.X
  have hP_zero : Ideal.Quotient.mk J (P : ℤ_[5]⟦X⟧) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hx_rel : x ^ 2 + 5 * x + 5 = 0 := by
    have hexp : (P : ℤ_[5]⟦X⟧) = PowerSeries.X ^ 2 + 5 * PowerSeries.X + 5 := by
      change ((Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
        Polynomial.C (5 : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧) = _
      push_cast
      rfl
    rw [hexp] at hP_zero
    simpa only [x, map_add, map_pow, map_mul, map_ofNat] using hP_zero
  have h5_ne_O : (5 : ℤ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (5 : ℕ) ≠ 0)
  have hnorm_5_ne : Algebra.norm ℤ_[5] (5 : M₅) ≠ 0 := by
    rw [show (5 : M₅) = algebraMap ℤ_[5] M₅ 5 from (map_ofNat _ 5).symm,
      Algebra.norm_algebraMap, hfinrank]
    exact pow_ne_zero 2 h5_ne_O
  have hnorm_X_ne : Algebra.norm ℤ_[5] (Ideal.Quotient.mk J (Iwasawa.omegaSeries 5 ℤ_[5] 0)) ≠
      0 := by
    rw [Iwasawa.omegaSeries_zero]
    have hprod : x * (-x - 5) = (5 : M₅) := by linear_combination -hx_rel
    have hn_mul : Algebra.norm ℤ_[5] x * Algebra.norm ℤ_[5] (-x - 5) =
        Algebra.norm ℤ_[5] (5 : M₅) := by
      rw [← map_mul, hprod]
    exact left_ne_zero_of_mul (hn_mul ▸ hnorm_5_ne)
  have hunit_5_mul : ∀ q : M₅, IsUnit (1 + 5 * q) := fun q ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hu : IsUnit ((1 : ℤ_[5]⟦X⟧) + 5 * s) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul, map_ofNat,
        ← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h5s : (5 : ℤ_[5]) * PowerSeries.constantCoeff s ∈ maximalIdeal ℤ_[5] :=
        (maximalIdeal ℤ_[5]).mul_mem_right _ h5_mem
      have h1 : (1 : ℤ_[5]) ∈ maximalIdeal ℤ_[5] := by
        have hsub := (maximalIdeal ℤ_[5]).sub_mem hmem h5s
        simpa only [add_sub_cancel_right] using hsub
      exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1
    simpa only [map_add, map_one, map_mul, map_ofNat] using hu.map (Ideal.Quotient.mk J)
  have hphi1_unit : ∃ u : M₅ˣ,
      Ideal.Quotient.mk J (Iwasawa.nuSeries 5 ℤ_[5] 0 1) = (5 : M₅) * u := by
    have hsum := Iwasawa.nuSeries_eq_sum_one_add_X_pow 5 ℤ_[5] (Nat.zero_le 1)
    rw [Nat.sub_zero, pow_one, pow_zero] at hsum
    have hmk : Ideal.Quotient.mk J (Iwasawa.nuSeries 5 ℤ_[5] 0 1) =
        1 + (1 + x) + (1 + x) ^ 2 + (1 + x) ^ 3 + (1 + x) ^ 4 := by
      rw [hsum]
      simp only [mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        pow_one, map_add, map_one, map_pow]
      rfl
    have hcalc : (1 : M₅) + (1 + x) + (1 + x) ^ 2 + (1 + x) ^ 3 + (1 + x) ^ 4 =
        (5 : M₅) * (1 + 5 * (-1) + (-3) * x) := by
      linear_combination (x ^ 2 + 5) * hx_rel
    have hu : IsUnit ((1 : M₅) + 5 * (-1) + (-3) * x) := by
      have huS : IsUnit ((1 : ℤ_[5]⟦X⟧) + 5 * (-1) + (-3) * PowerSeries.X) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_add, map_one, map_mul,
          map_ofNat, map_neg, map_one, map_mul, map_neg, map_ofNat, PowerSeries.constantCoeff_X,
          mul_zero, add_zero, ← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have h5_neg : (5 : ℤ_[5]) * (-1) ∈ maximalIdeal ℤ_[5] :=
          (maximalIdeal ℤ_[5]).mul_mem_right _ h5_mem
        have h1 : (1 : ℤ_[5]) ∈ maximalIdeal ℤ_[5] := by
          have hsub := (maximalIdeal ℤ_[5]).sub_mem hmem h5_neg
          simpa only [add_sub_cancel_right] using hsub
        exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1
      simpa only [x, map_add, map_one, map_mul, map_ofNat, map_neg] using
        huS.map (Ideal.Quotient.mk J)
    exact ⟨hu.unit, by rw [hmk, hcalc, IsUnit.unit_spec]⟩
  have hx5_sub : ∃ w₀ : M₅, (1 + x) ^ 5 - 1 = 5 * w₀ := by
    obtain ⟨u₁, hu₁⟩ := hphi1_unit
    have homega1 := congrArg (Ideal.Quotient.mk J)
      (Iwasawa.nuSeries_mul_omegaSeries 5 ℤ_[5] (Nat.zero_le 1))
    rw [map_mul, hu₁, Iwasawa.omegaSeries_zero,
      Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, pow_one] at homega1
    refine ⟨(u₁ : M₅) * x, ?_⟩
    simpa only [x, map_sub, map_pow, map_add, map_one, mul_assoc] using homega1.symm
  have hstep_unit : ∀ k : ℕ, ∃ u : M₅ˣ,
      Ideal.Quotient.mk J
        (((Polynomial.cyclotomic (5 ^ (k + 1)) ℤ_[5]).comp (Polynomial.X + 1) : ℤ_[5][X]) :
          ℤ_[5]⟦X⟧) = (5 : M₅) * u := by
    intro k
    cases k with
    | zero =>
      rw [← Iwasawa.nuSeries_succ_self 5 ℤ_[5] 0]
      exact hphi1_unit
    | succ k =>
      rw [← Iwasawa.nuSeries_succ_self 5 ℤ_[5] (k + 1)]
      have hsum := Iwasawa.nuSeries_eq_sum_one_add_X_pow 5 ℤ_[5] (Nat.le_succ (k + 1))
      have hsub1 : (k + 1 + 1) - (k + 1) = 1 := by omega
      rw [hsub1, pow_one] at hsum
      obtain ⟨w, hw⟩ := exists_pow_five_sub_one_eq_five_mul x hx5_sub (k + 1)
        (Nat.succ_le_succ (Nat.zero_le k))
      set z : M₅ := (1 + x) ^ 5 ^ (k + 1)
      have hz : z = 1 + 5 * w := eq_add_of_sub_eq' hw
      have hmk : Ideal.Quotient.mk J (Iwasawa.nuSeries 5 ℤ_[5] (k + 1) (k + 2)) =
          1 + z + z ^ 2 + z ^ 3 + z ^ 4 := by
        rw [hsum]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, map_add,
          map_one, map_pow, pow_mul']
        dsimp only [z, x]
        ring
      set q : M₅ := 2 * w + 10 * w ^ 2 + 25 * w ^ 3 + 25 * w ^ 4
      have hpoly : (1 : M₅) + z + z ^ 2 + z ^ 3 + z ^ 4 = (5 : M₅) * (1 + 5 * q) := by
        rw [hz]
        dsimp only [q]
        ring
      have hu : IsUnit (1 + 5 * q) := hunit_5_mul q
      exact ⟨hu.unit, by rw [hmk, hpoly, IsUnit.unit_spec]⟩
  have hnorm_omega_ne : ∀ n : ℕ,
      Algebra.norm ℤ_[5] (Ideal.Quotient.mk J (Iwasawa.omegaSeries 5 ℤ_[5] n)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact hnorm_X_ne
    | succ n ih =>
      rw [Iwasawa.omegaSeries_succ, map_mul, map_mul]
      obtain ⟨u, hu⟩ := hstep_unit n
      have hnu_ne : Algebra.norm ℤ_[5] (Ideal.Quotient.mk J
          (((Polynomial.cyclotomic (5 ^ (n + 1)) ℤ_[5]).comp (Polynomial.X + 1) : ℤ_[5][X]) :
            ℤ_[5]⟦X⟧)) ≠ 0 := by
        rw [hu, map_mul]
        exact mul_ne_zero hnorm_5_ne (u.isUnit.map _).ne_zero
      exact mul_ne_zero hnu_ne ih
  have htors_and_fin : ∀ n : ℕ,
      omegaTorsion 5 ℤ_[5] M₅ n = ⊥ ∧
        Finite (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) M₅) := fun n ↦ by
    rw [omegaTorsion_def, H.torsionBy_eq_bot_iff, H.finite_quotSMulTop_iff]
    exact ⟨hnorm_omega_ne n, hnorm_omega_ne n⟩
  have hM5_tors : Module.IsTorsion ℤ_[5]⟦X⟧ M₅ :=
    Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries fun n ↦ (htors_and_fin n).2
  exact ⟨hnontriv, inferInstance, hM5_tors, hno_fin, htors_and_fin⟩

/-- **Sharpness Counterexample: Cyclotomic quotient with infinite $\omega_{3, 1}$-torsion.** Let
$N_3 = \mathbb{Z}_3\llbracket X \rrbracket / (\omega_{3, 1}(X))$. Although $N_3$ is a finitely
generated torsion $\mathbb{Z}_3\llbracket X \rrbracket$-module, its support contains a cyclotomic
height-one divisor: for every $n \ge 1$, `omegaTorsion 3 ℤ_[3] N_3 n = ⊤` is **infinite**, so the
cokernel of any surjective descent map onto `omegaTorsion 3 ℤ_[3] N_3 n` is infinite. -/
theorem cyclotomic_quotient_infinite_omegaTorsion_counterexample :
    let N₃ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {Iwasawa.omegaSeries 3 ℤ_[3] 1}
    Module.Finite ℤ_[3]⟦X⟧ N₃ ∧
      Module.IsTorsion ℤ_[3]⟦X⟧ N₃ ∧
      ¬ AvoidsCyclotomicSupport 3 ℤ_[3] N₃ ∧
      ∀ n ≥ 1,
        omegaTorsion 3 ℤ_[3] N₃ n = ⊤ ∧
        Infinite (omegaTorsion 3 ℤ_[3] N₃ n) ∧
        ¬ Finite (omegaTorsion 3 ℤ_[3] N₃ n) := by
  intro N₃
  set I : Ideal ℤ_[3]⟦X⟧ := Ideal.span {Iwasawa.omegaSeries 3 ℤ_[3] 1}
  have homega_ne : Iwasawa.omegaSeries 3 ℤ_[3] 1 ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 3) h0
    rw [Iwasawa.omegaSeries_def, Polynomial.coeff_coe, map_zero] at hc
    have hdeg : (Iwasawa.omegaPoly 3 ℤ_[3] 1).natDegree = 3 := by
      rw [Iwasawa.natDegree_omegaPoly, pow_one]
    have hlead : (Iwasawa.omegaPoly 3 ℤ_[3] 1).coeff 3 = 1 := by
      have hm := (Iwasawa.monic_omegaPoly 3 ℤ_[3] 1).coeff_natDegree
      rwa [hdeg] at hm
    exact one_ne_zero (hlead.symm.trans hc)
  have hN3_tors : Module.IsTorsion ℤ_[3]⟦X⟧ N₃ := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨⟨Iwasawa.omegaSeries 3 ℤ_[3] 1, mem_nonZeroDivisors_of_ne_zero homega_ne⟩, ?_⟩
    change Ideal.Quotient.mk I (Iwasawa.omegaSeries 3 ℤ_[3] 1 * f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right f (Ideal.mem_span_singleton_self _)
  have hinj_C : Injective (fun c : ℤ_[3] ↦ (Ideal.Quotient.mk I (PowerSeries.C c) : N₃)) := by
    intro c₁ c₂ hEq
    have hsub : Ideal.Quotient.mk I (PowerSeries.C (c₁ - c₂)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact hEq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
    obtain ⟨q, hq⟩ := hsub
    have hcc := congrArg (PowerSeries.constantCoeff (R := ℤ_[3])) hq
    rw [PowerSeries.constantCoeff_C, map_mul, Iwasawa.constantCoeff_omegaSeries, zero_mul] at hcc
    exact sub_eq_zero.mp hcc
  have hinf_N3 : Infinite N₃ := Infinite.of_injective _ hinj_C
  have htors_ge_one : ∀ n ≥ 1,
      omegaTorsion 3 ℤ_[3] N₃ n = ⊤ ∧
      Infinite (omegaTorsion 3 ℤ_[3] N₃ n) ∧
      ¬ Finite (omegaTorsion 3 ℤ_[3] N₃ n) := fun n hn ↦ by
    have htop1 : omegaTorsion 3 ℤ_[3] N₃ 1 = ⊤ := by
      rw [omegaTorsion_eq_top_iff]
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I (Iwasawa.omegaSeries 3 ℤ_[3] 1 * f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right f (Ideal.mem_span_singleton_self _)
    have htop_n : omegaTorsion 3 ℤ_[3] N₃ n = ⊤ :=
      top_unique (htop1 ▸ omegaTorsion_le_of_le hn)
    have hinf_n : Infinite (omegaTorsion 3 ℤ_[3] N₃ n) := by
      rw [htop_n]
      exact Submodule.topEquiv.toEquiv.infinite_iff.mpr hinf_N3
    exact ⟨htop_n, hinf_n, not_finite_iff_infinite.mpr hinf_n⟩
  have hnot_avoid : ¬ AvoidsCyclotomicSupport 3 ℤ_[3] N₃ := by
    intro havoid
    obtain ⟨hfin_all, _, _⟩ := finite_omegaTorsion_of_avoidsCyclotomicSupport havoid
    exact (htors_ge_one 1 le_rfl).2.2 (hfin_all 1)
  exact ⟨inferInstance, hN3_tors, hnot_avoid, htors_ge_one⟩

end WitnessesAndSharpness

end EtaleCohomology.TowerDescent

end
