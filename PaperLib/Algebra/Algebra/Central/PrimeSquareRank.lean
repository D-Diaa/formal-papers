module

public import Mathlib.Algebra.Central.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.Algebra.Algebra.Central.Localization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Submodule

/-!
# Centralizers in Domains of Prime-Square Rank over Their Center

Let $A$ be a domain (not necessarily commutative) of rank $p^2$ over its center
$Z = \mathrm{Subring.center}\,A$, where $p$ is a prime number (in particular, any domain finitely
generated of rank $p^2$ over its center). We prove the Bitoun–Desrochers prime-square-rank
centralizer theorem: for every noncentral element $a \in A \setminus Z$, the centralizer
$B_a = \mathrm{Subalgebra.centralizer}\,Z\,\{a\}$ is commutative, and the natural inclusion
$Z[a] \subseteq B_a$ induces an isomorphism of fraction fields
$\mathrm{Frac}(Z[a]) \simeq+* \mathrm{Frac}(B_a)$.

The proof follows the dimension count in the division ring $A_K = K \otimes_Z A$ over the fraction
field $K = \mathrm{Frac}(Z)$:
- Every central localization $S \otimes_R D$ of a domain $D$ along a commutative central subring
  $R$ at a submonoid $U \subseteq R \setminus \{0\}$ is again a domain
  (`PaperLib.IsLocalization.isDomain_baseChange`).
- When $D$ is a finite-dimensional division ring over a central subfield $K$ with
  $\dim_K(D) = p^2$ ($p$ prime), every intermediate division subalgebra
  $K \subsetneq E \subsetneq D$ satisfies $\dim_K(E) = p$, forcing every noncentral
  $a \in D \setminus K$ to have commutative centralizer equal to $K[a]$
  (`PaperLib.DivisionRing.centralizer_eq_adjoin_of_finrank_eq_prime_sq`).
- Passing from $A$ to $A_K = K \otimes_Z A$ via `IsBaseChange.finrank_eq` and
  `divisionRingOfFiniteDimensional` shows $A_K$ is a $p^2$-dimensional division ring over $K$, and
  identifies the subalgebras $K \otimes_Z Z[a] \subseteq K \otimes_Z B_a$ inside $A_K$, yielding
  commutativity of $B_a$ and bijectivity of the induced fraction-field map
  $\mathrm{Frac}(Z[a]) \to \mathrm{Frac}(B_a)$.

## Main declarations

- `PaperLib.IsLocalization.noZeroDivisors_baseChange`,
  `PaperLib.IsLocalization.isDomain_baseChange`,
  `PaperLib.IsLocalization.includeRight_injective`: domain permanence and right-inclusion
  injectivity for scalar localization $S \otimes_R A$ when $U$ acts injectively on $A$.
- `PaperLib.DivisionRing.finrank_subalgebra_dvd`,
  `PaperLib.DivisionRing.finrank_centralizer_eq_prime`,
  `PaperLib.DivisionRing.centralizer_eq_adjoin_of_finrank_eq_prime_sq`,
  `PaperLib.DivisionRing.centralizer_commute_of_finrank_eq_prime_sq`: in a $p^2$-dimensional
  division ring over $K$, every noncentral element $a$ has centralizer equal to $K[a]$ of
  $K$-dimension $p$.
- `PaperLib.Subalgebra.centralizer_commute_of_finrank_center_eq_prime_sq`,
  `PaperLib.Subalgebra.commRingCentralizerOfFinrankCenterEqPrimeSq`: for a domain $A$ finitely
  generated of rank $p^2$ ($p$ prime) over $Z = \mathrm{Subring.center}\,A$, the centralizer $B_a$
  of any $a \notin Z$ is commutative.
- `PaperLib.Subalgebra.adjoin_le_centralizer_singleton`,
  `PaperLib.Subalgebra.adjoinSingletonToCentralizer`,
  `PaperLib.Subalgebra.exists_mul_mem_adjoin_of_mem_centralizer`,
  `PaperLib.Subalgebra.adjoinSingletonToCentralizer_fractionMap_bijective`,
  `PaperLib.Subalgebra.adjoinSingletonFractionRingEquiv`: natural inclusion
  $Z[a] \hookrightarrow B_a$ and the induced isomorphism of fraction fields `L' ≃+* L` for any
  fraction fields of `Z[a]` and `B_a`.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### 1. Domain permanence under central scalar localization -/

namespace IsLocalization

section DomainBaseChange

variable {R : Type*} [CommRing R] (U : Submonoid R) {S : Type*} [CommRing S] [Algebra R S]
  [IsLocalization U S] {A : Type*} [Ring A] [Algebra R A]

/-- If `A` has no zero divisors and every element of `U : Submonoid R` acts injectively on `A`,
then the scalar localization `S ⊗[R] A` has no zero divisors. -/
theorem noZeroDivisors_baseChange [NoZeroDivisors A]
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    NoZeroDivisors (S ⊗[R] A) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    obtain ⟨u, a, rfl⟩ := exists_mk'_one_tmul_eq U x
    obtain ⟨v, b, rfl⟩ := exists_mk'_one_tmul_eq U y
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← IsLocalization.mk'_mul, one_mul] at hxy
    have h1ab : (1 : S) ⊗ₜ[R] (a * b) = (1 : S) ⊗ₜ[R] (0 : A) := by
      have hsmul := congrArg (algebraMap R S (u * v : U) • ·) hxy
      rw [TensorProduct.smul_tmul', smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
        IsLocalization.mk'_self, smul_zero] at hsmul
      exact hsmul.trans (TensorProduct.tmul_zero A (1 : S)).symm
    obtain ⟨w, hw⟩ := (one_tmul_eq_one_tmul_iff U).mp h1ab
    have hab : a * b = 0 := hU w (by simpa [smul_zero] using hw)
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hab with rfl | rfl
    · left; simp
    · right; simp

/-- If `A` is a domain, `S` is a localization of `R` at `U`, and every `u ∈ U` acts injectively on
`A`, then `S ⊗[R] A` is a domain. -/
theorem isDomain_baseChange [IsDomain A]
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    IsDomain (S ⊗[R] A) := by
  have : NoZeroDivisors (S ⊗[R] A) := noZeroDivisors_baseChange U hU
  have : Nontrivial (S ⊗[R] A) := by
    refine ⟨⟨(1 : S) ⊗ₜ[R] (1 : A), (1 : S) ⊗ₜ[R] (0 : A), fun h ↦ ?_⟩⟩
    obtain ⟨w, hw⟩ := (one_tmul_eq_one_tmul_iff U).mp h
    exact one_ne_zero (hU w (by simpa using hw))
  exact NoZeroDivisors.to_isDomain _

/-- The canonical map `a ↦ (1 : S) ⊗ₜ[R] a` from `A` into `S ⊗[R] A` is injective whenever every
element of `U` acts injectively on `A`. -/
theorem includeRight_injective (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    Function.Injective (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)) :=
  fun _ _ h ↦ by
    obtain ⟨w, hw⟩ := (one_tmul_eq_one_tmul_iff U).mp h
    exact hU w hw

end DomainBaseChange

end IsLocalization

/-! ### 2. Division rings of prime-square dimension over a central subfield -/

namespace DivisionRing

section PrimeSquareDim

variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]

/-- A subalgebra of a finite-dimensional division ring over a central subfield `K` is a division
ring. -/
@[expose, instance_reducible]
noncomputable def subalgebraDivisionRing [FiniteDimensional K D] (E : Subalgebra K D) :
    DivisionRing E :=
  divisionRingOfFiniteDimensional K E

/-- If `E` is a subalgebra of a finite-dimensional `K`-division ring `D`, then `dim_K(E)` divides
`dim_K(D)`. -/
theorem finrank_subalgebra_dvd [FiniteDimensional K D] (E : Subalgebra K D) :
    Module.finrank K E ∣ Module.finrank K D := by
  let _ : DivisionRing E := subalgebraDivisionRing E
  let _ : Module E D :=
    { smul := fun e d ↦ (e : D) * d
      one_smul := fun d ↦ one_mul d
      mul_smul := fun e₁ e₂ d ↦ mul_assoc (e₁ : D) (e₂ : D) d
      smul_zero := fun e ↦ mul_zero (e : D)
      smul_add := fun e d₁ d₂ ↦ mul_add (e : D) d₁ d₂
      add_smul := fun e₁ e₂ d ↦ add_mul (e₁ : D) (e₂ : D) d
      zero_smul := fun d ↦ zero_mul d }
  have : IsScalarTower K E D :=
    ⟨fun c e d ↦ by
      change ((c • e : E) : D) * d = c • ((e : D) * d)
      rw [Subalgebra.coe_smul, smul_mul_assoc]⟩
  have : StrongRankCondition E := inferInstance
  have : Module.Free E D := inferInstance
  exact Module.finrank_dvd_finrank_right K E D

/-- Any intermediate subalgebra `⊥ < E < ⊤` of a `p^2`-dimensional division ring `D` over a field
`K` (with `p` prime) has `K`-dimension exactly `p`. -/
theorem finrank_subalgebra_eq_prime_of_strict {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank K D = p ^ 2) {E : Subalgebra K D} (hbot : ⊥ < E) (htop : E < ⊤) :
    Module.finrank K E = p := by
  have : FiniteDimensional K D :=
    Module.finite_of_finrank_pos (by rw [hdim]; exact pow_pos hp.pos 2)
  have hdvd : Module.finrank K E ∣ p ^ 2 := hdim ▸ finrank_subalgebra_dvd E
  rw [Nat.dvd_prime_pow hp] at hdvd
  obtain ⟨i, hi, hfin⟩ := hdvd
  have h1 : 1 < Module.finrank K E := by
    have hbot_eq : Module.finrank K (⊥ : Subalgebra K D) = 1 := by
      have heq : (⊥ : Subalgebra K D).toSubmodule = Submodule.span K {(1 : D)} := by
        ext x
        simp [Algebra.mem_bot, Submodule.mem_span_singleton, Algebra.algebraMap_eq_smul_one]
      rw [show Module.finrank K (⊥ : Subalgebra K D) =
          Module.finrank K (⊥ : Subalgebra K D).toSubmodule from rfl, heq]
      exact finrank_span_singleton one_ne_zero
    have hlt : Module.finrank K (⊥ : Subalgebra K D) < Module.finrank K E := by
      by_contra hle
      push Not at hle
      have heq : (⊥ : Subalgebra K D).toSubmodule = E.toSubmodule :=
        Submodule.eq_of_le_of_finrank_le hbot.le hle
      exact hbot.ne (Subalgebra.toSubmodule_injective heq)
    omega
  have h2 : Module.finrank K E < p ^ 2 := by
    by_contra hge
    push Not at hge
    have htop_eq : E.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (hdim ▸ Submodule.finrank_le E.toSubmodule) (hdim ▸ hge))
    exact htop.ne (Subalgebra.toSubmodule_injective htop_eq)
  have hi1 : i = 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [pow_zero] at hfin; omega
    · rfl
    · exact absurd (hfin ▸ h2) (lt_irrefl _)
  rw [hfin, hi1, pow_one]

/-- In a `p^2`-dimensional division ring `D` over a field `K` (`p` prime), for any element `a ∈ D`
that does not lie in the center `Subalgebra.center K D`, the centralizer `Subalgebra.centralizer K
{a}` has `K`-dimension `p`. -/
theorem finrank_centralizer_eq_prime {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank K D = p ^ 2) {a : D} (ha : a ∉ Subalgebra.center K D) :
    Module.finrank K (Subalgebra.centralizer K ({a} : Set D)) = p := by
  refine finrank_subalgebra_eq_prime_of_strict hp hdim ?_ ?_
  · refine lt_of_le_of_ne bot_le fun heq ↦ ha ?_
    have ha_mem : a ∈ Subalgebra.centralizer K ({a} : Set D) := by
      rw [Subalgebra.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
    rw [← heq, Algebra.mem_bot] at ha_mem
    obtain ⟨c, rfl⟩ := ha_mem
    exact Subalgebra.algebraMap_mem _ c
  · refine lt_of_le_of_ne le_top fun heq ↦ ha ?_
    rw [Subalgebra.mem_center_iff]
    intro y
    have hy : y ∈ Subalgebra.centralizer K ({a} : Set D) := heq.symm ▸ trivial
    rw [Subalgebra.mem_centralizer_iff] at hy
    exact (hy a rfl).symm

/-- In a `p^2`-dimensional division ring `D` over a field `K` (`p` prime), for any element `a ∈ D`
not in the center `Subalgebra.center K D`, the subalgebra `Algebra.adjoin K {a}` equals the
centralizer `Subalgebra.centralizer K {a}`. -/
theorem centralizer_eq_adjoin_of_finrank_eq_prime_sq {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank K D = p ^ 2) {a : D} (ha : a ∉ Subalgebra.center K D) :
    Subalgebra.centralizer K ({a} : Set D) = Algebra.adjoin K ({a} : Set D) := by
  have : FiniteDimensional K D :=
    Module.finite_of_finrank_pos (by rw [hdim]; exact pow_pos hp.pos 2)
  have hle : Algebra.adjoin K ({a} : Set D) ≤ Subalgebra.centralizer K ({a} : Set D) := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    change a ∈ Subalgebra.centralizer K ({a} : Set D)
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
  have hbot : (⊥ : Subalgebra K D) < Algebra.adjoin K ({a} : Set D) := by
    refine lt_of_le_of_ne bot_le fun heq ↦ ha ?_
    have ha_mem : a ∈ Algebra.adjoin K ({a} : Set D) := Algebra.subset_adjoin rfl
    rw [← heq, Algebra.mem_bot] at ha_mem
    obtain ⟨c, rfl⟩ := ha_mem
    exact Subalgebra.algebraMap_mem _ c
  have htop : Algebra.adjoin K ({a} : Set D) < ⊤ :=
    lt_of_le_of_lt hle (lt_of_le_of_ne le_top fun heq ↦
      ha <| Subalgebra.mem_center_iff.mpr fun y ↦ by
        have hy : y ∈ Subalgebra.centralizer K ({a} : Set D) := heq.symm ▸ trivial
        rw [Subalgebra.mem_centralizer_iff] at hy
        exact (hy a rfl).symm)
  have hdim_adj : Module.finrank K (Algebra.adjoin K ({a} : Set D)) = p :=
    finrank_subalgebra_eq_prime_of_strict hp hdim hbot htop
  have hdim_cent : Module.finrank K (Subalgebra.centralizer K ({a} : Set D)) = p :=
    finrank_centralizer_eq_prime hp hdim ha
  exact (Subalgebra.toSubmodule_injective <|
    Submodule.eq_of_le_of_finrank_eq hle (hdim_adj.trans hdim_cent.symm)).symm

/-- In a `p^2`-dimensional division ring `D` over a field `K` (`p` prime), any two elements
commuting with a noncentral element `a ∈ D \ Z(D)` commute with each other. -/
theorem centralizer_commute_of_finrank_eq_prime_sq {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank K D = p ^ 2) {a : D} (ha : a ∉ Subalgebra.center K D)
    {x y : D} (hx : x ∈ Subalgebra.centralizer K ({a} : Set D))
    (hy : y ∈ Subalgebra.centralizer K ({a} : Set D)) :
    x * y = y * x := by
  rw [centralizer_eq_adjoin_of_finrank_eq_prime_sq hp hdim ha] at hx hy
  have hcomm_ay : Commute a y :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw]
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]
    exact hcomm_ay.symm).symm

end PrimeSquareDim

end DivisionRing

/-! ### 3. Domains of prime-square rank over their center -/

namespace Subalgebra

section AdjoinSingleton

variable {A : Type*} [Ring A]

/-- The natural subalgebra inclusion `Z[a] ≤ B_a` from the `Z`-subalgebra generated by `a` into the
centralizer of `a` in `A`, where `Z = Subring.center A`. -/
theorem adjoin_le_centralizer_singleton (a : A) :
    Algebra.adjoin (Subring.center A) ({a} : Set A) ≤
      Subalgebra.centralizer (Subring.center A) ({a} : Set A) := by
  rw [Algebra.adjoin_le_iff]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  change a ∈ Subalgebra.centralizer (Subring.center A) ({a} : Set A)
  rw [Subalgebra.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff.mp hz]

/-- Canonical `Subring.center A`-algebra homomorphism `Z[a] →ₐ[Z] B_a` induced by the inclusion
`Z[a] ≤ B_a`. -/
def adjoinSingletonToCentralizer (a : A) :
    Algebra.adjoin (Subring.center A) ({a} : Set A) →ₐ[Subring.center A]
      Subalgebra.centralizer (Subring.center A) ({a} : Set A) :=
  Subalgebra.inclusion (adjoin_le_centralizer_singleton a)

/-- Definitional expansion of `adjoinSingletonToCentralizer`. -/
theorem adjoinSingletonToCentralizer_def (a : A) :
    adjoinSingletonToCentralizer a =
      Subalgebra.inclusion (adjoin_le_centralizer_singleton a) := by
  rfl

/-- Applying `adjoinSingletonToCentralizer a` preserves the underlying element of `A`. -/
@[simp, grind =]
theorem coe_adjoinSingletonToCentralizer (a : A)
    (x : Algebra.adjoin (Subring.center A) ({a} : Set A)) :
    ((adjoinSingletonToCentralizer a x :
      Subalgebra.centralizer (Subring.center A) ({a} : Set A)) : A) = x := by
  rfl

/-- `adjoinSingletonToCentralizer a` is injective. -/
theorem adjoinSingletonToCentralizer_injective (a : A) :
    Function.Injective (adjoinSingletonToCentralizer a) :=
  Subalgebra.inclusion_injective (adjoin_le_centralizer_singleton a)

/-- The commutative ring structure on `Algebra.adjoin (Subring.center A) {a}`. -/
@[expose, instance_reducible]
def commRingAdjoinSingleton (a : A) :
    CommRing (Algebra.adjoin (Subring.center A) ({a} : Set A)) :=
  { (inferInstance : Ring (Algebra.adjoin (Subring.center A) ({a} : Set A))) with
    mul_comm := fun x y ↦ Subtype.ext <| by
      have hcomm_ay : Commute a (y : A) :=
        Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2 fun w hw ↦ by
          rw [Set.mem_singleton_iff.mp hw]
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2 fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]
        exact hcomm_ay.symm).symm }

end AdjoinSingleton

section PrimeSquareRank

variable {A : Type*} [Ring A] [IsDomain A]

private lemma smul_center_injective (u : nonZeroDivisors (Subring.center A)) :
    Function.Injective (((u : Subring.center A) : Subring.center A) • · : A → A) := by
  intro x y hxy
  have hu0 : ((u : Subring.center A) : A) ≠ 0 := by
    intro h0
    have : (u : Subring.center A) = 0 := Subtype.ext h0
    exact nonZeroDivisors.coe_ne_zero u this
  exact mul_left_cancel₀ hu0 hxy

/-- **Bitoun–Desrochers prime-square-rank centralizer theorem (commutativity)**:
if `A` is a domain of rank `p ^ 2` (`p` prime) over its center `Z = Subring.center A`, then for
every noncentral element `a ∉ Z`, any two elements of the centralizer
`Subalgebra.centralizer Z {a}` commute. -/
theorem centralizer_commute_of_finrank_center_eq_prime_sq {p : ℕ} (hp : p.Prime)
    (hrank : Module.finrank (Subring.center A) A = p ^ 2)
    {a : A} (ha : a ∉ Subring.center A)
    {x y : A} (hx : x ∈ Subalgebra.centralizer (Subring.center A) ({a} : Set A))
    (hy : y ∈ Subalgebra.centralizer (Subring.center A) ({a} : Set A)) :
    x * y = y * x := by
  let Z := Subring.center A
  let K := FractionRing Z
  let AK := K ⊗[Z] A
  have hU : ∀ u : nonZeroDivisors Z, Function.Injective ((u : Z) • · : A → A) :=
    smul_center_injective
  have : IsDomain AK := IsLocalization.isDomain_baseChange (nonZeroDivisors Z) hU
  have hdim_AK : Module.finrank K AK = p ^ 2 := by
    rw [(TensorProduct.isBaseChange Z A K).finrank_eq, hrank]
  have : FiniteDimensional K AK :=
    Module.finite_of_finrank_pos (by rw [hdim_AK]; exact pow_pos hp.pos 2)
  let _ : DivisionRing AK := divisionRingOfFiniteDimensional K AK
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := Z) (A := K) (B := A)) :=
    IsLocalization.includeRight_injective (nonZeroDivisors Z) hU
  have ha_not_center : (1 : K) ⊗ₜ[Z] a ∉ Subalgebra.center K AK := by
    intro hmem
    have hmem_base : a ∈ Subalgebra.center Z A := by
      rw [Subalgebra.mem_center_iff]
      intro b
      have hcomm := Subalgebra.mem_center_iff.mp hmem ((1 : K) ⊗ₜ[Z] b)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hcomm
      exact hinj hcomm
    exact ha (Subring.mem_center_iff.mpr fun b ↦ Subalgebra.mem_center_iff.mp hmem_base b)
  rw [Subalgebra.mem_centralizer_iff] at hx hy
  have hx_cent : (1 : K) ⊗ₜ[Z] x ∈ Subalgebra.centralizer K ({(1 : K) ⊗ₜ[Z] a} : Set AK) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hx a rfl]
  have hy_cent : (1 : K) ⊗ₜ[Z] y ∈ Subalgebra.centralizer K ({(1 : K) ⊗ₜ[Z] a} : Set AK) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hy a rfl]
  have hxy_AK : ((1 : K) ⊗ₜ[Z] x) * ((1 : K) ⊗ₜ[Z] y) = ((1 : K) ⊗ₜ[Z] y) * ((1 : K) ⊗ₜ[Z] x) :=
    DivisionRing.centralizer_commute_of_finrank_eq_prime_sq hp hdim_AK ha_not_center hx_cent hy_cent
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hxy_AK
  exact hinj hxy_AK

/-- The commutative ring structure on the centralizer `B_a = Subalgebra.centralizer Z {a}` of a
noncentral element `a ∉ Z` in a domain `A` of rank `p ^ 2` (`p` prime) over its center
`Z = Subring.center A`. -/
@[expose, instance_reducible]
def commRingCentralizerOfFinrankCenterEqPrimeSq {p : ℕ} (hp : p.Prime)
    (hrank : Module.finrank (Subring.center A) A = p ^ 2)
    {a : A} (ha : a ∉ Subring.center A) :
    CommRing (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) :=
  { (inferInstance : Ring (Subalgebra.centralizer (Subring.center A) ({a} : Set A))) with
    mul_comm := fun x y ↦ Subtype.ext <|
      centralizer_commute_of_finrank_center_eq_prime_sq hp hrank ha x.2 y.2 }

/-- **Bitoun–Desrochers prime-square-rank centralizer theorem (common denominator property)**:
for a domain `A` of rank `p ^ 2` (`p` prime) over its center `Z = Subring.center A` and any
noncentral element `a ∉ Z`, for every `b ∈ B_a` there exist `c ∈ Z[a]` with `c ≠ 0` and `d ∈ Z[a]`
such that `c * b = d` (equivalently `b = d / c` in `Frac(B_a)`). -/
theorem exists_mul_mem_adjoin_of_mem_centralizer {p : ℕ} (hp : p.Prime)
    (hrank : Module.finrank (Subring.center A) A = p ^ 2)
    {a : A} (ha : a ∉ Subring.center A)
    {b : A} (hb : b ∈ Subalgebra.centralizer (Subring.center A) ({a} : Set A)) :
    ∃ (c d : Algebra.adjoin (Subring.center A) ({a} : Set A)),
      c ≠ 0 ∧ (c : A) * b = (d : A) := by
  let Z := Subring.center A
  let K := FractionRing Z
  let AK := K ⊗[Z] A
  have hU : ∀ u : nonZeroDivisors Z, Function.Injective ((u : Z) • · : A → A) :=
    smul_center_injective
  have : IsDomain AK := IsLocalization.isDomain_baseChange (nonZeroDivisors Z) hU
  have hdim_AK : Module.finrank K AK = p ^ 2 := by
    rw [(TensorProduct.isBaseChange Z A K).finrank_eq, hrank]
  have : FiniteDimensional K AK :=
    Module.finite_of_finrank_pos (by rw [hdim_AK]; exact pow_pos hp.pos 2)
  let _ : DivisionRing AK := divisionRingOfFiniteDimensional K AK
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := Z) (A := K) (B := A)) :=
    IsLocalization.includeRight_injective (nonZeroDivisors Z) hU
  have ha_not_center : (1 : K) ⊗ₜ[Z] a ∉ Subalgebra.center K AK := by
    intro hmem
    have hmem_base : a ∈ Subalgebra.center Z A := by
      rw [Subalgebra.mem_center_iff]
      intro y
      have hcomm := Subalgebra.mem_center_iff.mp hmem ((1 : K) ⊗ₜ[Z] y)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hcomm
      exact hinj hcomm
    exact ha (Subring.mem_center_iff.mpr fun y ↦ Subalgebra.mem_center_iff.mp hmem_base y)
  rw [Subalgebra.mem_centralizer_iff] at hb
  have hb_cent : (1 : K) ⊗ₜ[Z] b ∈ Subalgebra.centralizer K ({(1 : K) ⊗ₜ[Z] a} : Set AK) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hb a rfl]
  have hb_adj : (1 : K) ⊗ₜ[Z] b ∈ Algebra.adjoin K ({(1 : K) ⊗ₜ[Z] a} : Set AK) := by
    rw [← DivisionRing.centralizer_eq_adjoin_of_finrank_eq_prime_sq hp hdim_AK ha_not_center]
    exact hb_cent
  have hclear : ∀ w ∈ Algebra.adjoin K ({(1 : K) ⊗ₜ[Z] a} : Set AK),
      ∃ (u : nonZeroDivisors Z) (d : Algebra.adjoin Z ({a} : Set A)),
        w = IsLocalization.mk' K 1 u ⊗ₜ[Z] (d : A) := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy]
      refine ⟨1, ⟨a, Algebra.subset_adjoin rfl⟩, ?_⟩
      simp
    | algebraMap k =>
      obtain ⟨⟨r, u⟩, hk⟩ := IsLocalization.surj (nonZeroDivisors Z) k
      have hk_eq : k = r • IsLocalization.mk' K 1 u := by
        rw [Algebra.smul_def, ← hk, mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
          IsLocalization.mk'_self, mul_one]
      refine ⟨u, ⟨algebraMap Z A r, Subalgebra.algebraMap_mem _ r⟩, ?_⟩
      change k ⊗ₜ[Z] (1 : A) = IsLocalization.mk' K 1 u ⊗ₜ[Z] algebraMap Z A r
      rw [hk_eq, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add x y _ _ ihx ihy =>
      obtain ⟨u₁, d₁, rfl⟩ := ihx
      obtain ⟨u₂, d₂, rfl⟩ := ihy
      refine ⟨u₁ * u₂, (u₂ : Z) • d₁ + (u₁ : Z) • d₂, ?_⟩
      have h1 : (u₂ : Z) • IsLocalization.mk' K 1 (u₁ * u₂) = IsLocalization.mk' K 1 u₁ := by
        rw [IsLocalization.eq_mk'_iff_mul_eq, Algebra.smul_def, mul_comm (algebraMap Z K u₂),
          mul_assoc, ← map_mul, mul_comm (u₂ : Z), ← Submonoid.coe_mul, IsLocalization.mk'_spec]
      have h2 : (u₁ : Z) • IsLocalization.mk' K 1 (u₁ * u₂) = IsLocalization.mk' K 1 u₂ := by
        rw [IsLocalization.eq_mk'_iff_mul_eq, Algebra.smul_def, mul_comm (algebraMap Z K u₁),
          mul_assoc, ← map_mul, ← Submonoid.coe_mul, IsLocalization.mk'_spec]
      simp only [Subalgebra.coe_add, Subalgebra.coe_smul, TensorProduct.tmul_add,
        ← TensorProduct.smul_tmul, h1, h2]
    | mul x y _ _ ihx ihy =>
      obtain ⟨u₁, d₁, rfl⟩ := ihx
      obtain ⟨u₂, d₂, rfl⟩ := ihy
      refine ⟨u₁ * u₂, d₁ * d₂, ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← IsLocalization.mk'_mul, one_mul,
        Subalgebra.coe_mul]
  obtain ⟨u, d, hd⟩ := hclear _ hb_adj
  have hmul : (1 : K) ⊗ₜ[Z] ((u : Z) • b) = (1 : K) ⊗ₜ[Z] (d : A) := by
    have hsmul := congrArg (algebraMap Z K u • ·) hd
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul', smul_eq_mul,
      IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self] at hsmul
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    exact hsmul
  have hEq : ((u : Z) : A) * b = (d : A) := hinj hmul
  refine ⟨algebraMap Z (Algebra.adjoin Z ({a} : Set A)) u, d, ?_, ?_⟩
  · intro h0
    have h0' : ((u : Z) : A) = 0 := congrArg Subtype.val h0
    exact nonZeroDivisors.coe_ne_zero u (Subtype.ext h0')
  · exact hEq

/-- **Bitoun–Desrochers prime-square-rank centralizer theorem (arbitrary fraction fields)**:
given any fraction fields `L'` of `Z[a]` and `L` of `B_a` (with the commutative ring structures
`commRingAdjoinSingleton a` and `commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha`), the
induced map `IsFractionRing.map` from `L'` to `L` along `Z[a] ↪ B_a` is bijective. -/
theorem adjoinSingletonToCentralizer_fractionMap_bijective {p : ℕ} (hp : p.Prime)
    (hrank : Module.finrank (Subring.center A) A = p ^ 2)
    {a : A} (ha : a ∉ Subring.center A)
    (L' L : Type*) [Field L'] [Field L]
    [let _ := commRingAdjoinSingleton a;
      Algebra (Algebra.adjoin (Subring.center A) ({a} : Set A)) L']
    [let _ := commRingAdjoinSingleton a;
      IsFractionRing (Algebra.adjoin (Subring.center A) ({a} : Set A)) L']
    [let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha;
      Algebra (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L]
    [let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha;
      IsFractionRing (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L] :
    let _ := commRingAdjoinSingleton a
    let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha
    Function.Bijective
      (IsFractionRing.map (K := L') (L := L)
        (j := (adjoinSingletonToCentralizer a).toRingHom)
        (adjoinSingletonToCentralizer_injective a)) := by
  let _ := commRingAdjoinSingleton a
  let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha
  set f : L' →+* L :=
    IsFractionRing.map (K := L') (L := L)
      (j := (adjoinSingletonToCentralizer a).toRingHom)
      (adjoinSingletonToCentralizer_injective a)
  refine ⟨f.injective, fun z ↦ ?_⟩
  obtain ⟨b₁, b₂, hb₂, rfl⟩ :=
    IsFractionRing.div_surjective (A := Subalgebra.centralizer (Subring.center A) ({a} : Set A)) z
  obtain ⟨c₁, d₁, hc₁, hcb₁⟩ := exists_mul_mem_adjoin_of_mem_centralizer hp hrank ha b₁.2
  obtain ⟨c₂, d₂, hc₂, hcb₂⟩ := exists_mul_mem_adjoin_of_mem_centralizer hp hrank ha b₂.2
  have hf_alg : ∀ x : Algebra.adjoin (Subring.center A) ({a} : Set A),
      f (algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' x) =
        algebraMap (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L
          (adjoinSingletonToCentralizer a x) := fun x ↦
    IsLocalization.map_eq (M := nonZeroDivisors (Algebra.adjoin (Subring.center A) ({a} : Set A)))
      (T := nonZeroDivisors (Subalgebra.centralizer (Subring.center A) ({a} : Set A))) _ x
  have hb₁_eq : algebraMap (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L b₁ =
      f (algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' d₁ /
        algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' c₁) := by
    have hmul : adjoinSingletonToCentralizer a c₁ * b₁ = adjoinSingletonToCentralizer a d₁ :=
      Subtype.ext hcb₁
    have hc₁_ne : algebraMap (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L
        (adjoinSingletonToCentralizer a c₁) ≠ 0 := by
      intro h0
      have h0' := IsFractionRing.injective
        (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L (h0.trans (map_zero _).symm)
      exact hc₁ (adjoinSingletonToCentralizer_injective a (h0'.trans (map_zero _).symm))
    rw [map_div₀, hf_alg, hf_alg]
    exact eq_div_of_mul_eq hc₁_ne (by rw [mul_comm, ← map_mul, hmul])
  have hb₂_eq : algebraMap (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L b₂ =
      f (algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' d₂ /
        algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' c₂) := by
    have hmul : adjoinSingletonToCentralizer a c₂ * b₂ = adjoinSingletonToCentralizer a d₂ :=
      Subtype.ext hcb₂
    have hc₂_ne : algebraMap (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L
        (adjoinSingletonToCentralizer a c₂) ≠ 0 := by
      intro h0
      have h0' := IsFractionRing.injective
        (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L (h0.trans (map_zero _).symm)
      exact hc₂ (adjoinSingletonToCentralizer_injective a (h0'.trans (map_zero _).symm))
    rw [map_div₀, hf_alg, hf_alg]
    exact eq_div_of_mul_eq hc₂_ne (by rw [mul_comm, ← map_mul, hmul])
  exact ⟨(algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' d₁ /
      algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' c₁) /
      (algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' d₂ /
      algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' c₂),
    by rw [map_div₀, ← hb₁_eq, ← hb₂_eq]⟩

/-- **Bitoun–Desrochers prime-square-rank centralizer theorem (canonical `RingEquiv` on fraction
fields)**: for a domain `A` of rank `p ^ 2` (`p` prime) over its center `Z = Subring.center A`
and any noncentral `a ∉ Z`, the natural embedding `Z[a] ↪ B_a` induces a ring isomorphism between
any fraction fields `L'` of `Z[a]` and `L` of `B_a`. -/
noncomputable def adjoinSingletonFractionRingEquiv {p : ℕ} (hp : p.Prime)
    (hrank : Module.finrank (Subring.center A) A = p ^ 2)
    {a : A} (ha : a ∉ Subring.center A)
    (L' L : Type*) [Field L'] [Field L]
    [let _ := commRingAdjoinSingleton a;
      Algebra (Algebra.adjoin (Subring.center A) ({a} : Set A)) L']
    [let _ := commRingAdjoinSingleton a;
      IsFractionRing (Algebra.adjoin (Subring.center A) ({a} : Set A)) L']
    [let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha;
      Algebra (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L]
    [let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha;
      IsFractionRing (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L] :
    L' ≃+* L :=
  let _ := commRingAdjoinSingleton a
  let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha
  RingEquiv.ofBijective
    (IsFractionRing.map (K := L') (L := L)
      (j := (adjoinSingletonToCentralizer a).toRingHom)
      (adjoinSingletonToCentralizer_injective a))
    (adjoinSingletonToCentralizer_fractionMap_bijective hp hrank ha L' L)

/-- On elements coming from `Z[a]`, `adjoinSingletonFractionRingEquiv` agrees with the canonical
inclusion `Z[a] ↪ B_a ↪ L`. -/
@[simp]
theorem adjoinSingletonFractionRingEquiv_algebraMap {p : ℕ} (hp : p.Prime)
    (hrank : Module.finrank (Subring.center A) A = p ^ 2)
    {a : A} (ha : a ∉ Subring.center A)
    (L' L : Type*) [Field L'] [Field L]
    [let _ := commRingAdjoinSingleton a;
      Algebra (Algebra.adjoin (Subring.center A) ({a} : Set A)) L']
    [let _ := commRingAdjoinSingleton a;
      IsFractionRing (Algebra.adjoin (Subring.center A) ({a} : Set A)) L']
    [let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha;
      Algebra (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L]
    [let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha;
      IsFractionRing (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L]
    (x : Algebra.adjoin (Subring.center A) ({a} : Set A)) :
    let _ := commRingAdjoinSingleton a
    let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha
    adjoinSingletonFractionRingEquiv hp hrank ha L' L
      (algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' x) =
      algebraMap (Subalgebra.centralizer (Subring.center A) ({a} : Set A)) L
        (adjoinSingletonToCentralizer a x) := by
  let _ := commRingAdjoinSingleton a
  let _ := commRingCentralizerOfFinrankCenterEqPrimeSq hp hrank ha
  change IsFractionRing.map (K := L') (L := L)
    (j := (adjoinSingletonToCentralizer a).toRingHom)
    (adjoinSingletonToCentralizer_injective a)
    (algebraMap (Algebra.adjoin (Subring.center A) ({a} : Set A)) L' x) = _
  exact IsLocalization.map_eq
    (M := nonZeroDivisors (Algebra.adjoin (Subring.center A) ({a} : Set A)))
    (T := nonZeroDivisors (Subalgebra.centralizer (Subring.center A) ({a} : Set A))) _ x

end PrimeSquareRank

end Subalgebra

end PaperLib
