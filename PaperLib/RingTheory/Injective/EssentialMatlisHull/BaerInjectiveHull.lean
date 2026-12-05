module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.Module.Injective.Noetherian

import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import TauCeti.Algebra.Module.Submodule.Essential

/-!
# Baer's Criterion, Divisible Modules, Essential Extensions, Injective Hulls, Bass–Papp & Matlis

Development of injective modules over associative and commutative rings, building on `Mathlib`
and `TauCeti` essential-submodule and injective-envelope foundations:

1. **Essential monomorphisms** (`IsEssentialMono`): range-intersection and scalar-multiplier
   characterizations, composition/cancellation, linear-equivalence transport, left-composition
   injectivity, and bijectivity from a linear retraction.
2. **Divisible modules and Baer's criterion** (`IsModuleDivisible`, `baerCriterion_iff_injective`,
   `baerCriterion_iff_exists_multiplier`, `baer_iff_divisible_of_pid`,
   `injective_iff_divisible_of_pid`, `injective_int_iff_divisibleBy`): quotient, product, and
   direct-sum permanence, equivalence with `DivisibleBy M ℤ`, and PID characterization.
3. **Eckmann–Schöpf injective hulls** (`IsInjectiveHull`, `injectiveHull_exists_uniqueUpToIso`):
   maximal-essential and minimal-injective characterizations, extension and rigidity properties,
   existence, and uniqueness up to non-canonical isomorphism preserving the base module.
4. **The Bass–Papp theorem** (`bassPapp_directSumInjective_iff_noetherian`,
   `bassPapp_nat_directSumInjective_iff_noetherian`): left Noetherianity iff arbitrary (or
   countable) direct sums of injectives are injective, alongside product and finite direct-sum
   injectivity over arbitrary rings.
5. **Matlis structure over commutative Noetherian rings** (`IsUniformModule`,
   `matlisIndecomposable_endLocal_of_noetherian`, `matlis_quotientPrime_hull_iso_iff`,
   `matlis_indecomposable_classification_of_noetherian`,
   `matlis_directSum_decomposition_of_noetherian`): indecomposability, uniformity, `p`-primary
   torsion (`p.primaryComponent E = ⊤`), bijective `s`-multiplication iff `s ∉ p`, local
   endomorphism rings, prime-hull classification, and direct-sum decomposition.
6. **Positive and negative witnesses**: `ℤ ↪ ℚ`, non-injectivity of `ℤ` and `ZMod 2`, non-essential
   `ℤ ↪ ℤ × ℤ`, Prüfer `2`-group as injective hull of `ℤ ⧸ (2)`, nontrivial automorphism fixing
   `ℤ ⧸ (2)` (multiplication by `3`), and the `MvPolynomial ℕ ℚ` Bass–Papp counterexample.
-/

public section

namespace RingTheory.InjectiveSpecSmith

open scoped DirectSum

universe u v w w'

/-! ### Section 1: Essential Monomorphisms -/

section EssentialMono

variable {R : Type u} [Semiring R] {M : Type v} {N : Type w} {P : Type w'}
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
variable [Module R M] [Module R N] [Module R P]

/-- An `R`-linear map `f : M →ₗ[R] N` is an *essential monomorphism* when it is injective and its
range meets every nonzero submodule of `N` nontrivially. -/
@[mk_iff]
structure IsEssentialMono (f : M →ₗ[R] N) : Prop where
  /-- The underlying `R`-linear map is injective. -/
  injective : Function.Injective f
  /-- The image of `f` has nontrivial intersection with every nonzero submodule of `N`. -/
  essential_range : ∀ K : Submodule R N, K ≠ ⊥ → LinearMap.range f ⊓ K ≠ ⊥

theorem isEssentialMono_def {f : M →ₗ[R] N} :
    IsEssentialMono f ↔
      Function.Injective f ∧ ∀ K : Submodule R N, K ≠ ⊥ → LinearMap.range f ⊓ K ≠ ⊥ :=
  isEssentialMono_iff f

private theorem isEssentialMono_iff_tauCeti {f : M →ₗ[R] N} :
    IsEssentialMono f ↔ Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f) := by
  rw [isEssentialMono_iff, TauCeti.isEssential_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun K hK ↦ by_contra fun hne ↦ h₂ K hne hK⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun K hne hbot ↦ hne (h₂ K hbot)⟩⟩

/-- Scalar-multiplier characterization of essential monomorphisms. -/
theorem isEssentialMono_iff_forall_exists_smul {f : M →ₗ[R] N} :
    IsEssentialMono f ↔
      Function.Injective f ∧
        ∀ y : N, y ≠ 0 → ∃ r : R, r • y ∈ LinearMap.range f ∧ r • y ≠ 0 := by
  rw [isEssentialMono_iff_tauCeti, TauCeti.isEssential_iff_forall_exists_smul]

/-- The identity linear map is an essential monomorphism. -/
@[simp]
theorem isEssentialMono_id : IsEssentialMono (LinearMap.id : M →ₗ[R] M) :=
  ⟨Function.injective_id, fun K hK ↦ by simpa [LinearMap.range_id] using hK⟩

/-- Composition of essential monomorphisms is an essential monomorphism. -/
theorem IsEssentialMono.comp {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : IsEssentialMono g) (hf : IsEssentialMono f) : IsEssentialMono (g ∘ₗ f) := by
  rw [isEssentialMono_iff_forall_exists_smul]
  refine ⟨hg.injective.comp hf.injective, fun z hz ↦ ?_⟩
  obtain ⟨r, ⟨y, hy⟩, hry⟩ := (isEssentialMono_iff_forall_exists_smul.mp hg).2 z hz
  obtain ⟨s, ⟨x, hx⟩, hsy⟩ := (isEssentialMono_iff_forall_exists_smul.mp hf).2 y
    (fun h0 ↦ hry (by rw [← hy, h0, map_zero]))
  refine ⟨s * r, ⟨x, by change g (f x) = _; rw [hx, mul_smul, ← hy, map_smul]⟩, ?_⟩
  rw [mul_smul, ← hy, ← map_smul]
  exact fun h0 ↦ hsy (hg.injective (h0.trans (map_zero g).symm))

/-- Cancellation for essential monomorphisms when the outer map is injective. -/
theorem IsEssentialMono.of_comp {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : Function.Injective g) (hgf : IsEssentialMono (g ∘ₗ f)) :
    IsEssentialMono f ∧ IsEssentialMono g := by
  refine ⟨isEssentialMono_iff_forall_exists_smul.mpr ⟨Function.Injective.of_comp hgf.injective,
      fun y hy ↦ ?_⟩, ⟨hg, fun K hK hbot ↦ hgf.essential_range K hK ?_⟩⟩
  · obtain ⟨r, ⟨x, hx⟩, hrgy⟩ := (isEssentialMono_iff_forall_exists_smul.mp hgf).2 (g y)
      (fun h0 ↦ hy (hg (h0.trans (map_zero g).symm)))
    exact ⟨r, ⟨x, hg (by rw [map_smul]; exact hx)⟩,
      fun h0 ↦ hrgy (by rw [← map_smul, h0, map_zero])⟩
  · rw [eq_bot_iff] at hbot ⊢
    exact le_trans (inf_le_inf_right K (LinearMap.range_comp_le_range f g)) hbot

/-- Composition equivalence for essential monomorphisms when the outer map is injective. -/
theorem isEssentialMono_comp_iff {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hg : Function.Injective g) :
    IsEssentialMono (g ∘ₗ f) ↔ IsEssentialMono f ∧ IsEssentialMono g :=
  ⟨IsEssentialMono.of_comp hg, fun ⟨hf, hg'⟩ ↦ hg'.comp hf⟩

/-- Every `R`-linear equivalence is an essential monomorphism. -/
@[simp]
theorem IsEssentialMono.of_linearEquiv (e : M ≃ₗ[R] N) : IsEssentialMono (e : M →ₗ[R] N) :=
  ⟨e.injective, fun K hK ↦ by simpa [LinearMap.range_eq_top.mpr e.surjective] using hK⟩

/-- Post-composition with an `R`-linear equivalence preserves `IsEssentialMono`. -/
@[simp]
theorem isEssentialMono_linearEquiv_comp_iff (e : N ≃ₗ[R] P) (f : M →ₗ[R] N) :
    IsEssentialMono ((e : N →ₗ[R] P) ∘ₗ f) ↔ IsEssentialMono f := by
  rw [isEssentialMono_comp_iff e.injective]; simp

/-- Pre-composition with an `R`-linear equivalence preserves `IsEssentialMono`. -/
@[simp]
theorem isEssentialMono_comp_linearEquiv_iff (f : N →ₗ[R] P) (e : M ≃ₗ[R] N) :
    IsEssentialMono (f ∘ₗ (e : M →ₗ[R] N)) ↔ IsEssentialMono f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.comp (IsEssentialMono.of_linearEquiv e)⟩
  have h' := h.comp (IsEssentialMono.of_linearEquiv e.symm)
  have hcomp : (f ∘ₗ (e : M →ₗ[R] N)) ∘ₗ (e.symm : N →ₗ[R] M) = f := by ext x; simp
  rwa [hcomp] at h'

end EssentialMono

section EssentialMonoGroup

variable {R : Type u} [Semiring R] {M : Type v} {N : Type w} {P : Type w'}
variable [AddCommMonoid M] [AddCommGroup N] [AddCommMonoid P]
variable [Module R M] [Module R N] [Module R P]

/-- If `f` is an essential monomorphism and `h ∘ₗ f` is injective, then `h` is injective. -/
theorem IsEssentialMono.injective_of_comp_injective {f : M →ₗ[R] N}
    (hf : IsEssentialMono f) {h : N →ₗ[R] P} (hhf : Function.Injective (h ∘ₗ f)) :
    Function.Injective h :=
  (isEssentialMono_iff_tauCeti.mp hf).2.injective_of_injective_comp hhf

/-- An essential monomorphism admitting a linear retraction is bijective. -/
theorem isEssentialMono_bijective_of_leftInverse {f : M →ₗ[R] N}
    (hf : IsEssentialMono f) {r : N →ₗ[R] M} (hrf : r ∘ₗ f = LinearMap.id) :
    Function.Bijective f := by
  have hr_inj : Function.Injective r :=
    hf.injective_of_comp_injective (by rw [hrf]; exact Function.injective_id)
  exact ⟨hf.injective, fun y ↦ ⟨r y, hr_inj (LinearMap.congr_fun hrf (r y))⟩⟩

end EssentialMonoGroup

section EssentialMonoRing

/-- Universal characterization of essential monomorphisms via left-composition injectivity. -/
theorem isEssentialMono_iff_forall_comp_injective {R : Type u} [Ring R]
    {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N]
    {f : M →ₗ[R] N} :
    IsEssentialMono f ↔
      Function.Injective f ∧
        ∀ {Q : Type w} [AddCommMonoid Q] [Module R Q] (h : N →ₗ[R] Q),
          Function.Injective (h ∘ₗ f) → Function.Injective h := by
  rw [isEssentialMono_iff_tauCeti]
  exact ⟨fun ⟨hinj, hess⟩ ↦ ⟨hinj, fun h hhf ↦ hess.injective_of_injective_comp hhf⟩,
    fun ⟨hinj, hall⟩ ↦ ⟨hinj, (TauCeti.isEssential_range_iff_forall_injective hinj).mpr hall⟩⟩

end EssentialMonoRing

/-! ### Section 2: Divisible Modules and Baer's Criterion -/

section DivisibleAndBaer

/-- A left `R`-module `M` is *divisible* if scalar multiplication by every nonzero ring element
`r : R` is surjective on `M`. -/
def IsModuleDivisible (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ r : R, r ≠ 0 → Function.Surjective (fun m : M ↦ r • m)

theorem isModuleDivisible_def (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    IsModuleDivisible R M ↔ ∀ r : R, r ≠ 0 → Function.Surjective (fun m : M ↦ r • m) := Iff.rfl

theorem isModuleDivisible_iff {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] :
    IsModuleDivisible R M ↔ ∀ r : R, r ≠ 0 → ∀ y : M, ∃ x : M, r • x = y := Iff.rfl

/-- Every subsingleton module is trivially divisible. -/
@[simp]
theorem isModuleDivisible_of_subsingleton (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] [Subsingleton M] : IsModuleDivisible R M :=
  fun _ _ y ↦ ⟨0, Subsingleton.elim _ y⟩

/-- A faithful algebra over a commutative ring whose target is a division ring is divisible. -/
theorem isModuleDivisible_of_divisionRing {R : Type u} [CommRing R] {K : Type v}
    [DivisionRing K] [Algebra R K] [FaithfulSMul R K] : IsModuleDivisible R K := fun r hr y ↦ by
  have hrK : algebraMap R K r ≠ 0 := fun h0 ↦
    hr (FaithfulSMul.algebraMap_injective R K (by simpa using h0))
  exact ⟨(algebraMap R K r)⁻¹ * y, by dsimp only; rw [Algebra.smul_def, mul_inv_cancel_left₀ hrK]⟩

/-- Divisibility is preserved by surjective `R`-linear maps. -/
theorem IsModuleDivisible.of_surjective {R : Type u} [Ring R]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (hM : IsModuleDivisible R M) {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    IsModuleDivisible R N := fun r hr y ↦ by
  obtain ⟨m, rfl⟩ := hf y; obtain ⟨x, rfl⟩ := hM r hr m
  exact ⟨f x, by dsimp only; rw [← map_smul]⟩

/-- Every quotient of a divisible module is divisible. -/
theorem IsModuleDivisible.quotient {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsModuleDivisible R M) (N : Submodule R M) : IsModuleDivisible R (M ⧸ N) :=
  hM.of_surjective N.mkQ_surjective

/-- Divisibility transfers across `R`-linear equivalences. -/
theorem IsModuleDivisible.of_linearEquiv {R : Type u} [Ring R]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (hM : IsModuleDivisible R M) (e : M ≃ₗ[R] N) : IsModuleDivisible R N :=
  hM.of_surjective e.surjective

/-- Divisibility is invariant under `R`-linear equivalences. -/
theorem isModuleDivisible_iff_of_linearEquiv {R : Type u} [Ring R]
    {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) : IsModuleDivisible R M ↔ IsModuleDivisible R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- An arbitrary product of modules is divisible iff every factor is divisible. -/
theorem isModuleDivisible_pi_iff {R : Type u} [Ring R] {ι : Type w}
    (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] :
    IsModuleDivisible R (∀ i, E i) ↔ ∀ i, IsModuleDivisible R (E i) := by
  refine ⟨fun h i ↦ h.of_surjective (f := LinearMap.proj i) (Function.surjective_eval i),
    fun h r hr y ↦ ?_⟩
  choose x hx using fun i ↦ h i r hr (y i); exact ⟨x, funext hx⟩

/-- An arbitrary direct sum of modules is divisible iff every summand is divisible. -/
theorem isModuleDivisible_directSum_iff {R : Type u} [Ring R] {ι : Type w}
    (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] :
    IsModuleDivisible R (⨁ i, E i) ↔ ∀ i, IsModuleDivisible R (E i) := by
  classical
  refine ⟨fun h i ↦ h.of_surjective (f := DirectSum.component R ι E i)
      (fun y ↦ ⟨DirectSum.lof R ι E i y, DirectSum.component.lof_self R i y⟩), fun h r hr y ↦ ?_⟩
  refine DirectSum.induction_on y ⟨0, smul_zero r⟩ ?_ ?_
  · intro i m; obtain ⟨x, rfl⟩ := h i r hr m
    exact ⟨DirectSum.lof R ι E i x, by dsimp only; rw [← map_smul]; rfl⟩
  · intro a b ⟨xa, hxa⟩ ⟨xb, hxb⟩
    exact ⟨xa + xb, by dsimp only at hxa hxb ⊢; rw [smul_add, hxa, hxb]⟩

/-- Over `ℤ`, `IsModuleDivisible ℤ M` is equivalent to `Nonempty (DivisibleBy M ℤ)`. -/
theorem isModuleDivisible_int_iff_divisibleBy {M : Type v} [AddCommGroup M] :
    IsModuleDivisible ℤ M ↔ Nonempty (DivisibleBy M ℤ) :=
  ⟨fun h ↦ ⟨AddCommGroup.divisibleByIntOfSMulTopEqTop M fun {n} hn ↦
      eq_top_iff.mpr fun y _ ↦ by obtain ⟨x, rfl⟩ := h n hn y; exact ⟨x, trivial, rfl⟩⟩,
   fun ⟨hd⟩ n hn y ↦ ⟨DivisibleBy.div y n, DivisibleBy.div_cancel y hn⟩⟩

/-- Baer's ideal extension criterion is equivalent to injectivity for `Small.{v} R` modules. -/
theorem baerCriterion_iff_injective {R : Type u} [Ring R] {Q : Type v}
    [AddCommGroup Q] [Module R Q] [Small.{v} R] :
    Module.Baer R Q ↔ Module.Injective R Q := Module.Baer.iff_injective

/-- Multiplier formulation of Baer's criterion for left ideals. -/
theorem baerCriterion_iff_exists_multiplier {R : Type u} [Ring R] {Q : Type v}
    [AddCommGroup Q] [Module R Q] :
    Module.Baer R Q ↔ ∀ (I : Ideal R) (g : I →ₗ[R] Q), ∃ q : Q, ∀ x : I, g x = x.1 • q := by
  refine ⟨fun hB I g ↦ ?_, fun h I g ↦ ?_⟩
  · obtain ⟨g', hg'⟩ := hB I g
    exact ⟨g' 1, fun x ↦ ((by simpa using g'.map_smul x.1 (1 : R) : g' x.1 = x.1 • g' 1).symm.trans
      (hg' x.1 x.2)).symm⟩
  · obtain ⟨q, hq⟩ := h I g
    exact ⟨LinearMap.toSpanSingleton R Q q, fun r hr ↦ by
      simpa [LinearMap.toSpanSingleton_apply] using (hq ⟨r, hr⟩).symm⟩

/-- Over any domain, every Baer module is divisible. -/
theorem IsModuleDivisible.of_baer {R : Type u} [Ring R] [IsDomain R]
    {Q : Type v} [AddCommGroup Q] [Module R Q] (hQ : Module.Baer R Q) :
    IsModuleDivisible R Q := fun r hr y ↦ by
  let I : Ideal R := Ideal.span {r}
  let φ : R →ₗ[R] R := LinearMap.mulRight R r
  have hφ_inj : Function.Injective φ := fun a b hab ↦ sub_eq_zero.mp
    ((mul_eq_zero.mp (by simpa [φ, sub_mul] using sub_eq_zero.mpr hab)).resolve_right hr)
  have hrange : LinearMap.range φ = I := by
    ext x; simp only [LinearMap.mem_range, φ, LinearMap.mulRight_apply, I,
      Ideal.mem_span_singleton']
  let e : R ≃ₗ[R] I := (LinearEquiv.ofInjective φ hφ_inj).trans (LinearEquiv.ofEq _ _ hrange)
  let g : I →ₗ[R] Q := (LinearMap.toSpanSingleton R Q y).comp e.symm.toLinearMap
  obtain ⟨q, hq⟩ := baerCriterion_iff_exists_multiplier.mp hQ I g
  have hrI : r ∈ I := Ideal.subset_span (Set.mem_singleton r)
  have he1 : e 1 = ⟨r, hrI⟩ := by ext; simp [e, φ]
  have h2 : g ⟨r, hrI⟩ = y := by rw [← he1]; simp [g]
  exact ⟨q, (h2.symm.trans (hq ⟨r, hrI⟩)).symm⟩

/-- Over a principal ideal domain, Baer's criterion is equivalent to divisibility. -/
theorem baer_iff_divisible_of_pid {R : Type u} [Ring R] [IsDomain R] [IsPrincipalIdealRing R]
    {Q : Type v} [AddCommGroup Q] [Module R Q] :
    Module.Baer R Q ↔ IsModuleDivisible R Q :=
  ⟨IsModuleDivisible.of_baer, Module.Baer.of_surjective_smul⟩

/-- Over a principal ideal domain, injectivity is equivalent to divisibility. -/
theorem injective_iff_divisible_of_pid {R : Type u} [Ring R] [IsDomain R] [IsPrincipalIdealRing R]
    {Q : Type v} [AddCommGroup Q] [Module R Q] [Small.{v} R] :
    Module.Injective R Q ↔ IsModuleDivisible R Q := by
  rw [← baerCriterion_iff_injective, baer_iff_divisible_of_pid]

/-- An abelian group is an injective `ℤ`-module iff it admits a `DivisibleBy M ℤ` structure. -/
theorem injective_int_iff_divisibleBy {M : Type v} [AddCommGroup M] :
    Module.Injective ℤ M ↔ Nonempty (DivisibleBy M ℤ) := by
  rw [injective_iff_divisible_of_pid, isModuleDivisible_int_iff_divisibleBy]

end DivisibleAndBaer

/-! ### Section 3: Injective Hulls and Eckmann–Schöpf Existence and Uniqueness -/

section InjectiveHull

variable {R : Type u} [Ring R] {M : Type v} {E : Type w} {E' : Type w'}
variable [AddCommGroup M] [AddCommGroup E] [AddCommGroup E']
variable [Module R M] [Module R E] [Module R E']

/-- An `R`-linear map `f : M →ₗ[R] E` is an *injective hull* (or *injective envelope*) when `E` is
an injective `R`-module and `f` is an essential monomorphism. -/
@[mk_iff]
structure IsInjectiveHull (f : M →ₗ[R] E) : Prop where
  /-- The codomain `E` is an injective `R`-module. -/
  injective_target : Module.Injective R E
  /-- The embedding `f` is an essential monomorphism. -/
  essential_mono : IsEssentialMono f

theorem isInjectiveHull_def {f : M →ₗ[R] E} :
    IsInjectiveHull f ↔ Module.Injective R E ∧ IsEssentialMono f := isInjectiveHull_iff f

private theorem isInjectiveHull_iff_tauCeti {f : M →ₗ[R] E} :
    IsInjectiveHull f ↔ TauCeti.IsInjectiveEnvelope f :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.injective, (isEssentialMono_iff_tauCeti.mp h₂).2⟩,
   fun h ↦ ⟨h.moduleInjective, isEssentialMono_iff_tauCeti.mpr ⟨h.injective, h.isEssential_range⟩⟩⟩

/-- The identity map on `M` is an injective hull iff `M` is injective. -/
@[simp]
theorem isInjectiveHull_id_iff :
    IsInjectiveHull (LinearMap.id : M →ₗ[R] M) ↔ Module.Injective R M := by
  simp [isInjectiveHull_iff]

/-- Post-composition with an `R`-linear equivalence preserves `IsInjectiveHull`. -/
theorem isInjectiveHull_linearEquiv_comp_iff [Small.{w} R] [Small.{w'} R]
    (e : E ≃ₗ[R] E') (f : M →ₗ[R] E) :
    IsInjectiveHull ((e : E →ₗ[R] E') ∘ₗ f) ↔ IsInjectiveHull f := by
  rw [isInjectiveHull_iff, isInjectiveHull_iff, isEssentialMono_linearEquiv_comp_iff]
  exact ⟨fun ⟨hE', hf⟩ ↦ ⟨(Module.Baer.of_equiv e.symm (Module.Baer.of_injective hE')).injective,
      hf⟩,
    fun ⟨hE, hf⟩ ↦ ⟨(Module.Baer.of_equiv e (Module.Baer.of_injective hE)).injective, hf⟩⟩

/-- Any linear map `g : M →ₗ[R] Q` into an injective module extends along an injective hull `ι`,
and the extension is injective whenever `g` is injective. -/
theorem IsInjectiveHull.extend_of_injective [Small.{w'} R]
    {Q : Type w'} [AddCommGroup Q] [Module R Q] [Module.Injective R Q]
    {ι : M →ₗ[R] E} (hι : IsInjectiveHull ι) (g : M →ₗ[R] Q) :
    ∃ h : E →ₗ[R] Q, h ∘ₗ ι = g ∧ (Function.Injective g → Function.Injective h) := by
  obtain ⟨h, hh⟩ := (Module.Baer.of_injective (inferInstance : Module.Injective R Q))
    |>.extension_property ι hι.essential_mono.injective g
  exact ⟨h, hh, fun hg ↦ hι.essential_mono.injective_of_comp_injective (hh.symm ▸ hg)⟩

/-- Any endomorphism of an injective hull fixing the base embedding `ι` is bijective. -/
theorem IsInjectiveHull.bijective_end_of_comp_eq [Small.{w} R]
    {ι : M →ₗ[R] E} (hι : IsInjectiveHull ι) {φ : Module.End R E} (hφ : φ ∘ₗ ι = ι) :
    Function.Bijective φ :=
  (isInjectiveHull_iff_tauCeti.mp hι).bijective_of_comp_eq hι.essential_mono.injective
    (isEssentialMono_iff_tauCeti.mp hι.essential_mono).2 hφ

/-- Any morphism between two injective hulls of `M` compatible with the base embeddings is
bijective. -/
theorem IsInjectiveHull.bijective_of_comp_eq [Small.{w} R]
    {ι₁ : M →ₗ[R] E} {ι₂ : M →ₗ[R] E'} (h₁ : IsInjectiveHull ι₁) (h₂ : IsInjectiveHull ι₂)
    {φ : E →ₗ[R] E'} (hφ : φ ∘ₗ ι₁ = ι₂) : Function.Bijective φ :=
  (isInjectiveHull_iff_tauCeti.mp h₁).bijective_of_comp_eq h₂.essential_mono.injective
    (isEssentialMono_iff_tauCeti.mp h₂.essential_mono).2 hφ

/-- Eckmann–Schöpf maximal-essential characterization of injective hulls. -/
theorem isInjectiveHull_iff_maximal_essential [Small.{w} R] {ι : M →ₗ[R] E} :
    IsInjectiveHull ι ↔
      IsEssentialMono ι ∧
        ∀ {F : Type w} [AddCommGroup F] [Module R F] (g : E →ₗ[R] F),
          IsEssentialMono g → Function.Bijective g := by
  refine ⟨fun hι ↦ ⟨hι.essential_mono, fun g hg ↦ ?_⟩, fun ⟨hι, hmax⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (Module.Baer.of_injective hι.injective_target).extension_property
      g hg.injective LinearMap.id
    exact isEssentialMono_bijective_of_leftInverse hg hr
  · obtain ⟨F, _, _, g, hg⟩ := TauCeti.exists_isInjectiveEnvelope (R := R) (M := E)
    have hg_hull : IsInjectiveHull g := isInjectiveHull_iff_tauCeti.mpr hg
    let e : E ≃ₗ[R] F := LinearEquiv.ofBijective g (hmax g hg_hull.essential_mono)
    exact ⟨Module.Injective.of_leftInverse hg_hull.injective_target e.toLinearMap
      e.symm.toLinearMap e.symm_apply_apply, hι⟩

/-- Eckmann–Schöpf minimal-injective characterization of injective hulls. -/
theorem isInjectiveHull_iff_minimal_injective [Small.{w} R] {ι : M →ₗ[R] E} :
    IsInjectiveHull ι ↔
      Module.Injective R E ∧ Function.Injective ι ∧
        ∀ P : Submodule R E, LinearMap.range ι ≤ P → Module.Injective R P → P = ⊤ := by
  refine ⟨fun hι ↦ ⟨hι.injective_target, hι.essential_mono.injective, fun P hle hP ↦ ?_⟩,
    fun ⟨hE, hinj, hmin⟩ ↦ ?_⟩
  · have hP_ess : IsEssentialMono P.subtype := isEssentialMono_iff_tauCeti.mpr
      ⟨Submodule.subtype_injective P, by
        rw [Submodule.range_subtype]
        exact (isEssentialMono_iff_tauCeti.mp hι.essential_mono).2.mono hle⟩
    obtain ⟨r, hr⟩ := (Module.Baer.of_injective hP).extension_property
      P.subtype (Submodule.subtype_injective P) LinearMap.id
    have hbij := isEssentialMono_bijective_of_leftInverse hP_ess hr
    exact eq_top_iff.mpr fun x _ ↦ by obtain ⟨⟨y, hy⟩, rfl⟩ := hbij.2 x; exact hy
  · have : Module.Injective R E := hE
    obtain ⟨P, hle, hP_env⟩ := LinearMap.exists_isInjectiveEnvelope_submodule ι hinj
    have hP_top : P = ⊤ := hmin P hle hP_env.moduleInjective
    refine ⟨hE, isEssentialMono_iff_tauCeti.mpr ⟨hinj,
      TauCeti.isEssential_iff_forall_exists_smul.mpr fun y hy ↦ ?_⟩⟩
    obtain ⟨r, ⟨m, hm⟩, hne'⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hP_env.isEssential_range)
        ⟨y, hP_top ▸ Submodule.mem_top⟩ (fun h0 ↦ hy (congrArg Subtype.val h0))
    exact ⟨r, ⟨m, congrArg Subtype.val hm⟩, fun h0 ↦ hne' (Subtype.ext h0)⟩

/-- Uniqueness up to `R`-linear isomorphism preserving `M` for any two injective hulls of `M`. -/
theorem IsInjectiveHull.exists_linearEquiv [Small.{w} R] [Small.{w'} R]
    {ι₁ : M →ₗ[R] E} {ι₂ : M →ₗ[R] E'}
    (h₁ : IsInjectiveHull ι₁) (h₂ : IsInjectiveHull ι₂) :
    ∃ e : E ≃ₗ[R] E', (e : E →ₗ[R] E') ∘ₗ ι₁ = ι₂ :=
  (isInjectiveHull_iff_tauCeti.mp h₁).exists_linearEquiv (isInjectiveHull_iff_tauCeti.mp h₂)

end InjectiveHull

section InjectiveHullExistence

/-- Existence of an injective hull in the same universe as `M` when `[Small.{v} R]`. -/
theorem exists_isInjectiveHull (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] [Small.{v} R] :
    ∃ (E : Type v) (_ : AddCommGroup E) (_ : Module R E) (ι : M →ₗ[R] E), IsInjectiveHull ι := by
  obtain ⟨E, hA, hM, ι, hι⟩ := TauCeti.exists_isInjectiveEnvelope (R := R) (M := M)
  exact ⟨E, hA, hM, ι, isInjectiveHull_iff_tauCeti.mpr hι⟩

/-- Eckmann–Schöpf theorem: every `R`-module `M` (with `[Small.{v} R]`) admits an injective hull
`ι : M →ₗ[R] E`, unique up to (non-canonical) `R`-linear isomorphism preserving `M`. -/
theorem injectiveHull_exists_uniqueUpToIso (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] [Small.{v} R] :
    (∃ (E : Type v) (_ : AddCommGroup E) (_ : Module R E) (ι : M →ₗ[R] E),
      IsInjectiveHull ι) ∧
    ∀ {E₁ E₂ : Type v} [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
      {ι₁ : M →ₗ[R] E₁} {ι₂ : M →ₗ[R] E₂},
      IsInjectiveHull ι₁ → IsInjectiveHull ι₂ →
      ∃ e : E₁ ≃ₗ[R] E₂, (e : E₁ →ₗ[R] E₂) ∘ₗ ι₁ = ι₂ :=
  ⟨exists_isInjectiveHull R M, fun h₁ h₂ ↦ h₁.exists_linearEquiv h₂⟩

end InjectiveHullExistence

/-! ### Section 4: Direct Products, Finite Direct Sums, and the Bass–Papp Theorem -/

section BassPapp

/-- A direct product of left `R`-modules is Baer iff every factor is Baer. -/
theorem baer_pi_iff {R : Type u} [Ring R] {ι : Type w}
    (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] :
    Module.Baer R (∀ i, E i) ↔ ∀ i, Module.Baer R (E i) := by
  classical
  refine ⟨fun hB i ↦ baerCriterion_iff_exists_multiplier.mpr fun I g ↦ ?_,
    fun hB ↦ baerCriterion_iff_exists_multiplier.mpr fun I g ↦ ?_⟩
  · obtain ⟨q, hq⟩ :=
      baerCriterion_iff_exists_multiplier.mp hB I ((LinearMap.single R E i).comp g)
    exact ⟨q i, fun x ↦ by simpa using congrFun (hq x) i⟩
  · choose q hq using fun i ↦
      baerCriterion_iff_exists_multiplier.mp (hB i) I ((LinearMap.proj i).comp g)
    exact ⟨q, fun x ↦ funext fun i ↦ by simpa using hq i x⟩

/-- Over any ring `R`, an arbitrary direct product of modules is injective iff every factor is
injective. -/
theorem injective_pi_iff {R : Type u} [Ring R] {ι : Type w}
    (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [Small.{v} R] :
    Module.Injective R (∀ i, E i) ↔ ∀ i, Module.Injective R (E i) := by
  have : Small.{max w v} R := small_lift R
  rw [← baerCriterion_iff_injective, baer_pi_iff]; simp only [baerCriterion_iff_injective]

/-- Over any ring `R`, a finite direct sum of injective modules is injective. -/
theorem injective_directSum_of_finite {R : Type u} [Ring R] {ι : Type w} [Finite ι]
    (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [Small.{v} R]
    (hE : ∀ i, Module.Injective R (E i)) :
    Module.Injective R (⨁ i, E i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Small.{max w v} R := small_lift R
  let e : (⨁ i, E i) ≃ₗ[R] (∀ i, E i) := DirectSum.linearEquivFunOnFintype R ι E
  exact (Module.Baer.of_equiv e.symm (Module.Baer.of_injective ((injective_pi_iff E).mpr hE)))
    |>.injective

private theorem baer_directSum_of_noetherian {R : Type u} [Ring R] [IsNoetherianRing R]
    {ι : Type w} (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    (hE : ∀ i, Module.Baer R (E i)) : Module.Baer R (⨁ i, E i) := by
  classical
  rw [baerCriterion_iff_exists_multiplier]
  intro I g
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  let T : Finset ι := S.attach.biUnion fun s ↦ (g ⟨s.1, hS ▸ Ideal.subset_span s.2⟩).support
  have hsupp : ∀ (x : R) (hx : x ∈ Ideal.span (S : Set R)) (i : ι),
      i ∉ T → (g ⟨x, hS ▸ hx⟩) i = 0 := fun x hx i hiT ↦ by
    refine Submodule.span_induction (p := fun y hy ↦ (g ⟨y, hS ▸ hy⟩) i = 0)
      (fun s hs ↦ DFinsupp.notMem_support_iff.mp fun hmem ↦
        hiT (Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, hmem⟩))
      (by change (g 0) i = 0; simp) ?_ ?_ hx
    · intro a b ha hb hga hgb
      have : (⟨a + b, hS ▸ Submodule.add_mem _ ha hb⟩ : I) = ⟨a, hS ▸ ha⟩ + ⟨b, hS ▸ hb⟩ := rfl
      rw [this, map_add, DFinsupp.add_apply, hga, hgb, add_zero]
    · intro r a ha hga
      have : (⟨r • a, hS ▸ Submodule.smul_mem _ r ha⟩ : I) = r • ⟨a, hS ▸ ha⟩ := rfl
      rw [this, map_smul, DFinsupp.smul_apply, hga, smul_zero]
  choose q hq using fun i : T ↦
    baerCriterion_iff_exists_multiplier.mp (hE i.1) I ((DirectSum.component R ι E i.1).comp g)
  let Q : ⨁ i, E i := ∑ i : T, DirectSum.lof R ι E i.1 (q i)
  refine ⟨Q, fun x ↦ ?_⟩
  ext i
  have hQ_eval : Q i = ∑ j : T, DirectSum.component R ι E i (DirectSum.lof R ι E j.1 (q j)) :=
    map_sum (DirectSum.component R ι E i) (fun j : T ↦ DirectSum.lof R ι E j.1 (q j)) Finset.univ
  by_cases hi : i ∈ T
  · have hQ_i : Q i = q ⟨i, hi⟩ := by
      rw [hQ_eval, Finset.sum_eq_single ⟨i, hi⟩]
      · exact DirectSum.component.lof_self R i (q ⟨i, hi⟩)
      · intro j _ hji; rw [DirectSum.component.of]
        split_ifs with h <;> first | rfl | exact False.elim (hji (Subtype.ext h))
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [DFinsupp.smul_apply, hQ_i]; exact hq ⟨i, hi⟩ x
  · have hQ_i : Q i = 0 := by
      rw [hQ_eval]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [DirectSum.component.of]
        split_ifs with h <;> first | rfl | exact False.elim (hi (h ▸ j.2))
    rw [DFinsupp.smul_apply, hQ_i, smul_zero]; exact hsupp x.1 (hS.symm ▸ x.2) i hi

private theorem injective_directSum_of_noetherian {R : Type u} [Ring R] [IsNoetherianRing R]
    {ι : Type w} (E : ι → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [Small.{v} R]
    (hE : ∀ i, Module.Injective R (E i)) : Module.Injective R (⨁ i, E i) :=
  (baer_directSum_of_noetherian E fun i ↦ Module.Baer.of_injective (hE i)).injective

private theorem isNoetherianRing_of_nat_directSum_injective {R : Type u} [Ring R]
    (h : ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
      (∀ n, Module.Injective R (E n)) → Module.Injective R (⨁ n, E n)) :
    IsNoetherianRing R := by
  classical
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro I
  let J : Ideal R := ⨆ n, I n
  choose E hA hM ι hι using fun n : ℕ ↦ exists_isInjectiveHull R (R ⧸ I n)
  have hsum_baer : Module.Baer R (⨁ n, E n) :=
    Module.Baer.of_injective (h E fun n ↦ (hι n).injective_target)
  have hfin : ∀ x : J, Set.Finite {n : ℕ | ι n (Submodule.Quotient.mk x.1) ≠ 0} := fun x ↦ by
    obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed I
      (fun a b ↦ ⟨max a b, I.mono (le_max_left a b), I.mono (le_max_right a b)⟩)).mp x.2
    refine (Set.finite_lt_nat N).subset fun n hn ↦ by_contra fun hge ↦ hn ?_
    rw [(Submodule.Quotient.mk_eq_zero (I n)).mpr (I.mono (Nat.le_of_not_lt hge) hN), map_zero]
  let gFun : J → ⨁ n, E n := fun x ↦
    ∑ n ∈ (hfin x).toFinset, DirectSum.lof R ℕ E n (ι n (Submodule.Quotient.mk x.1))
  have hgFun_apply : ∀ (x : J) (k : ℕ), gFun x k = ι k (Submodule.Quotient.mk x.1) := fun x k ↦ by
    have heval : gFun x k = ∑ n ∈ (hfin x).toFinset,
        DirectSum.component R ℕ E k (DirectSum.lof R ℕ E n (ι n (Submodule.Quotient.mk x.1))) :=
      map_sum (DirectSum.component R ℕ E k)
        (fun n ↦ DirectSum.lof R ℕ E n (ι n (Submodule.Quotient.mk x.1))) (hfin x).toFinset
    rw [heval]
    by_cases hk : k ∈ (hfin x).toFinset
    · rw [Finset.sum_eq_single k]
      · exact DirectSum.component.lof_self R k _
      · intro j _ hjk; rw [DirectSum.component.of]
        split_ifs with h <;> first | rfl | exact False.elim (hjk h)
      · intro hnot; exact False.elim (hnot hk)
    · rw [show ι k (Submodule.Quotient.mk x.1) = 0 by simpa [Set.Finite.mem_toFinset] using hk]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [DirectSum.component.of]
        split_ifs with h <;> first | rfl | exact False.elim (hk (h ▸ hj))
  let g : J →ₗ[R] ⨁ n, E n :=
    { toFun := gFun
      map_add' := fun x y ↦ by
        ext k; rw [DFinsupp.add_apply, hgFun_apply, hgFun_apply, hgFun_apply]
        change ι k (Submodule.Quotient.mk (x.1 + y.1)) = _; rw [Submodule.Quotient.mk_add, map_add]
      map_smul' := fun r x ↦ by
        ext k; rw [RingHom.id_apply, DFinsupp.smul_apply, hgFun_apply, hgFun_apply]
        change ι k (Submodule.Quotient.mk (r • x.1)) =
          _; rw [Submodule.Quotient.mk_smul, map_smul] }
  obtain ⟨q, hq⟩ := baerCriterion_iff_exists_multiplier.mp hsum_baer J g
  let N : ℕ := q.support.sup id + 1
  have hqN : q N = 0 := DFinsupp.notMem_support_iff.mp fun hmem ↦ by
    have hle : N ≤ q.support.sup id := Finset.le_sup (f := id) hmem; omega
  refine ⟨N, fun m hm ↦ le_antisymm (I.mono hm) fun x hx ↦ ?_⟩
  have hgx := congrArg (fun f : ⨁ n, E n ↦ f N) (hq ⟨x, Submodule.mem_iSup_of_mem m hx⟩)
  rw [DFinsupp.smul_apply, hqN, smul_zero] at hgx
  have hι0 : ι N (Submodule.Quotient.mk x) = 0 := by simpa [g, hgFun_apply] using hgx
  exact (Submodule.Quotient.mk_eq_zero (I N)).mp
    ((hι N).essential_mono.injective (hι0.trans (map_zero (ι N)).symm))

/-- **Bass–Papp theorem (countable direct sums)**: a ring `R` is left Noetherian iff every
countable direct sum of injective left `R`-modules is injective. -/
theorem bassPapp_nat_directSumInjective_iff_noetherian (R : Type u) [Ring R] :
    IsNoetherianRing R ↔
      ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
        (∀ n, Module.Injective R (E n)) → Module.Injective R (⨁ n, E n) :=
  ⟨fun _ E _ _ hE ↦ injective_directSum_of_noetherian E hE,
   isNoetherianRing_of_nat_directSum_injective⟩

/-- **Bass–Papp theorem (arbitrary direct sums)**: a ring `R` is left Noetherian iff every
arbitrary indexed direct sum of injective left `R`-modules is injective. -/
theorem bassPapp_directSumInjective_iff_noetherian (R : Type u) [Ring R] :
    IsNoetherianRing R ↔
      ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
        (∀ i, Module.Injective R (E i)) → Module.Injective R (⨁ i, E i) := by
  refine ⟨fun _ _ E _ _ hE ↦ injective_directSum_of_noetherian E hE, fun h ↦ ?_⟩
  refine isNoetherianRing_of_nat_directSum_injective fun E _ _ hE ↦ ?_
  let F : ULift.{u} ℕ → Type u := fun n ↦ E n.down
  have hF : Module.Injective R (⨁ n : ULift.{u} ℕ, F n) := h (ULift.{u} ℕ) F fun n ↦ hE n.down
  let e : (⨁ n : ℕ, E n) ≃ₗ[R] (⨁ n : ULift.{u} ℕ, F n) :=
    DirectSum.lequivCongrLeft R Equiv.ulift.symm
  exact Module.Injective.of_leftInverse hF e.toLinearMap e.symm.toLinearMap e.symm_apply_apply

end BassPapp

/-! ### Section 5: Uniform Modules and Matlis Structure over Commutative Noetherian Rings -/

section MatlisStructure

/-- A module `M` is *uniform* if it is nontrivial and any two nonzero submodules intersect
nontrivially. -/
@[mk_iff]
structure IsUniformModule (R : Type u) [Semiring R] (M : Type v) [AddCommMonoid M]
    [Module R M] : Prop where
  /-- The module is nontrivial. -/
  nontrivial : Nontrivial M
  /-- Any two nonzero submodules intersect nontrivially. -/
  inf_ne_bot : ∀ A B : Submodule R M, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥

theorem isUniformModule_def (R : Type u) [Semiring R] (M : Type v) [AddCommMonoid M]
    [Module R M] :
    IsUniformModule R M ↔
      Nontrivial M ∧ ∀ A B : Submodule R M, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥ :=
  isUniformModule_iff R M

/-- Every uniform module is indecomposable. -/
theorem IsUniformModule.isIndecomposable {R : Type u} [Semiring R] {M : Type v}
    [AddCommMonoid M] [Module R M] (hM : IsUniformModule R M) :
    Nontrivial M ∧ ∀ A B : Submodule R M, IsCompl A B → A = ⊥ ∨ B = ⊥ :=
  ⟨hM.nontrivial, fun A B hAB ↦ by
    by_contra h; push Not at h; exact hM.inf_ne_bot A B h.1 h.2 hAB.inf_eq_bot⟩

/-- Uniformity is preserved across essential monomorphisms. -/
theorem IsEssentialMono.isUniformModule_iff {R : Type u} [Semiring R]
    {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {f : M →ₗ[R] N} (hf : IsEssentialMono f) :
    IsUniformModule R M ↔ IsUniformModule R N := by
  constructor
  · intro hM
    obtain ⟨x, y, hxy⟩ := hM.nontrivial
    refine ⟨⟨⟨f x, f y, fun h ↦ hxy (hf.injective h)⟩⟩, fun A B hA hB hbot ↦ ?_⟩
    have hcomap : ∀ K : Submodule R N, K ≠ ⊥ → K.comap f ≠ ⊥ := fun K hK hK0 ↦
      hf.essential_range K hK <| eq_bot_iff.mpr fun z ⟨⟨a, ha⟩, hzK⟩ ↦ by
        have ha' : a ∈ K.comap f := by change f a ∈ K; rw [ha]; exact hzK
        rw [hK0, Submodule.mem_bot] at ha'; rw [← ha, ha', map_zero, Submodule.mem_bot]
    obtain ⟨a, ⟨haA, haB⟩, ha0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hM.inf_ne_bot _ _ (hcomap A hA) (hcomap B hB))
    have hfa : f a ∈ A ⊓ B := ⟨haA, haB⟩
    rw [hbot, Submodule.mem_bot] at hfa
    exact ha0 (hf.injective (hfa.trans (map_zero f).symm))
  · intro hN
    have : Nontrivial N := hN.nontrivial
    obtain ⟨y, hy⟩ := exists_ne (0 : N)
    obtain ⟨r, ⟨x, hx⟩, hry⟩ := (isEssentialMono_iff_forall_exists_smul.mp hf).2 y hy
    refine ⟨⟨⟨x, 0, fun h0 ↦ hry (by rw [← hx, h0, map_zero])⟩⟩, fun A B hA hB hbot ↦ ?_⟩
    have hmap : ∀ K : Submodule R M, K ≠ ⊥ → K.map f ≠ ⊥ := fun K hK hK0 ↦ by
      obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      have hfa : f a ∈ K.map f := ⟨a, haK, rfl⟩
      rw [hK0, Submodule.mem_bot] at hfa; exact ha0 (hf.injective (hfa.trans (map_zero f).symm))
    obtain ⟨z, ⟨⟨a, haA, rfl⟩, ⟨b, hbB, hba⟩⟩, hz0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hN.inf_ne_bot _ _ (hmap A hA) (hmap B hB))
    have ha_inf : a ∈ A ⊓ B := ⟨haA, hf.injective hba ▸ hbB⟩
    rw [hbot, Submodule.mem_bot] at ha_inf; exact hz0 (by rw [ha_inf, map_zero])

/-- Uniformity transfers across `R`-linear equivalences. -/
theorem IsUniformModule.of_linearEquiv {R : Type u} [Semiring R]
    {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (hM : IsUniformModule R M) (e : M ≃ₗ[R] N) : IsUniformModule R N :=
  (IsEssentialMono.of_linearEquiv e).isUniformModule_iff.mp hM

/-- For any commutative ring `R` and prime ideal `p`, the quotient `R ⧸ p` is uniform. -/
theorem isUniformModule_quotient_prime {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    IsUniformModule R (R ⧸ p) := by
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top', fun A B hA hB hbot ↦ ?_⟩
  obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
  obtain ⟨ra, rfl⟩ := Submodule.Quotient.mk_surjective p a
  obtain ⟨rb, rfl⟩ := Submodule.Quotient.mk_surjective p b
  have heq : rb • (Submodule.Quotient.mk ra : R ⧸ p) =
      ra • (Submodule.Quotient.mk rb : R ⧸ p) := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
      mul_comm]
  have hmem : rb • (Submodule.Quotient.mk ra : R ⧸ p) ∈ A ⊓ B :=
    ⟨A.smul_mem rb haA, heq.symm ▸ B.smul_mem ra hbB⟩
  rw [hbot, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul] at hmem
  exact (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim
    (fun h ↦ hb0 ((Submodule.Quotient.mk_eq_zero p).mpr h))
    (fun h ↦ ha0 ((Submodule.Quotient.mk_eq_zero p).mpr h))

private theorem bijective_end_of_injective_of_uniform_injective {R : Type u} [Ring R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hU : IsUniformModule R E) {φ : Module.End R E} (hφ : Function.Injective φ) :
    Function.Bijective φ := by
  have : Nontrivial E := hU.nontrivial
  have hrange_ne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hfx : φ x ∈ LinearMap.range φ := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hfx; exact hx (hφ (hfx.trans (map_zero φ).symm))
  obtain ⟨r, hr⟩ := (inferInstance : Module.Injective R E).out φ hφ LinearMap.id
  exact isEssentialMono_bijective_of_leftInverse ⟨hφ, fun K hK ↦ hU.inf_ne_bot _ K hrange_ne hK⟩
    (by ext x; exact hr x)

/-- Any uniform injective module over any ring has a local endomorphism ring. -/
theorem isLocalRing_end_of_uniform_injective {R : Type u} [Ring R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hU : IsUniformModule R E) : IsLocalRing (Module.End R E) := by
  have : Nontrivial E := hU.nontrivial
  have : Nontrivial (Module.End R E) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨1, 0, fun h ↦ hx (by simpa using LinearMap.congr_fun h x)⟩⟩
  have hunit : ∀ ψ : Module.End R E, LinearMap.ker ψ = ⊥ → IsUnit ψ := fun ψ hker ↦ by
    let e : E ≃ₗ[R] E := LinearEquiv.ofBijective ψ
      (bijective_end_of_injective_of_uniform_injective hU (LinearMap.ker_eq_bot.mp hker))
    exact ⟨⟨ψ, e.symm.toLinearMap, by ext x; exact e.apply_symm_apply x,
      by ext x; exact e.symm_apply_apply x⟩, rfl⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun φ ↦ ?_
  by_cases hker : LinearMap.ker φ = ⊥
  · exact Or.inl (hunit φ hker)
  · refine Or.inr (hunit (1 - φ) (by_contra fun hne ↦ ?_))
    obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hU.inf_ne_bot _ _ hker hne)
    have hsub : x - φ x = 0 := by simpa using LinearMap.mem_ker.mp hx2
    rw [LinearMap.mem_ker.mp hx1, sub_zero] at hsub; exact hx0 hsub

section CommutativeNoetherian

variable {R : Type u} [CommRing R]

private theorem associatedPrimes_eq_singleton_of_isInjectiveHull_quotient_prime [IsNoetherianRing R]
    {p : Ideal R} [p.IsPrime] {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ p) →ₗ[R] E} (hι : IsInjectiveHull ι) :
    associatedPrimes R E = {p} := by
  ext q
  rw [Set.mem_singleton_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨hq_prime, x, hq_eq⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hq_prime.ne_top
      (hq_eq.trans (by subst h0; ext r; simp [Submodule.mem_colon_singleton]))
    obtain ⟨r, ⟨y, hy⟩, hrx0⟩ :=
      (isEssentialMono_iff_forall_exists_smul.mp hι.essential_mono).2 x hx0
    have hr_not_q : r ∉ q := by rw [hq_eq, Submodule.mem_colon_singleton]; exact hrx0
    have hcolon_rx : (⊥ : Submodule R E).colon {r • x} = q := by
      ext a; rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      refine ⟨fun harx ↦ (hq_prime.mem_or_mem ?_).resolve_right hr_not_q, fun haq ↦ ?_⟩
      · rw [hq_eq, Submodule.mem_colon_singleton, Submodule.mem_bot, mul_smul]; exact harx
      · rw [hq_eq, Submodule.mem_colon_singleton, Submodule.mem_bot] at haq
        rw [smul_comm, haq, smul_zero]
    have hcolon_y : (⊥ : Submodule R E).colon {ι y} = p := by
      ext a; rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective p y
      have hb : b ∉ p := fun h ↦ hrx0 (by rw [← hy, (Submodule.Quotient.mk_eq_zero p).mpr h,
        map_zero])
      refine ⟨fun hay ↦ ?_, fun hap ↦ by
        rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          (Submodule.Quotient.mk_eq_zero p).mpr (Ideal.mul_mem_right b p hap), map_zero]⟩
      have h0 : a • (Submodule.Quotient.mk b : R ⧸ p) = 0 :=
        hι.essential_mono.injective (by rw [map_smul, map_zero]; exact hay)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
      exact (Ideal.IsPrime.mem_or_mem inferInstance h0).resolve_right hb
    rw [← hcolon_rx, ← hy, hcolon_y]
  · intro hqp; subst hqp
    refine ⟨inferInstance, ι (Submodule.Quotient.mk 1), ?_⟩
    ext a; rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    refine ⟨fun haq ↦ by
        rw [← map_smul, ← Submodule.Quotient.mk_smul,
          (Submodule.Quotient.mk_eq_zero q).mpr (by simpa using haq), map_zero],
      fun ha0 ↦ ?_⟩
    have h0 : a • (Submodule.Quotient.mk 1 : R ⧸ q) = 0 :=
      hι.essential_mono.injective (by rw [map_smul, map_zero]; exact ha0)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0; simpa using h0

private theorem mem_primaryComponent_of_associatedPrimes_eq_singleton [IsNoetherianRing R]
    {p : Ideal R} {E : Type v} [AddCommGroup E] [Module R E]
    (hass : associatedPrimes R E = {p}) (x : E) : x ∈ p.primaryComponent E := by
  by_cases hx : x = 0
  · subst hx; exact (p.primaryComponent E).zero_mem
  let N : Submodule R E := Submodule.span R {x}
  have : Module.Finite R N := (Module.finite_def (R := R) (M := N)).mpr
    (by rw [Submodule.fg_top]; exact Submodule.fg_span_singleton x)
  have hann_ne_top : Module.annihilator R N ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ Module.annihilator R N := htop ▸ Submodule.mem_top
    have hx0 := (Module.mem_annihilator.mp h1) ⟨x, Submodule.mem_span_singleton_self x⟩
    exact hx (by simpa using congrArg Subtype.val hx0)
  have hmin_sub : (Module.annihilator R N).minimalPrimes ⊆ {p} := fun q hq ↦ by
    have hq_E := associatedPrimes.subset_of_injective (Submodule.subtype_injective N)
      (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R N hq)
    rwa [hass] at hq_E
  obtain ⟨q₀, hq₀⟩ := Ideal.nonempty_minimalPrimes hann_ne_top
  have hrad_eq : (Module.annihilator R N).radical = p := by
    rw [← Ideal.sInf_minimalPrimes, Set.Subset.antisymm hmin_sub
      (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hmin_sub hq₀)) ▸ hq₀)),
      sInf_singleton]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad_eq.ge (IsNoetherian.noetherian p)
  rw [Ideal.primaryComponent_mem]
  exact ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr fun r ↦ congrArg Subtype.val
    ((Module.mem_annihilator.mp (hn r.2)) ⟨x, Submodule.mem_span_singleton_self x⟩)⟩

/-- Over a commutative Noetherian ring `R`, every element of an injective hull `E` of `R ⧸ p`
(with `p` prime) is `p`-primary, i.e., `p.primaryComponent E = ⊤`. -/
theorem primaryComponent_eq_top_of_isInjectiveHull_quotient_prime [IsNoetherianRing R]
    {p : Ideal R} [p.IsPrime] {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ p) →ₗ[R] E} (hι : IsInjectiveHull ι) :
    p.primaryComponent E = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_primaryComponent_of_associatedPrimes_eq_singleton
    (associatedPrimes_eq_singleton_of_isInjectiveHull_quotient_prime hι) x

/-- Over any commutative ring `R`, scalar multiplication by `s` on an injective hull `E` of
`R ⧸ p` (`p` prime) is bijective iff `s ∉ p`. -/
theorem bijective_smul_iff_notMem_of_isInjectiveHull_quotient_prime
    {p : Ideal R} [p.IsPrime] {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ p) →ₗ[R] E} (hι : IsInjectiveHull ι) (s : R) :
    Function.Bijective (fun x : E ↦ s • x) ↔ s ∉ p := by
  have hU := hι.essential_mono.isUniformModule_iff.mp (isUniformModule_quotient_prime p)
  have : Module.Injective R E := hι.injective_target
  refine ⟨fun hbij hsp ↦ ?_, fun hs ↦ ?_⟩
  · have h1 : ι (Submodule.Quotient.mk 1) ≠ 0 := fun h0 ↦ Ideal.IsPrime.ne_top'
      (Ideal.eq_top_of_isUnit_mem p ((Submodule.Quotient.mk_eq_zero p).mp
        (hι.essential_mono.injective (h0.trans (map_zero ι).symm))) isUnit_one)
    have hs0 : s • ι (Submodule.Quotient.mk 1) = 0 := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero p).mpr hsp, map_zero]
    exact h1 (hbij.1 (hs0.trans (smul_zero s).symm))
  · let φ : Module.End R E := DistribSMul.toLinearMap R E s
    have hcomp_inj : Function.Injective (φ ∘ₗ ι) := fun a b hab ↦ by
      have hsub : s • (a - b) = 0 := hι.essential_mono.injective
        (by rw [map_smul, map_sub, map_zero, smul_sub]; exact sub_eq_zero.mpr hab)
      obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective p (a - b)
      rw [← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsub
      exact sub_eq_zero.mp (hr ▸ (Submodule.Quotient.mk_eq_zero p).mpr
        ((Ideal.IsPrime.mem_or_mem inferInstance hsub).resolve_left hs))
    exact bijective_end_of_injective_of_uniform_injective hU
      (hι.essential_mono.injective_of_comp_injective hcomp_inj)

/-- Over any commutative ring `R`, an injective hull `E` of `R ⧸ p` (`p` prime) has a local
endomorphism ring. -/
theorem isLocalRing_end_of_isInjectiveHull_quotient_prime
    {p : Ideal R} [p.IsPrime] {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ p) →ₗ[R] E} (hι : IsInjectiveHull ι) :
    IsLocalRing (Module.End R E) :=
  have : Module.Injective R E := hι.injective_target
  isLocalRing_end_of_uniform_injective
    (hι.essential_mono.isUniformModule_iff.mp (isUniformModule_quotient_prime p))

/-- Over any commutative ring `R`, an injective hull `E` of `R ⧸ p` (`p` prime) is
indecomposable. -/
theorem isIndecomposable_of_isInjectiveHull_quotient_prime
    {p : Ideal R} [p.IsPrime] {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ p) →ₗ[R] E} (hι : IsInjectiveHull ι) :
    Nontrivial E ∧ ∀ A B : Submodule R E, IsCompl A B → A = ⊥ ∨ B = ⊥ :=
  (hι.essential_mono.isUniformModule_iff.mp (isUniformModule_quotient_prime p)).isIndecomposable

/-- **Matlis's structure lemma over commutative Noetherian rings**: for a prime ideal `p` and an
injective hull `ι : (R ⧸ p) →ₗ[R] E`, `E` is indecomposable and uniform, every element of `E` is
`p`-primary (`p.primaryComponent E = ⊤`), multiplication by `s` on `E` is bijective iff `s ∉ p`,
and `Module.End R E` is a local ring. -/
theorem matlisIndecomposable_endLocal_of_noetherian [IsNoetherianRing R]
    {p : Ideal R} [p.IsPrime] {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ p) →ₗ[R] E} (hι : IsInjectiveHull ι) :
    (Nontrivial E ∧ ∀ A B : Submodule R E, IsCompl A B → A = ⊥ ∨ B = ⊥) ∧
    IsUniformModule R E ∧
    p.primaryComponent E = ⊤ ∧
    (∀ s : R, Function.Bijective (fun x : E ↦ s • x) ↔ s ∉ p) ∧
    IsLocalRing (Module.End R E) :=
  ⟨isIndecomposable_of_isInjectiveHull_quotient_prime hι,
   hι.essential_mono.isUniformModule_iff.mp (isUniformModule_quotient_prime p),
   primaryComponent_eq_top_of_isInjectiveHull_quotient_prime hι,
   bijective_smul_iff_notMem_of_isInjectiveHull_quotient_prime hι,
   isLocalRing_end_of_isInjectiveHull_quotient_prime hι⟩

/-- **Matlis prime-hull isomorphism classification**: over any commutative ring `R`, injective
hulls of `R ⧸ p` and `R ⧸ q` (for prime ideals `p, q`) are `R`-linearly isomorphic iff `p = q`. -/
theorem matlis_quotientPrime_hull_iso_iff [Small.{v} R] [Small.{w} R]
    {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    {E₁ : Type v} [AddCommGroup E₁] [Module R E₁] {ι₁ : (R ⧸ p) →ₗ[R] E₁}
    {E₂ : Type w} [AddCommGroup E₂] [Module R E₂] {ι₂ : (R ⧸ q) →ₗ[R] E₂}
    (h₁ : IsInjectiveHull ι₁) (h₂ : IsInjectiveHull ι₂) :
    Nonempty (E₁ ≃ₗ[R] E₂) ↔ p = q := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ by subst h; obtain ⟨e, _⟩ := h₁.exists_linearEquiv h₂; exact ⟨e⟩⟩
  ext s
  have hbij_iff :
      Function.Bijective (fun x : E₁ ↦ s • x) ↔ Function.Bijective (fun y : E₂ ↦ s • y) := by
    have h1 : (fun y : E₂ ↦ s • y) = e ∘ (fun x : E₁ ↦ s • x) ∘ e.symm := by ext y; simp
    have h2 : (fun x : E₁ ↦ s • x) = e.symm ∘ (fun y : E₂ ↦ s • y) ∘ e := by ext x; simp
    exact ⟨fun h ↦ h1 ▸ e.bijective.comp (h.comp e.symm.bijective),
      fun h ↦ h2 ▸ e.symm.bijective.comp (h.comp e.bijective)⟩
  have hp := bijective_smul_iff_notMem_of_isInjectiveHull_quotient_prime h₁ s
  have hq := bijective_smul_iff_notMem_of_isInjectiveHull_quotient_prime h₂ s
  tauto

private theorem isUniformModule_of_indecomposable_injective {E : Type v}
    [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hind : Nontrivial E ∧ ∀ A B : Submodule R E, IsCompl A B → A = ⊥ ∨ B = ⊥) :
    IsUniformModule R E := ⟨hind.1, fun A B hA hB hbot ↦ by
  obtain ⟨P, hle, hP_env⟩ :=
    LinearMap.exists_isInjectiveEnvelope_submodule A.subtype (Submodule.subtype_injective A)
  obtain ⟨r, hr⟩ :=
    hP_env.moduleInjective.out P.subtype (Submodule.subtype_injective P) LinearMap.id
  simp only [LinearMap.id_apply] at hr
  have hcompl : IsCompl P (LinearMap.ker r) := LinearMap.isCompl_of_proj hr
  have hP_ne : P ≠ ⊥ := fun hP0 ↦ hA (eq_bot_iff.mpr <| by
    rw [← Submodule.range_subtype A]; exact hle.trans hP0.le)
  have hP_top : P = ⊤ := by
    simpa [(hind.2 P (LinearMap.ker r) hcompl).resolve_left hP_ne] using hcompl.sup_eq_top
  obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
  obtain ⟨s, ⟨a, ha⟩, hsne⟩ :=
    (TauCeti.isEssential_iff_forall_exists_smul.mp hP_env.isEssential_range)
      ⟨b, hP_top ▸ Submodule.mem_top⟩ (fun h ↦ hb0 (congrArg Subtype.val h))
  have ha_eq : (a : E) = s • b := congrArg Subtype.val ha
  have hsb_inf : s • b ∈ A ⊓ B := ⟨ha_eq ▸ a.2, B.smul_mem s hbB⟩
  rw [hbot, Submodule.mem_bot] at hsb_inf; exact hsne (Subtype.ext hsb_inf)⟩

private theorem exists_isInjectiveHull_quotient_prime_of_uniform_injective [IsNoetherianRing R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hU : IsUniformModule R E) :
    ∃ p : Ideal R, p.IsPrime ∧ ∃ ι : (R ⧸ p) →ₗ[R] E, IsInjectiveHull ι := by
  have : Nontrivial E := hU.nontrivial
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R E
  obtain ⟨hp_prime, ι, hι_inj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p E).mp hp
  have hrange_ne : LinearMap.range ι ≠ ⊥ := fun hbot ↦ by
    have h1 : (Submodule.Quotient.mk 1 : R ⧸ p) ≠ 0 := fun h0 ↦ hp_prime.ne_top
      (Ideal.eq_top_of_isUnit_mem p ((Submodule.Quotient.mk_eq_zero p).mp h0) isUnit_one)
    have hmem : ι (Submodule.Quotient.mk 1) ∈ LinearMap.range ι := ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact h1 (hι_inj (hmem.trans (map_zero ι).symm))
  exact ⟨p, hp_prime, ι, inferInstance, hι_inj, fun K hK ↦ hU.inf_ne_bot _ K hrange_ne hK⟩

/-- **Matlis classification of indecomposable injectives**: over a commutative Noetherian ring `R`,
an injective module `E` is indecomposable iff it is an injective hull of `R ⧸ p` for some prime
ideal `p`. -/
theorem matlis_indecomposable_classification_of_noetherian [IsNoetherianRing R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Injective R E] :
    (Nontrivial E ∧ ∀ A B : Submodule R E, IsCompl A B → A = ⊥ ∨ B = ⊥) ↔
      ∃ p : Ideal R, p.IsPrime ∧ ∃ ι : (R ⧸ p) →ₗ[R] E, IsInjectiveHull ι :=
  ⟨fun hind ↦ exists_isInjectiveHull_quotient_prime_of_uniform_injective
      (isUniformModule_of_indecomposable_injective hind),
   fun ⟨_, _, _, hι⟩ ↦ isIndecomposable_of_isInjectiveHull_quotient_prime hι⟩

private theorem sSupIndep_sUnion_of_chain {I : Type v} [AddCommGroup I] [Module R I]
    {c : Set (Set (Submodule R I))} (hc : IsChain (· ⊆ ·) c)
    (h : ∀ s ∈ c, sSupIndep s) : sSupIndep (⋃₀ c) := by
  classical
  intro P ⟨S₀, hS₀c, hPS₀⟩
  rw [Submodule.disjoint_def]
  intro x hxP hxSup
  have hmem : x ∈ ⨆ Q : {Q : Submodule R I // Q ∈ ⋃₀ c \ {P}}, Q.1 := by rwa [← sSup_eq_iSup']
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hmem
  obtain ⟨f, hf_mem, rfl⟩ := hmem
  choose g hg_c hg_mem using fun Q : {Q : Submodule R I // Q ∈ ⋃₀ c \ {P}} ↦ Q.2.1
  have hT : ∀ t : Finset {Q : Submodule R I // Q ∈ ⋃₀ c \ {P}},
      ∃ S ∈ c, S₀ ⊆ S ∧ ∀ Q ∈ t, g Q ⊆ S := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact ⟨S₀, hS₀c, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert a s _ ih =>
      obtain ⟨S, hSc, hS₀S, hsS⟩ := ih
      rcases hc.total hSc (hg_c a) with hle | hle
      · exact ⟨g a, hg_c a, hS₀S.trans hle, fun Q hQ ↦
          (Finset.mem_insert.mp hQ).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hsS Q h).trans hle⟩
      · exact ⟨S, hSc, hS₀S, fun Q hQ ↦
          (Finset.mem_insert.mp hQ).elim (fun h ↦ h ▸ hle) (hsS Q)⟩
  obtain ⟨S, hSc, hS₀S, hQ_sub⟩ := hT f.support
  have hsum_mem : (f.sum fun _ xi ↦ xi) ∈ sSup (S \ {P}) := by
    rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun Q hQ ↦ ?_
    have hQS : Q.1 ∈ S \ {P} := ⟨hQ_sub Q hQ (hg_mem Q), Q.2.2⟩
    exact le_sSup hQS (hf_mem Q)
  exact (Submodule.disjoint_def.mp (h S hSc (hS₀S hPS₀))) _ hxP hsum_mem

private theorem sSupIndep_insert_of_disjoint {I : Type v} [AddCommGroup I] [Module R I]
    {S : Set (Submodule R I)} {P : Submodule R I}
    (hS : sSupIndep S) (hPS : P ∉ S) (hdisj : Disjoint P (sSup S)) :
    sSupIndep (insert P S) := fun Q hQ ↦ by
  rcases Set.mem_insert_iff.mp hQ with rfl | hQS
  · simpa [Set.insert_sdiff_self_of_notMem hPS] using hdisj
  · have hdiff : insert P S \ {Q} = insert P (S \ {Q}) := by
      ext X; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hX, hXQ⟩ ↦ hX.elim Or.inl fun hXS ↦ Or.inr ⟨hXS, hXQ⟩,
        fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, fun h' ↦ hPS (h ▸ h' ▸ hQS)⟩)
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    rw [hdiff, sSup_insert, Submodule.disjoint_def]
    intro x hxQ hxSup
    obtain ⟨p, hpP, y, hyS, rfl⟩ := Submodule.mem_sup.mp hxSup
    have hp_mem : p ∈ sSup S := by
      have : p = (p + y) - y := by abel
      rw [this]
      exact Submodule.sub_mem _ (le_sSup hQS hxQ)
        ((sSup_le_sSup (Set.sdiff_subset : S \ {Q} ⊆ S)) hyS)
    have hp0 : p = 0 := Submodule.disjoint_def.mp hdisj p hpP hp_mem
    subst hp0; rw [zero_add] at hxQ ⊢
    exact Submodule.disjoint_def.mp (hS hQS) y hxQ hyS

/-- **Matlis direct-sum decomposition**: over a commutative Noetherian ring `R`, every injective
module `I : Type v` (with `[Small.{v} R]`) decomposes as a direct sum of injective hulls of prime
quotients `R ⧸ pᵢ`. -/
theorem matlis_directSum_decomposition_of_noetherian [IsNoetherianRing R]
    (I : Type v) [AddCommGroup I] [Module R I] [Module.Injective R I] [Small.{v} R] :
    ∃ (ι : Type v) (p : ι → Ideal R) (_ : ∀ i, (p i).IsPrime)
      (E : ι → Type v) (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module R (E i))
      (f : ∀ i, (R ⧸ p i) →ₗ[R] E i),
      (∀ i, IsInjectiveHull (f i)) ∧ Nonempty ((⨁ i, E i) ≃ₗ[R] I) := by
  classical
  let fam : Set (Set (Submodule R I)) :=
    {S | sSupIndep S ∧ ∀ P ∈ S, Module.Injective R P ∧ IsUniformModule R P}
  obtain ⟨S, hmax⟩ := zorn_subset fam fun c hcF hc ↦
    ⟨⋃₀ c, ⟨sSupIndep_sUnion_of_chain hc fun s hs ↦ (hcF hs).1,
      fun P ⟨s, hs, hPs⟩ ↦ (hcF hs).2 P hPs⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  have hS_indep : iSupIndep (Subtype.val : S → Submodule R I) := (sSupIndep_iff S).mp hmax.prop.1
  let M : Submodule R I := ⨆ P : S, P.1
  have hM_eq_sSup : M = sSup S := iSup_subtype.trans sSup_eq_iSup.symm
  let A : S → Submodule R M := fun P ↦ P.1.comap M.subtype
  have hA_indep : iSupIndep A := fun P ↦ Submodule.disjoint_def.mpr fun x hxP hxSup ↦ by
    have hle : (⨆ Q : {Q : S // Q ≠ P}, A Q.1).map M.subtype ≤ ⨆ Q : {Q : S // Q ≠ P}, Q.1.1 := by
      rw [Submodule.map_iSup]; exact iSup_mono fun Q ↦ Submodule.map_comap_le M.subtype Q.1.1
    exact Subtype.ext (Submodule.disjoint_def.mp (hS_indep P) x.1 hxP
      (by simpa [iSup_subtype'] using hle ⟨x, by simpa [iSup_subtype'] using hxSup, rfl⟩))
  have hA_top : ⨆ P : S, A P = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have heq : ∀ P : S, (A P).map M.subtype = P.1 := fun P ↦ by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (le_iSup _ P)]
    obtain ⟨y, hy, hyx⟩ : x.1 ∈ (⨆ P : S, A P).map M.subtype := by
      rw [Submodule.map_iSup]; simp [heq]
    exact Subtype.ext hyx ▸ hy
  let eM : (⨁ P : S, A P) ≃ₗ[R] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap A)
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).mpr ⟨hA_indep, hA_top⟩)
  have hA_inj : ∀ P : S, Module.Injective R (A P) := fun P ↦ by
    let eP : A P ≃ₗ[R] P.1 := Submodule.comapSubtypeEquivOfLe (le_iSup (Subtype.val : S → _) P)
    exact Module.Injective.of_leftInverse (hmax.prop.2 P.1 P.2).1 eP.toLinearMap
      eP.symm.toLinearMap eP.symm_apply_apply
  have hInjM : Module.Injective R M :=
    Module.Injective.of_leftInverse (injective_directSum_of_noetherian (fun P ↦ A P) hA_inj)
      eM.symm.toLinearMap eM.toLinearMap eM.apply_symm_apply
  obtain ⟨r, hr⟩ := hInjM.out M.subtype (Submodule.subtype_injective M) LinearMap.id
  simp only [LinearMap.id_apply] at hr
  let K : Submodule R I := LinearMap.ker r
  have hMK : IsCompl M K := LinearMap.isCompl_of_proj hr
  have hM_top : M = ⊤ := by_contra fun hMne ↦ by
    have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr
      (fun hK0 ↦ hMne (by simpa [hK0] using hMK.sup_eq_top))
    let retK : I →ₗ[R] K := (LinearMap.id - M.subtype ∘ₗ r).codRestrict K fun x ↦ by
      rw [LinearMap.mem_ker]; change r (x - M.subtype (r x)) = 0; rw [map_sub, hr, sub_self]
    have : Module.Injective R K :=
      Module.Injective.of_leftInverse inferInstance K.subtype retK fun k ↦ by
        ext; have hk0 : r k.1 = 0 := k.2; simp [retK, hk0]
    obtain ⟨p, hpAssoc⟩ := associatedPrimes.nonempty R K
    obtain ⟨hp, j, hj_inj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p K).mp hpAssoc
    obtain ⟨P₀, _, hP₀_env⟩ := j.exists_isInjectiveEnvelope_submodule hj_inj
    let P : Submodule R I := P₀.map K.subtype
    let eP : P₀ ≃ₗ[R] P :=
      Submodule.equivMapOfInjective K.subtype (Submodule.subtype_injective K) P₀
    have hInj_new : Module.Injective R P :=
      Module.Injective.of_leftInverse hP₀_env.moduleInjective eP.symm.toLinearMap eP.toLinearMap
        eP.apply_symm_apply
    have : p.IsPrime := hp
    have hUni_new : IsUniformModule R P :=
      ((isInjectiveHull_iff_tauCeti.mpr hP₀_env).essential_mono.isUniformModule_iff.mp
        (isUniformModule_quotient_prime p)).of_linearEquiv eP
    have hPM_disj : Disjoint P M := hMK.symm.disjoint.mono_left (Submodule.map_subtype_le K P₀)
    have hPS : P ∉ S := fun hmem ↦ (Submodule.nontrivial_iff_ne_bot.mp hUni_new.nontrivial)
      (hPM_disj.eq_bot_of_le (le_iSup (Subtype.val : S → Submodule R I) ⟨P, hmem⟩))
    have hins : insert P S ∈ fam :=
      ⟨sSupIndep_insert_of_disjoint hmax.prop.1 hPS (hM_eq_sSup ▸ hPM_disj), fun Q hQ ↦
        (Set.mem_insert_iff.mp hQ).elim (fun hQP ↦ hQP ▸ ⟨hInj_new, hUni_new⟩) (hmax.prop.2 Q)⟩
    exact hPS (hmax.eq_of_subset hins (Set.subset_insert P S) ▸ Set.mem_insert P S)
  choose p hp f hf using fun P : S ↦
    have : Module.Injective R P.1 := (hmax.prop.2 P.1 P.2).1
    exists_isInjectiveHull_quotient_prime_of_uniform_injective (hmax.prop.2 P.1 P.2).2
  exact ⟨S, p, hp, fun P ↦ (P.1 : Type v), inferInstance, inferInstance, f, hf,
    ⟨LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hS_indep, hM_top⟩)⟩⟩

end CommutativeNoetherian

end MatlisStructure

/-! ### Section 6: Positive Non-Vacuity and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `Algebra.linearMap ℤ ℚ : ℤ →ₗ[ℤ] ℚ` is an injective hull, `ℚ` is a divisible
`ℤ`-module, and `Module.End ℤ ℚ` is a local ring. -/
theorem injective_int_rat_hull :
    IsInjectiveHull (Algebra.linearMap ℤ ℚ) ∧
    IsModuleDivisible ℤ ℚ ∧
    IsLocalRing (Module.End ℤ ℚ) := by
  have hdiv : IsModuleDivisible ℤ ℚ := isModuleDivisible_of_divisionRing
  have hinj : Module.Injective ℤ ℚ := (injective_iff_divisible_of_pid (R := ℤ) (Q := ℚ)).mpr hdiv
  have hess : IsEssentialMono (Algebra.linearMap ℤ ℚ) := by
    rw [isEssentialMono_iff_forall_exists_smul]
    refine ⟨FaithfulSMul.algebraMap_injective ℤ ℚ, fun q hq0 ↦ ⟨(q.den : ℤ), ⟨q.num, ?_⟩, ?_⟩⟩
    · change (q.num : ℚ) = (q.den : ℤ) • q
      rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]; exact (Rat.mul_den_eq_num q).symm
    · rw [zsmul_eq_mul]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr q.den_nz)) hq0
  have : (⊥ : Ideal ℤ).IsPrime := Ideal.isPrime_bot
  have hU_Q : IsUniformModule ℤ ℚ := hess.isUniformModule_iff.mp <|
    (isUniformModule_quotient_prime (⊥ : Ideal ℤ)).of_linearEquiv
      (Submodule.quotEquivOfEqBot (⊥ : Ideal ℤ) rfl)
  exact ⟨⟨hinj, hess⟩, hdiv, isLocalRing_end_of_uniform_injective hU_Q⟩

/-- Negative sharpness witness for `IsEssentialMono`: `LinearMap.inl ℤ ℤ ℤ` is injective but not an
essential monomorphism. -/
theorem not_isEssentialMono_inl_int_prod :
    Function.Injective (LinearMap.inl ℤ ℤ ℤ) ∧ ¬ IsEssentialMono (LinearMap.inl ℤ ℤ ℤ) := by
  refine ⟨LinearMap.inl_injective, fun hess ↦ ?_⟩
  let K : Submodule ℤ (ℤ × ℤ) := LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
  have hK : K ≠ ⊥ := fun hbot ↦ by
    have hmem : ((0, 1) : ℤ × ℤ) ∈ K := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.snd hmem)
  have hinf : LinearMap.range (LinearMap.inl ℤ ℤ ℤ) ⊓ K = ⊥ := eq_bot_iff.mpr fun ⟨a, b⟩
    ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
      rw [Submodule.mem_bot]; exact Prod.ext (Prod.mk.inj hy).1.symm (Prod.mk.inj hx).2.symm
  exact hess.essential_range K hK hinf

/-- Negative sharpness witness for injectivity over `ℤ`: neither `ℤ` nor `ZMod 2` is injective. -/
theorem not_injective_int_self_and_zmod :
    ¬ Module.Injective ℤ ℤ ∧ ¬ Module.Injective ℤ (ZMod 2) := by
  refine ⟨fun hinj ↦ ?_, fun hinj ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (injective_iff_divisible_of_pid (R := ℤ) (Q := ℤ)).mp hinj 2 (by norm_num) 1
    dsimp only at hk; rw [smul_eq_mul] at hk; omega
  · obtain ⟨x, hx⟩ :=
      (injective_iff_divisible_of_pid (R := ℤ) (Q := ZMod 2)).mp hinj 2 (by norm_num) (1 : ZMod 2)
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hzero : (2 : ℤ) • x = (0 : ZMod 2) := by
      rw [zsmul_eq_mul]; change (2 : ZMod 2) * x = 0; rw [h2, zero_mul]
    exact zero_ne_one (hzero.symm.trans hx)

private abbrev QModZ : Type := ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)

private abbrev PruferTwo : Type := (Ideal.span {(2 : ℤ)}).primaryComponent QModZ

private lemma two_pow_smul_mk_div_pow (n : ℕ) :
    ((2 : ℤ) ^ n) • (Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n) : QModZ) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨1, by simp [zsmul_eq_mul]⟩

private noncomputable def pruferGen (n : ℕ) : PruferTwo :=
  ⟨Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n), by
    rw [Ideal.primaryComponent_mem]
    refine ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr fun r ↦ ?_⟩
    have hr2 : r.1 ∈ Ideal.span {((2 : ℤ) ^ n)} := by rw [← Ideal.span_singleton_pow]; exact r.2
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hr2
    change r.1 • (Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n) : QModZ) = 0
    rw [hk, mul_comm, mul_smul, two_pow_smul_mk_div_pow, smul_zero]⟩

private lemma two_smul_pruferGen_succ (n : ℕ) : (2 : ℤ) • pruferGen (n + 1) = pruferGen n := by
  ext
  change (2 : ℤ) • (Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) : QModZ) =
    Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ n)
  rw [← Submodule.Quotient.mk_smul]; congr 1; rw [zsmul_eq_mul, pow_succ']; push_cast; ring

private lemma pow_smul_pruferGen_add (n k : ℕ) :
    ((2 : ℤ) ^ k) • pruferGen (n + k) = pruferGen n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ← add_assoc, two_smul_pruferGen_succ, ih]

private lemma pruferGen_one_ne_zero : pruferGen 1 ≠ 0 := fun h ↦ by
  obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (by simpa [pruferGen] using congrArg Subtype.val h :
      (Submodule.Quotient.mk ((1 : ℚ) / 2) : QModZ) = 0)
  have hk' : (2 : ℚ) * (k : ℚ) = 1 := by linarith [show (k : ℚ) = 1 / 2 by simpa using hk]
  have hk_int : 2 * k = 1 := by exact_mod_cast hk'
  omega

private lemma exists_isInjectiveHull_pruferTwo :
    ∃ f : (ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] PruferTwo, IsInjectiveHull f := by
  classical
  let g : ℤ →ₗ[ℤ] PruferTwo := LinearMap.toSpanSingleton ℤ _ (pruferGen 1)
  have hker : LinearMap.ker g = Ideal.span {(2 : ℤ)} := by
    ext k
    simp only [LinearMap.mem_ker, g, LinearMap.toSpanSingleton_apply, Ideal.mem_span_singleton]
    refine ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · have hk0 : (Submodule.Quotient.mk ((k : ℚ) * ((1 : ℚ) / 2)) : QModZ) = 0 := by
        simpa [pruferGen, ← Submodule.Quotient.mk_smul, zsmul_eq_mul] using congrArg Subtype.val hk
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hk0
      have hm' : (k : ℚ) = 2 * (m : ℚ) := by
        linarith [show (m : ℚ) = (k : ℚ) * (1 / 2) by simpa using hm]
      exact ⟨m, by exact_mod_cast hm'⟩
    · subst hm; rw [mul_comm, mul_smul, two_smul_pruferGen_succ 0,
        show pruferGen 0 = 0 from Subtype.ext (by simp [pruferGen]), smul_zero]
  let f := (Ideal.span {(2 : ℤ)}).liftQ g hker.ge
  have hf_inj := LinearMap.ker_eq_bot.mp ((Ideal.span {(2 : ℤ)}).ker_liftQ_eq_bot' g hker.symm)
  have : Module.Injective ℤ QModZ := Submodule.injective_quotient_of_divisionRing _
  refine ⟨f, Ideal.injective_primaryComponent _,
    isEssentialMono_iff_forall_exists_smul.mpr ⟨hf_inj, fun x hx0 ↦ ?_⟩⟩
  have hex : ∃ n : ℕ, ((2 : ℤ) ^ n) • x = 0 := by
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem (M := QModZ) (I :=
      Ideal.span {(2 : ℤ)}) x.1).mp x.2
    have hmem : ((2 : ℤ) ^ n) ∈ (Ideal.span {(2 : ℤ)} ^ n : Ideal ℤ) := by
      rw [Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _)
    exact ⟨n, Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).mp hn ⟨(2 : ℤ) ^ n, hmem⟩)⟩
  have hn_spec := Nat.find_spec hex
  rcases hfind : Nat.find hex with _ | m
  · rw [hfind, pow_zero, one_smul] at hn_spec; exact False.elim (hx0 hn_spec)
  · rw [hfind] at hn_spec
    have hgen : ∃ k : ℤ, x = k • pruferGen (m + 1) := by
      obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ x.1
      have hqn : ((2 : ℤ) ^ (m + 1)) • (Submodule.Quotient.mk q : QModZ) = 0 :=
        hq ▸ congrArg Subtype.val hn_spec
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hqn
      obtain ⟨k, hk⟩ := hqn
      have hq_eq : q = (k : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (m + 1)) := by
        have h2 : ((2 : ℚ) ^ (m + 1)) ≠ 0 := by positivity
        have hk' : (k : ℚ) = ((2 : ℚ) ^ (m + 1)) * q := by simpa [zsmul_eq_mul] using hk
        field_simp [h2] at hk' ⊢; linarith
      refine ⟨k, Subtype.ext ?_⟩
      change x.1 = k • Submodule.Quotient.mk ((1 : ℚ) / (2 : ℚ) ^ (m + 1))
      rw [← hq, ← Submodule.Quotient.mk_smul, hq_eq, zsmul_eq_mul]
    obtain ⟨k, rfl⟩ := hgen
    have hm_not : ((2 : ℤ) ^ m) • (k • pruferGen (m + 1)) ≠ 0 :=
      Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self m)
    have h2pow : ((2 : ℤ) ^ (m + 1)) • pruferGen (m + 1) = 0 :=
      Subtype.ext (two_pow_smul_mk_div_pow (m + 1))
    have hk_odd : ¬ (2 : ℤ) ∣ k := fun ⟨l, hl⟩ ↦ hm_not <| by
      subst hl
      calc ((2 : ℤ) ^ m) • ((2 * l) • pruferGen (m + 1))
        _ = l • (((2 : ℤ) ^ (m + 1)) • pruferGen (m + 1)) := by
            rw [smul_smul, smul_smul, pow_succ]; congr 1; ring
        _ = 0 := by rw [h2pow, smul_zero]
    have hcop2 : IsCoprime k (2 : ℤ) := ⟨1, -(k / 2), by omega⟩
    obtain ⟨u, v, huv⟩ := hcop2.pow_right (n := m + 1)
    have hu : u • (k • pruferGen (m + 1)) = pruferGen (m + 1) := by
      calc u • (k • pruferGen (m + 1))
        _ = (u * k) • pruferGen (m + 1) + v • (((2 : ℤ) ^ (m + 1)) • pruferGen (m + 1)) := by
            rw [h2pow, smul_zero, add_zero, mul_smul]
        _ = (u * k + v * (2 : ℤ) ^ (m + 1)) • pruferGen (m + 1) := by rw [← mul_smul, ← add_smul]
        _ = pruferGen (m + 1) := by rw [huv, one_smul]
    have hsmul1 : ((2 : ℤ) ^ m * u) • (k • pruferGen (m + 1)) = pruferGen 1 := by
      rw [mul_smul, hu, show m + 1 = 1 + m by omega, pow_smul_pruferGen_add 1 m]
    refine ⟨(2 : ℤ) ^ m * u, ⟨Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1, ?_⟩,
      hsmul1 ▸ pruferGen_one_ne_zero⟩
    rw [hsmul1]
    change (Ideal.span {(2 : ℤ)}).liftQ g hker.ge (Submodule.Quotient.mk 1) = pruferGen 1
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- Positive Matlis witness: the Prüfer `2`-group is an injective hull of `ℤ ⧸ Ideal.span {2}`,
is wholly `(2)`-primary, and has a local endomorphism ring. -/
theorem injectiveHull_pruferTwo_matlis_witness :
    ∃ f : (ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ]
        (Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)),
      IsInjectiveHull f ∧
      (Ideal.span {(2 : ℤ)}).primaryComponent
          ((Ideal.span {(2 : ℤ)}).primaryComponent
            (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) = ⊤ ∧
      IsLocalRing
        (Module.End ℤ
          ((Ideal.span {(2 : ℤ)}).primaryComponent
            (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)))) := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
  obtain ⟨f, hf⟩ := exists_isInjectiveHull_pruferTwo
  have hmat := matlisIndecomposable_endLocal_of_noetherian hf
  exact ⟨f, hf, hmat.2.2.1, hmat.2.2.2.2⟩

/-- Sharpness witness for non-uniqueness of injective hull isomorphisms: on the Prüfer `2`-group
as an injective hull of `ℤ ⧸ Ideal.span {2}`, multiplication by `3` defines a nontrivial
`ℤ`-linear automorphism fixing `f` pointwise while moving `4`-torsion. -/
theorem injectiveHull_nonUnique_automorphism_witness :
    ∃ (f : (ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ]
        (Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)))
      (e : (Ideal.span {(2 : ℤ)}).primaryComponent
          (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)) ≃ₗ[ℤ]
        (Ideal.span {(2 : ℤ)}).primaryComponent (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))),
      IsInjectiveHull f ∧
      (e : _ →ₗ[ℤ] _) ∘ₗ f = f ∧
      e ≠ LinearEquiv.refl ℤ _ := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime Int.prime_two
  obtain ⟨f, hf⟩ := exists_isInjectiveHull_pruferTwo
  have h3_not_mem : (3 : ℤ) ∉ Ideal.span {(2 : ℤ)} := by rw [Ideal.mem_span_singleton]; omega
  let e : PruferTwo ≃ₗ[ℤ] PruferTwo := LinearEquiv.ofBijective
    (DistribSMul.toLinearMap ℤ PruferTwo (3 : ℤ))
    ((bijective_smul_iff_notMem_of_isInjectiveHull_quotient_prime hf 3).mpr h3_not_mem)
  have hfix : (e : PruferTwo →ₗ[ℤ] PruferTwo) ∘ₗ f = f := LinearMap.ext fun z ↦ by
    change (3 : ℤ) • f z = f z
    have h2z : (2 : ℤ) • z = 0 := by
      induction z using Submodule.Quotient.induction_on with
      | _ r =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        exact ⟨r, by simp⟩
    have h2fz : (2 : ℤ) • f z = 0 := by rw [← map_smul, h2z, map_zero]
    calc (3 : ℤ) • f z = (2 : ℤ) • f z + (1 : ℤ) • f z := by rw [← add_smul]; norm_num
      _ = f z := by rw [h2fz, zero_add, one_smul]
  have hne : e ≠ LinearEquiv.refl ℤ PruferTwo := fun heq ↦ by
    have h3x : (3 : ℤ) • pruferGen 2 = pruferGen 2 := DFunLike.congr_fun heq (pruferGen 2)
    have h2x : (2 : ℤ) • pruferGen 2 = 0 := by
      calc (2 : ℤ) • pruferGen 2 = (3 - 1 : ℤ) • pruferGen 2 := by norm_num
        _ = (3 : ℤ) • pruferGen 2 - (1 : ℤ) • pruferGen 2 := sub_smul _ _ _
        _ = 0 := by rw [h3x, one_smul, sub_self]
    rw [two_smul_pruferGen_succ 1] at h2x; exact pruferGen_one_ne_zero h2x
  exact ⟨f, e, hf, hfix, hne⟩

/-- Negative sharpness witness for the Bass–Papp theorem: `MvPolynomial ℕ ℚ` is not Noetherian,
and admits a countable family of injective modules whose direct sum is not injective. -/
theorem nonNoetherian_directSumInjective_counterexample :
    ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) ∧
    ∃ (E : ℕ → Type) (_ : ∀ n, AddCommGroup (E n)) (_ : ∀ n, Module (MvPolynomial ℕ ℚ) (E n)),
      (∀ n, Module.Injective (MvPolynomial ℕ ℚ) (E n)) ∧
      ¬ Module.Injective (MvPolynomial ℕ ℚ) (⨁ n, E n) := by
  have hnot_noeth : ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) := fun hN ↦ by
    let chain : ℕ →o Ideal (MvPolynomial ℕ ℚ) :=
      { toFun := fun n ↦ Ideal.span (MvPolynomial.X '' {k : ℕ | k < n})
        monotone' := fun a b hab ↦
          Ideal.span_mono <| Set.image_mono fun k hk ↦ lt_of_lt_of_le hk hab }
    rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian] at hN
    obtain ⟨n, hn⟩ := hN chain
    have hmem : MvPolynomial.X n ∈ chain n :=
      (hn (n + 1) (Nat.le_succ n)).symm ▸ Ideal.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
    obtain ⟨k, hkn, hk_ne⟩ := (MvPolynomial.mem_ideal_span_X_image.mp hmem) (Finsupp.single n 1)
      (by simp [MvPolynomial.X])
    exact hk_ne (Finsupp.single_eq_of_ne (Nat.ne_of_lt hkn))
  refine ⟨hnot_noeth, ?_⟩
  have hnot_all : ¬ ∀ (E : ℕ → Type) [∀ n, AddCommGroup (E n)]
      [∀ n, Module (MvPolynomial ℕ ℚ) (E n)],
      (∀ n, Module.Injective (MvPolynomial ℕ ℚ) (E n)) →
      Module.Injective (MvPolynomial ℕ ℚ) (⨁ n, E n) :=
    fun hall ↦ hnot_noeth ((bassPapp_nat_directSumInjective_iff_noetherian _).mpr hall)
  push Not at hnot_all; exact hnot_all

end Witnesses

end RingTheory.InjectiveSpecSmith
