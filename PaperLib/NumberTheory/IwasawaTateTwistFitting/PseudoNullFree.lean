module

public import PaperLib.RingTheory.Iwasawa.ElementaryUniqueness
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.FittingIdeal.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Extension
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Maximal Pseudo-Null Submodules, Syzygy Freeness, and Fitting Exactness

Self-contained foundations for Iwasawa modules over commutative and regular local rings of Krull
dimension at most two (standard Lean axioms; built directly over `Mathlib` and `TauCeti` without
importing pre-`v4.36.0` `PaperLib.RingTheory` modules that do not compile on current toolchain):
1. `NumberTheory.IwasawaTateTwistFitting.pseudoNullSubmodule`,
  `NumberTheory.IwasawaTateTwistFitting.PseudoNullFree`, functoriality, permanence, associated
   primes, pseudo-isomorphism kernels, and local dimension-two finiteness (including
   $\mathcal{O}\llbracket X \rrbracket$).
2. Syzygy freeness and short/square finite free resolutions in regular local dimension $\le 2$.
3. Fitting ideal quotient base change, semilinear transport, right-exact supermultiplicativity,
   square-presentation multiplicativity, and finite product/direct-sum multiplicativity.
4. Separation witness over $\mathbb{Z}_p\llbracket X \rrbracket$.
-/

public section

noncomputable section

open IsLocalRing Ideal RingTheory.Sequence TauCeti.IsLocalRing TauCeti.Iwasawa PowerSeries
open scoped DirectSum PowerSeries TensorProduct

namespace NumberTheory.IwasawaTateTwistFitting

universe u v w

/-! ### 1. Maximal pseudo-null submodule and pseudo-null-free predicate -/

/-- The maximal pseudo-null submodule of an $A$-module $M$. -/
def pseudoNullSubmodule (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M] :
    Submodule A M :=
  sSup {N : Submodule A M | TauCeti.Iwasawa.IsPseudoNull A N}

/-- An $A$-module $M$ is pseudo-null-free if every pseudo-null $A$-submodule of $M$ vanishes. -/
class PseudoNullFree (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M] :
    Prop where
  /-- Every pseudo-null submodule of a pseudo-null-free module equals `⊥`. -/
  eq_bot_of_isPseudoNull (N : Submodule A M) : TauCeti.Iwasawa.IsPseudoNull A N → N = ⊥

section BasicCalculus

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Definitional expansion of `NumberTheory.IwasawaTateTwistFitting.pseudoNullSubmodule`. -/
theorem pseudoNullSubmodule_def :
    pseudoNullSubmodule A M = sSup {P : Submodule A M | TauCeti.Iwasawa.IsPseudoNull A P} := by
  rw [pseudoNullSubmodule]

/-- Every pseudo-null submodule of $M$ is contained in `pseudoNullSubmodule A M`. -/
theorem le_pseudoNullSubmodule_of_isPseudoNull {P : Submodule A M}
    (hP : TauCeti.Iwasawa.IsPseudoNull A P) : P ≤ pseudoNullSubmodule A M := le_sSup hP

/-- The maximal pseudo-null submodule of a subsingleton module is `⊥`. -/
@[grind =]
theorem pseudoNullSubmodule_of_subsingleton [Subsingleton M] : pseudoNullSubmodule A M = ⊥ :=
  Subsingleton.elim _ _

/-- Characterization of `PseudoNullFree A M` via vanishing of all pseudo-null submodules. -/
@[grind =]
theorem pseudoNullFree_iff :
    PseudoNullFree A M ↔ ∀ P : Submodule A M, TauCeti.Iwasawa.IsPseudoNull A P → P = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_isPseudoNull, fun h ↦ ⟨h⟩⟩

/-- `pseudoNullSubmodule A M = ⊥` if and only if $M$ is pseudo-null-free over $A$. -/
@[simp, grind =]
theorem pseudoNullSubmodule_eq_bot_iff : pseudoNullSubmodule A M = ⊥ ↔ PseudoNullFree A M := by
  rw [pseudoNullSubmodule_def, sSup_eq_bot, pseudoNullFree_iff]; rfl

/-- For a pseudo-null-free $A$-module $M$, `pseudoNullSubmodule A M = ⊥`. -/
@[simp]
theorem pseudoNullSubmodule_eq_bot [PseudoNullFree A M] : pseudoNullSubmodule A M = ⊥ :=
  pseudoNullSubmodule_eq_bot_iff.mpr ‹_›

/-- Every subsingleton $A$-module is pseudo-null-free. -/
instance instPseudoNullFreeOfSubsingleton [Subsingleton M] : PseudoNullFree A M :=
  ⟨fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A module that is simultaneously pseudo-null and pseudo-null-free is a subsingleton. -/
theorem subsingleton_of_isPseudoNull_of_pseudoNullFree (hM : TauCeti.Iwasawa.IsPseudoNull A M)
    [PseudoNullFree A M] : Subsingleton M := by
  have hbot : (⊤ : Submodule A M) = ⊥ := PseudoNullFree.eq_bot_of_isPseudoNull ⊤
    (hM.of_surjective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.surjective)
  have h0 (z : M) : z ∈ (⊥ : Submodule A M) := hbot ▸ Submodule.mem_top
  simp_rw [Submodule.mem_bot] at h0; exact ⟨fun x y ↦ by rw [h0 x, h0 y]⟩

private lemma isPseudoNull_map (P : Submodule A M)
    (hP : TauCeti.Iwasawa.IsPseudoNull A P) (f : M →ₗ[A] N) :
    TauCeti.Iwasawa.IsPseudoNull A (P.map f) :=
  hP.of_surjective ((f.domRestrict P).codRestrict (P.map f) fun x ↦ Submodule.mem_map_of_mem x.2)
    fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private lemma submodule_map_eq_bot_iff {P : Submodule A M} {f : M →ₗ[A] N}
    (hf : Function.Injective f) : P.map f = ⊥ ↔ P = ⊥ :=
  ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ hf <| by
      rw [map_zero, ← Submodule.mem_bot (R := A), ← h]; exact Submodule.mem_map_of_mem hx,
    fun h ↦ by simp [h]⟩

/-- Every $A$-linear map carries `pseudoNullSubmodule A M` into `pseudoNullSubmodule A N`. -/
theorem map_pseudoNullSubmodule_le (f : M →ₗ[A] N) :
    (pseudoNullSubmodule A M).map f ≤ pseudoNullSubmodule A N := by
  rw [pseudoNullSubmodule_def, Submodule.map_le_iff_le_comap, sSup_le_iff]
  intro P hP; rw [← Submodule.map_le_iff_le_comap]
  exact le_pseudoNullSubmodule_of_isPseudoNull (isPseudoNull_map P hP f)

/-- Every $A$-linear equivalence maps `pseudoNullSubmodule A M` onto `pseudoNullSubmodule A N`. -/
@[simp]
theorem map_pseudoNullSubmodule_linearEquiv (e : M ≃ₗ[A] N) :
    (pseudoNullSubmodule A M).map (e : M →ₗ[A] N) = pseudoNullSubmodule A N := by
  refine le_antisymm (map_pseudoNullSubmodule_le (e : M →ₗ[A] N)) ?_
  calc pseudoNullSubmodule A N
      = ((pseudoNullSubmodule A N).map (e.symm : N →ₗ[A] M)).map (e : M →ₗ[A] N) := by ext; simp
    _ ≤ (pseudoNullSubmodule A M).map (e : M →ₗ[A] N) :=
        Submodule.map_mono (map_pseudoNullSubmodule_le (e.symm : N →ₗ[A] M))

/-- Pseudo-null-freeness is invariant under $A$-linear equivalences. -/
theorem pseudoNullFree_iff_of_linearEquiv (e : M ≃ₗ[A] N) :
    PseudoNullFree A M ↔ PseudoNullFree A N := by
  rw [← pseudoNullSubmodule_eq_bot_iff, ← pseudoNullSubmodule_eq_bot_iff (M := N),
    ← map_pseudoNullSubmodule_linearEquiv e, submodule_map_eq_bot_iff e.injective]

/-- The maximal pseudo-null submodule of a binary product is the product of the factors. -/
@[simp, grind =]
theorem pseudoNullSubmodule_prod :
    pseudoNullSubmodule A (M × N) = (pseudoNullSubmodule A M).prod (pseudoNullSubmodule A N) := by
  refine le_antisymm (fun z hz ↦ ?_) (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_)
  · rw [Submodule.mem_prod]
    exact ⟨map_pseudoNullSubmodule_le (LinearMap.fst A M N) (Submodule.mem_map_of_mem hz),
      map_pseudoNullSubmodule_le (LinearMap.snd A M N) (Submodule.mem_map_of_mem hz)⟩
  · rw [show (x, y) = LinearMap.inl A M N x + LinearMap.inr A M N y by simp]
    exact add_mem (map_pseudoNullSubmodule_le (LinearMap.inl A M N) (Submodule.mem_map_of_mem hx))
      (map_pseudoNullSubmodule_le (LinearMap.inr A M N) (Submodule.mem_map_of_mem hy))

/-- The supremum of two pseudo-null submodules of $M$ is pseudo-null over $A$. -/
theorem isPseudoNull_sup {P Q : Submodule A M} (hP : TauCeti.Iwasawa.IsPseudoNull A P)
    (hQ : TauCeti.Iwasawa.IsPseudoNull A Q) : TauCeti.Iwasawa.IsPseudoNull A ↥(P ⊔ Q) := by
  let φ : P × Q →ₗ[A] ↥(P ⊔ Q) :=
    (P.subtype.coprod Q.subtype).codRestrict (P ⊔ Q) fun z ↦ Submodule.add_mem_sup z.1.2 z.2.2
  refine (hP.prod hQ).of_surjective φ fun ⟨z, hz⟩ ↦ ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz; exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩

private lemma isPseudoNull_span_finset (s : Finset M)
    (hs : ∀ x ∈ s, TauCeti.Iwasawa.IsPseudoNull A (Submodule.span A {x})) :
    TauCeti.Iwasawa.IsPseudoNull A (Submodule.span A (s : Set M)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Submodule.span_empty]; exact .of_subsingleton
  | insert x s _ ih =>
    have hsup : Submodule.span A (↑(insert x s) : Set M) =
        Submodule.span A {x} ⊔ Submodule.span A (s : Set M) := by
      rw [Finset.coe_insert, Submodule.span_insert]
    let e := LinearEquiv.ofEq _ _ hsup.symm
    exact (isPseudoNull_sup (hs x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy))).of_surjective e.toLinearMap e.surjective

/-- Over a commutative ring of Krull dimension at most one, every module is pseudo-null-free. -/
instance instPseudoNullFreeOfKrullDimLEOne [Ring.KrullDimLE 1 A] : PseudoNullFree A M :=
  ⟨fun _ hN ↦ Submodule.subsingleton_iff_eq_bot.mp (isPseudoNull_iff_subsingleton.mp hN)⟩

/-- Over an integral domain $A$, `pseudoNullSubmodule A M` lies in `Submodule.torsion A M`. -/
theorem pseudoNullSubmodule_le_torsion [IsDomain A] :
    pseudoNullSubmodule A M ≤ Submodule.torsion A M := by
  rw [pseudoNullSubmodule_def, sSup_le_iff]
  intro P hP x hx; obtain ⟨a, ha⟩ := hP.isTorsion (x := ⟨x, hx⟩)
  exact (Submodule.mem_torsion_iff x).mpr ⟨a, congrArg Subtype.val ha⟩

/-- Over an integral domain $A$, every torsion-free $A$-module is pseudo-null-free. -/
instance instPseudoNullFreeOfIsTorsionFree [IsDomain A] [Module.IsTorsionFree A M] :
    PseudoNullFree A M := by
  rw [← pseudoNullSubmodule_eq_bot_iff, eq_bot_iff]; intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp (pseudoNullSubmodule_le_torsion hx)
  rw [Submonoid.smul_def] at ha
  exact (smul_eq_zero.mp ha).resolve_left (nonZeroDivisors.ne_zero a.2)

end BasicCalculus

section Noetherian

variable {A : Type*} [CommRing A] [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M]

private lemma mem_pseudoNullSubmodule_iff_span {x : M} :
    x ∈ pseudoNullSubmodule A M ↔ TauCeti.Iwasawa.IsPseudoNull A (Submodule.span A {x}) := by
  refine ⟨fun hx ↦ ?_,
    fun hx ↦ le_pseudoNullSubmodule_of_isPseudoNull hx (Submodule.mem_span_singleton_self x)⟩
  let S : Submodule A M :=
    { carrier := {y : M | TauCeti.Iwasawa.IsPseudoNull A (Submodule.span A {y})}
      zero_mem' := by dsimp; rw [Submodule.span_zero_singleton]; exact .of_subsingleton
      add_mem' := fun {y z} hy hz ↦ (isPseudoNull_sup hy hz).of_injective (Submodule.inclusion
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.add_mem_sup
          (Submodule.mem_span_singleton_self y) (Submodule.mem_span_singleton_self z))))
        (Submodule.inclusion_injective _)
      smul_mem' := fun c {y} hy ↦ hy.of_injective (Submodule.inclusion
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y))))
        (Submodule.inclusion_injective _) }
  have hle : pseudoNullSubmodule A M ≤ S := by
    rw [pseudoNullSubmodule_def, sSup_le_iff]
    exact fun P hP y hy ↦ hP.of_injective (Submodule.inclusion
      ((Submodule.span_singleton_le_iff_mem y P).mpr hy)) (Submodule.inclusion_injective _)
  exact hle hx

/-- Over Noetherian $A$, $x \in M$ is in `pseudoNullSubmodule A M` iff primes containing the
annihilator of $A x$ have height $> 1$. -/
theorem mem_pseudoNullSubmodule_iff_annihilator {x : M} :
    x ∈ pseudoNullSubmodule A M ↔ ∀ 𝔭 : PrimeSpectrum A,
      (Submodule.span A {x}).annihilator ≤ 𝔭.asIdeal → 1 < 𝔭.asIdeal.height := by
  have := Module.Finite.span_of_finite A (Set.finite_singleton x)
  have hann : Module.annihilator A (Submodule.span A {x}) = (Submodule.span A {x}).annihilator := by
    ext r; simp
  rw [mem_pseudoNullSubmodule_iff_span, isPseudoNull_iff_annihilator, hann]

variable [Module.Finite A M]

/-- For finite $M$ over Noetherian $A$, `pseudoNullSubmodule A M` is pseudo-null. -/
theorem isPseudoNull_pseudoNullSubmodule :
    TauCeti.Iwasawa.IsPseudoNull A (pseudoNullSubmodule A M) := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (pseudoNullSubmodule A M)
  let e := LinearEquiv.ofEq _ _ hs
  exact (isPseudoNull_span_finset s fun x hx ↦
    mem_pseudoNullSubmodule_iff_span.mp (hs ▸ Submodule.subset_span hx)).of_surjective
    e.toLinearMap e.surjective

/-- For finite $M$ over Noetherian $A$, $N \le M$ is pseudo-null iff $N \le M_{\mathrm{pn}}$. -/
theorem isPseudoNull_submodule_iff_le_pseudoNullSubmodule {N : Submodule A M} :
    TauCeti.Iwasawa.IsPseudoNull A N ↔ N ≤ pseudoNullSubmodule A M :=
  ⟨le_pseudoNullSubmodule_of_isPseudoNull, fun hle ↦ isPseudoNull_pseudoNullSubmodule.of_injective
    (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩

/-- Finite $M$ over Noetherian $A$ is pseudo-null iff `pseudoNullSubmodule A M = ⊤`. -/
theorem isPseudoNull_iff_pseudoNullSubmodule_eq_top :
    TauCeti.Iwasawa.IsPseudoNull A M ↔ pseudoNullSubmodule A M = ⊤ := by
  refine ⟨fun hM ↦ top_unique (le_pseudoNullSubmodule_of_isPseudoNull
    (hM.of_surjective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.surjective)),
    fun htop ↦ isPseudoNull_pseudoNullSubmodule.of_surjective
      ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).toLinearMap
      ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).surjective⟩

/-- For finite $M$ over Noetherian $A$, `(pseudoNullSubmodule A M).mkQ` is a pseudo-isomorphism. -/
theorem isPseudoIsomorphism_mkQ_pseudoNullSubmodule :
    TauCeti.Iwasawa.IsPseudoIsomorphism (pseudoNullSubmodule A M).mkQ := by
  refine ⟨isPseudoNull_pseudoNullSubmodule.of_surjective
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _).symm).toLinearMap
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _).symm).surjective, ?_⟩
  have : Subsingleton _ :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.range_mkQ (pseudoNullSubmodule A M))
  exact .of_subsingleton

/-- For finite $M$ over Noetherian $A$, `M ⧸ pseudoNullSubmodule A M` is pseudo-null-free. -/
instance instPseudoNullFreeQuotientPseudoNullSubmodule :
    PseudoNullFree A (M ⧸ pseudoNullSubmodule A M) := by
  refine ⟨fun Q hQ ↦ ?_⟩
  let P : Submodule A M := Q.comap (pseudoNullSubmodule A M).mkQ
  have hle : pseudoNullSubmodule A M ≤ P := fun x hx ↦ by
    change (pseudoNullSubmodule A M).mkQ x ∈ Q
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]; exact Q.zero_mem
  let f : pseudoNullSubmodule A M →ₗ[A] P := Submodule.inclusion hle
  let g : P →ₗ[A] Q := ((pseudoNullSubmodule A M).mkQ ∘ₗ P.subtype).codRestrict Q fun x ↦ x.2
  have hg : Function.Surjective g := fun ⟨q, hq⟩ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q; exact ⟨⟨x, hq⟩, rfl⟩
  have hfg : Function.Exact f g := fun ⟨x, hx⟩ ↦ by
    rw [Subtype.ext_iff]; change (pseudoNullSubmodule A M).mkQ x = 0 ↔ ⟨x, hx⟩ ∈ Set.range f
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range]
    refine ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ ↦ ?_⟩
    have hxy : y = x := congrArg Subtype.val h; exact hxy ▸ hy
  have hP_le := le_pseudoNullSubmodule_of_isPseudoNull
    (isPseudoNull_pseudoNullSubmodule.of_exact hfg (Submodule.inclusion_injective hle) hg hQ)
  rw [eq_bot_iff]; intro q hq; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hP_le hq)

end Noetherian

section Permanence

variable {A : Type*} [CommRing A]

/-- If $f : M \to N$ is injective into pseudo-null-free $N$, then $M$ is pseudo-null-free. -/
theorem pseudoNullFree_of_injective {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [PseudoNullFree A N]
    (f : M →ₗ[A] N) (hf : Function.Injective f) : PseudoNullFree A M :=
  ⟨fun P hP ↦ (submodule_map_eq_bot_iff hf).mp
    (PseudoNullFree.eq_bot_of_isPseudoNull (P.map f) (isPseudoNull_map P hP f))⟩

/-- Every $A$-submodule of a pseudo-null-free module is pseudo-null-free. -/
instance instPseudoNullFreeSubmodule {M : Type*} [AddCommGroup M] [Module A M]
    [PseudoNullFree A M] (N : Submodule A M) : PseudoNullFree A N :=
  pseudoNullFree_of_injective N.subtype N.subtype_injective

/-- A binary product of pseudo-null-free $A$-modules is pseudo-null-free. -/
instance instPseudoNullFreeProd {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [PseudoNullFree A M] [PseudoNullFree A N] :
    PseudoNullFree A (M × N) := by
  rw [← pseudoNullSubmodule_eq_bot_iff, pseudoNullSubmodule_prod]; ext ⟨x, y⟩; simp

/-- An arbitrary indexed product of pseudo-null-free $A$-modules is pseudo-null-free. -/
instance instPseudoNullFreePi {ι : Type*} {M : ι → Type*}
    [(i : ι) → AddCommGroup (M i)] [(i : ι) → Module A (M i)]
    [(i : ι) → PseudoNullFree A (M i)] : PseudoNullFree A ((i : ι) → M i) := by
  refine ⟨fun P hP ↦ eq_bot_iff.mpr fun x hx ↦ funext fun i ↦ ?_⟩
  have hpi : P.map (LinearMap.proj i) = ⊥ :=
    PseudoNullFree.eq_bot_of_isPseudoNull _ (isPseudoNull_map P hP _)
  have hmem : x i ∈ P.map (LinearMap.proj i) := Submodule.mem_map_of_mem hx; rwa [hpi] at hmem

/-- In $0 \to M_1 \to M_2 \to M_3$, if $M_1, M_3$ are pseudo-null-free, then so is $M_2$. -/
theorem pseudoNullFree_of_exact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
    [PseudoNullFree A M₁] [PseudoNullFree A M₃]
    {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} (hfg : Function.Exact f g)
    (hf : Function.Injective f) : PseudoNullFree A M₂ := by
  refine ⟨fun P hP ↦ ?_⟩
  have hgP : P.map g = ⊥ := PseudoNullFree.eq_bot_of_isPseudoNull _ (isPseudoNull_map P hP g)
  have hle : P ≤ LinearMap.range f := fun x hx ↦ by
    rw [← hfg.linearMap_ker_eq, LinearMap.mem_ker]
    have hmem : g x ∈ P.map g := Submodule.mem_map_of_mem hx; rwa [hgP, Submodule.mem_bot] at hmem
  have : PseudoNullFree A (LinearMap.range f) :=
    (pseudoNullFree_iff_of_linearEquiv (LinearEquiv.ofInjective f hf)).mp ‹_›
  let Q : Submodule A (LinearMap.range f) := (Submodule.inclusion hle).range
  have hQbot : Q = ⊥ := PseudoNullFree.eq_bot_of_isPseudoNull Q (hP.of_surjective
    (Submodule.inclusion hle).rangeRestrict (LinearMap.surjective_rangeRestrict _))
  rw [eq_bot_iff]; intro x hx
  have hxQ : (⟨x, hle hx⟩ : LinearMap.range f) ∈ Q := ⟨⟨x, hx⟩, rfl⟩
  rw [hQbot, Submodule.mem_bot] at hxQ; exact congrArg Subtype.val hxQ

/-- Over Noetherian $A$, $M$ is pseudo-null-free iff all associated primes have height $\le 1$. -/
theorem pseudoNullFree_iff_forall_associatedPrimes_height_le_one [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] :
    PseudoNullFree A M ↔ ∀ 𝔭 ∈ associatedPrimes A M, 𝔭.height ≤ 1 := by
  refine ⟨fun h 𝔭 h𝔭 ↦ ?_, fun h ↦ ⟨fun N hN ↦ ?_⟩⟩
  · obtain ⟨hprime, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap 𝔭 M).mp h𝔭
    have : PseudoNullFree A (A ⧸ 𝔭) := pseudoNullFree_of_injective f hf
    by_contra! hgt
    have : Subsingleton (A ⧸ 𝔭) := subsingleton_of_isPseudoNull_of_pseudoNullFree
      ((isPseudoNull_quotient_iff 𝔭).mpr fun 𝔮 h𝔮 ↦ lt_of_lt_of_le hgt (Ideal.height_mono h𝔮))
    exact hprime.ne_top (Ideal.Quotient.subsingleton_iff.mp this)
  · by_contra hne; have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨𝔭, h𝔭⟩ := associatedPrimes.nonempty A N
    have h𝔭M := associatedPrimes.subset_of_injective N.subtype_injective h𝔭
    have : Module.Finite A N := hN.finite
    have hann : Module.annihilator A N ≤ 𝔭 := by
      rw [← Submodule.annihilator_top]; exact h𝔭.annihilator_le
    exact ((isPseudoNull_iff_annihilator.mp hN) ⟨𝔭, h𝔭.isPrime⟩ hann).not_ge (h 𝔭 h𝔭M)

/-- If prime $\mathfrak{p}$ has height $\le 1$, then $A / \mathfrak{p}$ is pseudo-null-free. -/
theorem pseudoNullFree_quotient_of_height_le_one {𝔭 : Ideal A} [𝔭.IsPrime]
    (h𝔭 : 𝔭.height ≤ 1) : PseudoNullFree A (A ⧸ 𝔭) := by
  refine ⟨fun P hP ↦ ?_⟩; by_contra hne
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∉ 𝔭 := Ideal.Quotient.eq_zero_iff_mem.not.mp hx0
  have : Module.Finite A P := hP.finite
  have hann : Module.annihilator A P ≤ 𝔭 := fun r hr ↦ by
    have hr1 : r • Ideal.Quotient.mk 𝔭 a = 0 :=
      congrArg Subtype.val (Module.mem_annihilator.mp hr ⟨Ideal.Quotient.mk 𝔭 a, hxP⟩)
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at hr1
    exact (Ideal.IsPrime.mem_or_mem ‹_› hr1).resolve_right ha
  exact ((isPseudoNull_iff_annihilator.mp hP) ⟨𝔭, ‹_›⟩ hann).not_ge h𝔭

/-- Over a Noetherian domain $A$, $A / (\pi^n)$ is pseudo-null-free for prime $\pi$. -/
theorem pseudoNullFree_quotient_span_prime_pow [IsDomain A] [IsNoetherianRing A] {π : A}
    (hπ : Prime π) (n : ℕ) : PseudoNullFree A (A ⧸ Ideal.span {π ^ n}) := by
  have hπ₀ : π ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hht := (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hπ₀ hπ.not_isUnit).le
  induction n with
  | zero => have : Subsingleton (A ⧸ Ideal.span {π ^ 0}) := by simp
            exact inferInstance
  | succ n _ =>
    have : PseudoNullFree A (A ⧸ Ideal.span {π}) := pseudoNullFree_quotient_of_height_le_one hht
    have hle₁ : Ideal.span {π} ≤
        Submodule.comap (LinearMap.lsmul A A (π ^ n)) (Ideal.span {π ^ (n + 1)}) := by
      rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul,
        ← pow_succ, Ideal.mem_span_singleton]
    let f := Submodule.mapQ (Ideal.span {π}) (Ideal.span {π ^ (n + 1)})
      (LinearMap.lsmul A A (π ^ n)) hle₁
    have hle₂ : Ideal.span {π ^ (n + 1)} ≤ Ideal.span {π ^ n} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ n))
    let g : A ⧸ Ideal.span {π ^ (n + 1)} →ₗ[A] A ⧸ Ideal.span {π ^ n} := Submodule.factor hle₂
    have hf : Function.Injective f := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.lsmul_apply,
        smul_eq_mul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      have hcancel : a = π * c := (mul_cancel_left_mem_nonZeroDivisors
        (Submonoid.pow_mem _ hπ₀ n)).mp (by rw [hc, pow_succ, mul_assoc])
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton]; exact ⟨c, hcancel⟩
    have hfg : Function.Exact f g := fun y ↦ by
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
      simp only [f, g, Submodule.factor, Submodule.mkQ_apply, Submodule.mapQ_apply,
        LinearMap.id_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, Set.mem_range]
      refine ⟨fun ⟨a, hb⟩ ↦ ⟨Submodule.Quotient.mk a, ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
      · rw [Submodule.mapQ_apply, LinearMap.lsmul_apply, smul_eq_mul, Submodule.Quotient.eq, hb,
          mul_comm]; simp
      · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
        rw [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.lsmul_apply, smul_eq_mul,
          Submodule.Quotient.eq] at hz
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle₂ hz)
        exact ⟨a - c, by linear_combination -hc⟩
    exact pseudoNullFree_of_exact hfg hf

end Permanence

section KernelAndDimTwo

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {f : M →ₗ[A] N}

/-- Every pseudo-isomorphism out of a pseudo-null-free $A$-module is injective. -/
theorem isPseudoIsomorphism_injective_of_pseudoNullFree [PseudoNullFree A M]
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) : Function.Injective f :=
  LinearMap.ker_eq_bot.mp (PseudoNullFree.eq_bot_of_isPseudoNull _ hf.isPseudoNull_ker)

/-- For a pseudo-isomorphism $f : M \to N$ to pseudo-null-free $N$, $\ker f = M_{\mathrm{pn}}$. -/
theorem isPseudoIsomorphism_ker_eq_pseudoNullSubmodule [PseudoNullFree A N]
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) : LinearMap.ker f = pseudoNullSubmodule A M := by
  refine le_antisymm (le_pseudoNullSubmodule_of_isPseudoNull hf.isPseudoNull_ker) ?_
  intro x hx; have hfx := map_pseudoNullSubmodule_le f (Submodule.mem_map_of_mem hx)
  rwa [pseudoNullSubmodule_eq_bot, Submodule.mem_bot, ← LinearMap.mem_ker] at hfx

/-- In two-dimensional Noetherian local $A$ with finite residue field, $M$ is pseudo-null-free
iff every finite submodule vanishes. -/
theorem pseudoNullFree_iff_forall_submodule_finite_eq_bot [IsLocalRing A] [IsNoetherianRing A]
    [Finite (ResidueField A)] (hdim : ringKrullDim A = 2) :
    PseudoNullFree A M ↔ ∀ N : Submodule A M, Finite N → N = ⊥ := by
  simp_rw [pseudoNullFree_iff, isPseudoNull_iff_finite hdim]

/-- In 2-dim Noetherian local $A$ with finite residue field, `pseudoNullSubmodule A M` is finite. -/
theorem finite_pseudoNullSubmodule [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]
    [Module.Finite A M] (hdim : ringKrullDim A = 2) : Finite (pseudoNullSubmodule A M) :=
  (isPseudoNull_iff_finite hdim).mp isPseudoNull_pseudoNullSubmodule

/-- Over $\mathcal{O}\llbracket X \rrbracket$ for a DVR $\mathcal{O}$ with finite residue field,
$M$ is pseudo-null-free iff every finite submodule vanishes. -/
theorem pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    {P : Type*} [AddCommGroup P] [Module O⟦X⟧ P] :
    PseudoNullFree O⟦X⟧ P ↔ ∀ N : Submodule O⟦X⟧ P, Finite N → N = ⊥ :=
  pseudoNullFree_iff_forall_submodule_finite_eq_bot
    (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O))

end KernelAndDimTwo

/-! ### 2. Syzygy freeness and short/square free resolutions in dimension at most two -/

section SyzygyFreeness

private lemma exists_smul_eq_of_smul_eq_in_free {A : Type u} [CommRing A] [IsDomain A]
    {F : Type w} [AddCommGroup F] [Module A F] [Module.Free A F]
    {x y : A} (hx0 : x ≠ 0) [hprime : (span {x}).IsPrime] (hy : y ∉ span {x})
    {k k' : F} (hrel : y • k = x • k') : ∃ w : F, k = x • w ∧ k' = y • w := by
  let b := Module.Free.chooseBasis A F
  have hcoord (i : Module.Free.ChooseBasisIndex A F) : x ∣ b.repr k i := by
    have hi := DFunLike.congr_fun (congrArg b.repr hrel) i
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hi
    exact mem_span_singleton.mp
      ((hprime.mem_or_mem (mem_span_singleton.mpr ⟨b.repr k' i, hi⟩)).resolve_left hy)
  classical
  choose c hc using hcoord
  let f : Module.Free.ChooseBasisIndex A F →₀ A :=
    Finsupp.onFinset (b.repr k).support (fun i ↦ if i ∈ (b.repr k).support then c i else 0)
      fun i hi ↦ by by_contra hni; simp [hni] at hi
  let w : F := b.repr.symm f
  have hkw : k = x • w := by
    apply b.repr.injective; rw [map_smul, LinearEquiv.apply_symm_apply]; ext i
    simp only [f, Finsupp.smul_apply, smul_eq_mul, Finsupp.onFinset_apply]
    by_cases hi : i ∈ (b.repr k).support
    · simp [hi, hc i]
    · simp [hi, Finsupp.notMem_support_iff.mp hi]
  exact ⟨w, hkw, smul_right_injective F hx0 (by dsimp only; rw [← hrel, hkw, smul_comm])⟩

private lemma two_dim_regular_parameters {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim2 : ringKrullDim A = 2) :
    ∃ x y : A, span {x, y} = maximalIdeal A ∧ x ∈ maximalIdeal A ∧ y ∈ maximalIdeal A ∧
      x ≠ 0 ∧ (span {x}).IsPrime ∧ y ∉ span {x} := by
  obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim2
  have hxm := mem_maximalIdeal_of_span_pair_eq_maximalIdeal hxy
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim2 ▸ by decide)
  exact ⟨x, y, hxy, hxm, hxy ▸ subset_span (by simp),
    ne_zero_of_span_pair_eq_maximalIdeal hprin hxy,
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm
      (notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy),
    notMem_span_singleton_of_span_pair_eq_maximalIdeal hprin hxy⟩

variable {A : Type u} [CommRing A] [IsRegularLocalRing A] {M : Type v} [AddCommGroup M]
  [Module A M]

/-- Over regular local $A$ with $\dim(A) \le 2$, for pseudo-null-free $M$ and $\pi : F \to M$
from a finite free module, $\ker(\pi)$ is free over $A$. -/
theorem free_ker_of_pseudoNullFree (hdim : ringKrullDim A ≤ 2) [PseudoNullFree A M]
    {F : Type w} [AddCommGroup F] [Module A F] [Module.Free A F] [Module.Finite A F]
    (π : F →ₗ[A] M) : Module.Free A (LinearMap.ker π) := by
  have : Module.Finite A (LinearMap.ker π) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  rcases hdim.lt_or_eq with hlt | hdim2
  · have := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
      (Order.le_of_lt_succ hlt)
    infer_instance
  · obtain ⟨x, y, hxy, -, -, hx0, hprime, hy⟩ := two_dim_regular_parameters hdim2
    have hreg : IsWeaklyRegular (LinearMap.ker π) [x, y] := by
      refine (isWeaklyRegular_cons_iff (LinearMap.ker π) x [y]).mpr
        ⟨fun a b hab ↦ Subtype.ext (smul_right_injective F hx0 (congrArg Subtype.val hab)),
        (isWeaklyRegular_singleton_iff _ _).mpr
          (TauCeti.isSMulRegular_quotSMulTop_iff.mpr fun k k' hkk' ↦ ?_)⟩
      obtain ⟨w, hkw, hk'w⟩ := exists_smul_eq_of_smul_eq_in_free hx0 hy
        (congrArg Subtype.val hkk').symm
      have hle_ann : maximalIdeal A ≤ (Submodule.span A {π w}).annihilator := by
        rw [← hxy, span_le]; rintro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hzy
        · exact (Submodule.mem_annihilator_span_singleton _ _).mpr (by rw [← map_smul, ← hkw, k.2])
        · rw [Set.mem_singleton_iff.mp hzy, SetLike.mem_coe]
          rw [Submodule.mem_annihilator_span_singleton, ← map_smul, ← hk'w, k'.2]
      have hmem_pn : π w ∈ pseudoNullSubmodule A M :=
        mem_pseudoNullSubmodule_iff_annihilator.mpr fun 𝔭 h𝔭 ↦
          (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim2).mpr
            ((maximalIdeal.isMaximal A).eq_of_le 𝔭.isPrime.ne_top (hle_ann.trans h𝔭)).symm
      rw [pseudoNullSubmodule_eq_bot, Submodule.mem_bot] at hmem_pn
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨⟨w, LinearMap.mem_ker.mpr hmem_pn⟩, Submodule.mem_top, Subtype.ext hkw.symm⟩
    exact TauCeti.IsRegularLocalRing.free_of_isWeaklyRegular hxy hreg

/-- In regular local dim $\le 2$, finite pseudo-null-free $M$ has a short free resolution. -/
theorem exists_short_free_resolution_of_pseudoNullFree (hdim : ringKrullDim A ≤ 2)
    [Module.Finite A M] [PseudoNullFree A M] :
    ∃ (s t : ℕ) (Φ : (Fin s → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  obtain ⟨t, π, hπ⟩ := Module.Finite.exists_fin' A M
  have : Module.Free A (LinearMap.ker π) := free_ker_of_pseudoNullFree hdim π
  have : Module.Finite A (LinearMap.ker π) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let e : (Fin (Module.finrank A (LinearMap.ker π)) → A) ≃ₗ[A] LinearMap.ker π :=
    (Module.finBasis A (LinearMap.ker π)).equivFun.symm
  let Φ := (LinearMap.ker π).subtype ∘ₗ e.toLinearMap
  have hrange : LinearMap.range Φ = LinearMap.ker π := by
    rw [LinearMap.range_comp_of_range_eq_top _ e.range, Submodule.range_subtype]
  exact ⟨_, t, Φ, π, (LinearMap.ker π).subtype_injective.comp e.injective,
    LinearMap.exact_iff.mpr hrange.symm, hπ⟩

/-- In regular local dim $\le 2$, any $M$ with a short free resolution is pseudo-null-free. -/
theorem pseudoNullFree_of_short_free_resolution (hdim : ringKrullDim A ≤ 2) {s t : ℕ}
    {Φ : (Fin s → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    PseudoNullFree A M := by
  rcases hdim.lt_or_eq with hlt | hdim2
  · have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (Order.le_of_lt_succ hlt); infer_instance
  · obtain ⟨x, y, -, hxm, hym, hx0, hprime, hy⟩ := two_dim_regular_parameters hdim2
    refine pseudoNullFree_iff_forall_associatedPrimes_height_le_one.mpr fun 𝔭 h𝔭 ↦ ?_
    by_contra! hgt; have := h𝔭.isPrime
    have hmax := (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim2).mp hgt
    obtain ⟨_, m, hm_eq⟩ := isAssociatedPrime_iff.mp h𝔭; rw [hmax] at hm_eq
    have hm0 : m ≠ 0 := by rintro rfl; exact (maximalIdeal.isMaximal A).ne_top (by simp [hm_eq])
    obtain ⟨v, rfl⟩ := hπ m
    have hxv : π (x • v) = 0 := by
      rw [map_smul, ← Submodule.mem_bot (R := A), ← Submodule.mem_colon_singleton, ← hm_eq]
      exact hxm
    have hyv : π (y • v) = 0 := by
      rw [map_smul, ← Submodule.mem_bot (R := A), ← Submodule.mem_colon_singleton, ← hm_eq]
      exact hym
    obtain ⟨u₁, hu₁⟩ := (hΦπ (x • v)).mp hxv; obtain ⟨u₂, hu₂⟩ := (hΦπ (y • v)).mp hyv
    have hrel : y • u₁ = x • u₂ := hΦ (by rw [map_smul, map_smul, hu₁, hu₂, smul_comm])
    obtain ⟨u₀, hu₁_eq, _⟩ := exists_smul_eq_of_smul_eq_in_free hx0 hy hrel
    have hxv_eq : x • Φ u₀ = x • v := by rw [← map_smul, ← hu₁_eq, hu₁]
    exact hm0 ((hΦπ v).mpr ⟨u₀, smul_right_injective (Fin t → A) hx0 hxv_eq⟩)

/-- In regular local dim $\le 2$, finite torsion pseudo-null-free $M$ has a square resolution. -/
theorem exists_square_free_resolution_of_isTorsion_of_pseudoNullFree
    (hdim : ringKrullDim A ≤ 2) [Module.Finite A M]
    (hT : Module.IsTorsion A M) [PseudoNullFree A M] :
    ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  obtain ⟨s, t, Φ, π, hΦ, hΦπ, hπ⟩ := exists_short_free_resolution_of_pseudoNullFree (M := M) hdim
  have hadd := torsionFreeRank_eq_add_of_exact hΦ hΦπ hπ
  rw [hT.torsionFreeRank_eq_zero, torsionFreeRank_fin_fun, torsionFreeRank_fin_fun] at hadd
  obtain rfl : s = t := by omega
  exact ⟨s, Φ, π, hΦ, hΦπ, hπ⟩

/-- In regular local dim $\le 2$, finite $M$ is torsion `PseudoNullFree` iff square-resolvable. -/
theorem isTorsion_and_pseudoNullFree_iff_exists_square_free_resolution
    (hdim : ringKrullDim A ≤ 2) [Module.Finite A M] :
    Module.IsTorsion A M ∧ PseudoNullFree A M ↔
      ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
        Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  refine ⟨fun ⟨hT, _⟩ ↦ exists_square_free_resolution_of_isTorsion_of_pseudoNullFree hdim hT,
    fun ⟨t, Φ, π, hΦ, hΦπ, hπ⟩ ↦ ⟨?_, pseudoNullFree_of_short_free_resolution hdim hΦ hΦπ hπ⟩⟩
  have hadd := torsionFreeRank_eq_add_of_exact hΦ hΦπ hπ
  rw [torsionFreeRank_fin_fun] at hadd; exact torsionFreeRank_eq_zero_iff.mp (by omega)

end SyzygyFreeness

/-! ### 3. Fitting ideal exactness and semilinear/quotient transport -/

section FittingExactness

/-- $\mathrm{Fitt}_k^{R/I}(M / I M) = \mathrm{Fitt}_k^R(M) \cdot (R / I)$. -/
theorem fittingIdeal_quotient_smul_top_eq_map {R M : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (k : ℕ) :
    TauCeti.fittingIdeal (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) k =
      (TauCeti.fittingIdeal R M k).map (Ideal.Quotient.mk I) := by
  let eR := TensorProduct.quotTensorEquivQuotSMul M I
  let eQ : ((R ⧸ I) ⊗[R] M) ≃ₗ[R ⧸ I] (M ⧸ (I • (⊤ : Submodule R M))) :=
    { toLinearMap := LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective eR.toLinearMap
      invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv }
  rw [← TauCeti.fittingIdeal_congr eQ k, TauCeti.fittingIdeal_baseChange]; rfl

private theorem fittingIdeal_eq_map_semilinear_aux {R S M N : Type*} [CommRing R] [CommRing S]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module S N] [Module.Finite S N] (e : M ≃ₛₗ[σ] N) (k : ℕ) :
    TauCeti.fittingIdeal S N k = (TauCeti.fittingIdeal R M k).map σ := by
  let _ : Algebra R S := σ.toAlgebra; let _ : Module R N := Module.compHom N σ
  have _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let g : M →ₗ[R] N := { toFun := e, map_add' := e.map_add, map_smul' := e.map_smulₛₗ }
  have hg : IsBaseChange S g := by
    refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ f ↦ ?_
    refine ⟨{ toFun := fun n ↦ f (e.symm n), map_add' := fun x y ↦ by simp [map_add]
              map_smul' := fun s n ↦ ?_ }, by ext m; simp [g],
      fun h hh ↦ by ext n; simpa [g] using LinearMap.congr_fun hh (e.symm n)⟩
    rw [e.symm.map_smulₛₗ, f.map_smul, ← algebraMap_smul S (σ' s)]
    change σ (σ' s) • f (e.symm n) = s • f (e.symm n); rw [RingHomInvPair.comp_apply_eq₂]
  exact hg.fittingIdeal_eq_map k

/-- Semilinear pushforward of Fitting ideals across $e : M \simeq_\sigma N$. -/
theorem fittingIdeal_eq_map_of_semilinearEquiv {R S M N : Type*} [CommRing R] [CommRing S]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module.Finite S N] (e : M ≃ₛₗ[σ] N) (k : ℕ) :
    TauCeti.fittingIdeal S N k = (@TauCeti.fittingIdeal R M _ _ _
      (Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective) k).map σ := by
  have := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact fittingIdeal_eq_map_semilinear_aux e k

/-- Semilinear pullback of Fitting ideals across $e : M \simeq_\sigma N$. -/
theorem fittingIdeal_eq_comap_of_semilinearEquiv {R S M N : Type*} [CommRing R] [CommRing S]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module.Finite R M] (e : M ≃ₛₗ[σ] N) (k : ℕ) :
    TauCeti.fittingIdeal R M k = (@TauCeti.fittingIdeal S N _ _ _
      (Module.Finite.of_surjective e.toLinearMap e.surjective) k).comap σ := by
  have := Module.Finite.of_surjective e.toLinearMap e.surjective
  rw [fittingIdeal_eq_map_semilinear_aux e k]; ext r; simp only [Ideal.mem_comap]
  refine ⟨fun hr ↦ Ideal.mem_map_of_mem σ hr, fun hr ↦ ?_⟩
  have hsub : (TauCeti.fittingIdeal R M k).map σ ≤ (TauCeti.fittingIdeal R M k).comap σ' :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      simpa [Ideal.mem_comap, RingHomInvPair.comp_apply_eq] using hx
  simpa [Ideal.mem_comap, RingHomInvPair.comp_apply_eq] using hsub hr

private lemma minorsIdeal_mul_le_iff {R F G : Type*} [CommRing R] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] {K : Submodule R F} {L : Submodule R G} {a b : ℕ}
    {I : Ideal R} :
    K.minorsIdeal a * L.minorsIdeal b ≤ I ↔
      ∀ (f : Fin a → Module.Dual R F) (v : Fin a → F), (∀ i, v i ∈ K) →
        ∀ (g : Fin b → Module.Dual R G) (w : Fin b → G), (∀ j, w j ∈ L) →
          (Matrix.of fun i j ↦ f j (v i)).det * (Matrix.of fun i j ↦ g j (w i)).det ∈ I := by
  refine ⟨fun h f v hv g w hw ↦ h (Ideal.mul_mem_mul (Submodule.det_mem_minorsIdeal f hv)
    (Submodule.det_mem_minorsIdeal g hw)), fun h ↦ Submodule.mul_le.2 fun x hx ↦ ?_⟩
  have hx' : ∀ (g : Fin b → Module.Dual R G) (w : Fin b → G), (∀ j, w j ∈ L) →
      x * (Matrix.of fun i j ↦ g j (w i)).det ∈ I := fun g w hw ↦
    (Submodule.minorsIdeal_le_iff.2 fun f v hv ↦ h f v hv g w hw :
      K.minorsIdeal a ≤ Submodule.comap (LinearMap.mulRight R _) I) hx
  exact fun y hy ↦ (Submodule.minorsIdeal_le_iff.2 fun g w hw ↦ hx' g w hw :
    L.minorsIdeal b ≤ Submodule.comap (LinearMap.mulLeft R x) I) hy

/-- Right-exact supermultiplicativity of Fitting ideals. -/
theorem fittingIdeal_mul_le_of_rightExact {R M₁ M₂ M₃ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i j : ℕ) :
    TauCeti.fittingIdeal R M₁ i * TauCeti.fittingIdeal R M₃ j ≤
      TauCeti.fittingIdeal R M₂ (i + j) := by
  nontriviality R
  obtain ⟨m, φ₁, hφ₁⟩ := Module.Finite.exists_fin' R M₁
  obtain ⟨n, φ₃, hφ₃⟩ := Module.Finite.exists_fin' R M₃
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property g φ₃ hg
  let Φ : (Fin m → R) × (Fin n → R) →ₗ[R] M₂ := (f ∘ₗ φ₁).coprod ψ
  have hΦ : Function.Surjective Φ := fun m₂ ↦ by
    obtain ⟨y, hy⟩ := hφ₃ (g m₂)
    obtain ⟨m₁, hm₁⟩ :=
      (hfg (m₂ - ψ y)).1 (by rw [map_sub, ← LinearMap.comp_apply, hψ, hy, sub_self])
    obtain ⟨x, rfl⟩ := hφ₁ m₁; exact ⟨(x, y), by simp [Φ, hm₁]⟩
  have hinl : (LinearMap.ker φ₁).map (LinearMap.inl R (Fin m → R) (Fin n → R)) ≤
      LinearMap.ker Φ := by rintro _ ⟨x, hx, rfl⟩; simp [Φ, LinearMap.mem_ker.1 hx]
  have hsnd : ∀ w ∈ LinearMap.ker φ₃, ∃ x : Fin m → R, (x, w) ∈ LinearMap.ker Φ := fun w hw ↦ by
    obtain ⟨m₁, hm₁⟩ := (hfg (-ψ w)).1
      (by rw [map_neg, ← LinearMap.comp_apply, hψ, LinearMap.mem_ker.1 hw, neg_zero])
    obtain ⟨x, rfl⟩ := hφ₁ m₁; exact ⟨x, by simp [Φ, hm₁]⟩
  rcases le_or_gt m i with hmi | _
  · rw [TauCeti.fittingIdeal_eq_top_of_surjective hφ₁ (by rwa [Module.finrank_fin_fun]),
      Ideal.top_mul, TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₃,
      TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    refine le_trans (b := (LinearMap.ker Φ).minorsIdeal (n - j)) ?_
      ((LinearMap.ker Φ).minorsIdeal_antitone (by omega))
    refine Submodule.minorsIdeal_le_iff.2 fun β w hw ↦ ?_
    choose x hx using fun b ↦ hsnd (w b) (hw b)
    exact Submodule.det_mem_minorsIdeal (fun b ↦ β b ∘ₗ LinearMap.snd R _ _) hx
  · rcases le_or_gt n j with hnj | _
    · rw [TauCeti.fittingIdeal_eq_top_of_surjective hφ₃ (by rwa [Module.finrank_fin_fun]),
        Ideal.mul_top, TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₁,
        TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      have hleft : Function.LeftInverse (LinearMap.fst R (Fin m → R) (Fin n → R))
          (LinearMap.inl R (Fin m → R) (Fin n → R)) := fun _ ↦ rfl
      calc (LinearMap.ker φ₁).minorsIdeal (m - i)
          = ((LinearMap.ker φ₁).map (LinearMap.inl R (Fin m → R) (Fin n → R))).minorsIdeal
              (m - i) := (Submodule.minorsIdeal_map_of_leftInverse hleft _ _).symm
        _ ≤ (LinearMap.ker Φ).minorsIdeal (m - i) := Submodule.minorsIdeal_mono hinl _
        _ ≤ (LinearMap.ker Φ).minorsIdeal (m + n - (i + j)) :=
            (LinearMap.ker Φ).minorsIdeal_antitone (by omega)
    · set p := m - i; set q := n - j
      rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₁, TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₃,
        TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun, show m + n - (i + j) = p + q by omega]
      refine minorsIdeal_mul_le_iff.2 fun α v hv β w hw ↦ ?_
      choose x hx using fun b ↦ hsnd (w b) (hw b)
      let γ : Fin (p + q) → Module.Dual R ((Fin m → R) × (Fin n → R)) := fun k ↦
        Sum.elim (fun a ↦ α a ∘ₗ LinearMap.fst R _ _) (fun b ↦ β b ∘ₗ LinearMap.snd R _ _)
          (finSumFinEquiv.symm k)
      let u : Fin (p + q) → (Fin m → R) × (Fin n → R) := fun k ↦
        Sum.elim (fun a ↦ (v a, 0)) (fun b ↦ (x b, w b)) (finSumFinEquiv.symm k)
      have hu : ∀ k, u k ∈ LinearMap.ker Φ := fun k ↦ by
        dsimp only [u]; rcases finSumFinEquiv.symm k with a | b
        exacts [hinl ⟨v a, hv a, rfl⟩, hx b]
      have hblocks : ((Matrix.of fun r c ↦ γ c (u r)).submatrix finSumFinEquiv finSumFinEquiv) =
          Matrix.fromBlocks (Matrix.of fun a₁ a₂ ↦ α a₂ (v a₁)) 0
            (Matrix.of fun b₁ a₂ ↦ α a₂ (x b₁)) (Matrix.of fun b₁ b₂ ↦ β b₂ (w b₁)) := by
        ext r c; rw [Matrix.submatrix_apply, Matrix.of_apply]; dsimp only [γ, u]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases r with r | r <;> rcases c with c | c <;> simp
      have hdet : (Matrix.of fun r c ↦ γ c (u r)).det =
          (Matrix.of fun a₁ a₂ ↦ α a₂ (v a₁)).det * (Matrix.of fun b₁ b₂ ↦ β b₂ (w b₁)).det := by
        rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblocks, Matrix.det_fromBlocks_zero₁₂]
      exact hdet ▸ Submodule.det_mem_minorsIdeal γ hu

/-- Multiplicativity of $\mathrm{Fitt}_0$ on exact sequences with square-presented quotient. -/
theorem fittingIdeal_zero_eq_mul_of_exact_square {R M₁ M₂ M₃ F : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃]
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (ψ : F →ₗ[R] F) {π₃ : F →ₗ[R] M₃} (hπ₃ : Function.Surjective π₃)
    (hker : LinearMap.ker π₃ = LinearMap.range ψ) :
    TauCeti.fittingIdeal R M₂ 0 = TauCeti.fittingIdeal R M₁ 0 * TauCeti.fittingIdeal R M₃ 0 := by
  rw [TauCeti.fittingIdeal_zero_eq_mul_span_det_of_exact hf hg hfg ψ hπ₃ hker,
    ψ.fittingIdeal_zero_eq_span_det_of_ker_eq_range hπ₃ hker]

private theorem fittingIdeal_fin_pi_zero {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (M : Fin n → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      [∀ i, Module.Finite R (M i)],
      TauCeti.fittingIdeal R (∀ i, M i) 0 = ∏ i, TauCeti.fittingIdeal R (M i) 0
  | 0, _, _, _, _ => by
    rw [Fin.prod_univ_zero, Ideal.one_eq_top]
    exact TauCeti.fittingIdeal_zero_eq_top_iff.2 inferInstance
  | n + 1, M, _, _, _ => by
    rw [TauCeti.fittingIdeal_congr (Fin.consLinearEquiv R M).symm 0, TauCeti.fittingIdeal_prod_zero,
      fittingIdeal_fin_pi_zero n, Fin.prod_univ_succ]

/-- The zeroth Fitting ideal of a finite product equals $\prod_i \mathrm{Fitt}_0^R(M_i)$. -/
theorem fittingIdeal_pi_zero {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R (∀ i, M i) 0 = ∏ i, TauCeti.fittingIdeal R (M i) 0 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← TauCeti.fittingIdeal_congr (LinearEquiv.piCongrLeft R M e) 0,
    fittingIdeal_fin_pi_zero (Fintype.card ι) (fun j ↦ M (e j))]
  exact Equiv.prod_comp e fun i ↦ TauCeti.fittingIdeal R (M i) 0

/-- The zeroth Fitting ideal of a finite direct sum equals $\prod_i \mathrm{Fitt}_0^R(M_i)$. -/
theorem fittingIdeal_directSum_zero {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R (⨁ i, M i) 0 = ∏ i, TauCeti.fittingIdeal R (M i) 0 := by
  classical
  rw [TauCeti.fittingIdeal_congr (DirectSum.linearEquivFunOnFintype R ι M) 0, fittingIdeal_pi_zero]

end FittingExactness

/-! ### 4. Concrete nontrivial witnesses over `ℤ_[p]⟦X⟧` -/

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, $\Lambda / (X) \times \Lambda / (p, X)$
is nontrivial and not pseudo-null-free with $\bot < M_{\mathrm{pn}} < \top$, while $\Lambda / (X)$
is nontrivial, pseudo-null-free, and contains no nonzero finite submodule. -/
theorem padicPowerSeries_pseudoNullFree_witness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let M₀ := Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}
    let M := M₀ × (Λ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X})
    Nontrivial M ∧ ¬ PseudoNullFree Λ M ∧ ⊥ < pseudoNullSubmodule Λ M ∧
      pseudoNullSubmodule Λ M < ⊤ ∧ PseudoNullFree Λ M₀ ∧
      (∀ N : Submodule Λ M₀, Finite N → N = ⊥) := by
  intro Λ M₀ M
  set K := Λ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}
  have hX_prime : (Ideal.span {(PowerSeries.X : Λ)}).IsPrime :=
    PowerSeries.ker_constantCoeff (R := ℤ_[p]) ▸ RingHom.ker_isPrime _
  have hM₀_nontriv : Nontrivial M₀ := Ideal.Quotient.nontrivial_iff.mpr hX_prime.ne_top
  have hM₀_pnf : PseudoNullFree Λ M₀ := pseudoNullFree_quotient_of_height_le_one
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
      (by rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
          exact not_isUnit_zero)).le
  have hres_nontriv : Nontrivial K := by
    rw [Ideal.Quotient.nontrivial_iff,
      ← TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p]
    exact (maximalIdeal.isMaximal Λ).ne_top
  have hres_not_pnf : ¬ PseudoNullFree Λ K := fun _ ↦ by
    have : Subsingleton K := subsingleton_of_isPseudoNull_of_pseudoNullFree
      ((isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
        PadicInt.one_lt_height_of_C_p_mem_of_X_mem
          (h𝔮 (Ideal.subset_span (by simp))) (h𝔮 (Ideal.subset_span (by simp))))
    exact false_of_nontrivial_of_subsingleton K
  have hM_not_pnf : ¬ PseudoNullFree Λ M := fun _ ↦
    hres_not_pnf (pseudoNullFree_of_injective (LinearMap.inr Λ M₀ _) LinearMap.inr_injective)
  refine ⟨inferInstance, hM_not_pnf,
    bot_lt_iff_ne_bot.mpr (by rwa [ne_eq, pseudoNullSubmodule_eq_bot_iff]),
    lt_top_iff_ne_top.mpr fun htop ↦ ?_, hM₀_pnf,
    pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mp hM₀_pnf⟩
  have hpn := isPseudoNull_iff_pseudoNullSubmodule_eq_top.mpr htop
  have : Subsingleton M₀ := subsingleton_of_isPseudoNull_of_pseudoNullFree
    (hpn.of_surjective (LinearMap.fst Λ M₀ _) LinearMap.fst_surjective)
  exact false_of_nontrivial_of_subsingleton M₀

end NumberTheory.IwasawaTateTwistFitting

end
