module

public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.UnramifiedBaseChange
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Global Unramified Base Change and Simple Trace Formula Isolation

This module develops the global unramified base-change framework for quasi-split unitary groups
$U_{E/F}(n)$ to $\mathrm{Res}_{E/F} \mathrm{GL}_n$ over an arbitrary indexed family of split and
inert unramified places `splitting : Place → PlaceSplitting`, culminating in the Labesse simple
global base-change and converse descent theorems:

1. **Artin–Dedekind spectral separation**: for any field $K$ and commutative $K$-algebra $A$,
   finite sets of $K$-algebra characters $A \to_K K$ admit multiplicative separators
   (`exists_algHom_separator`), yielding exact character-by-character spectral isolation
   (`algHom_spectral_isolation`) and linear independence (`sum_algHom_eq_zero_imp_coeff_zero`).
2. **Global unramified places, Satake families, and base change**: `PlaceSplitting`,
   `UnitarySatakeFamily`, `GLSatakeFamily`, `IsGlobalConjugateSelfDual`, and
   `globalUnramifiedBaseChange`, together with conjugate self-duality of the image when
   $\eta^2 = 1$ and exact twisted inverse $L$-polynomial matching at every split and inert place.
3. **Global spherical Hecke algebra and transfer $b^S$**: concrete commutative algebras
   `GlobalSphericalHecke` and `GlobalUnitaryHecke`, the global transfer homomorphism
   `globalHeckeTransfer`, exact Satake duality (`evalUnitaryHecke_comp_globalHeckeTransfer`),
   and global Satake character rigidity (`evalGLHecke_injective`, `evalUnitaryHecke_injective`).
4. **Labesse simple global base change and converse descent**: `SimpleGlobalTraceComparison`,
   spectral isolation (`labesse_spectral_isolation`), existence and uniqueness of global base
   change under strong multiplicity one (`labesse_simple_global_base_change`), the
   supercuspidal-at-split-place cuspidality criterion
   (`labesse_simple_global_base_change_cuspidal`), and converse descent
   (`converse_descent_of_conjugate_self_dual`).
5. **Concrete non-vacuous instantiation**: a two-place system (`Bool`) with both a split and an
   inert place, rank $n = 2$, $\mu$-twisted base change ($\eta = -1$), distinct Satake families,
   and both cuspidal and non-cuspidal constituents, verified under standard Lean axioms.
-/

public section

open Polynomial
open scoped BigOperators ConjugateSelfDualBaseChange HeckeCosetModule

universe u v w₁ w₂

namespace ConjugateSelfDualBaseChange

/-! ### Section 1: Artin–Dedekind spectral separation for commutative algebras -/

section SpectralSeparation

/-- **Artin–Dedekind algebra-character separator**: for any field $K$, commutative $K$-algebra
$A$, finite set $S$ of $K$-algebra characters $A \to_K K$, and target character $\chi_0$, there
exists $h \in A$ satisfying $\chi_0(h) = 1$ and $\chi(h) = 0$ for every $\chi \in S \setminus
\{\chi_0\}$. -/
theorem exists_algHom_separator {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (S : Finset (A →ₐ[K] K)) (χ₀ : A →ₐ[K] K) :
    ∃ h : A, χ₀ h = 1 ∧ ∀ χ ∈ S, χ ≠ χ₀ → χ h = 0 := by
  classical
  have hsep : ∀ χ : A →ₐ[K] K, χ ≠ χ₀ → ∃ b : A, χ₀ b = 1 ∧ χ b = 0 := by
    intro χ hne
    have hex : ∃ a : A, χ a ≠ χ₀ a := by
      by_contra hall
      push Not at hall
      exact hne (AlgHom.ext hall)
    obtain ⟨a, ha⟩ := hex
    have hdiff : χ₀ a - χ a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    refine ⟨(χ₀ a - χ a)⁻¹ • (a - algebraMap K A (χ a)), ?_, ?_⟩
    · simp [map_smul, map_sub, AlgHom.commutes, smul_eq_mul, inv_mul_cancel₀ hdiff]
    · simp [map_smul, map_sub, AlgHom.commutes]
  choose b hb₀ hb using fun (χ : A →ₐ[K] K) (h : χ ≠ χ₀) ↦ hsep χ h
  let f : (A →ₐ[K] K) → A := fun χ ↦ if h : χ ≠ χ₀ then b χ h else 1
  refine ⟨∏ χ ∈ S.erase χ₀, f χ, ?_, ?_⟩
  · rw [map_prod]
    refine Finset.prod_eq_one fun χ hχ ↦ ?_
    have hne : χ ≠ χ₀ := (Finset.mem_erase.mp hχ).1
    dsimp only [f]
    split_ifs
    exact hb₀ χ hne
  · intro χ hχ hne
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hχ⟩) ?_
    dsimp only [f]
    split_ifs
    exact hb χ hne

/-- **Spectral isolation for finite sums of algebra characters**: if two finite weighted sums of
$K$-algebra characters $A \to_K K$ agree on all $h \in A$, then for every character $\chi_0$, the
sum of weights over the $\chi_0$-fiber is the same on both sides. -/
theorem algHom_spectral_isolation {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
    [DecidableEq (A →ₐ[K] K)]
    (sI : Finset I) (sJ : Finset J)
    (χI : I → (A →ₐ[K] K)) (χJ : J → (A →ₐ[K] K))
    (c : I → K) (d : J → K)
    (htrace : ∀ h : A, ∑ j ∈ sJ, d j * χJ j h = ∑ i ∈ sI, c i * χI i h)
    (χ₀ : A →ₐ[K] K) :
    ∑ j ∈ sJ.filter (fun j ↦ χJ j = χ₀), d j =
      ∑ i ∈ sI.filter (fun i ↦ χI i = χ₀), c i := by
  let S : Finset (A →ₐ[K] K) := sI.image χI ∪ sJ.image χJ
  obtain ⟨h, hχ₀, hvan⟩ := exists_algHom_separator S χ₀
  have hlhs : ∑ j ∈ sJ, d j * χJ j h = ∑ j ∈ sJ.filter (fun j ↦ χJ j = χ₀), d j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hEq : χJ j = χ₀
    · simp [hEq, hχ₀]
    · have hmem : χJ j ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem χJ hj)
      simp [hEq, hvan _ hmem hEq]
  have hrhs : ∑ i ∈ sI, c i * χI i h = ∑ i ∈ sI.filter (fun i ↦ χI i = χ₀), c i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hEq : χI i = χ₀
    · simp [hEq, hχ₀]
    · have hmem : χI i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem χI hi)
      simp [hEq, hvan _ hmem hEq]
  rw [← hlhs, ← hrhs]
  exact htrace h

/-- If a finite weighted sum of algebra characters vanishes identically on $A$, then every fiber
sum vanishes. -/
theorem sum_algHom_eq_zero_imp_fiber_zero {K A I : Type*} [Field K] [CommRing A] [Algebra K A]
    [DecidableEq (A →ₐ[K] K)]
    (sI : Finset I) (χI : I → (A →ₐ[K] K)) (c : I → K)
    (hzero : ∀ h : A, ∑ i ∈ sI, c i * χI i h = 0) (χ₀ : A →ₐ[K] K) :
    ∑ i ∈ sI.filter (fun i ↦ χI i = χ₀), c i = 0 := by
  have hiso := algHom_spectral_isolation sI (∅ : Finset Empty) χI Empty.elim c Empty.elim
    (fun h ↦ by simpa using (hzero h).symm) χ₀
  simpa using hiso.symm

/-- **Artin–Dedekind linear independence of distinct algebra characters**: if $\chi_I$ is
injective on $s_I$ and $\sum_{i \in s_I} c_i \chi_I(i)(h) = 0$ for all $h \in A$, then $c_i = 0$
for all $i \in s_I$. -/
theorem sum_algHom_eq_zero_imp_coeff_zero {K A I : Type*} [Field K] [CommRing A] [Algebra K A]
    (sI : Finset I) (χI : I → (A →ₐ[K] K)) (c : I → K)
    (hinj : Set.InjOn χI sI)
    (hzero : ∀ h : A, ∑ i ∈ sI, c i * χI i h = 0) :
    ∀ i ∈ sI, c i = 0 := by
  classical
  intro i hi
  have hfib := sum_algHom_eq_zero_imp_fiber_zero sI χI c hzero (χI i)
  have hfilt : sI.filter (fun i' ↦ χI i' = χI i) = {i} := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi', hEq⟩ ↦ hinj hi' hi hEq, fun hEq ↦ by subst hEq; exact ⟨hi, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton] at hfib
  exact hfib

/-- When $\chi_J$ is injective on $s_J$, spectral isolation recovers each individual weight
$d(j_0)$ as the $\chi_I$-fiber sum over $\chi_J(j_0)$. -/
theorem algHom_spectral_isolation_of_injOn {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
    [DecidableEq (A →ₐ[K] K)]
    (sI : Finset I) (sJ : Finset J)
    (χI : I → (A →ₐ[K] K)) (χJ : J → (A →ₐ[K] K))
    (c : I → K) (d : J → K)
    (htrace : ∀ h : A, ∑ j ∈ sJ, d j * χJ j h = ∑ i ∈ sI, c i * χI i h)
    (hinj : Set.InjOn χJ sJ) {j₀ : J} (hj₀ : j₀ ∈ sJ) :
    d j₀ = ∑ i ∈ sI.filter (fun i ↦ χI i = χJ j₀), c i := by
  have hiso := algHom_spectral_isolation sI sJ χI χJ c d htrace (χJ j₀)
  have hfilt : sJ.filter (fun j ↦ χJ j = χJ j₀) = {j₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hEq⟩ ↦ hinj hj hj₀ hEq, fun hEq ↦ by subst hEq; exact ⟨hj₀, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton] at hiso
  exact hiso

/-- When $\chi_J$ is injective on $s_J$, any character $\chi_0$ with nonzero $\chi_I$-fiber sum
occurs uniquely in $s_J$. -/
theorem exists_unique_of_algHom_trace_eq {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
    [DecidableEq (A →ₐ[K] K)]
    (sI : Finset I) (sJ : Finset J)
    (χI : I → (A →ₐ[K] K)) (χJ : J → (A →ₐ[K] K))
    (c : I → K) (d : J → K)
    (htrace : ∀ h : A, ∑ j ∈ sJ, d j * χJ j h = ∑ i ∈ sI, c i * χI i h)
    (hinj : Set.InjOn χJ sJ) (χ₀ : A →ₐ[K] K)
    (hne : ∑ i ∈ sI.filter (fun i ↦ χI i = χ₀), c i ≠ 0) :
    ∃! j₀, j₀ ∈ sJ ∧ χJ j₀ = χ₀ := by
  have hiso := algHom_spectral_isolation sI sJ χI χJ c d htrace χ₀
  have hnonempty : (sJ.filter (fun j ↦ χJ j = χ₀)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hiso
    exact hne hiso.symm
  obtain ⟨j₀, hj₀⟩ := hnonempty
  obtain ⟨hj₀_mem, hj₀_eq⟩ := Finset.mem_filter.mp hj₀
  refine ⟨j₀, ⟨hj₀_mem, hj₀_eq⟩, ?_⟩
  rintro j ⟨hj_mem, hj_eq⟩
  exact hinj hj_mem hj₀_mem (hj_eq.trans hj₀_eq.symm)

end SpectralSeparation

/-! ### Section 2: Global unramified places, Satake families, and base change -/

section GlobalPlacesAndSatake

/-- Splitting behavior of an unramified finite place of $F$ in a quadratic extension $E/F$. -/
inductive PlaceSplitting : Type
  | split
  | inert
  deriving DecidableEq

/-- Local Satake parameter carrier for quasi-split $U_{E/F}(n)$ at a place with splitting type
`t`: `GLSatakeParam n S` at split places and `UnitarySatakeParam n S` at inert places. -/
abbrev LocalUnitarySatake (n : ℕ) (S : Type v) [Monoid S] : PlaceSplitting → Type v
  | .split => GLSatakeParam n S
  | .inert => UnitarySatakeParam n S

/-- Local Satake parameter carrier for $\mathrm{Res}_{E/F} \mathrm{GL}_n$ at a place with
splitting type `t`: pairs `GLSatakeParam n S × GLSatakeParam n S` at split places and
`GLSatakeParam n S` at inert places. -/
abbrev LocalGLSatake (n : ℕ) (S : Type v) [Monoid S] : PlaceSplitting → Type v
  | .split => GLSatakeParam n S × GLSatakeParam n S
  | .inert => GLSatakeParam n S

/-- A global family of unramified Satake parameters for quasi-split $U_{E/F}(n)$ over an indexed
system of unramified places `splitting : Place → PlaceSplitting`. -/
abbrev UnitarySatakeFamily {Place : Type u} (splitting : Place → PlaceSplitting)
    (n : ℕ) (S : Type v) [Monoid S] : Type (max u v) :=
  ∀ v : Place, LocalUnitarySatake n S (splitting v)

/-- A global family of unramified Satake parameters for $\mathrm{GL}_n(\mathbb{A}_E)$ over an
indexed system of unramified places `splitting : Place → PlaceSplitting`. -/
abbrev GLSatakeFamily {Place : Type u} (splitting : Place → PlaceSplitting)
    (n : ℕ) (S : Type v) [Monoid S] : Type (max u v) :=
  ∀ v : Place, LocalGLSatake n S (splitting v)

/-- Local conjugate self-duality condition at a place of splitting type `t`. -/
def IsLocalConjugateSelfDual {n : ℕ} {S : Type*} [CommMonoid S] :
    ∀ t : PlaceSplitting, LocalGLSatake n S t → Prop
  | .split, p => IsSplitConjugateSelfDual p
  | .inert, s => glSatakeDual s = s

@[simp, grind =]
theorem isLocalConjugateSelfDual_split {n : ℕ} {S : Type*} [CommMonoid S]
    (p : GLSatakeParam n S × GLSatakeParam n S) :
    IsLocalConjugateSelfDual .split p ↔ IsSplitConjugateSelfDual p := (Iff.rfl)

@[simp, grind =]
theorem isLocalConjugateSelfDual_inert {n : ℕ} {S : Type*} [CommMonoid S]
    (s : GLSatakeParam n S) :
    IsLocalConjugateSelfDual .inert s ↔ glSatakeDual s = s := (Iff.rfl)

/-- A global $\mathrm{GL}_n(\mathbb{A}_E)$ Satake family is **conjugate self-dual** if it is
split-conjugate-self-dual at every split place and self-dual at every inert place. -/
def IsGlobalConjugateSelfDual {Place : Type u} {splitting : Place → PlaceSplitting}
    {n : ℕ} {S : Type*} [CommMonoid S] (s : GLSatakeFamily splitting n S) : Prop :=
  ∀ v : Place, IsLocalConjugateSelfDual (splitting v) (s v)

theorem isGlobalConjugateSelfDual_def {Place : Type u} {splitting : Place → PlaceSplitting}
    {n : ℕ} {S : Type*} [CommMonoid S] (s : GLSatakeFamily splitting n S) :
    IsGlobalConjugateSelfDual s ↔ ∀ v : Place, IsLocalConjugateSelfDual (splitting v) (s v) :=
  (Iff.rfl)

/-- Local unramified base change on Satake parameters at a place of splitting type `t`. -/
noncomputable def localBaseChange {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ) :
    ∀ t : PlaceSplitting, LocalUnitarySatake n S t → LocalGLSatake n S t
  | .split, s => splitBaseChangeSatake s
  | .inert, s => inertBaseChangeSatake n η s

@[simp, grind =]
theorem localBaseChange_split {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ)
    (s : GLSatakeParam n S) :
    localBaseChange n η .split s = splitBaseChangeSatake s := (rfl)

@[simp, grind =]
theorem localBaseChange_inert {S : Type*} [CommMonoid S] (n : ℕ) (η : Sˣ)
    (s : UnitarySatakeParam n S) :
    localBaseChange n η .inert s = inertBaseChangeSatake n η s := (rfl)

/-- **Global unramified base change** sending a $U_{E/F}(n)$ Satake family to a
$\mathrm{GL}_n(\mathbb{A}_E)$ Satake family using `splitBaseChangeSatake` at split places and
`inertBaseChangeSatake n η` at inert places. -/
noncomputable def globalUnramifiedBaseChange {Place : Type u} (splitting : Place → PlaceSplitting)
    (n : ℕ) {S : Type*} [CommMonoid S] (η : Sˣ) (s : UnitarySatakeFamily splitting n S) :
    GLSatakeFamily splitting n S :=
  fun v ↦ localBaseChange n η (splitting v) (s v)

@[simp, grind =]
theorem globalUnramifiedBaseChange_apply {Place : Type u} (splitting : Place → PlaceSplitting)
    (n : ℕ) {S : Type*} [CommMonoid S] (η : Sˣ) (s : UnitarySatakeFamily splitting n S)
    (v : Place) :
    globalUnramifiedBaseChange splitting n η s v = localBaseChange n η (splitting v) (s v) :=
  (rfl)

theorem isLocalConjugateSelfDual_localBaseChange {S : Type*} [CommMonoid S] {n : ℕ} {η : Sˣ}
    (hη : η ^ 2 = 1) (t : PlaceSplitting) (s : LocalUnitarySatake n S t) :
    IsLocalConjugateSelfDual t (localBaseChange n η t s) := by
  cases t with
  | split => exact isSplitConjugateSelfDual_splitBaseChangeSatake s
  | inert => exact glSatakeDual_inertBaseChangeSatake_eq_self hη s

/-- For $\eta^2 = 1$ (including standard $\eta = 1$ and $\mu$-twisted $\eta = -1$ base change),
the global unramified base change of every unitary Satake family is conjugate self-dual. -/
theorem isGlobalConjugateSelfDual_globalUnramifiedBaseChange {Place : Type u}
    {splitting : Place → PlaceSplitting} {S : Type*} [CommMonoid S] {n : ℕ} {η : Sˣ}
    (hη : η ^ 2 = 1) (s : UnitarySatakeFamily splitting n S) :
    IsGlobalConjugateSelfDual (globalUnramifiedBaseChange splitting n η s) :=
  fun v ↦ isLocalConjugateSelfDual_localBaseChange hη (splitting v) (s v)

/-- Local unramified character twist at a place of splitting type `t`: a pair `(c₁, c₂) : kˣ × kˣ`
at a split place and a single unit `c : kˣ` at an inert place. -/
abbrev LocalTwist (k : Type v) [Monoid k] : PlaceSplitting → Type v
  | .split => kˣ × kˣ
  | .inert => kˣ

/-- Local twisted inverse $L$-polynomial of a $\mathrm{GL}_n(E_v)$ Satake parameter at a place of
splitting type `t`. -/
noncomputable def localGLInvLPoly {n : ℕ} {k : Type*} [CommRing k] :
    ∀ t : PlaceSplitting, LocalGLSatake n k t → LocalTwist k t → k[X]
  | .split, p, c =>
      glSatakeInvLPoly (glSatakeTwist c.1 p.1) * glSatakeInvLPoly (glSatakeTwist c.2 p.2)
  | .inert, s, c =>
      glSatakeInvLPoly (glSatakeTwist c s)

@[simp, grind =]
theorem localGLInvLPoly_split {n : ℕ} {k : Type*} [CommRing k]
    (p : GLSatakeParam n k × GLSatakeParam n k) (c : kˣ × kˣ) :
    localGLInvLPoly .split p c =
      glSatakeInvLPoly (glSatakeTwist c.1 p.1) * glSatakeInvLPoly (glSatakeTwist c.2 p.2) :=
  (rfl)

@[simp, grind =]
theorem localGLInvLPoly_inert {n : ℕ} {k : Type*} [CommRing k]
    (s : GLSatakeParam n k) (c : kˣ) :
    localGLInvLPoly .inert s c = glSatakeInvLPoly (glSatakeTwist c s) := (rfl)

/-- Local twisted unitary base-change inverse $L$-polynomial at a place of splitting type `t`. -/
noncomputable def localUnitaryBaseChangeInvLPoly {n : ℕ} {k : Type*} [CommRing k] (η : kˣ) :
    ∀ t : PlaceSplitting, LocalUnitarySatake n k t → LocalTwist k t → k[X]
  | .split, s, c =>
      glSatakeInvLPoly (glSatakeTwist c.1 s) *
        glSatakeInvLPoly (glSatakeTwist c.2 (glSatakeDual s))
  | .inert, s, c =>
      unitaryBaseChangeInvLPoly n (c * η) s

@[simp, grind =]
theorem localUnitaryBaseChangeInvLPoly_split {n : ℕ} {k : Type*} [CommRing k] (η : kˣ)
    (s : GLSatakeParam n k) (c : kˣ × kˣ) :
    localUnitaryBaseChangeInvLPoly η .split s c =
      glSatakeInvLPoly (glSatakeTwist c.1 s) *
        glSatakeInvLPoly (glSatakeTwist c.2 (glSatakeDual s)) := (rfl)

@[simp, grind =]
theorem localUnitaryBaseChangeInvLPoly_inert {n : ℕ} {k : Type*} [CommRing k] (η : kˣ)
    (s : UnitarySatakeParam n k) (c : kˣ) :
    localUnitaryBaseChangeInvLPoly η .inert s c = unitaryBaseChangeInvLPoly n (c * η) s := (rfl)

theorem localGLInvLPoly_localBaseChange {n : ℕ} {k : Type*} [CommRing k] (η : kˣ)
    (t : PlaceSplitting) (s : LocalUnitarySatake n k t) (c : LocalTwist k t) :
    localGLInvLPoly t (localBaseChange n η t s) c = localUnitaryBaseChangeInvLPoly η t s c := by
  cases t with
  | split => exact splitBaseChange_invLPoly s c.1 c.2
  | inert => exact inertBaseChange_invLPoly n η c s

/-- **Exact global local $L$-factor matching**: at every unramified split or inert place $v$ and
for every local unramified twist $c$, the twisted inverse $L$-polynomial of
`globalUnramifiedBaseChange splitting n η s` equals the unitary base-change inverse
$L$-polynomial of `s`. -/
theorem localGLInvLPoly_globalUnramifiedBaseChange {Place : Type u}
    {splitting : Place → PlaceSplitting} {n : ℕ} {k : Type*} [CommRing k] (η : kˣ)
    (s : UnitarySatakeFamily splitting n k) (v : Place) (c : LocalTwist k (splitting v)) :
    localGLInvLPoly (splitting v) (globalUnramifiedBaseChange splitting n η s v) c =
      localUnitaryBaseChangeInvLPoly η (splitting v) (s v) c :=
  localGLInvLPoly_localBaseChange η (splitting v) (s v) c

private lemma localBaseChange_injective_of_split {S : Type*} [CommMonoid S] {n : ℕ} {η : Sˣ}
    {t : PlaceSplitting} (ht : t = .split) {x₁ x₂ : LocalUnitarySatake n S t}
    (h : localBaseChange n η t x₁ = localBaseChange n η t x₂) : x₁ = x₂ := by
  subst ht
  exact splitBaseChangeSatake_injective h

/-- If two unitary Satake families have the same global unramified base change, then their local
parameters coincide at every split place. -/
theorem eq_at_split_of_globalUnramifiedBaseChange_eq {Place : Type u}
    {splitting : Place → PlaceSplitting} {n : ℕ} {S : Type*} [CommMonoid S] {η : Sˣ}
    {s₁ s₂ : UnitarySatakeFamily splitting n S}
    (h : globalUnramifiedBaseChange splitting n η s₁ =
      globalUnramifiedBaseChange splitting n η s₂)
    {v : Place} (hv : splitting v = .split) :
    s₁ v = s₂ v :=
  localBaseChange_injective_of_split hv (congrFun h v)

end GlobalPlacesAndSatake

/-! ### Section 3: Global spherical Hecke algebra, transfer $b^S$, and character rigidity -/

section GlobalHeckeAlgebra

/-- The local spherical Hecke algebra of $\mathrm{GL}_n$ with coefficients in $R$. -/
abbrev GLHeckeAlg (n : ℕ) (R : Type*) [CommSemiring R] : Type _ :=
  HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (Multiplicative (Fin n → ℤ))

/-- The local inert spherical Hecke algebra of quasi-split $U_n$ with coefficients in $R$. -/
abbrev UnitaryHeckeAlg (n : ℕ) (R : Type*) [CommSemiring R] : Type _ :=
  HeckeCosetModule.wInvariantSubalgebra (SignedPerm (n / 2)) R (Multiplicative (Fin (n / 2) → ℤ))

/-- Local spherical Hecke generators for $\mathrm{GL}_n(E_v)$ at a place of splitting type `t`. -/
abbrev LocalGLHecke (n : ℕ) (R : Type*) [CommSemiring R] : PlaceSplitting → Type _
  | .split => GLHeckeAlg n R × GLHeckeAlg n R
  | .inert => GLHeckeAlg n R

/-- Local spherical Hecke generators for $U_n(F_v)$ at a place of splitting type `t`. -/
abbrev LocalUnitaryHecke (n : ℕ) (R : Type*) [CommSemiring R] : PlaceSplitting → Type _
  | .split => GLHeckeAlg n R
  | .inert => UnitaryHeckeAlg n R

/-- The **global unramified spherical Hecke algebra** for $\mathrm{GL}_n(\mathbb{A}_E)$ over
`splitting`, realized as the commutative polynomial $R$-algebra generated by the local spherical
Hecke elements at all places $v$. -/
abbrev GlobalSphericalHecke {Place : Type u} (splitting : Place → PlaceSplitting) (n : ℕ)
    (R : Type*) [CommSemiring R] : Type _ :=
  MvPolynomial (Σ v : Place, LocalGLHecke n R (splitting v)) R

/-- The **global unramified spherical Hecke algebra** for $U_{E/F}(n)(\mathbb{A}_F)$ over
`splitting`. -/
abbrev GlobalUnitaryHecke {Place : Type u} (splitting : Place → PlaceSplitting) (n : ℕ)
    (R : Type*) [CommSemiring R] : Type _ :=
  MvPolynomial (Σ v : Place, LocalUnitaryHecke n R (splitting v)) R

/-- Local spherical Hecke base-change transfer at a place of splitting type `t`. -/
noncomputable def localHeckeTransfer {R : Type*} [CommSemiring R] (n : ℕ) (η : Rˣ) :
    ∀ t : PlaceSplitting, LocalGLHecke n R t → LocalUnitaryHecke n R t
  | .split, p => splitHeckeTransfer p.1 p.2
  | .inert, p => inertHeckeTransfer n η p

@[simp, grind =]
theorem localHeckeTransfer_split {R : Type*} [CommSemiring R] (n : ℕ) (η : Rˣ)
    (p : GLHeckeAlg n R × GLHeckeAlg n R) :
    localHeckeTransfer n η .split p = splitHeckeTransfer p.1 p.2 := (rfl)

@[simp, grind =]
theorem localHeckeTransfer_inert {R : Type*} [CommSemiring R] (n : ℕ) (η : Rˣ)
    (p : GLHeckeAlg n R) :
    localHeckeTransfer n η .inert p = inertHeckeTransfer n η p := (rfl)

/-- **Global spherical Hecke base-change transfer**
$b^S : \mathcal{H}^S(\mathrm{GL}_n / E) \to_R \mathcal{H}^S(U_n / F)$ applying
`splitHeckeTransfer` at split places and `inertHeckeTransfer n η` at inert places. -/
noncomputable def globalHeckeTransfer {Place : Type u} (splitting : Place → PlaceSplitting)
    (n : ℕ) {R : Type*} [CommSemiring R] (η : Rˣ) :
    GlobalSphericalHecke splitting n R →ₐ[R] GlobalUnitaryHecke splitting n R :=
  MvPolynomial.aeval fun x ↦ MvPolynomial.X ⟨x.1, localHeckeTransfer n η (splitting x.1) x.2⟩

@[simp, grind =]
theorem globalHeckeTransfer_X {Place : Type u} (splitting : Place → PlaceSplitting) (n : ℕ)
    {R : Type*} [CommSemiring R] (η : Rˣ)
    (v : Place) (p : LocalGLHecke n R (splitting v)) :
    globalHeckeTransfer splitting n η (MvPolynomial.X ⟨v, p⟩) =
      MvPolynomial.X ⟨v, localHeckeTransfer n η (splitting v) p⟩ :=
  MvPolynomial.aeval_X _ _

/-- Local Satake evaluation of a $\mathrm{GL}_n(E_v)$ Satake parameter on a local Hecke
element. -/
noncomputable def localEvalGL {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] {n : ℕ} :
    ∀ t : PlaceSplitting, LocalGLSatake n S t → LocalGLHecke n R t → S
  | .split, s, p =>
      satakeCharHom R s.1 p.1 * satakeCharHom R s.2 p.2
  | .inert, s, p =>
      satakeCharHom R s p

@[simp, grind =]
theorem localEvalGL_split {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] {n : ℕ}
    (s : GLSatakeParam n S × GLSatakeParam n S) (p : GLHeckeAlg n R × GLHeckeAlg n R) :
    localEvalGL .split s p =
      satakeCharHom R s.1 p.1 * satakeCharHom R s.2 p.2 :=
  (rfl)

@[simp, grind =]
theorem localEvalGL_inert {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] {n : ℕ}
    (s : GLSatakeParam n S) (p : GLHeckeAlg n R) :
    localEvalGL .inert s p = satakeCharHom R s p := (rfl)

/-- Local Satake evaluation of a $U_n(F_v)$ Satake parameter on a local unitary Hecke element. -/
noncomputable def localEvalUnitary {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    {n : ℕ} :
    ∀ t : PlaceSplitting, LocalUnitarySatake n S t → LocalUnitaryHecke n R t → S
  | .split, s, p => satakeCharHom R s p
  | .inert, s, p => satakeCharHom R s p

@[simp, grind =]
theorem localEvalUnitary_split {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] {n : ℕ}
    (s : GLSatakeParam n S) (p : GLHeckeAlg n R) :
    localEvalUnitary .split s p = satakeCharHom R s p := (rfl)

@[simp, grind =]
theorem localEvalUnitary_inert {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] {n : ℕ}
    (s : UnitarySatakeParam n S) (p : UnitaryHeckeAlg n R) :
    localEvalUnitary .inert s p = satakeCharHom R s p := (rfl)

/-- Global Satake character homomorphism $\Theta_{\mathrm{GL}}(s) : \mathcal{H}^S(\mathrm{GL}_n/E)
\to_R S$ attached to a global $\mathrm{GL}_n(\mathbb{A}_E)$ Satake family `s`. -/
noncomputable def evalGLHecke {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    (R : Type*) {S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (s : GLSatakeFamily splitting n S) :
    GlobalSphericalHecke splitting n R →ₐ[R] S :=
  MvPolynomial.aeval fun x ↦ localEvalGL (splitting x.1) (s x.1) x.2

@[simp, grind =]
theorem evalGLHecke_X {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    (R : Type*) {S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (s : GLSatakeFamily splitting n S) (v : Place) (p : LocalGLHecke n R (splitting v)) :
    evalGLHecke R s (MvPolynomial.X ⟨v, p⟩) = localEvalGL (splitting v) (s v) p :=
  MvPolynomial.aeval_X _ _

/-- Global Satake character homomorphism $\Theta_U(s) : \mathcal{H}^S(U_n/F) \to_R S$ attached to
a global $U_{E/F}(n)$ Satake family `s`. -/
noncomputable def evalUnitaryHecke {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    (R : Type*) {S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (s : UnitarySatakeFamily splitting n S) :
    GlobalUnitaryHecke splitting n R →ₐ[R] S :=
  MvPolynomial.aeval fun x ↦ localEvalUnitary (splitting x.1) (s x.1) x.2

@[simp, grind =]
theorem evalUnitaryHecke_X {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    (R : Type*) {S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (s : UnitarySatakeFamily splitting n S) (v : Place) (p : LocalUnitaryHecke n R (splitting v)) :
    evalUnitaryHecke R s (MvPolynomial.X ⟨v, p⟩) = localEvalUnitary (splitting v) (s v) p :=
  MvPolynomial.aeval_X _ _

/-- The pulled-back unitary Satake character $\Theta_U(s) \circ b^S :
\mathcal{H}^S(\mathrm{GL}_n / E) \to_R S$. -/
noncomputable def evalUnitaryBaseChangeHecke {Place : Type u} {splitting : Place → PlaceSplitting}
    {n : ℕ} (R : Type*) {S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (η : Rˣ) (s : UnitarySatakeFamily splitting n S) :
    GlobalSphericalHecke splitting n R →ₐ[R] S :=
  (evalUnitaryHecke R s).comp (globalHeckeTransfer splitting n η)

@[simp, grind =]
theorem evalUnitaryBaseChangeHecke_apply {Place : Type u} {splitting : Place → PlaceSplitting}
    {n : ℕ} (R : Type*) {S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (η : Rˣ) (s : UnitarySatakeFamily splitting n S) (h : GlobalSphericalHecke splitting n R) :
    evalUnitaryBaseChangeHecke R η s h =
      evalUnitaryHecke R s (globalHeckeTransfer splitting n η h) := (rfl)

theorem localEvalUnitary_localHeckeTransfer {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] (n : ℕ) (η : Rˣ) (t : PlaceSplitting)
    (s : LocalUnitarySatake n S t) (p : LocalGLHecke n R t) :
    localEvalUnitary t s (localHeckeTransfer n η t p) =
      localEvalGL t (localBaseChange n (Units.map (algebraMap R S).toMonoidHom η) t s) p := by
  cases t with
  | split =>
      exact satakeCharHom_splitHeckeTransfer s p.1 p.2
  | inert =>
      exact (satakeCharHom_inertBaseChangeSatake n η s p).symm

/-- **Exact global Hecke transfer duality**: pulling back the unitary Satake character along
`globalHeckeTransfer splitting n η` equals the $\mathrm{GL}_n$ Satake character of
`globalUnramifiedBaseChange`. -/
theorem evalUnitaryHecke_comp_globalHeckeTransfer {Place : Type u}
    {splitting : Place → PlaceSplitting} {n : ℕ} (R : Type*) {S : Type*} [CommSemiring R]
    [CommRing S] [Algebra R S] (η : Rˣ) (s : UnitarySatakeFamily splitting n S) :
    (evalUnitaryHecke R s).comp (globalHeckeTransfer splitting n η) =
      evalGLHecke R
        (globalUnramifiedBaseChange splitting n (Units.map (algebraMap R S).toMonoidHom η) s) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨v, p⟩
  simp only [AlgHom.comp_apply, globalHeckeTransfer_X, evalUnitaryHecke_X, evalGLHecke_X,
    globalUnramifiedBaseChange_apply]
  exact localEvalUnitary_localHeckeTransfer n η (splitting v) (s v) p

/-- Specialized global Hecke transfer duality when base and coefficient rings coincide. -/
theorem evalUnitaryBaseChangeHecke_eq_evalGLHecke {Place : Type u}
    {splitting : Place → PlaceSplitting} {n : ℕ} {K : Type*} [CommRing K]
    (η : Kˣ) (s : UnitarySatakeFamily splitting n K) :
    evalUnitaryBaseChangeHecke K η s =
      evalGLHecke K (globalUnramifiedBaseChange splitting n η s) := by
  have h := evalUnitaryHecke_comp_globalHeckeTransfer (splitting := splitting) (n := n)
    K (S := K) η s
  have hη : Units.map (algebraMap K K).toMonoidHom η = η := by
    ext; rfl
  simpa only [evalUnitaryBaseChangeHecke, hη] using h

private lemma localEvalGL_injective {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
    (t : PlaceSplitting) {s₁ s₂ : LocalGLSatake n k t}
    (h : ∀ p : LocalGLHecke n k t, localEvalGL t s₁ p = localEvalGL t s₂ p) :
    s₁ = s₂ := by
  cases t with
  | split =>
      apply Prod.ext
      · apply satakeCharHom_injective (k := k)
        apply AlgHom.ext; intro p
        have hp := h (p, 1)
        change satakeCharHom k s₁.1 p *
            satakeCharHom k s₁.2 1 =
          satakeCharHom k s₂.1 p *
            satakeCharHom k s₂.2 1 at hp
        simpa [map_one] using hp
      · apply satakeCharHom_injective (k := k)
        apply AlgHom.ext; intro q
        have hq := h (1, q)
        change satakeCharHom k s₁.1 1 *
            satakeCharHom k s₁.2 q =
          satakeCharHom k s₂.1 1 *
            satakeCharHom k s₂.2 q at hq
        simpa [map_one] using hq
  | inert =>
      apply satakeCharHom_injective (k := k)
      apply AlgHom.ext; intro p
      exact h p

/-- **Global Satake character rigidity for $\mathrm{GL}_n(\mathbb{A}_E)$**: over any integral
domain $k$, two global Satake families inducing the same character on
`GlobalSphericalHecke splitting n k` are equal at every unramified place. -/
theorem evalGLHecke_injective {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    {k : Type*} [CommRing k] [IsDomain k] :
    Function.Injective (evalGLHecke (splitting := splitting) (n := n) k (S := k)) := by
  intro s₁ s₂ h
  funext v
  refine localEvalGL_injective (splitting v) fun p ↦ ?_
  have hv := AlgHom.congr_fun h (MvPolynomial.X ⟨v, p⟩)
  simpa [evalGLHecke_X] using hv

private lemma localEvalUnitary_injective {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
    (t : PlaceSplitting) {s₁ s₂ : LocalUnitarySatake n k t}
    (h : ∀ p : LocalUnitaryHecke n k t, localEvalUnitary t s₁ p = localEvalUnitary t s₂ p) :
    s₁ = s₂ := by
  cases t with
  | split =>
      apply satakeCharHom_injective (k := k)
      apply AlgHom.ext; intro p
      exact h p
  | inert =>
      apply satakeCharHom_injective (k := k)
      apply AlgHom.ext; intro p
      exact h p

/-- **Global Satake character rigidity for $U_{E/F}(n)$**: over any integral domain $k$, two
global unitary Satake families inducing the same character on `GlobalUnitaryHecke splitting n k`
are equal at every unramified place. -/
theorem evalUnitaryHecke_injective {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    {k : Type*} [CommRing k] [IsDomain k] :
    Function.Injective (evalUnitaryHecke (splitting := splitting) (n := n) k (S := k)) := by
  intro s₁ s₂ h
  funext v
  refine localEvalUnitary_injective (splitting v) fun p ↦ ?_
  have hv := AlgHom.congr_fun h (MvPolynomial.X ⟨v, p⟩)
  simpa [evalUnitaryHecke_X] using hv

end GlobalHeckeAlgebra

/-! ### Section 4: Labesse simple global base-change theorem and converse descent -/

section LabesseGlobalBaseChange

/-- A **simple global trace comparison** between finite contributing sets of automorphic
representations of $U_{E/F}(n)$ and conjugate-self-dual automorphic representations of
$\mathrm{GL}_n(\mathbb{A}_E)$ over an unramified place system `splitting` with twist `η`. -/
structure SimpleGlobalTraceComparison {Place : Type u} (splitting : Place → PlaceSplitting)
    (n : ℕ) (K : Type v) [Field K] (η : Kˣ) (UIdx : Type w₁) (GLIdx : Type w₂) where
  /-- Finite support of contributing automorphic representations of $U_{E/F}(n)$. -/
  uSupport : Finset UIdx
  /-- Unramified Satake family of each contributing $U_{E/F}(n)$ representation. -/
  uSatake : UIdx → UnitarySatakeFamily splitting n K
  /-- Spectral trace weight (outside $S$) of each contributing $U_{E/F}(n)$ representation. -/
  uTrace : UIdx → K
  /-- Finite support of contributing automorphic representations of
  $\mathrm{GL}_n(\mathbb{A}_E)$. -/
  glSupport : Finset GLIdx
  /-- Unramified Satake family of each contributing $\mathrm{GL}_n(\mathbb{A}_E)$
  representation. -/
  glSatake : GLIdx → GLSatakeFamily splitting n K
  /-- Twisted spectral trace weight (outside $S$) of each contributing $\mathrm{GL}_n(\mathbb{A}_E)$
  representation. -/
  glTrace : GLIdx → K
  /-- Every contributing $\mathrm{GL}_n(\mathbb{A}_E)$ constituent is globally conjugate
  self-dual. -/
  glConjSelfDual : ∀ j ∈ glSupport, IsGlobalConjugateSelfDual (glSatake j)
  /-- Finite subset of cuspidal contributing $\mathrm{GL}_n(\mathbb{A}_E)$ constituents. -/
  glCuspidalSupport : Finset GLIdx
  /-- Every cuspidal constituent lies in `glSupport`. -/
  glCuspidalSupport_subset : glCuspidalSupport ⊆ glSupport
  /-- Simple global trace identity comparing twisted $\mathrm{GL}_n(\mathbb{A}_E)$ traces against
  $U_{E/F}(n)$ traces transferred by $b^S$. -/
  trace_eq :
    ∀ h : GlobalSphericalHecke splitting n K,
      ∑ j ∈ glSupport, glTrace j * evalGLHecke K (glSatake j) h =
        ∑ i ∈ uSupport,
          uTrace i * evalUnitaryHecke K (uSatake i) (globalHeckeTransfer splitting n η h)

namespace SimpleGlobalTraceComparison

variable {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ} {K : Type*} [Field K]
  {η : Kˣ} {UIdx GLIdx : Type*}

/-- **Strong multiplicity one** on the contributing $\mathrm{GL}_n(\mathbb{A}_E)$ spectrum:
distinct constituents in `glSupport` have distinct unramified Satake families. -/
def HasStrongMultiplicityOne
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx) : Prop :=
  Set.InjOn T.glSatake T.glSupport

theorem hasStrongMultiplicityOne_def
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx) :
    T.HasStrongMultiplicityOne ↔ Set.InjOn T.glSatake T.glSupport := (Iff.rfl)

/-- Total spectral trace weight of contributing $\mathrm{GL}_n(\mathbb{A}_E)$ constituents having
Satake family `s₀`. -/
noncomputable def glFiberTrace [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (s₀ : GLSatakeFamily splitting n K) : K :=
  ∑ j ∈ T.glSupport.filter (fun j ↦ T.glSatake j = s₀), T.glTrace j

theorem glFiberTrace_def [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (s₀ : GLSatakeFamily splitting n K) :
    T.glFiberTrace s₀ = ∑ j ∈ T.glSupport.filter (fun j ↦ T.glSatake j = s₀), T.glTrace j :=
  (rfl)

/-- Total spectral trace weight of contributing $U_{E/F}(n)$ constituents whose global unramified
base change equals `s₀`. -/
noncomputable def unitaryFiberTrace [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (s₀ : GLSatakeFamily splitting n K) : K :=
  ∑ i ∈ T.uSupport.filter (fun i ↦ globalUnramifiedBaseChange splitting n η (T.uSatake i) = s₀),
    T.uTrace i

theorem unitaryFiberTrace_def [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (s₀ : GLSatakeFamily splitting n K) :
    T.unitaryFiberTrace s₀ =
      ∑ i ∈ T.uSupport.filter
        (fun i ↦ globalUnramifiedBaseChange splitting n η (T.uSatake i) = s₀),
        T.uTrace i := (rfl)

end SimpleGlobalTraceComparison

/-- **Labesse spectral isolation**: in any simple global trace comparison, for every target
$\mathrm{GL}_n(\mathbb{A}_E)$ Satake family `s₀`, the sum of $\mathrm{GL}_n$ trace weights over
the `s₀`-fiber equals the sum of unitary trace weights over the base-change fiber of `s₀`. -/
theorem labesse_spectral_isolation {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    {K : Type*} [Field K] {η : Kˣ} {UIdx GLIdx : Type*}
    [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (s₀ : GLSatakeFamily splitting n K) :
    T.glFiberTrace s₀ = T.unitaryFiberTrace s₀ := by
  classical
  have htrace' :
      ∀ h : GlobalSphericalHecke splitting n K,
        ∑ j ∈ T.glSupport, T.glTrace j * evalGLHecke K (T.glSatake j) h =
          ∑ i ∈ T.uSupport,
            T.uTrace i *
              evalGLHecke K (globalUnramifiedBaseChange splitting n η (T.uSatake i)) h := by
    intro h
    rw [T.trace_eq h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdual := AlgHom.congr_fun
      (evalUnitaryBaseChangeHecke_eq_evalGLHecke (splitting := splitting) (n := n)
        η (T.uSatake i)) h
    simpa [evalUnitaryBaseChangeHecke_apply] using congrArg (T.uTrace i * ·) hdual
  have hiso := algHom_spectral_isolation T.uSupport T.glSupport
    (fun i ↦ evalGLHecke K (globalUnramifiedBaseChange splitting n η (T.uSatake i)))
    (fun j ↦ evalGLHecke K (T.glSatake j))
    T.uTrace T.glTrace htrace' (evalGLHecke K s₀)
  have hgl :
      T.glSupport.filter (fun j ↦ evalGLHecke K (T.glSatake j) = evalGLHecke K s₀) =
        T.glSupport.filter (fun j ↦ T.glSatake j = s₀) := by
    ext j
    simp only [Finset.mem_filter, evalGLHecke_injective.eq_iff]
  have hu :
      T.uSupport.filter (fun i ↦
          evalGLHecke K (globalUnramifiedBaseChange splitting n η (T.uSatake i)) =
            evalGLHecke K s₀) =
        T.uSupport.filter
          (fun i ↦ globalUnramifiedBaseChange splitting n η (T.uSatake i) = s₀) := by
    ext i
    simp only [Finset.mem_filter, evalGLHecke_injective.eq_iff]
  rw [SimpleGlobalTraceComparison.glFiberTrace_def,
    SimpleGlobalTraceComparison.unitaryFiberTrace_def, ← hgl, ← hu]
  exact hiso

/-- Under strong multiplicity one, the trace weight of any `j₀ ∈ T.glSupport` equals the unitary
fiber trace of `T.glSatake j₀`. -/
theorem labesse_glTrace_eq_unitaryFiberTrace {Place : Type u} {splitting : Place → PlaceSplitting}
    {n : ℕ} {K : Type*} [Field K] {η : Kˣ} {UIdx GLIdx : Type*}
    [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (hSMO : T.HasStrongMultiplicityOne) {j₀ : GLIdx} (hj₀ : j₀ ∈ T.glSupport) :
    T.glTrace j₀ = T.unitaryFiberTrace (T.glSatake j₀) := by
  have hiso := labesse_spectral_isolation T (T.glSatake j₀)
  rw [SimpleGlobalTraceComparison.glFiberTrace_def] at hiso
  have hfilt : T.glSupport.filter (fun j ↦ T.glSatake j = T.glSatake j₀) = {j₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hEq⟩ ↦ hSMO hj hj₀ hEq, fun hEq ↦ by subst hEq; exact ⟨hj₀, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton] at hiso
  exact hiso

/-- **Labesse simple global base-change theorem**: given strong multiplicity one on `glSupport`
and a unitary index `i₀` whose base-change fiber trace is nonzero, there exists a unique
`j₀ ∈ T.glSupport` matching `globalUnramifiedBaseChange splitting n η (T.uSatake i₀)`. -/
theorem labesse_simple_global_base_change {Place : Type u} {splitting : Place → PlaceSplitting}
    {n : ℕ} {K : Type*} [Field K] {η : Kˣ} {UIdx GLIdx : Type*}
    [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (hSMO : T.HasStrongMultiplicityOne) (i₀ : UIdx)
    (hne : T.unitaryFiberTrace (globalUnramifiedBaseChange splitting n η (T.uSatake i₀)) ≠ 0) :
    ∃! j₀, j₀ ∈ T.glSupport ∧
      T.glSatake j₀ = globalUnramifiedBaseChange splitting n η (T.uSatake i₀) := by
  set s₀ := globalUnramifiedBaseChange splitting n η (T.uSatake i₀)
  have hiso := labesse_spectral_isolation T s₀
  rw [SimpleGlobalTraceComparison.glFiberTrace_def] at hiso
  have hnonempty : (T.glSupport.filter (fun j ↦ T.glSatake j = s₀)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hiso
    exact hne hiso.symm
  obtain ⟨j₀, hj₀⟩ := hnonempty
  obtain ⟨hj₀_mem, hj₀_eq⟩ := Finset.mem_filter.mp hj₀
  refine ⟨j₀, ⟨hj₀_mem, hj₀_eq⟩, ?_⟩
  rintro j ⟨hj_mem, hj_eq⟩
  exact hSMO hj_mem hj₀_mem (hj_eq.trans hj₀_eq.symm)

/-- Full structural properties of the unique base-change lift `j₀` produced by
`labesse_simple_global_base_change`: trace matching, global conjugate self-duality, and exact
local twisted inverse $L$-polynomial matching at every split and inert place. -/
theorem labesse_simple_global_base_change_props {Place : Type u}
    {splitting : Place → PlaceSplitting} {n : ℕ} {K : Type*} [Field K] {η : Kˣ}
    {UIdx GLIdx : Type*} [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (hSMO : T.HasStrongMultiplicityOne) {i₀ : UIdx} {j₀ : GLIdx}
    (hj₀ : j₀ ∈ T.glSupport)
    (hmatch : T.glSatake j₀ = globalUnramifiedBaseChange splitting n η (T.uSatake i₀)) :
    T.glTrace j₀ = T.unitaryFiberTrace (globalUnramifiedBaseChange splitting n η (T.uSatake i₀)) ∧
      IsGlobalConjugateSelfDual (T.glSatake j₀) ∧
      ∀ (v : Place) (c : LocalTwist K (splitting v)),
        localGLInvLPoly (splitting v) (T.glSatake j₀ v) c =
          localUnitaryBaseChangeInvLPoly η (splitting v) (T.uSatake i₀ v) c := by
  refine ⟨?_, T.glConjSelfDual j₀ hj₀, ?_⟩
  · rw [← hmatch]
    exact labesse_glTrace_eq_unitaryFiberTrace T hSMO hj₀
  · intro v c
    rw [hmatch]
    exact localGLInvLPoly_globalUnramifiedBaseChange η (T.uSatake i₀) v c

/-- **Supercuspidal-at-split-place cuspidality criterion**: if the test function at an auxiliary
split place kills all non-cuspidal (properly parabolically induced) constituents (so every
non-cuspidal `j ∈ T.glSupport` has `T.glTrace j = 0`), then every base-change lift `j₀` of a
unitary constituent with nonzero fiber trace is cuspidal. -/
theorem labesse_simple_global_base_change_cuspidal {Place : Type u}
    {splitting : Place → PlaceSplitting} {n : ℕ} {K : Type*} [Field K] {η : Kˣ}
    {UIdx GLIdx : Type*} [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (hSMO : T.HasStrongMultiplicityOne)
    (hnoncusp : ∀ j ∈ T.glSupport, j ∉ T.glCuspidalSupport → T.glTrace j = 0)
    (i₀ : UIdx)
    (hne : T.unitaryFiberTrace (globalUnramifiedBaseChange splitting n η (T.uSatake i₀)) ≠ 0) :
    ∃! j₀, j₀ ∈ T.glSupport ∧
      T.glSatake j₀ = globalUnramifiedBaseChange splitting n η (T.uSatake i₀) ∧
      j₀ ∈ T.glCuspidalSupport := by
  obtain ⟨j₀, ⟨hj₀_mem, hj₀_eq⟩, hj₀_uniq⟩ :=
    labesse_simple_global_base_change T hSMO i₀ hne
  have htr : T.glTrace j₀ ≠ 0 := by
    rw [labesse_glTrace_eq_unitaryFiberTrace T hSMO hj₀_mem, hj₀_eq]
    exact hne
  have hcusp : j₀ ∈ T.glCuspidalSupport := by
    by_contra hnc
    exact htr (hnoncusp j₀ hj₀_mem hnc)
  refine ⟨j₀, ⟨hj₀_mem, hj₀_eq, hcusp⟩, ?_⟩
  rintro j ⟨hj_mem, hj_eq, _⟩
  exact hj₀_uniq j ⟨hj_mem, hj_eq⟩

/-- **Converse descent criterion**: under strong multiplicity one on `glSupport`, every
conjugate-self-dual constituent `j₀ ∈ T.glSupport` with nonzero twisted trace `T.glTrace j₀ ≠ 0`
descends to at least one contributing unitary constituent `i₀ ∈ T.uSupport` with nonzero trace
`T.uTrace i₀ ≠ 0` and matching global unramified base change. -/
theorem converse_descent_of_conjugate_self_dual {Place : Type u}
    {splitting : Place → PlaceSplitting} {n : ℕ} {K : Type*} [Field K] {η : Kˣ}
    {UIdx GLIdx : Type*}
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (hSMO : T.HasStrongMultiplicityOne) {j₀ : GLIdx} (hj₀ : j₀ ∈ T.glSupport)
    (htr : T.glTrace j₀ ≠ 0) :
    ∃ i₀ ∈ T.uSupport,
      globalUnramifiedBaseChange splitting n η (T.uSatake i₀) = T.glSatake j₀ ∧
      T.uTrace i₀ ≠ 0 := by
  classical
  have hfib : T.unitaryFiberTrace (T.glSatake j₀) ≠ 0 := by
    rw [← labesse_glTrace_eq_unitaryFiberTrace T hSMO hj₀]
    exact htr
  rw [SimpleGlobalTraceComparison.unitaryFiberTrace_def] at hfib
  obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfib
  obtain ⟨hi₀_supp, hi₀_eq⟩ := Finset.mem_filter.mp hi₀_mem
  exact ⟨i₀, hi₀_supp, hi₀_eq, hi₀_ne⟩

/-- When strong multiplicity one holds on both sides and all trace weights on both supports are
nonzero, the images of the two supports in `GLSatakeFamily splitting n K` coincide exactly. -/
theorem labesse_satake_image_eq {Place : Type u} {splitting : Place → PlaceSplitting} {n : ℕ}
    {K : Type*} [Field K] {η : Kˣ} {UIdx GLIdx : Type*}
    [DecidableEq (GLSatakeFamily splitting n K)]
    (T : SimpleGlobalTraceComparison splitting n K η UIdx GLIdx)
    (hSMO : T.HasStrongMultiplicityOne)
    (hUInj : Set.InjOn (fun i ↦ globalUnramifiedBaseChange splitting n η (T.uSatake i)) T.uSupport)
    (hUNz : ∀ i ∈ T.uSupport, T.uTrace i ≠ 0)
    (hGLNz : ∀ j ∈ T.glSupport, T.glTrace j ≠ 0) :
    T.glSupport.image T.glSatake =
      T.uSupport.image (fun i ↦ globalUnramifiedBaseChange splitting n η (T.uSatake i)) := by
  ext s
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi, heq, _⟩ :=
      converse_descent_of_conjugate_self_dual T hSMO hj (hGLNz j hj)
    exact ⟨i, hi, heq⟩
  · rintro ⟨i, hi, rfl⟩
    have hfilt :
        T.uSupport.filter
          (fun i' ↦ globalUnramifiedBaseChange splitting n η (T.uSatake i') =
            globalUnramifiedBaseChange splitting n η (T.uSatake i)) = {i} := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hi', hEq⟩ ↦ hUInj hi' hi hEq, fun hEq ↦ by subst hEq; exact ⟨hi, rfl⟩⟩
    have hne : T.unitaryFiberTrace (globalUnramifiedBaseChange splitting n η (T.uSatake i)) ≠ 0 :=
      by
        rw [SimpleGlobalTraceComparison.unitaryFiberTrace_def, hfilt, Finset.sum_singleton]
        exact hUNz i hi
    obtain ⟨j, ⟨hj, heq⟩, _⟩ := labesse_simple_global_base_change T hSMO i hne
    exact ⟨j, hj, heq⟩

end LabesseGlobalBaseChange

/-! ### Section 5: Concrete non-vacuous instantiation on a split-and-inert place system -/

section ConcreteInstantiation

/-- A concrete two-place splitting assignment on `Bool` with one split place (`true`) and one
inert place (`false`). -/
@[expose] def twoPlaceSplitting : Bool → PlaceSplitting
  | true => .split
  | false => .inert

private noncomputable def scalarGLSatake (c : ℚˣ) : GLSatakeParam 2 ℚ :=
  SatakeOrbit.mk (W := Equiv.Perm (Fin 2)) (charOfTuple fun _ : Fin 2 ↦ c)

private noncomputable def scalarUnitarySatake (c : ℚˣ) : UnitarySatakeParam 2 ℚ :=
  SatakeOrbit.mk (W := SignedPerm (2 / 2)) (charOfTuple fun _ : Fin 1 ↦ c)

private lemma glSatakeInvLPoly_scalarGLSatake_eval_one (c : ℚˣ) :
    (glSatakeInvLPoly (scalarGLSatake c)).eval 1 = (1 - (c : ℚ)) ^ 2 := by
  rw [scalarGLSatake, glSatakeInvLPoly_mk, satakeInvLPoly_def]
  simp only [Fin.prod_univ_two, charOfTuple_stdCoweight, eval_mul, eval_sub, eval_one, eval_C,
    eval_X, mul_one, sq]

private lemma scalarGLSatake_ne_of_eval {c₁ c₂ : ℚˣ}
    (h : (1 - (c₁ : ℚ)) ^ 2 ≠ (1 - (c₂ : ℚ)) ^ 2) :
    scalarGLSatake c₁ ≠ scalarGLSatake c₂ := by
  intro hEq
  apply h
  rw [← glSatakeInvLPoly_scalarGLSatake_eval_one, ← glSatakeInvLPoly_scalarGLSatake_eval_one, hEq]

private noncomputable def twoPlaceUnitaryFamily (c : ℚˣ) :
    UnitarySatakeFamily twoPlaceSplitting 2 ℚ
  | true => scalarGLSatake c
  | false => scalarUnitarySatake c

private lemma neg_one_rat_sq : (-1 : ℚˣ) ^ 2 = 1 := by
  ext; norm_num

private lemma twoPlaceBaseChange_ne {c₁ c₂ : ℚˣ}
    (h : (1 - (c₁ : ℚ)) ^ 2 ≠ (1 - (c₂ : ℚ)) ^ 2) :
    globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ) (twoPlaceUnitaryFamily c₁) ≠
      globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ) (twoPlaceUnitaryFamily c₂) := by
  intro hEq
  have hsplit := eq_at_split_of_globalUnramifiedBaseChange_eq hEq (v := true) rfl
  exact scalarGLSatake_ne_of_eval h hsplit

private def twoPlaceUParam : Fin 2 → ℚˣ
  | 0 => 1
  | 1 => Units.mk0 (2 : ℚ) (by norm_num)

private def twoPlaceGLParam : Fin 3 → ℚˣ
  | 0 => 1
  | 1 => Units.mk0 (2 : ℚ) (by norm_num)
  | 2 => Units.mk0 (3 : ℚ) (by norm_num)

private def twoPlaceUTrace : Fin 2 → ℚ
  | 0 => 3
  | 1 => 5

private def twoPlaceGLTrace : Fin 3 → ℚ
  | 0 => 3
  | 1 => 5
  | 2 => 0

/-- A concrete, non-vacuous `SimpleGlobalTraceComparison` for rank $n = 2$ and $\mu$-twisted base
change ($\eta = -1$) over `twoPlaceSplitting` (one split and one inert place), with two distinct
unitary constituents, two cuspidal $\mathrm{GL}_2$ lifts, and one non-cuspidal constituent of
vanishing trace. -/
noncomputable def twoPlaceTraceComparison :
    SimpleGlobalTraceComparison twoPlaceSplitting 2 ℚ (-1 : ℚˣ) (Fin 2) (Fin 3) where
  uSupport := Finset.univ
  uSatake i := twoPlaceUnitaryFamily (twoPlaceUParam i)
  uTrace := twoPlaceUTrace
  glSupport := Finset.univ
  glSatake j :=
    globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
      (twoPlaceUnitaryFamily (twoPlaceGLParam j))
  glTrace := twoPlaceGLTrace
  glConjSelfDual j _ :=
    isGlobalConjugateSelfDual_globalUnramifiedBaseChange neg_one_rat_sq _
  glCuspidalSupport := {0, 1}
  glCuspidalSupport_subset := Finset.subset_univ _
  trace_eq h := by
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    have h0 := AlgHom.congr_fun
      (evalUnitaryBaseChangeHecke_eq_evalGLHecke (splitting := twoPlaceSplitting) (n := 2)
        (-1 : ℚˣ) (twoPlaceUnitaryFamily (twoPlaceUParam 0))) h
    have h1 := AlgHom.congr_fun
      (evalUnitaryBaseChangeHecke_eq_evalGLHecke (splitting := twoPlaceSplitting) (n := 2)
        (-1 : ℚˣ) (twoPlaceUnitaryFamily (twoPlaceUParam 1))) h
    simp only [evalUnitaryBaseChangeHecke_apply] at h0 h1
    change twoPlaceGLTrace 0 * _ + twoPlaceGLTrace 1 * _ + twoPlaceGLTrace 2 * _ =
      twoPlaceUTrace 0 * _ + twoPlaceUTrace 1 * _
    simp only [twoPlaceGLTrace, twoPlaceUTrace, zero_mul, add_zero]
    rw [h0, h1]
    rfl

/-- `twoPlaceTraceComparison` satisfies strong multiplicity one (all three contributing
$\mathrm{GL}_2$ Satake families are pairwise distinct). -/
theorem twoPlaceTraceComparison_hasStrongMultiplicityOne :
    twoPlaceTraceComparison.HasStrongMultiplicityOne := by
  intro j₁ _ j₂ _ hEq
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceGLParam]))
  · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceGLParam]))
  · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceGLParam]))
  · rfl
  · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceGLParam]))
  · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceGLParam]))
  · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceGLParam]))
  · rfl

/-- End-to-end non-vacuity verification on `twoPlaceTraceComparison`: both unitary constituents
admit unique cuspidal global base-change lifts, the cuspidal $\mathrm{GL}_2$ constituent descends
to a unitary constituent, and the third constituent is genuinely non-cuspidal. -/
theorem twoPlaceTraceComparison_baseChange_and_descent :
    (∀ i : Fin 2, ∃! j : Fin 3,
        j ∈ twoPlaceTraceComparison.glSupport ∧
        twoPlaceTraceComparison.glSatake j =
          globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
            (twoPlaceTraceComparison.uSatake i) ∧
        j ∈ twoPlaceTraceComparison.glCuspidalSupport) ∧
    (∃ i : Fin 2, i ∈ twoPlaceTraceComparison.uSupport ∧
        globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
          (twoPlaceTraceComparison.uSatake i) = twoPlaceTraceComparison.glSatake 1 ∧
        twoPlaceTraceComparison.uTrace i ≠ 0) ∧
    (2 : Fin 3) ∉ twoPlaceTraceComparison.glCuspidalSupport := by
  classical
  have hSMO := twoPlaceTraceComparison_hasStrongMultiplicityOne
  have hnoncusp : ∀ j ∈ twoPlaceTraceComparison.glSupport,
      j ∉ twoPlaceTraceComparison.glCuspidalSupport → twoPlaceTraceComparison.glTrace j = 0 := by
    intro j _ hnc
    fin_cases j
    · exact absurd (by decide : (0 : Fin 3) ∈ twoPlaceTraceComparison.glCuspidalSupport) hnc
    · exact absurd (by decide : (1 : Fin 3) ∈ twoPlaceTraceComparison.glCuspidalSupport) hnc
    · rfl
  refine ⟨fun i ↦ ?_, ?_, by decide⟩
  · refine labesse_simple_global_base_change_cuspidal twoPlaceTraceComparison hSMO hnoncusp i ?_
    rw [SimpleGlobalTraceComparison.unitaryFiberTrace_def]
    fin_cases i
    · dsimp only
      have hfilt :
          twoPlaceTraceComparison.uSupport.filter (fun i' ↦
            globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
              (twoPlaceTraceComparison.uSatake i') =
            globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
              (twoPlaceTraceComparison.uSatake 0)) = {0} := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hEq⟩
          fin_cases i'
          · rfl
          · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceUParam]))
        · rintro rfl; exact ⟨Finset.mem_univ 0, rfl⟩
      change ∑ i' ∈ twoPlaceTraceComparison.uSupport.filter (fun i' ↦
          globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
            (twoPlaceTraceComparison.uSatake i') =
          globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
            (twoPlaceTraceComparison.uSatake 0)),
        twoPlaceTraceComparison.uTrace i' ≠ 0
      rw [hfilt, Finset.sum_singleton]
      norm_num [twoPlaceTraceComparison, twoPlaceUTrace]
    · dsimp only
      have hfilt :
          twoPlaceTraceComparison.uSupport.filter (fun i' ↦
            globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
              (twoPlaceTraceComparison.uSatake i') =
            globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
              (twoPlaceTraceComparison.uSatake 1)) = {1} := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hEq⟩
          fin_cases i'
          · exact absurd hEq (twoPlaceBaseChange_ne (by norm_num [twoPlaceUParam]))
          · rfl
        · rintro rfl; exact ⟨Finset.mem_univ 1, rfl⟩
      change ∑ i' ∈ twoPlaceTraceComparison.uSupport.filter (fun i' ↦
          globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
            (twoPlaceTraceComparison.uSatake i') =
          globalUnramifiedBaseChange twoPlaceSplitting 2 (-1 : ℚˣ)
            (twoPlaceTraceComparison.uSatake 1)),
        twoPlaceTraceComparison.uTrace i' ≠ 0
      rw [hfilt, Finset.sum_singleton]
      norm_num [twoPlaceTraceComparison, twoPlaceUTrace]
  · exact converse_descent_of_conjugate_self_dual twoPlaceTraceComparison hSMO
      (Finset.mem_univ 1) (by norm_num [twoPlaceTraceComparison, twoPlaceGLTrace])

end ConcreteInstantiation

end ConjugateSelfDualBaseChange
