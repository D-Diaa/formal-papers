/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.Derivation.DifferentialOperator

/-!
# Ideal-Quotient Jet Modules and Universal Factorization

Given a commutative ring $A$, an ideal $I \le A$, and an $A$-module $E$, the $k$-th jet vanishing
submodule $N^k_I(E) = I^{k+1} \cdot \top_E$ consists of elements vanishing to order $k$ along $I$,
and the quotient $\mathrm{J}^k_I(E) = E / (I^{k+1} \cdot \top_E)$ is the ideal-quotient $k$-jet
module of $E$ relative to $I$.

This module constructs ideal-quotient $k$-jet modules and universal $k$-jet projections, the
projective system of jet truncation maps and its exact kernel sequence, functorial pushforwards
along $A$-linear maps and equivalences, universal factorization of Grothendieck differential
operators of order at most $k$ into $I$-annihilated targets, the canonical $R$-linear equivalence
$\mathrm{Diff}^{\le k}_{A/R}(E, F) \simeq_R \mathrm{Hom}_R(\mathrm{J}^k_I(E), F)$ at an augmented
fiber, and the first-jet cotangent splitting $\mathrm{J}^1_I(A) \simeq_R R \times (I / I^2)$ using
`Ideal.Cotangent`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Ideal.jetSubmodule`, `PaperLib.Ideal.JetModule`, `PaperLib.Ideal.jetProj`: the $k$-th
  jet vanishing submodule $I^{k+1} \cdot \top \le E$, the ideal-quotient $k$-jet module
  $\mathrm{J}^k_I(E) = E / (I^{k+1} \cdot \top)$, and the universal $k$-jet projection
  $\mathrm{j}^k_I : E \to_A \mathrm{J}^k_I(E)$.
- `PaperLib.Ideal.jetProjMap`, `PaperLib.Ideal.jetTruncationSubmodule`: the projective system of
  jet truncation maps $\pi_{l, k} : \mathrm{J}^l_I(E) \to_A \mathrm{J}^k_I(E)$ for $k \le l$ and its
  kernel submodule.
- `PaperLib.Ideal.jetMap`, `PaperLib.Ideal.jetMapEquiv`: functorial pushforwards of
  $\mathrm{J}^k_I(-)$ along $A$-linear maps and $A$-linear equivalences.
- `PaperLib.Ideal.jetDesc`, `PaperLib.Ideal.jetUniversalEquiv`: universal descent of Grothendieck
  differential operators through $\mathrm{J}^k_I(E)$ and the canonical $R$-linear equivalence at an
  augmented fiber.
- `PaperLib.Ideal.firstJetCotangentEquiv`: the canonical $R$-linear first-jet splitting
  $\mathrm{J}^1_I(A) \simeq_R R \times \mathrm{Cotangent}(I)$ for an augmented $R$-algebra.

## Main results

- `PaperLib.Ideal.jetSubmodule_succ`, `PaperLib.Ideal.jetSubmodule_antitone`,
  `PaperLib.Ideal.jetSubmodule_mono`, `PaperLib.Ideal.subsingleton_jetModule_iff`,
  `PaperLib.Ideal.nontrivial_jetModule_iff`: filtration recursion, monotonicity, and quotient
  nontriviality characterization.
- `PaperLib.Ideal.jetProj_surjective`, `PaperLib.Ideal.jetProjMap_surjective`,
  `PaperLib.Ideal.jetProjMap_comp_jetProjMap`,
  `PaperLib.Ideal.ker_jetProjMap_eq_jetTruncationSubmodule`,
  `PaperLib.Ideal.exact_jetTruncationSubmodule_jetProjMap`: projective system compatibility and
  exactness of the truncation sequence.
- `PaperLib.Ideal.map_jetSubmodule_le`, `PaperLib.Ideal.jetMap_unique`,
  `PaperLib.Ideal.jetMap_comp`, `PaperLib.Ideal.jetProjMap_comp_jetMap`,
  `PaperLib.Ideal.jetMapEquiv_trans`: functoriality and naturality with jet truncations.
- `PaperLib.Ideal.apply_eq_zero_of_mem_differentialOperators_of_mem_jetSubmodule`,
  `PaperLib.Ideal.jetDesc_unique`, `PaperLib.Ideal.jetDesc_of_le`,
  `PaperLib.Ideal.comp_jetProj_mem_differentialOperators_of_ker_eq`: universal factorization of
  differential operators of order at most $k$ through ideal-quotient $k$-jets.
- `PaperLib.Ideal.firstJetCotangentEquiv_jetProj`,
  `PaperLib.Ideal.firstJetCotangentEquiv_symm_toCotangent`: evaluation and inverse formulas for the
  first-jet cotangent splitting.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Section 25, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics 150, Chapter 16, doi:10.1007/978-1-4612-5350-1, ISBN
  978-0-387-94268-1.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV. Étude locale des schémas
  et des morphismes de schémas (Quatrième partie)*, Publications Mathématiques de l'IHÉS **32**
  (1967), 5–361, §16.8.

## Tags

jet module, differential operator, ideal quotient, cotangent module, augmentation
-/

public section

namespace PaperLib.Ideal

/-! ### Ideal-quotient jet modules and projective truncations -/

section JetModuleBasic

variable {A : Type*} [CommRing A] (I : _root_.Ideal A)

/-- The $k$-th jet vanishing submodule $N^k_I(E) = I^{k + 1} \cdot \top \le E$ of an $A$-module
$E$ relative to an ideal $I \le A$. -/
def jetSubmodule (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) : Submodule A E :=
  (I ^ (k + 1)) • ⊤

/-- Explicit unfolding of `PaperLib.Ideal.jetSubmodule` as $(I^{k + 1}) \cdot \top$. -/
lemma jetSubmodule_def (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    jetSubmodule I E k = (I ^ (k + 1)) • ⊤ := by
  unfold jetSubmodule
  rfl

/-- Any scalar multiple $a \cdot e$ with $a \in I^{k + 1}$ belongs to `PaperLib.Ideal.jetSubmodule`.
-/
theorem smul_mem_jetSubmodule {E : Type*} [AddCommGroup E] [Module A E] {k : ℕ} {a : A}
    (ha : a ∈ I ^ (k + 1)) (e : E) :
    a • e ∈ jetSubmodule I E k := by
  rw [jetSubmodule_def]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

/-- Monotonicity of `PaperLib.Ideal.jetSubmodule` in the ideal $I$. -/
@[gcongr]
theorem jetSubmodule_mono {I J : _root_.Ideal A} (hIJ : I ≤ J) (E : Type*)
    [AddCommGroup E] [Module A E] (k : ℕ) :
    jetSubmodule I E k ≤ jetSubmodule J E k := by
  rw [jetSubmodule_def, jetSubmodule_def]
  exact Submodule.smul_mono_left (_root_.Ideal.pow_right_mono hIJ (k + 1))

/-- At order $k = 0$, the jet vanishing submodule equals $I \cdot \top$. -/
@[simp, grind =]
lemma jetSubmodule_zero (E : Type*) [AddCommGroup E] [Module A E] :
    jetSubmodule I E 0 = I • ⊤ := by
  rw [jetSubmodule_def, zero_add, pow_one]

/-- Recursive identity $N^{k + 1}_I(E) = I \cdot N^k_I(E)$ for the jet vanishing submodule. -/
theorem jetSubmodule_succ (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    jetSubmodule I E (k + 1) = I • jetSubmodule I E k := by
  rw [jetSubmodule_def, pow_succ', mul_smul, ← jetSubmodule_def]

/-- Antitonicity of the jet vanishing filtration: for $k \le l$, $N^l_I(E) \le N^k_I(E)$. -/
theorem jetSubmodule_antitone (E : Type*) [AddCommGroup E] [Module A E] {k l : ℕ} (hkl : k ≤ l) :
    jetSubmodule I E l ≤ jetSubmodule I E k := by
  rw [jetSubmodule_def, jetSubmodule_def]
  exact Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (Nat.add_le_add_right hkl 1))

/-- For $A$ viewed as an $A$-module over itself, $N^k_I(A) = I^{k + 1}$. -/
@[simp, grind =]
lemma jetSubmodule_self (k : ℕ) : jetSubmodule I A k = I ^ (k + 1) := by
  rw [jetSubmodule_def, _root_.Ideal.smul_eq_mul, _root_.Ideal.mul_top]

/-- For $A$ viewed as an $A$-module over itself, $N^k_I(A) \le I$. -/
lemma jetSubmodule_self_le (k : ℕ) : jetSubmodule I A k ≤ I := by
  rw [jetSubmodule_self]
  exact _root_.Ideal.pow_le_self (Nat.succ_ne_zero k)

/-- The ideal-quotient $k$-jet module $\mathrm{J}^k_I(E) = E / (I^{k + 1} \cdot \top)$ of an
$A$-module $E$ relative to an ideal $I \le A$. -/
abbrev JetModule (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) : Type _ :=
  E ⧸ jetSubmodule I E k

/-- The universal $k$-jet projection $\mathrm{j}^k_I : E \to_A \mathrm{J}^k_I(E)$ sending $e \in E$
to its $k$-jet congruence class modulo $I^{k + 1} \cdot \top$. -/
def jetProj (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) : E →ₗ[A] JetModule I E k :=
  (jetSubmodule I E k).mkQ

/-- Explicit unfolding of `PaperLib.Ideal.jetProj` as `(jetSubmodule I E k).mkQ`. -/
lemma jetProj_def (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    jetProj I E k = (jetSubmodule I E k).mkQ := by
  unfold jetProj
  rfl

/-- Applying `PaperLib.Ideal.jetProj` to $e \in E$ produces `Submodule.Quotient.mk e`. -/
lemma jetProj_apply {E : Type*} [AddCommGroup E] [Module A E] (k : ℕ) (e : E) :
    jetProj I E k e = Submodule.Quotient.mk e := by
  rw [jetProj_def, Submodule.mkQ_apply]

/-- Surjectivity of the universal $k$-jet projection `PaperLib.Ideal.jetProj`. -/
theorem jetProj_surjective (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    Function.Surjective (jetProj I E k) :=
  Submodule.mkQ_surjective (jetSubmodule I E k)

/-- The range of the universal $k$-jet projection `PaperLib.Ideal.jetProj` is $\top$. -/
@[simp]
lemma range_jetProj (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    LinearMap.range (jetProj I E k) = ⊤ :=
  Submodule.range_mkQ (jetSubmodule I E k)

/-- The kernel of `PaperLib.Ideal.jetProj` equals `PaperLib.Ideal.jetSubmodule`. -/
@[simp]
lemma ker_jetProj (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    LinearMap.ker (jetProj I E k) = jetSubmodule I E k :=
  Submodule.ker_mkQ (jetSubmodule I E k)

/-- The $k$-jet $\mathrm{j}^k_I(e)$ vanishes if and only if $e \in N^k_I(E)$. -/
@[simp, grind =]
lemma jetProj_eq_zero_iff {E : Type*} [AddCommGroup E] [Module A E] (k : ℕ) (e : E) :
    jetProj I E k e = 0 ↔ e ∈ jetSubmodule I E k := by
  rw [← LinearMap.mem_ker, ker_jetProj]

/-- Two elements $e_1, e_2 \in E$ have the same $k$-jet along $I$ if and only if
$e_1 - e_2 \in N^k_I(E)$. -/
lemma jetProj_eq_iff {E : Type*} [AddCommGroup E] [Module A E] (k : ℕ) (e₁ e₂ : E) :
    jetProj I E k e₁ = jetProj I E k e₂ ↔ e₁ - e₂ ∈ jetSubmodule I E k := by
  rw [← sub_eq_zero, ← map_sub, jetProj_eq_zero_iff]

/-- The $k$-jet module $\mathrm{J}^k_I(E)$ is subsingleton if and only if $N^k_I(E) = \top$. -/
theorem subsingleton_jetModule_iff (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    Subsingleton (JetModule I E k) ↔ jetSubmodule I E k = ⊤ :=
  Submodule.Quotient.subsingleton_iff

/-- The $k$-jet module $\mathrm{J}^k_I(E)$ is nontrivial if and only if $N^k_I(E) \ne \top$. -/
theorem nontrivial_jetModule_iff (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    Nontrivial (JetModule I E k) ↔ jetSubmodule I E k ≠ ⊤ :=
  Submodule.Quotient.nontrivial_iff

/-- For $k \le l$, the canonical $A$-linear jet truncation map
$\pi_{l, k} : \mathrm{J}^l_I(E) \to_A \mathrm{J}^k_I(E)$ induced by $N^l_I(E) \le N^k_I(E)$. -/
def jetProjMap (E : Type*) [AddCommGroup E] [Module A E] {k l : ℕ} (hkl : k ≤ l) :
    JetModule I E l →ₗ[A] JetModule I E k :=
  Submodule.factor (jetSubmodule_antitone I E hkl)

/-- Explicit unfolding of `PaperLib.Ideal.jetProjMap` via `Submodule.factor`. -/
lemma jetProjMap_def (E : Type*) [AddCommGroup E] [Module A E] {k l : ℕ} (hkl : k ≤ l) :
    jetProjMap I E hkl = Submodule.factor (jetSubmodule_antitone I E hkl) := by
  unfold jetProjMap
  rfl

/-- The jet truncation map $\pi_{l, k}$ sends the $l$-jet of $e \in E$ to its $k$-jet. -/
@[simp, grind =]
lemma jetProjMap_jetProj {E : Type*} [AddCommGroup E] [Module A E] {k l : ℕ} (hkl : k ≤ l)
    (e : E) :
    jetProjMap I E hkl (jetProj I E l e) = jetProj I E k e := by
  rw [jetProjMap_def, jetProj_apply, jetProj_apply]
  rfl

/-- Precomposing the jet truncation map $\pi_{l, k}$ with $\mathrm{j}^l_I$ recovers
$\mathrm{j}^k_I$. -/
@[simp]
lemma jetProjMap_comp_jetProj (E : Type*) [AddCommGroup E] [Module A E] {k l : ℕ} (hkl : k ≤ l) :
    jetProjMap I E hkl ∘ₗ jetProj I E l = jetProj I E k := by
  ext e
  exact jetProjMap_jetProj I hkl e

/-- Surjectivity of the jet truncation map `PaperLib.Ideal.jetProjMap` for $k \le l$. -/
theorem jetProjMap_surjective (E : Type*) [AddCommGroup E] [Module A E] {k l : ℕ} (hkl : k ≤ l) :
    Function.Surjective (jetProjMap I E hkl) := by
  intro q
  obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
  exact ⟨jetProj I E l e, jetProjMap_jetProj I hkl e⟩

/-- At $k = l$, the jet truncation map $\pi_{k, k}$ is the identity on $\mathrm{J}^k_I(E)$. -/
@[simp]
lemma jetProjMap_refl (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    jetProjMap I E (le_refl k) = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
  exact jetProjMap_jetProj I (le_refl k) e

/-- Projective system compatibility of jet truncation maps: for $m \le k \le l$,
$\pi_{k, m} \circ \pi_{l, k} = \pi_{l, m}$. -/
@[simp]
theorem jetProjMap_comp_jetProjMap (E : Type*) [AddCommGroup E] [Module A E] {m k l : ℕ}
    (hmk : m ≤ k) (hkl : k ≤ l) :
    jetProjMap I E hmk ∘ₗ jetProjMap I E hkl = jetProjMap I E (hmk.trans hkl) := by
  rw [jetProjMap_def, jetProjMap_def, jetProjMap_def]
  exact Submodule.factor_comp (jetSubmodule_antitone I E hkl) (jetSubmodule_antitone I E hmk)

/-- Pointwise projective system compatibility of jet truncation maps for $m \le k \le l$. -/
@[simp]
lemma jetProjMap_jetProjMap {E : Type*} [AddCommGroup E] [Module A E] {m k l : ℕ}
    (hmk : m ≤ k) (hkl : k ≤ l) (q : JetModule I E l) :
    jetProjMap I E hmk (jetProjMap I E hkl q) = jetProjMap I E (hmk.trans hkl) q :=
  LinearMap.congr_fun (jetProjMap_comp_jetProjMap I E hmk hkl) q

/-- The jet truncation submodule $K_{k, l}(E) = \mathrm{j}^l_I(N^k_I(E)) \le \mathrm{J}^l_I(E)$,
defined as the image of `PaperLib.Ideal.jetSubmodule` at order $k$ under `PaperLib.Ideal.jetProj`
at order $l$. -/
def jetTruncationSubmodule (E : Type*) [AddCommGroup E] [Module A E] (k l : ℕ) :
    Submodule A (JetModule I E l) :=
  (jetSubmodule I E k).map (jetProj I E l)

/-- Explicit unfolding of `PaperLib.Ideal.jetTruncationSubmodule` as the image of
`PaperLib.Ideal.jetSubmodule` under `PaperLib.Ideal.jetProj`. -/
lemma jetTruncationSubmodule_def (E : Type*) [AddCommGroup E] [Module A E] (k l : ℕ) :
    jetTruncationSubmodule I E k l = (jetSubmodule I E k).map (jetProj I E l) := by
  unfold jetTruncationSubmodule
  rfl

/-- For $k \le l$, the $l$-jet $\mathrm{j}^l_I(e)$ belongs to
`PaperLib.Ideal.jetTruncationSubmodule` if and only if $e \in N^k_I(E)$. -/
@[simp, grind =]
theorem mem_jetTruncationSubmodule_iff {E : Type*} [AddCommGroup E] [Module A E] {k l : ℕ}
    (hkl : k ≤ l) (e : E) :
    jetProj I E l e ∈ jetTruncationSubmodule I E k l ↔ e ∈ jetSubmodule I E k := by
  rw [jetTruncationSubmodule_def, Submodule.mem_map]
  refine ⟨?_, fun he ↦ ⟨e, he, rfl⟩⟩
  rintro ⟨e', he', h_eq⟩
  have h_sub : e - e' ∈ jetSubmodule I E k :=
    jetSubmodule_antitone I E hkl ((jetProj_eq_iff I l e e').mp h_eq.symm)
  simpa using Submodule.add_mem (jetSubmodule I E k) h_sub he'

/-- For $k \le l$, the kernel of $\pi_{l, k} : \mathrm{J}^l_I(E) \to_A \mathrm{J}^k_I(E)$ equals
`PaperLib.Ideal.jetTruncationSubmodule`. -/
theorem ker_jetProjMap_eq_jetTruncationSubmodule (E : Type*) [AddCommGroup E] [Module A E]
    {k l : ℕ} (hkl : k ≤ l) :
    LinearMap.ker (jetProjMap I E hkl) = jetTruncationSubmodule I E k l := by
  ext q
  obtain ⟨e, rfl⟩ := jetProj_surjective I E l q
  rw [LinearMap.mem_ker, jetProjMap_jetProj, jetProj_eq_zero_iff,
    mem_jetTruncationSubmodule_iff I hkl]

/-- Exactness of the jet truncation sequence: for $k \le l$, the submodule inclusion of
`PaperLib.Ideal.jetTruncationSubmodule` into $\mathrm{J}^l_I(E)$ followed by
`PaperLib.Ideal.jetProjMap` is exact. -/
theorem exact_jetTruncationSubmodule_jetProjMap (E : Type*) [AddCommGroup E] [Module A E]
    {k l : ℕ} (hkl : k ≤ l) :
    Function.Exact (jetTruncationSubmodule I E k l).subtype (jetProjMap I E hkl) := by
  rw [LinearMap.exact_iff, ker_jetProjMap_eq_jetTruncationSubmodule, Submodule.range_subtype]

end JetModuleBasic

/-! ### Functoriality of ideal-quotient jet modules -/

section JetFunctoriality

variable {A : Type*} [CommRing A] (I : _root_.Ideal A)

/-- Every $A$-linear map $f : E \to_A F$ carries $N^k_I(E)$ into $N^k_I(F)$. -/
theorem map_jetSubmodule_le {E F : Type*} [AddCommGroup E] [Module A E]
    [AddCommGroup F] [Module A F] (k : ℕ) (f : E →ₗ[A] F) :
    (jetSubmodule I E k).map f ≤ jetSubmodule I F k := by
  rw [jetSubmodule_def, jetSubmodule_def, Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- Functorial pushforward $\mathrm{J}^k_I(f) : \mathrm{J}^k_I(E) \to_A \mathrm{J}^k_I(F)$ of
$k$-jets along an $A$-linear map $f : E \to_A F$. -/
def jetMap {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F] (k : ℕ)
    (f : E →ₗ[A] F) :
    JetModule I E k →ₗ[A] JetModule I F k :=
  Submodule.mapQ (jetSubmodule I E k) (jetSubmodule I F k) f
    (Submodule.map_le_iff_le_comap.mp (map_jetSubmodule_le I k f))

/-- Explicit unfolding of `PaperLib.Ideal.jetMap` via `Submodule.mapQ`. -/
lemma jetMap_def {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F] (k : ℕ)
    (f : E →ₗ[A] F) :
    jetMap I k f =
      Submodule.mapQ (jetSubmodule I E k) (jetSubmodule I F k) f
        (Submodule.map_le_iff_le_comap.mp (map_jetSubmodule_le I k f)) := by
  unfold jetMap
  rfl

/-- `PaperLib.Ideal.jetMap` sends the $k$-jet of $e \in E$ to the $k$-jet of $f(e) \in F$. -/
@[simp, grind =]
lemma jetMap_jetProj {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (f : E →ₗ[A] F) (e : E) :
    jetMap I k f (jetProj I E k e) = jetProj I F k (f e) := by
  rw [jetMap_def, jetProj_apply, jetProj_apply, Submodule.mapQ_apply]

/-- Naturality of the universal $k$-jet projection with respect to `PaperLib.Ideal.jetMap`. -/
@[simp]
lemma jetMap_comp_jetProj {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (f : E →ₗ[A] F) :
    jetMap I k f ∘ₗ jetProj I E k = jetProj I F k ∘ₗ f := by
  ext e
  exact jetMap_jetProj I k f e

/-- Uniqueness of the functorial $k$-jet pushforward: an $A$-linear map
$g : \mathrm{J}^k_I(E) \to_A \mathrm{J}^k_I(F)$ satisfies
$g \circ \mathrm{j}^k_I = \mathrm{j}^k_I \circ f$ if and only if $g = \mathrm{J}^k_I(f)$. -/
theorem jetMap_unique {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (f : E →ₗ[A] F) (g : JetModule I E k →ₗ[A] JetModule I F k) :
    g ∘ₗ jetProj I E k = jetProj I F k ∘ₗ f ↔ g = jetMap I k f := by
  refine ⟨fun hg ↦ LinearMap.ext fun q ↦ ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
    exact (LinearMap.congr_fun hg e).trans (jetMap_jetProj I k f e).symm
  · rintro rfl
    exact jetMap_comp_jetProj I k f

/-- `PaperLib.Ideal.jetMap` sends the zero $A$-linear map to the zero map. -/
@[simp]
lemma jetMap_zero {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) :
    jetMap I k (0 : E →ₗ[A] F) = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
  simp only [jetMap_jetProj, LinearMap.zero_apply, map_zero]

/-- Additivity of `PaperLib.Ideal.jetMap` in the $A$-linear map. -/
@[simp]
lemma jetMap_add {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (f g : E →ₗ[A] F) :
    jetMap I k (f + g) = jetMap I k f + jetMap I k g := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
  simp only [jetMap_jetProj, LinearMap.add_apply, map_add]

/-- $A$-scalar equivariance of `PaperLib.Ideal.jetMap` in the $A$-linear map. -/
@[simp]
lemma jetMap_smul {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (a : A) (f : E →ₗ[A] F) :
    jetMap I k (a • f) = a • jetMap I k f := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
  simp only [jetMap_jetProj, LinearMap.smul_apply, map_smul]

/-- Functoriality of `PaperLib.Ideal.jetMap` on the identity $A$-linear map. -/
@[simp]
lemma jetMap_id (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    jetMap I k (LinearMap.id : E →ₗ[A] E) = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
  exact jetMap_jetProj I k LinearMap.id e

/-- Functoriality of `PaperLib.Ideal.jetMap` under composition of $A$-linear maps. -/
theorem jetMap_comp {E F G : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    [AddCommGroup G] [Module A G] (k : ℕ) (g : F →ₗ[A] G) (f : E →ₗ[A] F) :
    jetMap I k (g ∘ₗ f) = jetMap I k g ∘ₗ jetMap I k f := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
  simp only [LinearMap.comp_apply, jetMap_jetProj]

/-- Naturality of the jet truncation map `PaperLib.Ideal.jetProjMap` with respect to
`PaperLib.Ideal.jetMap`: $\pi_{l, k} \circ \mathrm{J}^l_I(f) = \mathrm{J}^k_I(f) \circ \pi_{l, k}$
for $k \le l$. -/
theorem jetProjMap_comp_jetMap {E F : Type*} [AddCommGroup E] [Module A E]
    [AddCommGroup F] [Module A F] {k l : ℕ} (hkl : k ≤ l) (f : E →ₗ[A] F) :
    jetProjMap I F hkl ∘ₗ jetMap I l f = jetMap I k f ∘ₗ jetProjMap I E hkl := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨e, rfl⟩ := jetProj_surjective I E l q
  simp only [LinearMap.comp_apply, jetMap_jetProj, jetProjMap_jetProj]

/-- Functorial $A$-linear equivalence $\mathrm{J}^k_I(e) : \mathrm{J}^k_I(E) \simeq_A
\mathrm{J}^k_I(F)$ induced by an $A$-linear equivalence $e : E \simeq_A F$. -/
def jetMapEquiv {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (e : E ≃ₗ[A] F) :
    JetModule I E k ≃ₗ[A] JetModule I F k :=
  LinearEquiv.ofLinearMap (jetMap I k e.toLinearMap) (jetMap I k e.symm.toLinearMap)
    (by rw [← jetMap_comp, e.comp_symm, jetMap_id])
    (by rw [← jetMap_comp, e.symm_comp, jetMap_id])

/-- Explicit unfolding of `PaperLib.Ideal.jetMapEquiv` via `LinearEquiv.ofLinearMap`. -/
lemma jetMapEquiv_def {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (e : E ≃ₗ[A] F) :
    jetMapEquiv I k e =
      LinearEquiv.ofLinearMap (jetMap I k e.toLinearMap) (jetMap I k e.symm.toLinearMap)
        (by rw [← jetMap_comp, e.comp_symm, jetMap_id])
        (by rw [← jetMap_comp, e.symm_comp, jetMap_id]) := by
  unfold jetMapEquiv
  rfl

/-- Applying `PaperLib.Ideal.jetMapEquiv` agrees with `PaperLib.Ideal.jetMap` on
`e.toLinearMap`. -/
@[simp, grind =]
lemma jetMapEquiv_apply {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (e : E ≃ₗ[A] F) (q : JetModule I E k) :
    jetMapEquiv I k e q = jetMap I k e.toLinearMap q := by
  rw [jetMapEquiv_def]
  rfl

/-- Underlying $A$-linear map of `PaperLib.Ideal.jetMapEquiv`. -/
@[simp]
lemma toLinearMap_jetMapEquiv {E F : Type*} [AddCommGroup E] [Module A E]
    [AddCommGroup F] [Module A F] (k : ℕ) (e : E ≃ₗ[A] F) :
    (jetMapEquiv I k e : JetModule I E k →ₗ[A] JetModule I F k) = jetMap I k e.toLinearMap :=
  LinearMap.ext fun q ↦ jetMapEquiv_apply I k e q

/-- Symmetry of `PaperLib.Ideal.jetMapEquiv` commutes with `LinearEquiv.symm`. -/
@[simp]
lemma jetMapEquiv_symm {E F : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
    (k : ℕ) (e : E ≃ₗ[A] F) :
    (jetMapEquiv I k e).symm = jetMapEquiv I k e.symm := by
  ext q
  rfl

/-- Applying the inverse of `PaperLib.Ideal.jetMapEquiv` agrees with `PaperLib.Ideal.jetMap` on
`e.symm.toLinearMap`. -/
@[grind =]
lemma jetMapEquiv_symm_apply {E F : Type*} [AddCommGroup E] [Module A E]
    [AddCommGroup F] [Module A F] (k : ℕ) (e : E ≃ₗ[A] F) (q : JetModule I F k) :
    (jetMapEquiv I k e).symm q = jetMap I k e.symm.toLinearMap q := by
  rw [jetMapEquiv_symm, jetMapEquiv_apply]

/-- `PaperLib.Ideal.jetMapEquiv` sends the identity equivalence to the identity equivalence on
$k$-jets. -/
@[simp]
lemma jetMapEquiv_refl (E : Type*) [AddCommGroup E] [Module A E] (k : ℕ) :
    jetMapEquiv I k (LinearEquiv.refl A E) = LinearEquiv.refl A (JetModule I E k) := by
  ext q
  exact LinearMap.congr_fun (jetMap_id I E k) q

/-- `PaperLib.Ideal.jetMapEquiv` commutes with transitivity of $A$-linear equivalences. -/
theorem jetMapEquiv_trans {E F G : Type*} [AddCommGroup E] [Module A E]
    [AddCommGroup F] [Module A F] [AddCommGroup G] [Module A G] (k : ℕ) (e₁ : E ≃ₗ[A] F)
    (e₂ : F ≃ₗ[A] G) :
    jetMapEquiv I k (e₁.trans e₂) = (jetMapEquiv I k e₁).trans (jetMapEquiv I k e₂) := by
  ext q
  exact LinearMap.congr_fun (jetMap_comp I k e₂.toLinearMap e₁.toLinearMap) q

end JetFunctoriality

/-! ### Universal factorization of differential operators through jet modules -/

section UniversalJetFactorization

open TauCeti

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (I : _root_.Ideal A)
  {E F : Type*} [AddCommGroup E] [Module A E] [Module R E] [IsScalarTower R A E]
  [AddCommGroup F] [Module A F] [Module R F] [IsScalarTower R A F]

/-- If $I \le A$ annihilates $F$, every Grothendieck differential operator $D : E \to_R F$ of order
at most $k$ vanishes on the $k$-th jet vanishing submodule $N^k_I(E)$. -/
theorem apply_eq_zero_of_mem_differentialOperators_of_mem_jetSubmodule {k : ℕ} {D : E →ₗ[R] F}
    (hD : D ∈ differentialOperators R A E F k) (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) {x : E}
    (hx : x ∈ jetSubmodule I E k) :
    D x = 0 := by
  rw [jetSubmodule_def] at hx
  exact Submodule.smul_induction_on (apply_mem_smul_top_of_mem_pow_smul_top hD I hx)
    (fun a ha y _ ↦ hF a ha y) (fun _ _ hy₁ hy₂ ↦ by rw [hy₁, hy₂, add_zero])

/-- Universal descent of Grothendieck differential operators through $k$-jets: when $I \le A$
annihilates $F$, every $D \in \mathrm{Diff}^{\le k}_{A/R}(E, F)$ descends to a unique $R$-linear
map $\widehat{D} : \mathrm{J}^k_I(E) \to_R F$. -/
def jetDesc (k : ℕ) (D : E →ₗ[R] F) (hD : D ∈ differentialOperators R A E F k)
    (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) :
    JetModule I E k →ₗ[R] F :=
  Submodule.liftQ ((jetSubmodule I E k).restrictScalars R) D fun _ hx ↦
    apply_eq_zero_of_mem_differentialOperators_of_mem_jetSubmodule I hD hF hx

/-- Explicit unfolding of `PaperLib.Ideal.jetDesc` via `Submodule.liftQ`. -/
lemma jetDesc_def (k : ℕ) (D : E →ₗ[R] F) (hD : D ∈ differentialOperators R A E F k)
    (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) :
    jetDesc I k D hD hF =
      Submodule.liftQ ((jetSubmodule I E k).restrictScalars R) D fun _ hx ↦
        apply_eq_zero_of_mem_differentialOperators_of_mem_jetSubmodule I hD hF hx := by
  unfold jetDesc
  rfl

/-- Evaluating `PaperLib.Ideal.jetDesc` of $D$ on the $k$-jet of $e \in E$ recovers $D(e)$. -/
@[simp, grind =]
lemma jetDesc_jetProj_apply (k : ℕ) (D : E →ₗ[R] F) (hD : D ∈ differentialOperators R A E F k)
    (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) (e : E) :
    jetDesc I k D hD hF (jetProj I E k e) = D e := by
  rw [jetDesc_def, jetProj_apply]
  rfl

/-- Precomposing `PaperLib.Ideal.jetDesc` of $D$ with the universal $k$-jet projection recovers
$D$. -/
@[simp]
lemma jetDesc_comp_jetProj (k : ℕ) (D : E →ₗ[R] F) (hD : D ∈ differentialOperators R A E F k)
    (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) :
    jetDesc I k D hD hF ∘ₗ (jetProj I E k).restrictScalars R = D := by
  ext e
  exact jetDesc_jetProj_apply I k D hD hF e

/-- Uniqueness of universal $k$-jet descent: an $R$-linear map $L : \mathrm{J}^k_I(E) \to_R F$
satisfies $L \circ \mathrm{j}^k_I = D$ if and only if $L$ equals `PaperLib.Ideal.jetDesc` of $D$.
-/
theorem jetDesc_unique (k : ℕ) (D : E →ₗ[R] F) (hD : D ∈ differentialOperators R A E F k)
    (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) (L : JetModule I E k →ₗ[R] F) :
    L ∘ₗ (jetProj I E k).restrictScalars R = D ↔ L = jetDesc I k D hD hF := by
  refine ⟨fun hL ↦ LinearMap.ext fun q ↦ ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
    exact (LinearMap.congr_fun hL e).trans (jetDesc_jetProj_apply I k D hD hF e).symm
  · rintro rfl
    exact jetDesc_comp_jetProj I k D hD hF

/-- `PaperLib.Ideal.jetDesc` sends the zero operator to zero. -/
@[simp]
lemma jetDesc_zero (k : ℕ) (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) :
    jetDesc I k (0 : E →ₗ[R] F) (zero_mem _) hF = 0 := by
  symm
  rw [← jetDesc_unique]
  exact LinearMap.zero_comp _

/-- Additivity of `PaperLib.Ideal.jetDesc` in the differential operator. -/
@[simp]
lemma jetDesc_add (k : ℕ) {D₁ D₂ : E →ₗ[R] F}
    (hD₁ : D₁ ∈ differentialOperators R A E F k)
    (hD₂ : D₂ ∈ differentialOperators R A E F k)
    (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) :
    jetDesc I k (D₁ + D₂) (add_mem hD₁ hD₂) hF =
      jetDesc I k D₁ hD₁ hF + jetDesc I k D₂ hD₂ hF := by
  symm
  rw [← jetDesc_unique]
  simp only [LinearMap.add_comp, jetDesc_comp_jetProj]

/-- $R$-scalar equivariance of `PaperLib.Ideal.jetDesc` in the differential operator. -/
@[simp]
lemma jetDesc_smul (k : ℕ) (r : R) {D : E →ₗ[R] F}
    (hD : D ∈ differentialOperators R A E F k) (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) :
    jetDesc I k (r • D) (Submodule.smul_mem _ r hD) hF = r • jetDesc I k D hD hF := by
  symm
  rw [← jetDesc_unique]
  simp only [LinearMap.smul_comp, jetDesc_comp_jetProj]

/-- Compatibility of `PaperLib.Ideal.jetDesc` with `PaperLib.Ideal.jetProjMap`: for $k \le l$,
the $l$-jet descent of $D \in \mathrm{Diff}^{\le k}_{A/R}(E, F)$ equals its $k$-jet descent
precomposed with $\pi_{l, k}$. -/
theorem jetDesc_of_le {k l : ℕ} (hkl : k ≤ l) (D : E →ₗ[R] F)
    (hD : D ∈ differentialOperators R A E F k) (hF : ∀ a ∈ I, ∀ y : F, a • y = 0) :
    jetDesc I l D (differentialOperators_mono hkl hD) hF =
      jetDesc I k D hD hF ∘ₗ (jetProjMap I E hkl).restrictScalars R := by
  symm
  rw [← jetDesc_unique I l D (differentialOperators_mono hkl hD) hF]
  ext e
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, jetProjMap_jetProj,
    jetDesc_jetProj_apply]

private lemma list_prod_smulCommutator_apply_of_smul_eq (ε : A →+* R)
    (hF : ∀ (a : A) (y : F), a • y = ε a • y) (D : E →ₗ[R] F) :
    ∀ (m : ℕ) (a : Fin m → A) (e : E),
      (List.ofFn fun i ↦ smulCommutator R (a i)).prod D e =
        D ((∏ i : Fin m, (a i - algebraMap R A (ε (a i)))) • e)
  | 0, _, e => by simp
  | m + 1, a, e => by
    have ih₁ := list_prod_smulCommutator_apply_of_smul_eq ε hF D m (fun i ↦ a i.succ) (a 0 • e)
    have ih₂ := list_prod_smulCommutator_apply_of_smul_eq ε hF D m (fun i ↦ a i.succ) e
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp,
      smulCommutator_apply_apply, ih₁, ih₂, hF (a 0), ← D.map_smul,
      ← algebraMap_smul A (ε (a 0)), ← D.map_sub, Fin.prod_univ_succ]
    refine congrArg D ?_
    rw [smul_smul, smul_smul, ← sub_smul]
    refine congrArg (· • e) ?_
    ring

private lemma fin_prod_sub_algebraMap_mem_pow (ε : A →+* R)
    (hε : ∀ r : R, ε (algebraMap R A r) = r) (hI : ∀ a : A, a ∈ I ↔ ε a = 0) :
    ∀ (m : ℕ) (g : Fin m → A), (∏ i : Fin m, (g i - algebraMap R A (ε (g i)))) ∈ I ^ m
  | 0, _ => by
    rw [Fin.prod_univ_zero, pow_zero, _root_.Ideal.one_eq_top]
    exact Submodule.mem_top
  | m + 1, g => by
    rw [Fin.prod_univ_succ, pow_succ']
    exact _root_.Ideal.mul_mem_mul ((hI _).mpr (by rw [map_sub, hε, sub_self]))
      (fin_prod_sub_algebraMap_mem_pow ε hε hI m (fun i ↦ g i.succ))

/-- At an augmented fiber where a ring homomorphism $\varepsilon : A \to R$ splits `algebraMap R A`
with kernel $I$ and $a \cdot y = \varepsilon(a) \cdot y$ on $F$, precomposing any $R$-linear map
$L : \mathrm{J}^k_I(E) \to_R F$ with $\mathrm{j}^k_I$ produces a differential operator of order at
most $k$. -/
theorem comp_jetProj_mem_differentialOperators_of_ker_eq (k : ℕ) (ε : A →+* R)
    (hε : ∀ r : R, ε (algebraMap R A r) = r) (hI : ∀ a : A, a ∈ I ↔ ε a = 0)
    (hF : ∀ (a : A) (y : F), a • y = ε a • y) (L : JetModule I E k →ₗ[R] F) :
    L ∘ₗ (jetProj I E k).restrictScalars R ∈ differentialOperators R A E F k := by
  let D : E →ₗ[R] F := L ∘ₗ (jetProj I E k).restrictScalars R
  rw [mem_differentialOperators_iff_forall_list_prod]
  intro a
  ext e
  rw [list_prod_smulCommutator_apply_of_smul_eq ε hF D (k + 1) a e, LinearMap.zero_apply]
  have h_mem : (∏ i : Fin (k + 1), (a i - algebraMap R A (ε (a i)))) • e ∈ jetSubmodule I E k :=
    smul_mem_jetSubmodule I (fin_prod_sub_algebraMap_mem_pow I ε hε hI (k + 1) a) e
  simp only [D, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    (jetProj_eq_zero_iff I k _).mpr h_mem, map_zero]

/-- Canonical $R$-linear universal equivalence
$\mathrm{Diff}^{\le k}_{A/R}(E, F) \simeq_R \mathrm{Hom}_R(\mathrm{J}^k_I(E), F)$ at an augmented
fiber where $\varepsilon : A \to R$ splits `algebraMap R A` with kernel $I$ and $F$ carries the
$\varepsilon$-scalar action $a \cdot y = \varepsilon(a) \cdot y$. -/
def jetUniversalEquiv (k : ℕ) (ε : A →+* R) (hε : ∀ r : R, ε (algebraMap R A r) = r)
    (hI : ∀ a : A, a ∈ I ↔ ε a = 0) (hF : ∀ (a : A) (y : F), a • y = ε a • y) :
    differentialOperators R A E F k ≃ₗ[R] (JetModule I E k →ₗ[R] F) where
  toFun D := jetDesc I k D.1 D.2 (fun a ha y ↦ by rw [hF a y, (hI a).mp ha, zero_smul])
  invFun L := ⟨L ∘ₗ (jetProj I E k).restrictScalars R,
    comp_jetProj_mem_differentialOperators_of_ker_eq I k ε hε hI hF L⟩
  left_inv _ := by ext; rfl
  right_inv _ := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
    rfl
  map_add' _ _ := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
    rfl
  map_smul' _ _ := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨e, rfl⟩ := jetProj_surjective I E k q
    rfl

/-- Forward direction of `PaperLib.Ideal.jetUniversalEquiv` as universal $k$-jet descent
`PaperLib.Ideal.jetDesc`. -/
lemma jetUniversalEquiv_apply (k : ℕ) (ε : A →+* R) (hε : ∀ r : R, ε (algebraMap R A r) = r)
    (hI : ∀ a : A, a ∈ I ↔ ε a = 0) (hF : ∀ (a : A) (y : F), a • y = ε a • y)
    (D : differentialOperators R A E F k) :
    jetUniversalEquiv I k ε hε hI hF D =
      jetDesc I k D.1 D.2 (fun a ha y ↦ by rw [hF a y, (hI a).mp ha, zero_smul]) := by
  unfold jetUniversalEquiv
  rfl

/-- Evaluating `PaperLib.Ideal.jetUniversalEquiv` on the $k$-jet of $e \in E$ yields $D(e)$. -/
@[simp, grind =]
lemma jetUniversalEquiv_apply_jetProj (k : ℕ) (ε : A →+* R)
    (hε : ∀ r : R, ε (algebraMap R A r) = r) (hI : ∀ a : A, a ∈ I ↔ ε a = 0)
    (hF : ∀ (a : A) (y : F), a • y = ε a • y) (D : differentialOperators R A E F k) (e : E) :
    jetUniversalEquiv I k ε hε hI hF D (jetProj I E k e) = D.1 e := by
  rw [jetUniversalEquiv_apply, jetDesc_jetProj_apply]

/-- Precomposing `PaperLib.Ideal.jetUniversalEquiv` with the universal $k$-jet projection recovers
$D$. -/
@[simp]
lemma jetUniversalEquiv_comp_jetProj (k : ℕ) (ε : A →+* R)
    (hε : ∀ r : R, ε (algebraMap R A r) = r) (hI : ∀ a : A, a ∈ I ↔ ε a = 0)
    (hF : ∀ (a : A) (y : F), a • y = ε a • y) (D : differentialOperators R A E F k) :
    jetUniversalEquiv I k ε hε hI hF D ∘ₗ (jetProj I E k).restrictScalars R = D.1 := by
  rw [jetUniversalEquiv_apply, jetDesc_comp_jetProj]

/-- Coercion of `LinearEquiv.symm` of `PaperLib.Ideal.jetUniversalEquiv` sends
$L : \mathrm{J}^k_I(E) \to_R F$ to $L \circ \mathrm{j}^k_I$. -/
@[simp]
lemma coe_jetUniversalEquiv_symm_apply (k : ℕ) (ε : A →+* R)
    (hε : ∀ r : R, ε (algebraMap R A r) = r) (hI : ∀ a : A, a ∈ I ↔ ε a = 0)
    (hF : ∀ (a : A) (y : F), a • y = ε a • y) (L : JetModule I E k →ₗ[R] F) :
    ((jetUniversalEquiv I k ε hε hI hF).symm L : E →ₗ[R] F) =
      L ∘ₗ (jetProj I E k).restrictScalars R := by
  unfold jetUniversalEquiv
  rfl

/-- Pointwise evaluation of `LinearEquiv.symm` of `PaperLib.Ideal.jetUniversalEquiv` on $L$ at
$e \in E$. -/
@[grind =]
lemma jetUniversalEquiv_symm_apply (k : ℕ) (ε : A →+* R) (hε : ∀ r : R, ε (algebraMap R A r) = r)
    (hI : ∀ a : A, a ∈ I ↔ ε a = 0) (hF : ∀ (a : A) (y : F), a • y = ε a • y)
    (L : JetModule I E k →ₗ[R] F) (e : E) :
    ((jetUniversalEquiv I k ε hε hI hF).symm L : E →ₗ[R] F) e = L (jetProj I E k e) := by
  rw [coe_jetUniversalEquiv_symm_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]

end UniversalJetFactorization

/-! ### First-jet cotangent splitting -/

section FirstJetCotangentSplitting

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (I : _root_.Ideal A)

private def firstJetCotangentFwd (ε : A →ₗ[R] R) (hε : ∀ r : R, ε (algebraMap R A r) = r)
    (hI : ∀ a : A, a ∈ I ↔ ε a = 0) :
    JetModule I A 1 →ₗ[R] R × I.Cotangent :=
  Submodule.liftQ ((jetSubmodule I A 1).restrictScalars R)
    (ε.prod (I.toCotangent.restrictScalars R ∘ₗ
      { toFun := fun a ↦
          ⟨a - algebraMap R A (ε a), (hI _).mpr (by rw [map_sub, hε, sub_self])⟩
        map_add' := fun a b ↦ by
          ext
          simp only [map_add, Submodule.coe_add]
          ring
        map_smul' := fun r a ↦ by
          ext
          rw [Submodule.coe_smul_of_tower, RingHom.id_apply]
          dsimp only
          rw [map_smul, smul_sub, smul_eq_mul, map_mul, ← Algebra.smul_def] }))
    fun a ha ↦ by
      rw [Submodule.restrictScalars_mem] at ha
      have hεa : ε a = 0 := (hI a).mp (jetSubmodule_self_le I 1 ha)
      refine Prod.ext hεa ?_
      change I.toCotangent ⟨a - algebraMap R A (ε a), _⟩ = 0
      rw [_root_.Ideal.toCotangent_eq_zero]
      change a - algebraMap R A (ε a) ∈ I ^ 2
      rw [hεa, map_zero, sub_zero, ← jetSubmodule_self I 1]
      exact ha

private lemma firstJetCotangentFwd_jetProj (ε : A →ₗ[R] R)
    (hε : ∀ r : R, ε (algebraMap R A r) = r) (hI : ∀ a : A, a ∈ I ↔ ε a = 0) (a : A) :
    firstJetCotangentFwd I ε hε hI (jetProj I A 1 a) =
      (ε a, I.toCotangent
        ⟨a - algebraMap R A (ε a), (hI _).mpr (by rw [map_sub, hε, sub_self])⟩) :=
  rfl

private def firstJetCotangentBwd : R × I.Cotangent →ₗ[R] JetModule I A 1 :=
  ((jetProj I A 1).restrictScalars R ∘ₗ Algebra.linearMap R A).coprod
    (_root_.Ideal.Cotangent.lift ((jetProj I A 1).restrictScalars R ∘ₗ I.subtype.restrictScalars R)
      fun x y ↦ by
        rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          LinearMap.restrictScalars_apply, Submodule.subtype_apply, MulMemClass.coe_mul,
          jetProj_eq_zero_iff, jetSubmodule_self, pow_two]
        exact _root_.Ideal.mul_mem_mul x.2 y.2)

private lemma firstJetCotangentBwd_apply (r : R) (x : I) :
    firstJetCotangentBwd I (r, I.toCotangent x) = jetProj I A 1 (algebraMap R A r + x.1) := by
  rw [map_add]
  rfl

/-- Canonical $R$-linear first-jet cotangent splitting
$\mathrm{J}^1_I(A) \simeq_R R \times \mathrm{Cotangent}(I)$ for an $R$-linear map
$\varepsilon : A \to_R R$ splitting `algebraMap R A` with kernel ideal $I$, sending
$\mathrm{j}^1_I(a)$ to $(\varepsilon(a), \bar{d}(a - \iota_{R, A}(\varepsilon(a))))$ with inverse
$(r, \bar{d}(x)) \mapsto \mathrm{j}^1_I(\iota_{R, A}(r) + x)$. -/
def firstJetCotangentEquiv (ε : A →ₗ[R] R) (hε : ∀ r : R, ε (algebraMap R A r) = r)
    (hI : ∀ a : A, a ∈ I ↔ ε a = 0) :
    JetModule I A 1 ≃ₗ[R] R × I.Cotangent :=
  LinearEquiv.ofLinearMap (firstJetCotangentFwd I ε hε hI) (firstJetCotangentBwd I)
    (LinearMap.ext fun ⟨r, q⟩ ↦ by
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective q
      have hx0 : ε x.1 = 0 := (hI x.1).mp x.2
      rw [LinearMap.comp_apply, firstJetCotangentBwd_apply, firstJetCotangentFwd_jetProj,
        LinearMap.id_apply]
      refine Prod.ext (by dsimp only; rw [map_add, hε, hx0, add_zero]) ?_
      refine congrArg I.toCotangent (Subtype.ext ?_)
      simp only [map_add, hε, hx0, add_zero, add_sub_cancel_left])
    (LinearMap.ext fun q ↦ by
      obtain ⟨a, rfl⟩ := jetProj_surjective I A 1 q
      rw [LinearMap.comp_apply, firstJetCotangentFwd_jetProj, firstJetCotangentBwd_apply,
        add_sub_cancel, LinearMap.id_apply])

/-- Evaluating `PaperLib.Ideal.firstJetCotangentEquiv` on $\mathrm{j}^1_I(a)$ yields
$(\varepsilon(a), \bar{d}(a - \iota_{R, A}(\varepsilon(a))))$. -/
@[simp, grind =]
lemma firstJetCotangentEquiv_jetProj (ε : A →ₗ[R] R) (hε : ∀ r : R, ε (algebraMap R A r) = r)
    (hI : ∀ a : A, a ∈ I ↔ ε a = 0) (a : A) :
    firstJetCotangentEquiv I ε hε hI (jetProj I A 1 a) =
      (ε a, I.toCotangent
        ⟨a - algebraMap R A (ε a), (hI _).mpr (by rw [map_sub, hε, sub_self])⟩) := by
  unfold firstJetCotangentEquiv
  exact firstJetCotangentFwd_jetProj I ε hε hI a

/-- Evaluating `LinearEquiv.symm` of `PaperLib.Ideal.firstJetCotangentEquiv` on $(r, \bar{d}(x))$
yields $\mathrm{j}^1_I(\iota_{R, A}(r) + x)$. -/
@[simp, grind =]
lemma firstJetCotangentEquiv_symm_toCotangent (ε : A →ₗ[R] R)
    (hε : ∀ r : R, ε (algebraMap R A r) = r) (hI : ∀ a : A, a ∈ I ↔ ε a = 0) (r : R) (x : I) :
    (firstJetCotangentEquiv I ε hε hI).symm (r, I.toCotangent x) =
      jetProj I A 1 (algebraMap R A r + x.1) :=
  firstJetCotangentBwd_apply I r x

end FirstJetCotangentSplitting

/-! ### Non-vacuity and non-tautology witnesses on polynomial rings -/

section NonVacuity

open Polynomial

private lemma jetProj_X_sq_eq_zero_intPolynomial :
    jetProj (_root_.Ideal.span ({(X : Polynomial ℤ)} : Set (Polynomial ℤ)))
      (Polynomial ℤ) 1 (X ^ 2) = 0 := by
  rw [jetProj_eq_zero_iff, jetSubmodule_self]
  exact _root_.Ideal.pow_mem_pow (_root_.Ideal.subset_span (Set.mem_singleton X)) 2

private lemma jetProj_X_ne_zero_intPolynomial :
    jetProj (_root_.Ideal.span ({(X : Polynomial ℤ)} : Set (Polynomial ℤ)))
      (Polynomial ℤ) 1 X ≠ 0 := by
  rw [ne_eq, jetProj_eq_zero_iff, jetSubmodule_self, _root_.Ideal.span_singleton_pow,
    _root_.Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have h1 := congrArg (fun p : Polynomial ℤ ↦ (derivative p).eval 0) hq
  rw [derivative_X, eval_one, sq, mul_assoc, derivative_mul, derivative_X, one_mul,
    eval_add, eval_mul, eval_X, zero_mul, zero_add, eval_mul, eval_X, zero_mul] at h1
  exact one_ne_zero h1

-- Non-vacuity and non-tautology checks on `ℤ[X]` along `I = (X)`: `j¹(X^2) = 0`, `j¹(X) ≠ 0`,
-- `J¹_{(X)}(ℤ[X])` is nontrivial, and the augmented evaluation `p ↦ p(0)` realizes
-- `firstJetCotangentEquiv`.
example :
    jetProj (_root_.Ideal.span ({(X : Polynomial ℤ)} : Set (Polynomial ℤ)))
      (Polynomial ℤ) 1 (X ^ 2) = 0 ∧
    jetProj (_root_.Ideal.span ({(X : Polynomial ℤ)} : Set (Polynomial ℤ)))
      (Polynomial ℤ) 1 X ≠ 0 ∧
    Nontrivial
      (JetModule (_root_.Ideal.span ({(X : Polynomial ℤ)} : Set (Polynomial ℤ)))
        (Polynomial ℤ) 1) :=
  ⟨jetProj_X_sq_eq_zero_intPolynomial, jetProj_X_ne_zero_intPolynomial,
    ⟨⟨_, 0, jetProj_X_ne_zero_intPolynomial⟩⟩⟩

example :
    let ε : Polynomial ℤ →+* ℤ := evalRingHom (0 : ℤ)
    let εL : Polynomial ℤ →ₗ[ℤ] ℤ := ε.toIntAlgHom.toLinearMap
    let I : _root_.Ideal (Polynomial ℤ) := RingHom.ker ε
    have hε : ∀ r : ℤ, εL (algebraMap ℤ (Polynomial ℤ) r) = r := fun r ↦ by simp [εL, ε]
    have hI : ∀ p : Polynomial ℤ, p ∈ I ↔ εL p = 0 := fun _ ↦ Iff.rfl
    (firstJetCotangentEquiv I εL hε hI (jetProj I (Polynomial ℤ) 1 (C 3 + X))).1 = 3 := by
  intro ε εL I hε hI
  rw [firstJetCotangentEquiv_jetProj]
  simp [εL, ε]

end NonVacuity

end PaperLib.Ideal
