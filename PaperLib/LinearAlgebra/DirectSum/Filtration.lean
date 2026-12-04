/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.DirectSum.Filtration

/-!
# Exhaustive Filtrations, Step Quotients, and Associated Graded Modules

Extending `TauCeti.LinearAlgebra.DirectSum.Filtration`, this module develops support-degree
recovery, stagewise image characterizations, step quotients, associated graded homomorphisms,
projective and division-ring splittings, and ascending-filtration reflection for
$\mathbb{N}$-indexed submodule filtrations. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

* `PaperLib.DirectSum.filtrationLinearEquiv`: canonical $R$-linear isomorphism
  $(\bigoplus_j Q_j) \simeq_R M$ induced by stagewise compatible maps along an exhaustive
  filtration.
* `PaperLib.Submodule.filtrationStepQuotient`: the $j$-th step quotient
  $N_{j+1} / (N_j \cap_{N_{j+1}} M)$ of a sequence $N : \mathbb{N} \to \mathrm{Submodule}\;R\;M$.
* `PaperLib.DirectSum.filtrationSymbol`: the $j$-th filtration symbol map
  $Q_j \to_R \mathrm{filtrationStepQuotient}\;N\;j$.
* `PaperLib.Submodule.stepQuotientMap`, `PaperLib.DirectSum.associatedGradedMap`: functorial maps
  induced on step quotients and on $\bigoplus_j \mathrm{gr}_j(N)$ by a filtration-preserving
  linear map.
* `PaperLib.DirectSum.twoStepIntFiltration`: two-step exhaustive increasing $\mathbb{Z}$-filtration
  on $\mathbb{Z}$ with $2$-torsion in degree $1$.
* `PaperLib.DirectSum.finsuppPrefixIntFiltration`, `PaperLib.DirectSum.finsuppCoordInclusion`,
  `PaperLib.DirectSum.finsuppPrefixIntFiltrationLinearEquiv`: concrete $\mathbb{Z}$-linear
  isomorphism
  $(\bigoplus_{j : \mathbb{N}} \mathbb{Z}) \simeq_{\mathbb{Z}} (\mathbb{N} \to_0 \mathbb{Z})$.

## Main results

* `PaperLib.DirectSum.toModule_mem_filtration_of_support_lt`,
  `PaperLib.DirectSum.toModule_mem_filtration_iff`,
  `PaperLib.DirectSum.toModule_mem_succ_and_notMem_of_ne_zero`,
  `PaperLib.DirectSum.mem_filtration_iff_exists_support_lt`: support-degree recovery, exact
  filtration order of nonzero elements, and stagewise image characterization.
* `PaperLib.DirectSum.bijective_toModule_of_filtration`,
  `PaperLib.DirectSum.filtrationLinearEquiv_apply`, `PaperLib.DirectSum.filtrationLinearEquiv_lof`,
  `PaperLib.DirectSum.filtrationLinearEquiv_symm_mem_iff`: bijectivity and coordinate evaluation
  for `PaperLib.DirectSum.filtrationLinearEquiv`.
* `PaperLib.DirectSum.injective_filtrationSymbol_iff`,
  `PaperLib.DirectSum.surjective_filtrationSymbol_iff`,
  `PaperLib.DirectSum.surjective_toModule_iff_iSup_eq_top_and_surjective_filtrationSymbol`,
  `PaperLib.DirectSum.bijective_toModule_iff_iSup_eq_top_and_surjective_filtrationSymbol`:
  symbol-map criteria for stagewise disjointness, congruence splitting, and global
  surjectivity/bijectivity.
* `PaperLib.DirectSum.exists_filtration_linearEquiv_of_projective`,
  `PaperLib.DirectSum.nonempty_stepQuotient_linearEquiv_of_projective`,
  `PaperLib.DirectSum.nonempty_stepQuotient_linearEquiv_of_divisionRing`: projective and
  division-ring splittings of exhaustive filtrations.
* `PaperLib.DirectSum.isEmpty_stepQuotient_linearEquiv_twoStepIntFiltration`: sharpness
  counterexample over $\mathbb{Z}$ showing that projectivity of step quotients cannot be omitted.
* `PaperLib.DirectSum.injective_of_associatedGradedMap_injective`,
  `PaperLib.DirectSum.surjective_of_associatedGradedMap_surjective`,
  `PaperLib.DirectSum.bijective_of_associatedGradedMap_bijective`: ascending-filtration reflection
  of injectivity, surjectivity, and bijectivity from `PaperLib.DirectSum.associatedGradedMap`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §§1–2, ISBN 3-540-64243-9.
* [C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*][nastasescu_van_oystaeyen_2004]
  (2004), Springer, doi:10.1007/b94904.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Springer, Ch. 5 & Ch. 7,
  doi:10.1007/978-1-4612-5350-1.

## Tags

direct sum, filtration, step quotient, associated graded module, projective splitting
-/

public section

open scoped DirectSum

namespace PaperLib

namespace DirectSum

section SupportAndStagewiseImage

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

private lemma support_erase_lt {Q : ℕ → Type*} [∀ j, AddCommMonoid (Q j)]
    [∀ j (x : Q j), Decidable (x ≠ 0)] {d : ⨁ j, Q j} {J : ℕ}
    (hd : ∀ j ∈ d.support, j < J + 1) :
    ∀ j ∈ (d.erase J).support, j < J := by
  intro j hj
  rw [DFinsupp.support_erase, Finset.mem_erase] at hj
  exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (hd j hj.2)) hj.1

private lemma toModule_eq_erase_add_single {Q : ℕ → Type*}
    [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]
    (f : ∀ j, Q j →ₗ[R] M) (j : ℕ) (d : ⨁ i, Q i) :
    _root_.DirectSum.toModule R ℕ M f d =
      _root_.DirectSum.toModule R ℕ M f (d.erase j) + f j (d j) := by
  conv_lhs => rw [← DFinsupp.erase_add_single j d]
  rw [map_add]
  exact congrArg _ (_root_.DirectSum.toModule_lof R j (d j))

/-- Over a semiring $R$, if $N : \mathbb{N} \to \mathrm{Submodule}\;R\;M$ is monotone and each
$f_j : Q_j \to_R M$ maps into $N_{j+1}$, then any $d \in \bigoplus_j Q_j$ whose support lies in
$\{0, \dots, J - 1\}$ maps into $N_J$ under `DirectSum.toModule`. -/
theorem toModule_mem_filtration_of_support_lt {Q : ℕ → Type*}
    [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)] [∀ j (x : Q j), Decidable (x ≠ 0)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    {J : ℕ} {d : ⨁ j, Q j} (hd : ∀ j ∈ d.support, j < J) :
    _root_.DirectSum.toModule R ℕ M f d ∈ N J := by
  induction J generalizing d with
  | zero =>
    have hd0 : d = 0 := DFinsupp.support_eq_empty.mp <|
      Finset.eq_empty_of_forall_notMem fun j hj ↦ Nat.not_lt_zero _ (hd j hj)
    subst hd0
    rw [map_zero]
    exact (N 0).zero_mem
  | succ J ih =>
    rw [toModule_eq_erase_add_single f J d]
    exact add_mem (hN J.le_succ (ih (support_erase_lt hd))) (hmem J (d J))

/-- Support-degree recovery for `DirectSum.toModule`: when $N$ is monotone, each $f_j$ maps into
$N_{j+1}$, and $f_j(q) \in N_j \implies q = 0$ for additive-group pieces $Q_j$, the image of $d$
belongs to $N_J$ if and only if every index in `d.support` is strictly less than $J$. -/
theorem toModule_mem_filtration_iff {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)] [∀ j (x : Q j), Decidable (x ≠ 0)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0) (J : ℕ) (d : ⨁ j, Q j) :
    _root_.DirectSum.toModule R ℕ M f d ∈ N J ↔ ∀ j ∈ d.support, j < J := by
  refine ⟨fun hmemJ j₀ hj₀ ↦ ?_, toModule_mem_filtration_of_support_lt N hN f hmem⟩
  by_contra! hle
  let K := d.support.max' ⟨j₀, hj₀⟩
  have hKmem : K ∈ d.support := Finset.max'_mem d.support ⟨j₀, hj₀⟩
  have hJK : J ≤ K := hle.trans (Finset.le_max' d.support j₀ hj₀)
  have hd' : ∀ j ∈ (-(d.erase K)).support, j < K := by
    intro j hj
    rw [DFinsupp.support_neg, DFinsupp.support_erase, Finset.mem_erase] at hj
    exact lt_of_le_of_ne (Finset.le_max' d.support j hj.2) hj.1
  have hneg : -_root_.DirectSum.toModule R ℕ M f (d.erase K) ∈ N K := by
    rw [← map_neg]
    exact toModule_mem_filtration_of_support_lt N hN f hmem hd'
  have hfK : f K (d K) ∈ N K := by
    have hsum : _root_.DirectSum.toModule R ℕ M f d +
        (-_root_.DirectSum.toModule R ℕ M f (d.erase K)) ∈ N K :=
      add_mem (hN hJK hmemJ) hneg
    rwa [toModule_eq_erase_add_single f K d,
      add_comm (_root_.DirectSum.toModule R ℕ M f (d.erase K)),
      add_neg_cancel_right] at hsum
  exact (DFinsupp.mem_support_iff.mp hKmem) (hzero K (d K) hfK)

/-- Exact filtration order of a nonzero direct-sum element: for $d \neq 0$ with maximum support
index $K = \max(\mathrm{supp}(d))$, `DirectSum.toModule R ℕ M f d` lies in
$N_{K+1} \setminus N_K$. -/
theorem toModule_mem_succ_and_notMem_of_ne_zero {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)] [∀ j (x : Q j), Decidable (x ≠ 0)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0) {d : ⨁ j, Q j} (hd : d ≠ 0) :
    _root_.DirectSum.toModule R ℕ M f d ∈
        N (d.support.max' (Finset.nonempty_iff_ne_empty.mpr
            (DFinsupp.support_eq_empty.not.mpr hd)) + 1) ∧
      _root_.DirectSum.toModule R ℕ M f d ∉
        N (d.support.max' (Finset.nonempty_iff_ne_empty.mpr
            (DFinsupp.support_eq_empty.not.mpr hd))) := by
  let hne : d.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (DFinsupp.support_eq_empty.not.mpr hd)
  let K := d.support.max' hne
  rw [toModule_mem_filtration_iff N hN f hmem hzero,
    toModule_mem_filtration_iff N hN f hmem hzero]
  refine ⟨fun j hj ↦ Nat.lt_succ_of_le (Finset.le_max' d.support j hj), fun hlt ↦ ?_⟩
  exact lt_irrefl K (hlt K (Finset.max'_mem d.support hne))

/-- Stagewise image characterization: when $N$ is monotone with $N_0 = \bot$, each $f_j$ maps into
$N_{j+1}$, and every $x \in N_{j+1}$ is congruent modulo $N_j$ to some $f_j(q)$, the stage $N_J$
consists precisely of the elements `DirectSum.toModule R ℕ M f d` with $\mathrm{supp}(d) \subseteq
\{0, \dots, J - 1\}$. -/
theorem mem_filtration_iff_exists_support_lt {Q : ℕ → Type*}
    [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)] [∀ j (x : Q j), Decidable (x ≠ 0)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hsplit : ∀ j, ∀ x ∈ N (j + 1), ∃ q, x - f j q ∈ N j) (J : ℕ) (x : M) :
    x ∈ N J ↔
      ∃ d : ⨁ j, Q j, (∀ j ∈ d.support, j < J) ∧ _root_.DirectSum.toModule R ℕ M f d = x := by
  refine ⟨?_, fun ⟨d, hd, hdx⟩ ↦ hdx ▸ toModule_mem_filtration_of_support_lt N hN f hmem hd⟩
  induction J generalizing x with
  | zero =>
    intro hx
    rw [h0, _root_.Submodule.mem_bot] at hx
    subst hx
    exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _), map_zero _⟩
  | succ J ih =>
    intro hx
    obtain ⟨q, hq⟩ := hsplit J x hx
    obtain ⟨d', hd', hdx'⟩ := ih (x - f J q) hq
    refine ⟨d' + _root_.DirectSum.lof R ℕ Q J q, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp (DFinsupp.support_add hj) with hj' | hjJ
      · exact lt_trans (hd' j hj') J.lt_succ_self
      · exact Nat.lt_succ_of_le (Finset.mem_singleton.mp (DFinsupp.support_single_subset hjJ)).le
    · rw [map_add, hdx', _root_.DirectSum.toModule_lof, sub_add_cancel]

/-- Along an exhaustive increasing filtration $N$ starting at $\bot$, maps $f_j : Q_j \to_R M$ into
$N_{j+1}$ satisfying stagewise disjointness (`hzero`) and congruence splitting (`hsplit`) assemble
into a bijective $R$-linear map `DirectSum.toModule R ℕ M f`. -/
theorem bijective_toModule_of_filtration {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0)
    (hsplit : ∀ j, ∀ x ∈ N (j + 1), ∃ q, x - f j q ∈ N j) :
    Function.Bijective (_root_.DirectSum.toModule R ℕ M f) :=
  ⟨_root_.DirectSum.toModule_injective_of_filtration N hN f hmem hzero,
    _root_.DirectSum.toModule_surjective_of_filtration N h0 htop f hsplit⟩

/-- Canonical $R$-linear isomorphism $(\bigoplus_j Q_j) \simeq_R M$ induced by maps
$f_j : Q_j \to_R M$ compatible with an exhaustive increasing filtration $N$ starting at $\bot$. -/
noncomputable def filtrationLinearEquiv {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0)
    (hsplit : ∀ j, ∀ x ∈ N (j + 1), ∃ q, x - f j q ∈ N j) :
    (⨁ j, Q j) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (_root_.DirectSum.toModule R ℕ M f)
    (bijective_toModule_of_filtration N hN h0 htop f hmem hzero hsplit)

/-- Applying `PaperLib.DirectSum.filtrationLinearEquiv` to $d \in \bigoplus_j Q_j$ agrees with
`DirectSum.toModule R ℕ M f d`. -/
@[simp, grind =]
theorem filtrationLinearEquiv_apply {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0)
    (hsplit : ∀ j, ∀ x ∈ N (j + 1), ∃ q, x - f j q ∈ N j) (d : ⨁ j, Q j) :
    filtrationLinearEquiv N hN h0 htop f hmem hzero hsplit d =
      _root_.DirectSum.toModule R ℕ M f d := by
  rfl

/-- Evaluating `PaperLib.DirectSum.filtrationLinearEquiv` on a summand generator
`DirectSum.lof R ℕ Q j q` recovers `f j q`. -/
theorem filtrationLinearEquiv_lof {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0)
    (hsplit : ∀ j, ∀ x ∈ N (j + 1), ∃ q, x - f j q ∈ N j) (j : ℕ) (q : Q j) :
    filtrationLinearEquiv N hN h0 htop f hmem hzero hsplit
        (_root_.DirectSum.lof R ℕ Q j q) = f j q := by
  rw [filtrationLinearEquiv_apply, _root_.DirectSum.toModule_lof]

/-- Under `PaperLib.DirectSum.filtrationLinearEquiv`, membership of $x \in M$ in $N_J$ is
equivalent to the support of the inverse image `(filtrationLinearEquiv ...).symm x` being bounded
strictly below $J$. -/
theorem filtrationLinearEquiv_symm_mem_iff {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)] [∀ j (x : Q j), Decidable (x ≠ 0)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0)
    (hsplit : ∀ j, ∀ x ∈ N (j + 1), ∃ q, x - f j q ∈ N j) (J : ℕ) (x : M) :
    x ∈ N J ↔
      ∀ j ∈ ((filtrationLinearEquiv N hN h0 htop f hmem hzero hsplit).symm x).support, j < J := by
  let e := filtrationLinearEquiv N hN h0 htop f hmem hzero hsplit
  conv_lhs => rw [← e.apply_symm_apply x]
  exact toModule_mem_filtration_iff N hN f hmem hzero J (e.symm x)

end SupportAndStagewiseImage

end DirectSum

namespace Submodule

section StepQuotient

variable {R M M' M'' : Type*} [Ring R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- The $j$-th step quotient $\mathrm{gr}_j(N) = N_{j+1} / (N_j \cap_{N_{j+1}} M)$ of an
$\mathbb{N}$-indexed family of $R$-submodules $N : \mathbb{N} \to \mathrm{Submodule}\;R\;M$, formed
without requiring monotonicity by pulling $N_j$ back along `(N (j + 1)).subtype`. -/
abbrev filtrationStepQuotient (N : ℕ → _root_.Submodule R M) (j : ℕ) : Type _ :=
  N (j + 1) ⧸ (N j).comap (N (j + 1)).subtype

/-- The $R$-linear map $\mathrm{gr}_j(g) : \mathrm{gr}_j(N) \to_R \mathrm{gr}_j(N')$ induced on the
$j$-th step quotients by an $R$-linear map $g : M \to_R M'$ satisfying $g(N_k) \subseteq N'_k$ for
all $k \in \mathbb{N}$. -/
def stepQuotientMap (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j)) (j : ℕ) :
    filtrationStepQuotient N j →ₗ[R] filtrationStepQuotient N' j :=
  _root_.Submodule.mapQ ((N j).comap (N (j + 1)).subtype) ((N' j).comap (N' (j + 1)).subtype)
    (g.restrict (hg (j + 1))) (fun _ hx ↦ hg j hx)

/-- Evaluating `PaperLib.Submodule.stepQuotientMap` on a quotient class
$\overline{x} \in \mathrm{gr}_j(N)$ sends it to the class of $g(x) \in N'_{j+1}$ in
$\mathrm{gr}_j(N')$. -/
@[simp, grind =]
theorem stepQuotientMap_mk (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j)) (j : ℕ) (x : N (j + 1)) :
    stepQuotientMap N N' g hg j (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk ⟨g x, hg (j + 1) x.2⟩ := by
  rfl

/-- `PaperLib.Submodule.stepQuotientMap` sends the identity linear map on $M$ to the identity linear
map on each step quotient $\mathrm{gr}_j(N)$. -/
@[simp]
theorem stepQuotientMap_id (N : ℕ → _root_.Submodule R M) (j : ℕ) :
    stepQuotientMap N N LinearMap.id (fun _ ↦ Set.mapsTo_id _) j = LinearMap.id := by
  ext ⟨_⟩
  rfl

/-- `PaperLib.Submodule.stepQuotientMap` commutes with composition of filtration-preserving linear
maps. -/
theorem stepQuotientMap_comp (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (N'' : ℕ → _root_.Submodule R M'') (g : M →ₗ[R] M') (g' : M' →ₗ[R] M'')
    (hg : ∀ j, Set.MapsTo g (N j) (N' j)) (hg' : ∀ j, Set.MapsTo g' (N' j) (N'' j)) (j : ℕ) :
    stepQuotientMap N N'' (g' ∘ₗ g) (fun k ↦ (hg' k).comp (hg k)) j =
      stepQuotientMap N' N'' g' hg' j ∘ₗ stepQuotientMap N N' g hg j := by
  ext ⟨_⟩
  rfl

end StepQuotient

end Submodule

namespace DirectSum

section SymbolAndGraded

variable {R M M' M'' : Type*} [Ring R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- The $j$-th filtration symbol map $\sigma_j : Q_j \to_R \mathrm{gr}_j(N)$ sending $q \in Q_j$ to
the class of $f_j(q) \in N_{j+1}$ in `PaperLib.Submodule.filtrationStepQuotient N j`. -/
def filtrationSymbol {Q : ℕ → Type*} [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (f : ∀ j, Q j →ₗ[R] M) (hf : ∀ j q, f j q ∈ N (j + 1))
    (j : ℕ) :
    Q j →ₗ[R] Submodule.filtrationStepQuotient N j :=
  ((N j).comap (N (j + 1)).subtype).mkQ ∘ₗ (f j).codRestrict (N (j + 1)) (hf j)

/-- Evaluating `PaperLib.DirectSum.filtrationSymbol N f hf j` at $q \in Q_j$ yields the quotient
class of $f_j(q) \in N_{j+1}$ in `PaperLib.Submodule.filtrationStepQuotient N j`. -/
@[simp, grind =]
theorem filtrationSymbol_apply {Q : ℕ → Type*} [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (f : ∀ j, Q j →ₗ[R] M) (hf : ∀ j q, f j q ∈ N (j + 1))
    (j : ℕ) (q : Q j) :
    filtrationSymbol N f hf j q = _root_.Submodule.Quotient.mk ⟨f j q, hf j q⟩ := by
  rfl

/-- An element $q \in Q_j$ lies in the kernel of `PaperLib.DirectSum.filtrationSymbol N f hf j` if
and only if $f_j(q) \in N_j$. -/
theorem filtrationSymbol_eq_zero_iff {Q : ℕ → Type*}
    [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (f : ∀ j, Q j →ₗ[R] M) (hf : ∀ j q, f j q ∈ N (j + 1))
    (j : ℕ) (q : Q j) :
    filtrationSymbol N f hf j q = 0 ↔ f j q ∈ N j := by
  rw [filtrationSymbol_apply, _root_.Submodule.Quotient.mk_eq_zero, _root_.Submodule.mem_comap,
    _root_.Submodule.coe_subtype]

/-- The associated graded $R$-linear homomorphism
$\mathrm{gr}(g) : \bigoplus_j \mathrm{gr}_j(N) \to_R \bigoplus_j \mathrm{gr}_j(N')$ induced
componentwise by `PaperLib.Submodule.stepQuotientMap`. -/
def associatedGradedMap (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j)) :
    (⨁ j, Submodule.filtrationStepQuotient N j) →ₗ[R]
      ⨁ j, Submodule.filtrationStepQuotient N' j :=
  _root_.DirectSum.lmap (Submodule.stepQuotientMap N N' g hg)

/-- Degree-$j$ component evaluation of `PaperLib.DirectSum.associatedGradedMap` via
`PaperLib.Submodule.stepQuotientMap`. -/
@[simp, grind =]
theorem associatedGradedMap_apply (N : ℕ → _root_.Submodule R M)
    (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j))
    (d : ⨁ j, Submodule.filtrationStepQuotient N j) (j : ℕ) :
    associatedGradedMap N N' g hg d j = Submodule.stepQuotientMap N N' g hg j (d j) := by
  rfl

/-- Applying `PaperLib.DirectSum.associatedGradedMap` to a degree-$j$ generator
$\mathrm{lof}_j(\overline{x})$ returns $\mathrm{lof}_j(\overline{g(x)})$. -/
@[simp]
theorem associatedGradedMap_lof_mk (N : ℕ → _root_.Submodule R M)
    (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j)) (j : ℕ) (x : N (j + 1)) :
    associatedGradedMap N N' g hg
        (_root_.DirectSum.lof R ℕ (Submodule.filtrationStepQuotient N) j
          (_root_.Submodule.Quotient.mk x)) =
      _root_.DirectSum.lof R ℕ (Submodule.filtrationStepQuotient N') j
        (_root_.Submodule.Quotient.mk ⟨g x, hg (j + 1) x.2⟩) := by
  change _root_.DirectSum.lmap (Submodule.stepQuotientMap N N' g hg) _ = _
  rw [_root_.DirectSum.lmap_lof, Submodule.stepQuotientMap_mk]

/-- `PaperLib.DirectSum.associatedGradedMap` sends the identity linear map on $M$ to the identity
linear map on $\bigoplus_j \mathrm{gr}_j(N)$. -/
@[simp]
theorem associatedGradedMap_id (N : ℕ → _root_.Submodule R M) :
    associatedGradedMap N N LinearMap.id (fun _ ↦ Set.mapsTo_id _) = LinearMap.id := by
  change _root_.DirectSum.lmap (Submodule.stepQuotientMap N N LinearMap.id _) = LinearMap.id
  rw [funext (Submodule.stepQuotientMap_id N), _root_.DirectSum.lmap_id]

/-- `PaperLib.DirectSum.associatedGradedMap` commutes with composition of filtration-preserving
linear maps. -/
theorem associatedGradedMap_comp (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (N'' : ℕ → _root_.Submodule R M'') (g : M →ₗ[R] M') (g' : M' →ₗ[R] M'')
    (hg : ∀ j, Set.MapsTo g (N j) (N' j)) (hg' : ∀ j, Set.MapsTo g' (N' j) (N'' j)) :
    associatedGradedMap N N'' (g' ∘ₗ g) (fun k ↦ (hg' k).comp (hg k)) =
      associatedGradedMap N' N'' g' hg' ∘ₗ associatedGradedMap N N' g hg := by
  change _root_.DirectSum.lmap (Submodule.stepQuotientMap N N'' (g' ∘ₗ g) _) =
    _root_.DirectSum.lmap (Submodule.stepQuotientMap N' N'' g' hg') ∘ₗ
      _root_.DirectSum.lmap (Submodule.stepQuotientMap N N' g hg)
  rw [funext (Submodule.stepQuotientMap_comp N N' N'' g g' hg hg'), _root_.DirectSum.lmap_comp]

/-- For an additive-group piece $Q_j$, the $j$-th symbol map
`PaperLib.DirectSum.filtrationSymbol N f hf j` is injective if and only if
$f_j(q) \in N_j \implies q = 0$ for every $q \in Q_j$. -/
theorem injective_filtrationSymbol_iff {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (f : ∀ j, Q j →ₗ[R] M) (hf : ∀ j q, f j q ∈ N (j + 1))
    (j : ℕ) :
    Function.Injective (filtrationSymbol N f hf j) ↔ ∀ q, f j q ∈ N j → q = 0 := by
  rw [injective_iff_map_eq_zero]
  exact forall_congr' fun q ↦ by rw [filtrationSymbol_eq_zero_iff]

/-- The $j$-th symbol map `PaperLib.DirectSum.filtrationSymbol N f hf j` is surjective if and only
if every $x \in N_{j+1}$ is congruent modulo $N_j$ to $f_j(q)$ for some $q \in Q_j$. -/
theorem surjective_filtrationSymbol_iff {Q : ℕ → Type*}
    [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (f : ∀ j, Q j →ₗ[R] M) (hf : ∀ j q, f j q ∈ N (j + 1))
    (j : ℕ) :
    Function.Surjective (filtrationSymbol N f hf j) ↔
      ∀ x ∈ N (j + 1), ∃ q, x - f j q ∈ N j := by
  constructor
  · intro hsurj x hx
    obtain ⟨q, hq⟩ := hsurj (_root_.Submodule.Quotient.mk ⟨x, hx⟩)
    refine ⟨q, ?_⟩
    rw [filtrationSymbol_apply, _root_.Submodule.Quotient.eq, _root_.Submodule.mem_comap,
      _root_.Submodule.coe_subtype, AddSubgroupClass.coe_sub] at hq
    simpa only [neg_sub] using (N j).neg_mem hq
  · intro hsplit y
    obtain ⟨⟨x, hx⟩, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ y
    obtain ⟨q, hq⟩ := hsplit x hx
    refine ⟨q, ?_⟩
    rw [filtrationSymbol_apply, _root_.Submodule.Quotient.eq, _root_.Submodule.mem_comap,
      _root_.Submodule.coe_subtype, AddSubgroupClass.coe_sub]
    simpa only [neg_sub] using (N j).neg_mem hq

/-- Under monotonicity, $N_0 = \bot$, and injectivity of every symbol map $\sigma_j$, the direct-sum
map `DirectSum.toModule R ℕ M f` is surjective if and only if $N$ is exhaustive ($\bigsqcup_j N_j =
\top$) and every symbol map $\sigma_j$ is surjective. -/
theorem surjective_toModule_iff_iSup_eq_top_and_surjective_filtrationSymbol {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥)
    (f : ∀ j, Q j →ₗ[R] M) (hf : ∀ j q, f j q ∈ N (j + 1))
    (hinj : ∀ j, Function.Injective (filtrationSymbol N f hf j)) :
    Function.Surjective (_root_.DirectSum.toModule R ℕ M f) ↔
      ⨆ j, N j = ⊤ ∧ ∀ j, Function.Surjective (filtrationSymbol N f hf j) := by
  classical
  have hzero : ∀ j q, f j q ∈ N j → q = 0 :=
    fun j ↦ (injective_filtrationSymbol_iff N f hf j).mp (hinj j)
  constructor
  · intro hsurj
    refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨d, rfl⟩ := hsurj x
      let J := d.support.sup id + 1
      have hd : ∀ k ∈ d.support, k < J :=
        fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      exact _root_.Submodule.mem_iSup_of_mem J
        (toModule_mem_filtration_of_support_lt N hN f hf hd)
    · rw [surjective_filtrationSymbol_iff]
      intro x hx
      obtain ⟨d, rfl⟩ := hsurj x
      have hd : ∀ m ∈ d.support, m < j + 1 :=
        (toModule_mem_filtration_iff N hN f hf hzero (j + 1) d).mp hx
      refine ⟨d j, ?_⟩
      rw [toModule_eq_erase_add_single f j d, add_sub_cancel_right]
      exact toModule_mem_filtration_of_support_lt N hN f hf (support_erase_lt hd)
  · rintro ⟨htop, hsurj⟩
    exact _root_.DirectSum.toModule_surjective_of_filtration N h0 htop f fun j ↦
      (surjective_filtrationSymbol_iff N f hf j).mp (hsurj j)

/-- Under monotonicity, $N_0 = \bot$, and injectivity of every symbol map $\sigma_j$, the direct-sum
map `DirectSum.toModule R ℕ M f` is bijective if and only if $N$ is exhaustive and every symbol map
$\sigma_j$ is surjective. -/
theorem bijective_toModule_iff_iSup_eq_top_and_surjective_filtrationSymbol {Q : ℕ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥)
    (f : ∀ j, Q j →ₗ[R] M) (hf : ∀ j q, f j q ∈ N (j + 1))
    (hinj : ∀ j, Function.Injective (filtrationSymbol N f hf j)) :
    Function.Bijective (_root_.DirectSum.toModule R ℕ M f) ↔
      ⨆ j, N j = ⊤ ∧ ∀ j, Function.Surjective (filtrationSymbol N f hf j) := by
  have hzero : ∀ j q, f j q ∈ N j → q = 0 :=
    fun j ↦ (injective_filtrationSymbol_iff N f hf j).mp (hinj j)
  rw [Function.Bijective,
    and_iff_right (_root_.DirectSum.toModule_injective_of_filtration N hN f hf hzero),
    surjective_toModule_iff_iSup_eq_top_and_surjective_filtrationSymbol N hN h0 f hf hinj]

/-- Projective splitting of exhaustive filtrations: if $N$ is monotone with $N_0 = \bot$ and
$\bigsqcup_j N_j = \top$, and every step quotient $\mathrm{gr}_j(N)$ is projective over $R$, then
there exist $R$-linear maps $s_j : \mathrm{gr}_j(N) \to_R M$ landing in $N_{j+1}$ whose direct-sum
assembly `DirectSum.toModule R ℕ M s` is bijective. -/
theorem exists_filtration_linearEquiv_of_projective
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    [∀ j, Module.Projective R (Submodule.filtrationStepQuotient N j)] :
    ∃ s : ∀ j, Submodule.filtrationStepQuotient N j →ₗ[R] M,
      (∀ j q, s j q ∈ N (j + 1)) ∧
        Function.Bijective (_root_.DirectSum.toModule R ℕ M s) := by
  have hsec : ∀ j, ∃ t : Submodule.filtrationStepQuotient N j →ₗ[R] N (j + 1),
      ((N j).comap (N (j + 1)).subtype).mkQ ∘ₗ t = LinearMap.id :=
    fun j ↦ Module.projective_lifting_property
      ((N j).comap (N (j + 1)).subtype).mkQ LinearMap.id (_root_.Submodule.mkQ_surjective _)
  choose t ht using hsec
  let s : ∀ j, Submodule.filtrationStepQuotient N j →ₗ[R] M := fun j ↦ (N (j + 1)).subtype ∘ₗ t j
  have hs_mem : ∀ j q, s j q ∈ N (j + 1) := fun j q ↦ (t j q).2
  have hsym : ∀ j, filtrationSymbol N s hs_mem j = LinearMap.id := by
    intro j
    apply LinearMap.ext
    intro q
    exact LinearMap.congr_fun (ht j) q
  refine ⟨s, hs_mem, ?_⟩
  refine (bijective_toModule_iff_iSup_eq_top_and_surjective_filtrationSymbol N hN h0 s hs_mem
    fun j ↦ ?_).mpr ⟨htop, fun j ↦ ?_⟩
  · rw [hsym j]
    exact Function.injective_id
  · rw [hsym j]
    exact Function.surjective_id

/-- When $N$ is an exhaustive increasing filtration starting at $\bot$ with projective step
quotients over $R$, the associated graded module $\bigoplus_j \mathrm{gr}_j(N)$ is $R$-linearly
isomorphic to $M$. -/
theorem nonempty_stepQuotient_linearEquiv_of_projective
    (N : ℕ → _root_.Submodule R M) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    [∀ j, Module.Projective R (Submodule.filtrationStepQuotient N j)] :
    Nonempty ((⨁ j, Submodule.filtrationStepQuotient N j) ≃ₗ[R] M) := by
  obtain ⟨s, _, hbij⟩ := exists_filtration_linearEquiv_of_projective N hN h0 htop
  exact ⟨LinearEquiv.ofBijective (_root_.DirectSum.toModule R ℕ M s) hbij⟩

/-- Over a division ring $K$, every exhaustive increasing subspace filtration starting at $\bot$
splits non-canonically as a $K$-linear isomorphism $(\bigoplus_j \mathrm{gr}_j(N)) \simeq_K V$. -/
theorem nonempty_stepQuotient_linearEquiv_of_divisionRing {K V : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    (N : ℕ → _root_.Submodule K V) (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤) :
    Nonempty ((⨁ j, Submodule.filtrationStepQuotient N j) ≃ₗ[K] V) :=
  nonempty_stepQuotient_linearEquiv_of_projective N hN h0 htop

/-- Ascending-filtration reflection of injectivity: if $g : M \to_R M'$ preserves submodules, $N$ is
monotone, $N_0 = \bot$, $\bigsqcup_j N_j = \top$, and $\mathrm{gr}(g)$ is injective, then $g$ is
injective. -/
theorem injective_of_associatedGradedMap_injective
    (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j))
    (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤)
    (hinj : Function.Injective (associatedGradedMap N N' g hg)) :
    Function.Injective g := by
  have hinj_step : ∀ j, Function.Injective (Submodule.stepQuotientMap N N' g hg j) :=
    (_root_.DirectSum.lmap_injective _).mp hinj
  have hstage : ∀ J, ∀ x ∈ N J, g x = 0 → x = 0 := by
    intro J
    induction J with
    | zero =>
      intro x hx _
      rwa [h0, _root_.Submodule.mem_bot] at hx
    | succ J ih =>
      intro x hx hgx
      have hmk : Submodule.stepQuotientMap N N' g hg J (_root_.Submodule.Quotient.mk ⟨x, hx⟩) =
          0 := by
        rw [Submodule.stepQuotientMap_mk, _root_.Submodule.Quotient.mk_eq_zero,
          _root_.Submodule.mem_comap, _root_.Submodule.coe_subtype]
        change g x ∈ N' J
        rw [hgx]
        exact (N' J).zero_mem
      have hx0 :
          _root_.Submodule.Quotient.mk (p := (N J).comap (N (J + 1)).subtype) ⟨x, hx⟩ = 0 :=
        (injective_iff_map_eq_zero _).mp (hinj_step J) _ hmk
      rw [_root_.Submodule.Quotient.mk_eq_zero, _root_.Submodule.mem_comap,
        _root_.Submodule.coe_subtype] at hx0
      exact ih x hx0 hgx
  rw [injective_iff_map_eq_zero]
  intro x hgx
  have hmem_top : x ∈ ⨆ j, N j := htop.symm ▸ _root_.Submodule.mem_top
  obtain ⟨J, hxJ⟩ := (_root_.Submodule.mem_iSup_of_directed N hN.directed_le).mp hmem_top
  exact hstage J x hxJ hgx

/-- Ascending-filtration reflection of surjectivity: if $g : M \to_R M'$ preserves submodules,
$N'_0 = \bot$, $\bigsqcup_j N'_j = \top$, and $\mathrm{gr}(g)$ is surjective, then $g$ is surjective
(requiring no monotonicity hypothesis on $N$ or $N'$). -/
theorem surjective_of_associatedGradedMap_surjective
    (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j))
    (h0' : N' 0 = ⊥) (htop' : ⨆ j, N' j = ⊤)
    (hsurj : Function.Surjective (associatedGradedMap N N' g hg)) :
    Function.Surjective g := by
  have hsurj_step : ∀ j, Function.Surjective (Submodule.stepQuotientMap N N' g hg j) :=
    (_root_.DirectSum.lmap_surjective _).mp hsurj
  rw [← LinearMap.range_eq_top, eq_top_iff, ← htop', iSup_le_iff]
  intro J
  induction J with
  | zero =>
    rw [h0']
    exact bot_le
  | succ J ih =>
    intro y hy
    obtain ⟨q, hq⟩ := hsurj_step J (_root_.Submodule.Quotient.mk ⟨y, hy⟩)
    obtain ⟨⟨x, hx⟩, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ q
    rw [Submodule.stepQuotientMap_mk, _root_.Submodule.Quotient.eq, _root_.Submodule.mem_comap,
      _root_.Submodule.coe_subtype, AddSubgroupClass.coe_sub] at hq
    have hyx : y - g x ∈ N' J := by simpa only [neg_sub] using (N' J).neg_mem hq
    obtain ⟨z, hz⟩ := ih hyx
    exact ⟨x + z, by rw [map_add, hz, add_sub_cancel]⟩

/-- Ascending-filtration reflection of bijectivity: if $g : M \to_R M'$ preserves submodules, $N$ is
monotone, $N_0 = \bot$, $N'_0 = \bot$, $\bigsqcup_j N_j = \top$, $\bigsqcup_j N'_j = \top$, and
$\mathrm{gr}(g)$ is bijective, then $g$ is bijective. -/
theorem bijective_of_associatedGradedMap_bijective
    (N : ℕ → _root_.Submodule R M) (N' : ℕ → _root_.Submodule R M')
    (g : M →ₗ[R] M') (hg : ∀ j, Set.MapsTo g (N j) (N' j))
    (hN : Monotone N) (h0 : N 0 = ⊥) (h0' : N' 0 = ⊥)
    (htop : ⨆ j, N j = ⊤) (htop' : ⨆ j, N' j = ⊤)
    (hbij : Function.Bijective (associatedGradedMap N N' g hg)) :
    Function.Bijective g :=
  ⟨injective_of_associatedGradedMap_injective N N' g hg hN h0 htop hbij.1,
    surjective_of_associatedGradedMap_surjective N N' g hg h0' htop' hbij.2⟩

end SymbolAndGraded

section Witnesses

/-- The two-step exhaustive increasing $\mathbb{Z}$-submodule filtration on $\mathbb{Z}$ given by
$N_0 = \bot$, $N_1 = 2\mathbb{Z}$, and $N_{j+2} = \top$, whose step quotient
$\mathrm{gr}_1(N) \cong \mathbb{Z} / 2\mathbb{Z}$ is non-projective over $\mathbb{Z}$. -/
def twoStepIntFiltration : ℕ → _root_.Submodule ℤ ℤ
  | 0 => ⊥
  | 1 => Ideal.span {(2 : ℤ)}
  | _ + 2 => ⊤

/-- At stage $0$, `PaperLib.DirectSum.twoStepIntFiltration` is $\bot$. -/
@[simp, grind =]
theorem twoStepIntFiltration_zero : twoStepIntFiltration 0 = ⊥ := by rfl

/-- At stage $1$, `PaperLib.DirectSum.twoStepIntFiltration` is the principal ideal $2\mathbb{Z}$. -/
@[simp, grind =]
theorem twoStepIntFiltration_one : twoStepIntFiltration 1 = Ideal.span {(2 : ℤ)} := by rfl

/-- At every stage $j + 2 \ge 2$, `PaperLib.DirectSum.twoStepIntFiltration` is $\top$. -/
@[simp, grind =]
theorem twoStepIntFiltration_add_two (j : ℕ) : twoStepIntFiltration (j + 2) = ⊤ := by rfl

/-- `PaperLib.DirectSum.twoStepIntFiltration` is monotone ($N_0 \le N_1 \le N_2 \le \cdots$). -/
theorem monotone_twoStepIntFiltration : Monotone twoStepIntFiltration := by
  refine monotone_nat_of_le_succ ?_
  rintro (_ | _ | _)
  · exact bot_le
  · exact le_top
  · exact le_rfl

/-- `PaperLib.DirectSum.twoStepIntFiltration` is exhaustive ($\bigsqcup_j N_j = \top$). -/
theorem iSup_twoStepIntFiltration : ⨆ j, twoStepIntFiltration j = ⊤ :=
  eq_top_iff.mpr (le_iSup_of_le 2 (by rw [twoStepIntFiltration_add_two 0]))

/-- Sharpness counterexample over $\mathbb{Z}$: although `PaperLib.DirectSum.twoStepIntFiltration`
is monotone, starts at $\bot$, and is exhaustive, its associated graded module carries $2$-torsion
in degree $1$ and therefore admits no $\mathbb{Z}$-linear isomorphism to $\mathbb{Z}$. -/
theorem isEmpty_stepQuotient_linearEquiv_twoStepIntFiltration :
    IsEmpty ((⨁ j, Submodule.filtrationStepQuotient twoStepIntFiltration j) ≃ₗ[ℤ] ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  let c : Submodule.filtrationStepQuotient twoStepIntFiltration 1 :=
    _root_.Submodule.Quotient.mk ⟨1, _root_.Submodule.mem_top⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [_root_.Submodule.Quotient.mk_eq_zero, _root_.Submodule.mem_comap,
      _root_.Submodule.coe_subtype, twoStepIntFiltration_one, Ideal.mem_span_singleton] at hc0
    have h1 : (2 : ℤ) ∣ 1 := hc0
    obtain ⟨k, hk⟩ := h1
    omega
  have hc_two : (2 : ℤ) • c = 0 := by
    have hmk : (2 : ℤ) • c = _root_.Submodule.Quotient.mk ⟨2, _root_.Submodule.mem_top⟩ := rfl
    rw [hmk, _root_.Submodule.Quotient.mk_eq_zero, _root_.Submodule.mem_comap,
      _root_.Submodule.coe_subtype, twoStepIntFiltration_one, Ideal.mem_span_singleton]
  let z : ⨁ j, Submodule.filtrationStepQuotient twoStepIntFiltration j :=
    _root_.DirectSum.lof ℤ ℕ (Submodule.filtrationStepQuotient twoStepIntFiltration) 1 c
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hz1 := DFunLike.congr_fun hz0 1
    dsimp only [z] at hz1
    rw [_root_.DirectSum.lof_apply, _root_.DirectSum.zero_apply] at hz1
    exact hc_ne hz1
  have hz_two : (2 : ℤ) • z = 0 := by
    rw [← map_smul, hc_two, map_zero]
  have hez : (2 : ℤ) • e z = 0 := by
    rw [← map_smul, hz_two, map_zero]
  rw [smul_eq_mul, mul_eq_zero] at hez
  have hez0 : e z = 0 := hez.resolve_left (by decide)
  exact hz_ne (e.injective (hez0.trans e.map_zero.symm))

/-- Positive witness filtration on $\mathbb{N} \to_0 \mathbb{Z}$ whose $j$-th stage consists of
finitely supported integer sequences supported strictly below $j$. -/
def finsuppPrefixIntFiltration (j : ℕ) : _root_.Submodule ℤ (ℕ →₀ ℤ) :=
  Finsupp.supported ℤ ℤ (Set.Iio j)

/-- Membership characterization for `PaperLib.DirectSum.finsuppPrefixIntFiltration`: $x$ belongs to
stage $j$ if and only if $\mathrm{supp}(x) \subseteq \{0, \dots, j - 1\}$. -/
@[simp, grind =]
theorem mem_finsuppPrefixIntFiltration_iff (j : ℕ) (x : ℕ →₀ ℤ) :
    x ∈ finsuppPrefixIntFiltration j ↔ (x.support : Set ℕ) ⊆ Set.Iio j := by
  rfl

/-- Coordinate $\mathbb{Z}$-linear inclusion $\mathbb{Z} \to_{\mathbb{Z}} (\mathbb{N} \to_0
\mathbb{Z})$ at index $j \in \mathbb{N}$ via `Finsupp.lsingle`. -/
noncomputable def finsuppCoordInclusion (j : ℕ) : ℤ →ₗ[ℤ] ℕ →₀ ℤ :=
  Finsupp.lsingle j

/-- Applying `PaperLib.DirectSum.finsuppCoordInclusion j` to $q \in \mathbb{Z}$ yields
`Finsupp.single j q`. -/
@[simp, grind =]
theorem finsuppCoordInclusion_apply (j : ℕ) (q : ℤ) :
    finsuppCoordInclusion j q = Finsupp.single j q := by
  rfl

/-- `PaperLib.DirectSum.finsuppPrefixIntFiltration` is monotone in the cutoff index
$j \in \mathbb{N}$. -/
theorem monotone_finsuppPrefixIntFiltration : Monotone finsuppPrefixIntFiltration :=
  fun _ _ hij _ hx ↦ hx.trans (Set.Iio_subset_Iio hij)

/-- At stage $0$, `PaperLib.DirectSum.finsuppPrefixIntFiltration` is $\bot$. -/
@[simp]
theorem finsuppPrefixIntFiltration_zero : finsuppPrefixIntFiltration 0 = ⊥ := by
  rw [finsuppPrefixIntFiltration,
    show Set.Iio (0 : ℕ) = ∅ from Set.eq_empty_of_forall_notMem fun _ h ↦ Nat.not_lt_zero _ h,
    Finsupp.supported_empty]

/-- `PaperLib.DirectSum.finsuppPrefixIntFiltration` is exhaustive on
$\mathbb{N} \to_0 \mathbb{Z}$. -/
theorem iSup_finsuppPrefixIntFiltration : ⨆ j, finsuppPrefixIntFiltration j = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let J := x.support.sup id + 1
  refine _root_.Submodule.mem_iSup_of_mem J ?_
  rw [mem_finsuppPrefixIntFiltration_iff]
  intro k hk
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hk))

/-- Every coordinate inclusion `PaperLib.DirectSum.finsuppCoordInclusion j` lands in stage $j + 1$
of `PaperLib.DirectSum.finsuppPrefixIntFiltration`. -/
theorem finsuppCoordInclusion_mem_succ (j : ℕ) (q : ℤ) :
    finsuppCoordInclusion j q ∈ finsuppPrefixIntFiltration (j + 1) :=
  Finsupp.single_mem_supported ℤ q (Nat.lt_succ_self j)

/-- Stagewise disjointness for `PaperLib.DirectSum.finsuppCoordInclusion`: landing in stage $j$
forces the input integer to be $0$. -/
theorem finsuppCoordInclusion_eq_zero_of_mem (j : ℕ) (q : ℤ)
    (hq : finsuppCoordInclusion j q ∈ finsuppPrefixIntFiltration j) : q = 0 := by
  have hj := (Finsupp.mem_supported' ℤ (finsuppCoordInclusion j q)).mp hq j (lt_irrefl j)
  simpa only [finsuppCoordInclusion_apply, Finsupp.single_eq_same] using hj

/-- Stagewise congruence splitting for `PaperLib.DirectSum.finsuppCoordInclusion`: subtracting
coordinate $j$ moves any $x \in \mathrm{finsuppPrefixIntFiltration}(j + 1)$ into stage $j$. -/
theorem exists_sub_finsuppCoordInclusion_mem (j : ℕ) (x : ℕ →₀ ℤ)
    (hx : x ∈ finsuppPrefixIntFiltration (j + 1)) :
    ∃ q : ℤ, x - finsuppCoordInclusion j q ∈ finsuppPrefixIntFiltration j := by
  refine ⟨x j, (Finsupp.mem_supported' ℤ _).mpr fun k hk ↦ ?_⟩
  simp only [Set.mem_Iio, not_lt] at hk
  rw [Finsupp.sub_apply, finsuppCoordInclusion_apply]
  rcases hk.eq_or_lt with rfl | hjk
  · rw [Finsupp.single_eq_same, sub_self]
  · have hxk : x k = 0 := (Finsupp.mem_supported' ℤ x).mp hx k (by simp only [Set.mem_Iio]; omega)
    rw [hxk, Finsupp.single_eq_of_ne (ne_of_gt hjk), sub_zero]

/-- Concrete non-degenerate $\mathbb{Z}$-linear isomorphism
$(\bigoplus_{j : \mathbb{N}} \mathbb{Z}) \simeq_{\mathbb{Z}} (\mathbb{N} \to_0 \mathbb{Z})$
instantiating `PaperLib.DirectSum.filtrationLinearEquiv` on the nontrivial torsion-free module
$\mathbb{N} \to_0 \mathbb{Z}$. -/
noncomputable def finsuppPrefixIntFiltrationLinearEquiv :
    (⨁ _ : ℕ, ℤ) ≃ₗ[ℤ] (ℕ →₀ ℤ) :=
  filtrationLinearEquiv finsuppPrefixIntFiltration monotone_finsuppPrefixIntFiltration
    finsuppPrefixIntFiltration_zero iSup_finsuppPrefixIntFiltration finsuppCoordInclusion
    finsuppCoordInclusion_mem_succ finsuppCoordInclusion_eq_zero_of_mem
    exists_sub_finsuppCoordInclusion_mem

/-- Evaluating `PaperLib.DirectSum.finsuppPrefixIntFiltrationLinearEquiv` on the degree-$j$
generator `DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) j q` yields `Finsupp.single j q`. -/
@[simp, grind =]
theorem finsuppPrefixIntFiltrationLinearEquiv_lof (j : ℕ) (q : ℤ) :
    finsuppPrefixIntFiltrationLinearEquiv (_root_.DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) j q) =
      Finsupp.single j q := by
  change filtrationLinearEquiv finsuppPrefixIntFiltration monotone_finsuppPrefixIntFiltration
      finsuppPrefixIntFiltration_zero iSup_finsuppPrefixIntFiltration finsuppCoordInclusion
      finsuppCoordInclusion_mem_succ finsuppCoordInclusion_eq_zero_of_mem
      exists_sub_finsuppCoordInclusion_mem (_root_.DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) j q) =
    Finsupp.single j q
  rw [filtrationLinearEquiv_lof, finsuppCoordInclusion_apply]

end Witnesses

end DirectSum

-- Non-vacuity witness: `finsuppPrefixIntFiltrationLinearEquiv` maps the degree-2 generator into
-- stage 3 and strictly outside stage 2.
example :
    DirectSum.finsuppPrefixIntFiltrationLinearEquiv (_root_.DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 2 1) ∈
        DirectSum.finsuppPrefixIntFiltration 3 ∧
      DirectSum.finsuppPrefixIntFiltrationLinearEquiv (_root_.DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 2 1) ∉
        DirectSum.finsuppPrefixIntFiltration 2 := by
  rw [DirectSum.finsuppPrefixIntFiltrationLinearEquiv_lof]
  refine ⟨Finsupp.single_mem_supported ℤ 1 (by decide), fun hmem ↦ ?_⟩
  have h0 := (Finsupp.mem_supported' ℤ (Finsupp.single (2 : ℕ) (1 : ℤ))).mp hmem 2 (by decide)
  rw [Finsupp.single_eq_same] at h0
  omega

end PaperLib
