/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm
public import TauCeti.Algebra.Lie.UniversalEnveloping.Subalgebra

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Weyl Group Integrality, Iwasawa PBW Factorization, and Infinite-Group Sharpness

Algebraic foundations connecting finite Weyl or reflection group invariant theory to triangular
Poincaré–Birkhoff–Witt factorization of universal enveloping algebras in the representation theory
of real reductive groups, following Bourbaki (*Commutative Algebra*, Chapter V, §1.9), Wallach
(*Real Reductive Groups I*, §3.7), and Casselman (*Canonical extensions of Harish-Chandra modules to
representations of G*, Canad. J. Math. 41 (1989), 385–438, §2). All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* **Finite group invariant integrality & module finiteness**: `OsborneWeyl.fixedSubalgebra`,
  `OsborneWeyl.orbitPolynomial`, `OsborneWeyl.orbitInvariantPolynomial`,
  `OsborneWeyl.algebra_isIntegral_fixedSubalgebra`,
  `OsborneWeyl.finite_over_fixedSubalgebra_of_finiteType`,
  `OsborneWeyl.finite_mvPolynomial_over_fixedSubalgebra`,
  `OsborneWeyl.finite_symmetricAlgebra_over_fixedSubalgebra`.
* **PBW commutator reordering & Iwasawa factorization**:
  `OsborneWeyl.prod_ofFn_ι_perm_sub_mem_pbwFiltration`,
  `OsborneWeyl.pbwFiltration_succ_le_iwasawaFiltered_sup`, `OsborneWeyl.iwasawa_enveloping_span`.
* **Rank-one Weyl basis & infinite scaling sharpness**:
  `OsborneWeyl.fixedSubalgebra_rankOneWeylAction`, `OsborneWeyl.rankOneWeylBasis`,
  `OsborneWeyl.finrank_rankOneWeyl_eq_card`, `OsborneWeyl.fixedSubalgebra_infiniteScalingAction`,
  `OsborneWeyl.not_finite_infiniteScalingAction`,
  `OsborneWeyl.not_isIntegral_infiniteScalingAction`.

## Source correspondence

* Blueprint companion `WeylIntegrality.tex` (`\label{sec:cg-hca-weyl-integrality}`):
  * `\label{def:ow-fixed-orbit-poly}`, `\label{lem:ow-orbit-poly-invariance}`,
    `\label{def:ow-lifted-orbit-poly}`, `\label{thm:ow-weyl-integrality}`,
    `\label{cor:ow-finite-over-fixed}` — Section 1 (`fixedSubalgebra` through
    `finite_symmetricAlgebra_over_fixedSubalgebra`).
  * `\label{lem:ow-pbw-reordering}`, `\label{def:ow-iwasawa-products}`,
    `\label{prop:ow-filtered-iwasawa-straightening}`, `\label{thm:ow-iwasawa-enveloping-span}` —
    Section 2 (`pbwFiltration_succ_eq_add_mul_one` through `iwasawa_enveloping_span`).
  * `\label{def:ow-rank-one-weyl}`, `\label{thm:ow-rank-one-weyl-basis}`,
    `\label{def:ow-infinite-scaling}`, `\label{thm:ow-infinite-scaling-sharpness}` — Section 3.
-/

public section

namespace PaperLib.OsborneWeyl

open TauCeti.UniversalEnvelopingAlgebra

universe u v

/-! ### Section 1: Finite Group Invariant Integrality and Module Finiteness -/

section FixedSubalgebra

variable {S : Type u} [CommRing S] [Algebra ℂ S] {W : Type v} [Group W]

/-- The `ℂ`-subalgebra `S^W` of elements fixed by a group `W` acting on `S` via `ℂ`-algebra
automorphisms `α : W →* (S ≃ₐ[ℂ] S)`. -/
@[expose] def fixedSubalgebra (α : W →* (S ≃ₐ[ℂ] S)) : Subalgebra ℂ S where
  carrier := {x : S | ∀ w : W, α w x = x}
  mul_mem' {a b} ha hb w := by rw [map_mul, ha w, hb w]
  one_mem' w := map_one (α w)
  add_mem' {a b} ha hb w := by rw [map_add, ha w, hb w]
  zero_mem' w := map_zero (α w)
  algebraMap_mem' c w := (α w).commutes c

@[simp]
theorem mem_fixedSubalgebra {α : W →* (S ≃ₐ[ℂ] S)} {x : S} :
    x ∈ fixedSubalgebra α ↔ ∀ w : W, α w x = x :=
  Iff.rfl

/-- An element of `fixedSubalgebra α` is fixed by every `w : W`. -/
theorem apply_eq_self_of_mem_fixedSubalgebra {α : W →* (S ≃ₐ[ℂ] S)} {x : S}
    (hx : x ∈ fixedSubalgebra α) (w : W) : α w x = x :=
  hx w

end FixedSubalgebra

section OrbitPolynomial

variable {S : Type u} [CommRing S] [Algebra ℂ S] {W : Type v} [Group W] [Fintype W]

/-- The Weyl orbit polynomial `P_x(T) = ∏_{w : W} (T - C(α_w(x)))` in `S[T]`. -/
@[expose] noncomputable def orbitPolynomial (α : W →* (S ≃ₐ[ℂ] S)) (x : S) : Polynomial S :=
  ∏ w : W, (Polynomial.X - Polynomial.C (α w x))

/-- Unfolding equation for `orbitPolynomial`. -/
theorem orbitPolynomial_def (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    orbitPolynomial α x = ∏ w : W, (Polynomial.X - Polynomial.C (α w x)) :=
  rfl

/-- Every Weyl orbit polynomial `P_x(T)` is monic in `S[T]`. -/
theorem monic_orbitPolynomial (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    (orbitPolynomial α x).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun w _ ↦ Polynomial.monic_X_sub_C (α w x)

/-- Over a nontrivial commutative `ℂ`-algebra `S`, `orbitPolynomial α x` has degree `|W|`. -/
theorem natDegree_orbitPolynomial [Nontrivial S] (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    (orbitPolynomial α x).natDegree = Fintype.card W := by
  rw [orbitPolynomial_def]
  rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun w _ ↦ Polynomial.monic_X_sub_C (α w x)]
  simp

/-- Evaluating the Weyl orbit polynomial `P_x(T)` at `x` yields `0`. -/
theorem eval_orbitPolynomial_self (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    (orbitPolynomial α x).eval x = 0 := by
  rw [orbitPolynomial_def, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (1 : W)) ?_
  have hone : α 1 x = x := by
    rw [map_one]
    rfl
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hone, sub_self]

/-- Coefficientwise action of `α w₀` fixes `orbitPolynomial α x` by reindexing `∏ w : W` along
left multiplication `Equiv.mulLeft w₀`. -/
theorem map_orbitPolynomial (α : W →* (S ≃ₐ[ℂ] S)) (w₀ : W) (x : S) :
    (orbitPolynomial α x).map (α w₀).toRingHom = orbitPolynomial α x := by
  rw [orbitPolynomial_def, Polynomial.map_prod]
  have hstep : ∀ w : W,
      (Polynomial.X - Polynomial.C (α w x)).map (α w₀).toRingHom =
        Polynomial.X - Polynomial.C (α (w₀ * w) x) := by
    intro w
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_mul]
    rfl
  simp_rw [hstep]
  exact Equiv.prod_comp (Equiv.mulLeft w₀) fun w ↦ Polynomial.X - Polynomial.C (α w x)

/-- Every coefficient of `orbitPolynomial α x` belongs to `fixedSubalgebra α`. -/
theorem coeff_orbitPolynomial_mem_fixedSubalgebra (α : W →* (S ≃ₐ[ℂ] S)) (x : S) (n : ℕ) :
    (orbitPolynomial α x).coeff n ∈ fixedSubalgebra α := by
  intro w₀
  have hmap := congrArg (fun p : Polynomial S ↦ p.coeff n) (map_orbitPolynomial α w₀ x)
  rwa [Polynomial.coeff_map] at hmap

/-- The lifted monic orbit polynomial `P_x^{\mathrm{inv}}(T) ∈ (fixedSubalgebra α)[T]` whose
image in `S[T]` is `orbitPolynomial α x`. -/
@[expose] noncomputable def orbitInvariantPolynomial (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    Polynomial (fixedSubalgebra α) :=
  ∑ n ∈ (orbitPolynomial α x).support,
    Polynomial.monomial n
      ⟨(orbitPolynomial α x).coeff n, coeff_orbitPolynomial_mem_fixedSubalgebra α x n⟩

/-- The `n`-th coefficient of `orbitInvariantPolynomial α x`, coerced to `S`, equals the `n`-th
coefficient of `orbitPolynomial α x`. -/
@[simp]
theorem coeff_orbitInvariantPolynomial (α : W →* (S ≃ₐ[ℂ] S)) (x : S) (n : ℕ) :
    ((orbitInvariantPolynomial α x).coeff n : S) = (orbitPolynomial α x).coeff n := by
  classical
  rw [orbitInvariantPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ (orbitPolynomial α x).support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro _ _ hbn
      simp [hbn]
    · intro hnot
      exact absurd hn hnot
  · rw [Finset.sum_eq_zero]
    · rw [ZeroMemClass.coe_zero]
      exact (Polynomial.notMem_support_iff.mp hn).symm
    · intro b hb
      simp [show b ≠ n from fun h ↦ hn (h ▸ hb)]

/-- Mapping `orbitInvariantPolynomial α x` along `algebraMap (fixedSubalgebra α) S` recovers
`orbitPolynomial α x`. -/
theorem map_orbitInvariantPolynomial (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    (orbitInvariantPolynomial α x).map (algebraMap (fixedSubalgebra α) S) =
      orbitPolynomial α x := by
  ext n
  rw [Polynomial.coeff_map]
  exact coeff_orbitInvariantPolynomial α x n

/-- The lifted invariant orbit polynomial `orbitInvariantPolynomial α x` is monic. -/
theorem monic_orbitInvariantPolynomial (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    (orbitInvariantPolynomial α x).Monic := by
  have hmon : ((orbitInvariantPolynomial α x).map (algebraMap (fixedSubalgebra α) S)).Monic := by
    rw [map_orbitInvariantPolynomial]
    exact monic_orbitPolynomial α x
  exact Polynomial.monic_of_injective Subtype.val_injective hmon

/-- Evaluating `orbitInvariantPolynomial α x` at `x` via `Polynomial.aeval` gives `0`. -/
theorem aeval_orbitInvariantPolynomial_self (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    Polynomial.aeval x (orbitInvariantPolynomial α x) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_orbitInvariantPolynomial]
  exact eval_orbitPolynomial_self α x

end OrbitPolynomial

section FiniteGroupIntegrality

variable {S : Type u} [CommRing S] [Algebra ℂ S] {W : Type v} [Group W] [Finite W]

/-- Every element `x : S` is integral over `fixedSubalgebra α`. -/
theorem isIntegral_fixedSubalgebra (α : W →* (S ≃ₐ[ℂ] S)) (x : S) :
    IsIntegral (fixedSubalgebra α) x := by
  let _ : Fintype W := Fintype.ofFinite W
  exact ⟨orbitInvariantPolynomial α x, monic_orbitInvariantPolynomial α x,
    aeval_orbitInvariantPolynomial_self α x⟩

/-- Any commutative `ℂ`-algebra `S` is integral over the fixed subalgebra `S^W` of any finite
group `W` of `ℂ`-algebra automorphisms. -/
theorem algebra_isIntegral_fixedSubalgebra (α : W →* (S ≃ₐ[ℂ] S)) :
    Algebra.IsIntegral (fixedSubalgebra α) S :=
  ⟨isIntegral_fixedSubalgebra α⟩

/-- **Bourbaki–Hilbert–Noether Module Finiteness over Finite Group Invariants.** If `S` is a
finitely generated commutative `ℂ`-algebra and `W` is a finite group acting on `S` by `ℂ`-algebra
automorphisms, then `S` is finitely generated as a module over `fixedSubalgebra α`. -/
theorem finite_over_fixedSubalgebra_of_finiteType [Algebra.FiniteType ℂ S]
    (α : W →* (S ≃ₐ[ℂ] S)) :
    Module.Finite (fixedSubalgebra α) S := by
  have _ : Algebra.FiniteType (fixedSubalgebra α) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (fixedSubalgebra α) S
  have _ : Algebra.IsIntegral (fixedSubalgebra α) S :=
    algebra_isIntegral_fixedSubalgebra α
  exact Algebra.IsIntegral.finite

/-- For any finite index type `ι`, `MvPolynomial ι ℂ` is finitely generated as a module over the
fixed subalgebra of any finite group `W` of `ℂ`-algebra automorphisms. -/
theorem finite_mvPolynomial_over_fixedSubalgebra {ι : Type*} [Finite ι]
    (α : W →* (MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ)) :
    Module.Finite (fixedSubalgebra α) (MvPolynomial ι ℂ) :=
  finite_over_fixedSubalgebra_of_finiteType α

/-- For any finite-dimensional `ℂ`-vector space `𝔞`, `SymmetricAlgebra ℂ 𝔞` is a finitely generated
`ℂ`-algebra. -/
theorem symmetricAlgebra_finiteType (𝔞 : Type u) [AddCommGroup 𝔞] [Module ℂ 𝔞]
    [FiniteDimensional ℂ 𝔞] :
    Algebra.FiniteType ℂ (SymmetricAlgebra ℂ 𝔞) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := 𝔞)
  let gen : Finset (SymmetricAlgebra ℂ 𝔞) := s.image (SymmetricAlgebra.ι ℂ 𝔞)
  let A := Algebra.adjoin ℂ (gen : Set (SymmetricAlgebra ℂ 𝔞))
  have hι : ∀ v : 𝔞, SymmetricAlgebra.ι ℂ 𝔞 v ∈ A := by
    intro v
    have hv : v ∈ Submodule.span ℂ (s : Set 𝔞) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction
      (fun x hx ↦ Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
      (by simp) ?_ ?_ hv
    · intro x y _ _ hx hy
      rw [map_add]
      exact A.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact A.smul_mem hx c
  have hall : ∀ z : SymmetricAlgebra ℂ 𝔞, z ∈ A := by
    intro z
    induction z using SymmetricAlgebra.induction with
    | algebraMap c => exact A.algebraMap_mem c
    | ι v => exact hι v
    | mul _ _ ha hb => exact A.mul_mem ha hb
    | add _ _ ha hb => exact A.add_mem ha hb
  exact Algebra.FiniteType.mk ⟨gen, eq_top_iff.mpr fun z _ ↦ hall z⟩

/-- For any finite-dimensional `ℂ`-vector space `𝔞` and any finite group `W` acting on
`SymmetricAlgebra ℂ 𝔞` by `ℂ`-algebra automorphisms, `SymmetricAlgebra ℂ 𝔞` is finitely generated
as a module over its `W`-invariants. -/
theorem finite_symmetricAlgebra_over_fixedSubalgebra {𝔞 : Type u} [AddCommGroup 𝔞] [Module ℂ 𝔞]
    [FiniteDimensional ℂ 𝔞]
    (α : W →* (SymmetricAlgebra ℂ 𝔞 ≃ₐ[ℂ] SymmetricAlgebra ℂ 𝔞)) :
    Module.Finite (fixedSubalgebra α) (SymmetricAlgebra ℂ 𝔞) := by
  have _ : Algebra.FiniteType ℂ (SymmetricAlgebra ℂ 𝔞) := symmetricAlgebra_finiteType 𝔞
  exact finite_over_fixedSubalgebra_of_finiteType α

end FiniteGroupIntegrality

/-! ### Section 2: PBW Word Reordering and Iwasawa Enveloping Factorization -/

private theorem list_ofFn_perm_comp {α : Type*} {d : ℕ} (f : Fin d → α)
    (σ : Equiv.Perm (Fin d)) :
    (List.ofFn fun i ↦ f (σ i)).Perm (List.ofFn f) := by
  have hnd₁ := (List.nodup_finRange d).map σ.injective
  have hperm_fin : ((List.finRange d).map σ).Perm (List.finRange d) := by
    rw [List.perm_ext_iff_of_nodup hnd₁ (List.nodup_finRange d)]
    intro j
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using hperm_fin.map f

private theorem filter_tag_eq_nil_of_forall_ne {α : Type*} {t : Fin 3} :
    ∀ {l : List (Fin 3 × α)},
      (∀ q ∈ l, q.1 ≠ t) → l.filter (fun p ↦ p.1 == t) = []
  | [], _ => rfl
  | q :: qs, h => by
      have hq : (q.1 == t) = false := beq_eq_false_iff_ne.mpr (h q List.mem_cons_self)
      rw [List.filter_cons_of_neg (by simp [hq])]
      exact filter_tag_eq_nil_of_forall_ne fun r hr ↦ h r (List.mem_cons_of_mem q hr)

private theorem sorted_tagged_list_eq_append_filters {α : Type*} :
    ∀ {l : List (Fin 3 × α)},
      l.Pairwise (fun p q ↦ p.1 ≤ q.1) →
      l.map Prod.snd =
        (l.filter (fun p ↦ p.1 == 0)).map Prod.snd ++
          (l.filter (fun p ↦ p.1 == 1)).map Prod.snd ++
          (l.filter (fun p ↦ p.1 == 2)).map Prod.snd
  | [], _ => rfl
  | (t, v) :: qs, hp => by
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
      have ih := sorted_tagged_list_eq_append_filters htail
      fin_cases t
      · simp [ih]
      · have hno0 : qs.filter (fun p ↦ p.1 == 0) = [] :=
          filter_tag_eq_nil_of_forall_ne fun q hq h0 ↦ by
            have hle : (1 : Fin 3) ≤ q.1 := hhead q hq
            rw [h0] at hle
            exact absurd hle (by simp)
        simp [ih, hno0]
      · have hno0 : qs.filter (fun p ↦ p.1 == 0) = [] :=
          filter_tag_eq_nil_of_forall_ne fun q hq h0 ↦ by
            have hle : (2 : Fin 3) ≤ q.1 := hhead q hq
            rw [h0] at hle
            exact absurd hle (by simp)
        have hno1 : qs.filter (fun p ↦ p.1 == 1) = [] :=
          filter_tag_eq_nil_of_forall_ne fun q hq h1 ↦ by
            have hle : (2 : Fin 3) ≤ q.1 := hhead q hq
            rw [h1] at hle
            exact absurd hle (by simp)
        simp [ih, hno0, hno1]

private theorem map_snd_ofFn {α β γ : Type*} {n : ℕ} (f : Fin n → α × β) (g : β → γ) :
    ((List.ofFn f).map Prod.snd).map g = List.ofFn fun i ↦ g (f i).2 := by
  simp [List.ofFn_eq_map, Function.comp_def]

section IwasawaPBW

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- Recursive step equation for the PBW filtration on `UniversalEnvelopingAlgebra ℂ 𝔤`:
`pbwFiltration ℂ 𝔤 (d + 1) = pbwFiltration ℂ 𝔤 d + pbwFiltration ℂ 𝔤 d * pbwFiltration ℂ 𝔤 1`. -/
theorem pbwFiltration_succ_eq_add_mul_one (d : ℕ) :
    pbwFiltration ℂ 𝔤 (d + 1) =
      pbwFiltration ℂ 𝔤 d + pbwFiltration ℂ 𝔤 d * pbwFiltration ℂ 𝔤 1 := by
  rw [pbwFiltration_mul ℂ 𝔤 d 1]
  exact (sup_eq_right.mpr (pbwFiltration_mono ℂ 𝔤 (Nat.le_succ d))).symm

/-- **PBW Reordering Commutator Lemma.** For any `d`-tuple `x : Fin d → 𝔤` and any permutation
`σ : Equiv.Perm (Fin d)`, the reordered enveloping product differs from the original product by an
element of PBW filtration degree at most `d - 1`. -/
theorem prod_ofFn_ι_perm_sub_mem_pbwFiltration {d : ℕ} (x : Fin d → 𝔤)
    (σ : Equiv.Perm (Fin d)) :
    (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (x (σ i))).prod -
        (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (x i)).prod ∈
      pbwFiltration ℂ 𝔤 (d - 1) := by
  cases d with
  | zero =>
      simp only [List.ofFn_zero, List.prod_nil, sub_self]
      exact (pbwFiltration ℂ 𝔤 0).zero_mem
  | succ k =>
      have hprev := prod_map_ι_sub_prod_map_ι_mem_pbwFiltrationPrevious_of_perm ℂ 𝔤
        (list_ofFn_perm_comp x σ)
      have hl₁ : (List.ofFn fun i ↦ x (σ i)).map ⇑(UniversalEnvelopingAlgebra.ι ℂ) =
          List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (x (σ i)) := by simp [List.ofFn_eq_map]
      have hl₂ : (List.ofFn x).map ⇑(UniversalEnvelopingAlgebra.ι ℂ) =
          List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (x i) := by simp [List.ofFn_eq_map]
      rw [hl₁, hl₂, List.length_ofFn, pbwFiltrationPrevious_succ] at hprev
      exact hprev

/-- Homogeneous PBW generator product `ι(y₀) ⋯ ι(y_{m-1})` of length `m` drawn from a Lie
subalgebra `𝔥 : LieSubalgebra ℂ 𝔤`. -/
@[expose] def lieSubalgebraWordProd (𝔥 : LieSubalgebra ℂ 𝔤) {m : ℕ} (y : Fin m → 𝔥) :
    UniversalEnvelopingAlgebra ℂ 𝔤 :=
  (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (y i : 𝔤)).prod

/-- Unfolding equation for `lieSubalgebraWordProd`. -/
theorem lieSubalgebraWordProd_def (𝔥 : LieSubalgebra ℂ 𝔤) {m : ℕ} (y : Fin m → 𝔥) :
    lieSubalgebraWordProd 𝔥 y =
      (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (y i : 𝔤)).prod :=
  rfl

/-- Every homogeneous generator product from `𝔥` belongs to `envelopingSubalgebra ℂ 𝔥`. -/
theorem lieSubalgebraWordProd_mem_envelopingSubalgebra (𝔥 : LieSubalgebra ℂ 𝔤) {m : ℕ}
    (y : Fin m → 𝔥) :
    lieSubalgebraWordProd 𝔥 y ∈ envelopingSubalgebra ℂ 𝔥 := by
  rw [lieSubalgebraWordProd_def]
  refine Subalgebra.list_prod_mem (envelopingSubalgebra ℂ 𝔥) fun u hu ↦ ?_
  rw [List.mem_ofFn] at hu
  obtain ⟨i, rfl⟩ := hu
  exact ι_mem_envelopingSubalgebra ℂ (y i).2

/-- Every homogeneous generator product of length `m` from `𝔥` has PBW degree at most `m`. -/
theorem lieSubalgebraWordProd_mem_pbwFiltration (𝔥 : LieSubalgebra ℂ 𝔤) {m : ℕ}
    (y : Fin m → 𝔥) :
    lieSubalgebraWordProd 𝔥 y ∈ pbwFiltration ℂ 𝔤 m := by
  rw [lieSubalgebraWordProd_def]
  have hmap : (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (y i : 𝔤)) =
      (List.ofFn fun i ↦ (y i : 𝔤)).map ⇑(UniversalEnvelopingAlgebra.ι ℂ) := by
    simp [List.ofFn_eq_map]
  rw [hmap]
  exact prod_map_ι_mem_pbwFiltration ℂ 𝔤 (by simp)

/-- The set of Iwasawa triple products `u_n * u_a * u_k` in `UniversalEnvelopingAlgebra ℂ 𝔤` with
`u_n ∈ envelopingSubalgebra ℂ 𝔫`, `u_a ∈ envelopingSubalgebra ℂ 𝔞`, and
`u_k ∈ envelopingSubalgebra ℂ 𝔨`. -/
@[expose] def iwasawaProductSet (𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤) :
    Set (UniversalEnvelopingAlgebra ℂ 𝔤) :=
  {u | ∃ u_n ∈ envelopingSubalgebra ℂ 𝔫,
    ∃ u_a ∈ envelopingSubalgebra ℂ 𝔞,
    ∃ u_k ∈ envelopingSubalgebra ℂ 𝔨,
      u_n * u_a * u_k = u}

@[simp]
theorem mem_iwasawaProductSet {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    {u : UniversalEnvelopingAlgebra ℂ 𝔤} :
    u ∈ iwasawaProductSet 𝔫 𝔞 𝔨 ↔
      ∃ u_n ∈ envelopingSubalgebra ℂ 𝔫,
        ∃ u_a ∈ envelopingSubalgebra ℂ 𝔞,
        ∃ u_k ∈ envelopingSubalgebra ℂ 𝔨,
          u_n * u_a * u_k = u :=
  Iff.rfl

/-- The `ℂ`-submodule of `UniversalEnvelopingAlgebra ℂ 𝔤` spanned by homogeneous Iwasawa triple
products `Π_𝔫(y_n) * Π_𝔞(y_a) * Π_𝔨(y_k)` of total generator length `d_n + d_a + d_k = d`. -/
@[expose] def iwasawaFilteredSubmodule (𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤) (d : ℕ) :
    Submodule ℂ (UniversalEnvelopingAlgebra ℂ 𝔤) :=
  Submodule.span ℂ
    {u | ∃ (d_n d_a d_k : ℕ) (_ : d_n + d_a + d_k = d)
      (y_n : Fin d_n → 𝔫) (y_a : Fin d_a → 𝔞) (y_k : Fin d_k → 𝔨),
      lieSubalgebraWordProd 𝔫 y_n * lieSubalgebraWordProd 𝔞 y_a *
        lieSubalgebraWordProd 𝔨 y_k = u}

private def taggedPieceValid (𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤) (t : Fin 3) (v : 𝔤) : Prop :=
  (t = 0 → v ∈ 𝔫) ∧ (t = 1 → v ∈ 𝔞) ∧ (t = 2 → v ∈ 𝔨)

private def taggedWordSet (𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤) (m : ℕ) :
    Set (UniversalEnvelopingAlgebra ℂ 𝔤) :=
  {u | ∃ w : List (Fin 3 × 𝔤),
    w.length = m ∧
    (∀ p ∈ w, taggedPieceValid 𝔫 𝔞 𝔨 p.1 p.2) ∧
    ((w.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod = u}

private theorem prod_map_ι_mem_span_taggedWordSet {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    (hspan : (𝔫 : Submodule ℂ 𝔤) + (𝔞 : Submodule ℂ 𝔤) + (𝔨 : Submodule ℂ 𝔤) = ⊤) :
    ∀ l : List 𝔤,
      (l.map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈
        Submodule.span ℂ (taggedWordSet 𝔫 𝔞 𝔨 l.length)
  | [] => Submodule.subset_span ⟨[], rfl, by simp, rfl⟩
  | x :: tail => by
      have hx_top : x ∈ (𝔫 : Submodule ℂ 𝔤) + (𝔞 : Submodule ℂ 𝔤) + (𝔨 : Submodule ℂ 𝔤) :=
        hspan ▸ Submodule.mem_top
      obtain ⟨x_na, hx_na, x_k, hx_k, rfl⟩ := Submodule.mem_sup.mp hx_top
      obtain ⟨x_n, hx_n, x_a, hx_a, rfl⟩ := Submodule.mem_sup.mp hx_na
      have ih := prod_map_ι_mem_span_taggedWordSet hspan tail
      simp only [List.map_cons, List.prod_cons, List.length_cons, map_add, add_mul]
      have hmul : ∀ (t : Fin 3) (v : 𝔤),
          taggedPieceValid 𝔫 𝔞 𝔨 t v →
          ∀ u ∈ Submodule.span ℂ (taggedWordSet 𝔫 𝔞 𝔨 tail.length),
            UniversalEnvelopingAlgebra.ι ℂ v * u ∈
              Submodule.span ℂ (taggedWordSet 𝔫 𝔞 𝔨 (tail.length + 1)) := by
        intro t v htv u hu
        let T := Submodule.span ℂ (taggedWordSet 𝔫 𝔞 𝔨 (tail.length + 1))
        change u ∈ T.comap (LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ v))
        refine Submodule.span_le.mpr ?_ hu
        rintro _ ⟨w, hlen, hw, rfl⟩
        refine Submodule.subset_span ⟨(t, v) :: w, by simp [hlen], ?_, by simp⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact htv
        · exact hw p hp'
      have h0 : taggedPieceValid 𝔫 𝔞 𝔨 0 x_n :=
        ⟨fun _ ↦ hx_n, fun h ↦ absurd h (by simp), fun h ↦ absurd h (by simp)⟩
      have h1 : taggedPieceValid 𝔫 𝔞 𝔨 1 x_a :=
        ⟨fun h ↦ absurd h (by simp), fun _ ↦ hx_a, fun h ↦ absurd h (by simp)⟩
      have h2 : taggedPieceValid 𝔫 𝔞 𝔨 2 x_k :=
        ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd h (by simp), fun _ ↦ hx_k⟩
      exact Submodule.add_mem _
        (Submodule.add_mem _ (hmul 0 x_n h0 _ ih) (hmul 1 x_a h1 _ ih))
        (hmul 2 x_k h2 _ ih)

private theorem list_prod_eq_lieSubalgebraWordProd (𝔥 : LieSubalgebra ℂ 𝔤)
    (l : List 𝔤) (hl : ∀ v ∈ l, v ∈ 𝔥) :
    ∃ y : Fin l.length → 𝔥,
      (l.map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod = lieSubalgebraWordProd 𝔥 y := by
  refine ⟨fun i ↦ ⟨l[i], hl l[i] (List.getElem_mem _)⟩, ?_⟩
  rw [lieSubalgebraWordProd_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

/-- **Filtered Iwasawa Straightening.** Whenever `𝔫 + 𝔞 + 𝔨 = 𝔤` as `ℂ`-submodules, every element
of `pbwFiltration ℂ 𝔤 (d + 1)` decomposes into a linear combination of homogeneous Iwasawa triple
products of total length `d + 1` plus an element of `pbwFiltration ℂ 𝔤 d`. -/
theorem pbwFiltration_succ_le_iwasawaFiltered_sup {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    (hspan : (𝔫 : Submodule ℂ 𝔤) + (𝔞 : Submodule ℂ 𝔤) + (𝔨 : Submodule ℂ 𝔤) = ⊤) (d : ℕ) :
    pbwFiltration ℂ 𝔤 (d + 1) ≤
      iwasawaFilteredSubmodule 𝔫 𝔞 𝔨 (d + 1) ⊔ pbwFiltration ℂ 𝔤 d := by
  rw [pbwFiltration_le_iff]
  intro l hl
  rcases Nat.lt_or_eq_of_le hl with hlt | heq
  · exact Submodule.mem_sup_right (prod_map_ι_mem_pbwFiltration ℂ 𝔤 (Nat.le_of_lt_succ hlt))
  · have hmem := heq ▸ prod_map_ι_mem_span_taggedWordSet hspan l
    refine Submodule.span_le.mpr ?_ hmem
    rintro u ⟨w, hwlen, hwvalid, rfl⟩
    let σ : Equiv.Perm (Fin w.length) := Tuple.sort fun i : Fin w.length ↦ (w[i]).1
    let ws : List (Fin 3 × 𝔤) := List.ofFn fun i : Fin w.length ↦ w[σ i]
    have hws_pair : ws.Pairwise (fun p q ↦ p.1 ≤ q.1) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [ws, List.getElem_ofFn]
      exact Tuple.monotone_sort (fun k : Fin w.length ↦ (w[k]).1) (Fin.mk_le_mk.mpr (le_of_lt hij))
    have hw_ofFn : w = List.ofFn fun i : Fin w.length ↦ w[i] :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hcomm :
        ((ws.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod -
            ((w.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈
          pbwFiltration ℂ 𝔤 d := by
      have hrew := prod_ofFn_ι_perm_sub_mem_pbwFiltration
        (𝔤 := 𝔤) (fun i : Fin w.length ↦ (w[i]).2) σ
      have hws_p := map_snd_ofFn (fun i : Fin w.length ↦ w[σ i]) ⇑(UniversalEnvelopingAlgebra.ι ℂ)
      have hw_p : ((w.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)) =
          List.ofFn fun i : Fin w.length ↦ UniversalEnvelopingAlgebra.ι ℂ (w[i]).2 := by
        conv_lhs => rw [hw_ofFn]
        exact map_snd_ofFn (fun i : Fin w.length ↦ w[i]) ⇑(UniversalEnvelopingAlgebra.ι ℂ)
      rw [hws_p, hw_p]
      simpa only [hwlen, Nat.add_sub_cancel] using hrew
    have hws_valid : ∀ p ∈ ws, taggedPieceValid 𝔫 𝔞 𝔨 p.1 p.2 := by
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hwvalid _ (List.getElem_mem _)
    let l₀ := (ws.filter (fun p ↦ p.1 == 0)).map Prod.snd
    let l₁ := (ws.filter (fun p ↦ p.1 == 1)).map Prod.snd
    let l₂ := (ws.filter (fun p ↦ p.1 == 2)).map Prod.snd
    have hsplit : ws.map Prod.snd = l₀ ++ l₁ ++ l₂ :=
      sorted_tagged_list_eq_append_filters hws_pair
    obtain ⟨y_n, hy_n⟩ := list_prod_eq_lieSubalgebraWordProd 𝔫 l₀ fun v hv ↦ by
      simp only [l₀, List.mem_map, List.mem_filter, beq_iff_eq] at hv
      obtain ⟨p, ⟨hp_m, hp0⟩, rfl⟩ := hv
      exact (hws_valid p hp_m).1 hp0
    obtain ⟨y_a, hy_a⟩ := list_prod_eq_lieSubalgebraWordProd 𝔞 l₁ fun v hv ↦ by
      simp only [l₁, List.mem_map, List.mem_filter, beq_iff_eq] at hv
      obtain ⟨p, ⟨hp_m, hp1⟩, rfl⟩ := hv
      exact (hws_valid p hp_m).2.1 hp1
    obtain ⟨y_k, hy_k⟩ := list_prod_eq_lieSubalgebraWordProd 𝔨 l₂ fun v hv ↦ by
      simp only [l₂, List.mem_map, List.mem_filter, beq_iff_eq] at hv
      obtain ⟨p, ⟨hp_m, hp2⟩, rfl⟩ := hv
      exact (hws_valid p hp_m).2.2 hp2
    have hlen_sum : l₀.length + l₁.length + l₂.length = d + 1 := by
      have hlen_eq := congrArg List.length hsplit
      simp only [ws, List.length_map, List.length_ofFn, List.length_append] at hlen_eq
      omega
    have hsorted_mem :
        ((ws.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈
          iwasawaFilteredSubmodule 𝔫 𝔞 𝔨 (d + 1) := by
      rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append,
        hy_n, hy_a, hy_k]
      exact Submodule.subset_span ⟨l₀.length, l₁.length, l₂.length, hlen_sum, y_n, y_a, y_k, rfl⟩
    have hdiff_neg :
        ((w.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod -
            ((ws.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈
          pbwFiltration ℂ 𝔤 d := by
      rw [← neg_sub]
      exact (pbwFiltration ℂ 𝔤 d).neg_mem hcomm
    rw [← add_sub_cancel ((ws.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod
      ((w.map Prod.snd).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsorted_mem)
      (Submodule.mem_sup_right hdiff_neg)

/-- Every PBW filtration step lies in the `ℂ`-span of `iwasawaProductSet 𝔫 𝔞 𝔨` whenever
`𝔫 + 𝔞 + 𝔨 = 𝔤`. -/
theorem pbwFiltration_le_span_iwasawaProductSet {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    (hspan : (𝔫 : Submodule ℂ 𝔤) + (𝔞 : Submodule ℂ 𝔤) + (𝔨 : Submodule ℂ 𝔤) = ⊤) (d : ℕ) :
    pbwFiltration ℂ 𝔤 d ≤ Submodule.span ℂ (iwasawaProductSet 𝔫 𝔞 𝔨) := by
  induction d with
  | zero =>
      rw [pbwFiltration_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨1, (envelopingSubalgebra ℂ 𝔫).one_mem,
        1, (envelopingSubalgebra ℂ 𝔞).one_mem, 1, (envelopingSubalgebra ℂ 𝔨).one_mem, by simp⟩
  | succ d ih =>
      refine (pbwFiltration_succ_le_iwasawaFiltered_sup hspan d).trans (sup_le ?_ ih)
      refine Submodule.span_le.mpr ?_
      rintro u ⟨d_n, d_a, d_k, _, y_n, y_a, y_k, rfl⟩
      exact Submodule.subset_span
        ⟨lieSubalgebraWordProd 𝔫 y_n, lieSubalgebraWordProd_mem_envelopingSubalgebra 𝔫 y_n,
          lieSubalgebraWordProd 𝔞 y_a, lieSubalgebraWordProd_mem_envelopingSubalgebra 𝔞 y_a,
          lieSubalgebraWordProd 𝔨 y_k, lieSubalgebraWordProd_mem_envelopingSubalgebra 𝔨 y_k,
          rfl⟩

/-- Elementwise form of Iwasawa enveloping factorization: every `u : UniversalEnvelopingAlgebra ℂ 𝔤`
belongs to `Submodule.span ℂ (iwasawaProductSet 𝔫 𝔞 𝔨)`. -/
theorem mem_span_iwasawaProductSet {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    (hspan : (𝔫 : Submodule ℂ 𝔤) + (𝔞 : Submodule ℂ 𝔤) + (𝔨 : Submodule ℂ 𝔤) = ⊤)
    (u : UniversalEnvelopingAlgebra ℂ 𝔤) :
    u ∈ Submodule.span ℂ (iwasawaProductSet 𝔫 𝔞 𝔨) := by
  obtain ⟨d, hd⟩ := exists_mem_pbwFiltration ℂ 𝔤 u
  exact pbwFiltration_le_span_iwasawaProductSet hspan d hd

/-- **Iwasawa Enveloping Factorization (`U(𝔤) = U(𝔫) · U(𝔞) · U(𝔨)`).** If Lie subalgebras
`𝔫, 𝔞, 𝔨 : LieSubalgebra ℂ 𝔤` span `𝔤` as a `ℂ`-vector space, then `UniversalEnvelopingAlgebra ℂ 𝔤`
is spanned over `ℂ` by products `u_n * u_a * u_k` with `u_n ∈ envelopingSubalgebra ℂ 𝔫`,
`u_a ∈ envelopingSubalgebra ℂ 𝔞`, and `u_k ∈ envelopingSubalgebra ℂ 𝔨`. -/
theorem iwasawa_enveloping_span {𝔫 𝔞 𝔨 : LieSubalgebra ℂ 𝔤}
    (hspan : (𝔫 : Submodule ℂ 𝔤) + (𝔞 : Submodule ℂ 𝔤) + (𝔨 : Submodule ℂ 𝔤) = ⊤) :
    Submodule.span ℂ (iwasawaProductSet 𝔫 𝔞 𝔨) = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ mem_span_iwasawaProductSet hspan u

end IwasawaPBW

/-! ### Section 3: Rank-One Weyl Reflection Basis and Infinite-Group Sharpness -/

section RankOneWeylWitness

/-- The `ℂ`-algebra involution `P(H) ↦ P(-H)` on `Polynomial ℂ`. -/
@[expose] noncomputable def negXAlgEquiv : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (-Polynomial.X)) (Polynomial.aeval (-Polynomial.X))
    (by
      apply Polynomial.algHom_ext
      simp)
    (by
      apply Polynomial.algHom_ext
      simp)

private theorem negXAlgEquiv_X :
    negXAlgEquiv (Polynomial.X : Polynomial ℂ) = -Polynomial.X := by
  simp [negXAlgEquiv]

/-- The rank-one Weyl reflection action of `ℤˣ = {±1}` on `Polynomial ℂ` sending `1 ↦ 1` and
`-1 ↦ negXAlgEquiv`. -/
@[expose] noncomputable def rankOneWeylAction : ℤˣ →* (Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ) where
  toFun u := if u = 1 then 1 else negXAlgEquiv
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rcases Int.units_eq_one_or v with rfl | rfl
      · simp
      · have hne : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
          have hv : (-1 : ℤ) = 1 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h
          omega
        have hmul : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by simp
        simp only [hmul, ↓reduceIte, hne]
        ext p : 1
        have hcomp : negXAlgEquiv.toAlgHom.comp negXAlgEquiv.toAlgHom =
            AlgHom.id ℂ (Polynomial ℂ) := by
          apply Polynomial.algHom_ext
          simp [negXAlgEquiv]
        exact (AlgHom.congr_fun hcomp p).symm

/-- The standard two-element basis tuple `(1, X)` of `Polynomial ℂ` over `ℂ[X²]`. -/
@[expose] noncomputable def rankOneWeylBasisVec : Fin 2 → Polynomial ℂ :=
  ![1, Polynomial.X]

private theorem mem_fixedSubalgebra_rankOne_iff (p : Polynomial ℂ) :
    p ∈ fixedSubalgebra rankOneWeylAction ↔ negXAlgEquiv p = p := by
  have hne : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
    have hv : (-1 : ℤ) = 1 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h
    omega
  refine ⟨fun hp ↦ by simpa [rankOneWeylAction, hne] using hp (-1), fun hp u ↦ ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [rankOneWeylAction]
  · simpa [rankOneWeylAction, hne] using hp

private theorem coeff_zero_negXAlgEquiv (p : Polynomial ℂ) :
    (negXAlgEquiv p).coeff 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ha, hb]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, negXAlgEquiv_X]
      have hc : negXAlgEquiv (Polynomial.C c) = Polynomial.C c := by
        rw [← Polynomial.algebraMap_eq]
        exact negXAlgEquiv.commutes c
      rw [hc]
      cases n with
      | zero => simp
      | succ k => simp [pow_succ]

private theorem negXAlgEquiv_divX_of_eigen (q : Polynomial ℂ) (hq0 : q.coeff 0 = 0) (s : ℂ)
    (hqs : negXAlgEquiv q = s • q) :
    negXAlgEquiv q.divX = (-s) • q.divX := by
  have hmul : q.divX * Polynomial.X = q := by simpa [hq0] using Polynomial.divX_mul_X_add q
  have hmap : negXAlgEquiv q.divX * (-Polynomial.X) = s • (q.divX * Polynomial.X) := by
    rw [← negXAlgEquiv_X, ← map_mul, hmul, hqs]
  have hzero : (negXAlgEquiv q.divX - (-s) • q.divX) * Polynomial.X = 0 := by
    rw [mul_neg] at hmap
    rw [sub_mul, neg_smul, neg_mul, sub_neg_eq_add, smul_mul_assoc, ← hmap, add_neg_cancel]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right Polynomial.X_ne_zero)

/-- The fixed subalgebra of `Polynomial ℂ` under the rank-one Weyl reflection `H ↦ -H` equals
`Algebra.adjoin ℂ {X ^ 2}`. -/
theorem fixedSubalgebra_rankOneWeylAction :
    fixedSubalgebra rankOneWeylAction = Algebra.adjoin ℂ {(Polynomial.X : Polynomial ℂ) ^ 2} := by
  apply le_antisymm
  · intro p hp
    have hfix : negXAlgEquiv p = p := (mem_fixedSubalgebra_rankOne_iff p).mp hp
    suffices ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ n → negXAlgEquiv q = q →
        q ∈ Algebra.adjoin ℂ {(Polynomial.X : Polynomial ℂ) ^ 2} from
      this p.natDegree p le_rfl hfix
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro q hdeg hq
        let q₀ : Polynomial ℂ := q - Polynomial.C (q.coeff 0)
        have hq₀_c0 : q₀.coeff 0 = 0 := by simp [q₀]
        by_cases hq₀_zero : q₀ = 0
        · rw [sub_eq_zero.mp hq₀_zero, ← Polynomial.algebraMap_eq]
          exact Subalgebra.algebraMap_mem _ _
        · have hq₀_fix : negXAlgEquiv q₀ = (1 : ℂ) • q₀ := by
            have hc : negXAlgEquiv (Polynomial.C (q.coeff 0)) = Polynomial.C (q.coeff 0) := by
              rw [← Polynomial.algebraMap_eq]
              exact negXAlgEquiv.commutes (q.coeff 0)
            simp [q₀, hq, hc]
          have hdiv1_anti := negXAlgEquiv_divX_of_eigen q₀ hq₀_c0 1 hq₀_fix
          have hdiv1_c0 : q₀.divX.coeff 0 = 0 := by
            have hev := coeff_zero_negXAlgEquiv q₀.divX
            rw [hdiv1_anti, neg_one_smul, Polynomial.coeff_neg] at hev
            have htwo : (2 : ℂ) * q₀.divX.coeff 0 = 0 := by linear_combination -hev
            exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
          let q₂ : Polynomial ℂ := q₀.divX.divX
          have hq₂_fix : negXAlgEquiv q₂ = q₂ := by
            simpa using negXAlgEquiv_divX_of_eigen q₀.divX hdiv1_c0 (-1) hdiv1_anti
          have hq₁_eq : q₀.divX * Polynomial.X = q₀ := by
            simpa [hq₀_c0] using Polynomial.divX_mul_X_add q₀
          have hq₂_eq : q₂ * Polynomial.X = q₀.divX := by
            simpa [hdiv1_c0] using Polynomial.divX_mul_X_add q₀.divX
          have hq₀_sq : q₀ = q₂ * Polynomial.X ^ 2 := by
            linear_combination -hq₁_eq - hq₂_eq * Polynomial.X
          have hq₂_ne : q₂ ≠ 0 := fun hz ↦ hq₀_zero (by rw [hq₀_sq, hz, zero_mul])
          have hdeg_q₀ : q₀.natDegree ≤ q.natDegree :=
            (Polynomial.natDegree_sub_le q _).trans (max_le le_rfl (by simp))
          have hdeg_sq : q₀.natDegree = q₂.natDegree + 2 := by
            rw [hq₀_sq, Polynomial.natDegree_mul hq₂_ne (pow_ne_zero 2 Polynomial.X_ne_zero),
              Polynomial.natDegree_X_pow]
          have hq₂_mem := ih q₂.natDegree (by omega) q₂ le_rfl hq₂_fix
          have hq_eq : q = Polynomial.C (q.coeff 0) + q₂ * Polynomial.X ^ 2 := by
            dsimp [q₀] at hq₀_sq
            linear_combination hq₀_sq
          rw [hq_eq]
          refine Subalgebra.add_mem _ ?_
            (Subalgebra.mul_mem _ hq₂_mem (Algebra.subset_adjoin rfl))
          rw [← Polynomial.algebraMap_eq]
          exact Subalgebra.algebraMap_mem _ _
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    change Polynomial.X ^ 2 ∈ fixedSubalgebra rankOneWeylAction
    rw [mem_fixedSubalgebra_rankOne_iff, map_pow, negXAlgEquiv_X]
    ring

/-- Free `fixedSubalgebra rankOneWeylAction`-basis `(1, X)` of `Polynomial ℂ`. -/
@[expose] noncomputable def rankOneWeylBasis :
    Module.Basis (Fin 2) (fixedSubalgebra rankOneWeylAction) (Polynomial ℂ) := by
  have hne : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
    have hv : (-1 : ℤ) = 1 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h
    omega
  have hX : negXAlgEquiv (Polynomial.X : Polynomial ℂ) = -Polynomial.X := by simp [negXAlgEquiv]
  have hinv : ∀ q : Polynomial ℂ, negXAlgEquiv (negXAlgEquiv q) = q := fun q ↦ by
    have hc : negXAlgEquiv.toAlgHom.comp negXAlgEquiv.toAlgHom = AlgHom.id ℂ (Polynomial ℂ) := by
      apply Polynomial.algHom_ext
      simp [negXAlgEquiv]
    exact AlgHom.congr_fun hc q
  have hfix_iff : ∀ q : Polynomial ℂ,
      q ∈ fixedSubalgebra rankOneWeylAction ↔ negXAlgEquiv q = q := fun q ↦ by
    refine ⟨fun hq ↦ by simpa [rankOneWeylAction, hne] using hq (-1), fun hq u ↦ ?_⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [rankOneWeylAction]
    · simpa [rankOneWeylAction, hne] using hq
  refine Module.Basis.mk (v := rankOneWeylBasisVec) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : (g 0 : Polynomial ℂ) + (g 1 : Polynomial ℂ) * Polynomial.X = 0 := by
      simpa [Fin.sum_univ_two, rankOneWeylBasisVec, Algebra.smul_def] using hg
    have hg0_fix := (hfix_iff _).mp (g 0).2
    have hg1_fix := (hfix_iff _).mp (g 1).2
    have hneg : (g 0 : Polynomial ℂ) - (g 1 : Polynomial ℂ) * Polynomial.X = 0 := by
      have h := congrArg negXAlgEquiv hsum
      rw [map_zero, map_add, map_mul, hg0_fix, hg1_fix, hX] at h
      linear_combination h
    have h2g0 : (2 : Polynomial ℂ) * (g 0 : Polynomial ℂ) = 0 := by
      linear_combination hsum + hneg
    have h2_ne : (2 : Polynomial ℂ) ≠ 0 := by exact_mod_cast (two_ne_zero : (2 : ℂ) ≠ 0)
    have hg0_zero : (g 0 : Polynomial ℂ) = 0 := (mul_eq_zero.mp h2g0).resolve_left h2_ne
    have hg1X_zero : (g 1 : Polynomial ℂ) * Polynomial.X = 0 := by
      linear_combination hsum - hg0_zero
    have hg1_zero := (mul_eq_zero.mp hg1X_zero).resolve_right Polynomial.X_ne_zero
    fin_cases i
    · exact Subtype.ext hg0_zero
    · exact Subtype.ext hg1_zero
  · rw [top_le_iff, eq_top_iff]
    have hc0 : ∀ q : Polynomial ℂ, (negXAlgEquiv q).coeff 0 = q.coeff 0 := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ha, hb]
      | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX]
          have hc : negXAlgEquiv (Polynomial.C c) = Polynomial.C c := by
            rw [← Polynomial.algebraMap_eq]
            exact negXAlgEquiv.commutes c
          rw [hc]
          cases n with
          | zero => simp
          | succ k => simp [pow_succ]
    intro p _
    let evenPart : Polynomial ℂ := (2⁻¹ : ℂ) • (p + negXAlgEquiv p)
    let diffPart : Polynomial ℂ := p - negXAlgEquiv p
    let oddPart : Polynomial ℂ := (2⁻¹ : ℂ) • diffPart.divX
    have heven_mem : evenPart ∈ fixedSubalgebra rankOneWeylAction := by
      rw [hfix_iff]
      simp only [evenPart, map_smul, map_add, hinv, add_comm]
    have hdiff_c0 : diffPart.coeff 0 = 0 := by simp [diffPart, hc0 p]
    have hdiff_mul : diffPart.divX * Polynomial.X = diffPart := by
      simpa [hdiff_c0] using Polynomial.divX_mul_X_add diffPart
    have hodd_mem : oddPart ∈ fixedSubalgebra rankOneWeylAction := by
      rw [hfix_iff]
      have hzero : (negXAlgEquiv oddPart - oddPart) * Polynomial.X = 0 := by
        have hm1 : negXAlgEquiv oddPart * (-Polynomial.X) = -(oddPart * Polynomial.X) := by
          rw [← hX, ← map_mul]
          dsimp [oddPart]
          rw [smul_mul_assoc, hdiff_mul, map_smul]
          dsimp [diffPart]
          rw [map_sub, hinv]
          module
        rw [mul_neg] at hm1
        rw [sub_mul, neg_inj.mp hm1, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right Polynomial.X_ne_zero)
    have hp_decomp :
        (⟨evenPart, heven_mem⟩ : fixedSubalgebra rankOneWeylAction) • rankOneWeylBasisVec 0 +
          (⟨oddPart, hodd_mem⟩ : fixedSubalgebra rankOneWeylAction) •
            rankOneWeylBasisVec 1 = p := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
      change evenPart * 1 + oddPart * Polynomial.X = p
      rw [mul_one]
      dsimp [evenPart, oddPart]
      rw [smul_mul_assoc, hdiff_mul]
      dsimp [diffPart]
      calc
        (2⁻¹ : ℂ) • (p + negXAlgEquiv p) + (2⁻¹ : ℂ) • (p - negXAlgEquiv p) =
            ((2⁻¹ : ℂ) + (2⁻¹ : ℂ)) • p := by module
        _ = p := by norm_num
    rw [← hp_decomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

@[simp]
theorem rankOneWeylBasis_zero : rankOneWeylBasis 0 = 1 := by
  simp [rankOneWeylBasis, rankOneWeylBasisVec]

@[simp]
theorem rankOneWeylBasis_one : rankOneWeylBasis 1 = Polynomial.X := by
  simp [rankOneWeylBasis, rankOneWeylBasisVec]

/-- The rank of `Polynomial ℂ` as a free module over `ℂ[X²]` equals `|ℤˣ| = 2`. -/
theorem finrank_rankOneWeyl_eq_card :
    Module.finrank (fixedSubalgebra rankOneWeylAction) (Polynomial ℂ) = Fintype.card ℤˣ := by
  rw [Module.finrank_eq_card_basis rankOneWeylBasis]
  simp

end RankOneWeylWitness

section InfiniteScalingSharpness

/-- The dyadic scaling `ℂ`-algebra automorphism `P(X) ↦ P(2^n X)` on `Polynomial ℂ` for `n : ℤ`. -/
@[expose] noncomputable def scalingAlgEquiv (n : ℤ) : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (((2 : ℂ) ^ n) • Polynomial.X))
    (Polynomial.aeval (((2 : ℂ) ^ (-n)) • Polynomial.X))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
        map_smul, smul_smul]
      rw [← zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0), neg_add_cancel, zpow_zero, one_smul])
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
        map_smul, smul_smul]
      rw [← zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0), add_neg_cancel, zpow_zero, one_smul])

/-- Infinite cyclic group action `Multiplicative ℤ →* (Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ)` by dyadic
scalings `n ↦ (P(X) ↦ P(2^n X))`. -/
@[expose] noncomputable def infiniteScalingAction :
    Multiplicative ℤ →* (Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ) where
  toFun g := scalingAlgEquiv (Multiplicative.toAdd g)
  map_one' := by
    ext p : 1
    have hid : (scalingAlgEquiv 0).toAlgHom = AlgHom.id ℂ (Polynomial ℂ) := by
      apply Polynomial.algHom_ext
      simp only [scalingAlgEquiv, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.ofAlgHom_apply, zpow_zero, one_smul, Polynomial.aeval_X]
    rw [toAdd_one]
    exact AlgHom.congr_fun hid p
  map_mul' g₁ g₂ := by
    ext p : 1
    have hcomp :
        (scalingAlgEquiv (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)).toAlgHom =
          (scalingAlgEquiv (Multiplicative.toAdd g₁)).toAlgHom.comp
            (scalingAlgEquiv (Multiplicative.toAdd g₂)).toAlgHom := by
      apply Polynomial.algHom_ext
      simp only [scalingAlgEquiv, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.ofAlgHom_apply, Polynomial.aeval_X, map_smul, smul_smul]
      rw [zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0), mul_comm]
    rw [toAdd_mul]
    exact AlgHom.congr_fun hcomp p

private theorem coeff_scalingAlgEquiv_one (p : Polynomial ℂ) (d : ℕ) :
    (scalingAlgEquiv 1 p).coeff d = (2 : ℂ) ^ d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n c =>
      simp only [scalingAlgEquiv, AlgEquiv.ofAlgHom_apply, Polynomial.aeval_monomial,
        Polynomial.algebraMap_eq, zpow_one, Algebra.smul_def, Polynomial.coeff_monomial]
      rw [mul_pow, ← Polynomial.C_pow]
      have hmon : Polynomial.C c * (Polynomial.C ((2 : ℂ) ^ n) * Polynomial.X ^ n) =
          Polynomial.monomial n ((2 : ℂ) ^ n * c) := by
        rw [← mul_assoc, ← Polynomial.C_mul, mul_comm c, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, Polynomial.coeff_monomial]
      by_cases hnd : n = d <;> simp [hnd]

/-- Under the infinite dyadic scaling action `infiniteScalingAction`, the fixed subalgebra of
`Polynomial ℂ` reduces to the trivial scalar subalgebra `⊥ = ℂ`. -/
theorem fixedSubalgebra_infiniteScalingAction :
    fixedSubalgebra infiniteScalingAction = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro p hp
  have hp1 : scalingAlgEquiv 1 p = p := hp (Multiplicative.ofAdd 1)
  have hcoeff_zero : ∀ d : ℕ, d ≠ 0 → p.coeff d = 0 := by
    intro d hd
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff d) hp1
    rw [coeff_scalingAlgEquiv_one] at hc
    have hsub : ((2 : ℂ) ^ d - 1) * p.coeff d = 0 := by linear_combination hc
    have hpow_ne_nat : (2 : ℕ) ^ d ≠ 1 := ne_of_gt (Nat.one_lt_pow hd (by omega))
    have hpow_ne : ((2 : ℂ) ^ d) ≠ 1 := fun h1 ↦ hpow_ne_nat (by exact_mod_cast h1)
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpow_ne)
  have hp_const : p = Polynomial.C (p.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · subst hd
      simp
    · rw [hcoeff_zero d hd, Polynomial.coeff_C_of_ne_zero hd]
  rw [hp_const, ← Polynomial.algebraMap_eq]
  exact Algebra.mem_bot.mpr ⟨p.coeff 0, rfl⟩

/-- **Sharpness of Finiteness of `W` (Module Non-Finiteness).** Although `Polynomial ℂ` is a
finitely generated commutative `ℂ`-algebra, it is not finitely generated as a module over its fixed
subalgebra under the infinite group `Multiplicative ℤ` acting via `infiniteScalingAction`. -/
theorem not_finite_infiniteScalingAction :
    ¬ Module.Finite (fixedSubalgebra infiniteScalingAction) (Polynomial ℂ) := by
  intro _
  have _ : Module.Finite ℂ (fixedSubalgebra infiniteScalingAction) := by
    refine ⟨⟨{1}, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    have hx : (x : Polynomial ℂ) ∈ (⊥ : Subalgebra ℂ (Polynomial ℂ)) :=
      fixedSubalgebra_infiniteScalingAction ▸ x.2
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hx
    have hx_eq : x = c • (1 : fixedSubalgebra infiniteScalingAction) := by
      apply Subtype.ext
      rw [Subalgebra.coe_smul, OneMemClass.coe_one, ← Algebra.algebraMap_eq_smul_one]
      exact hc.symm
    rw [hx_eq]
    refine Submodule.smul_mem _ c ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self 1))
  have _ : Module.Finite ℂ (Polynomial ℂ) :=
    Module.Finite.trans (fixedSubalgebra infiniteScalingAction) (Polynomial ℂ)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := Polynomial ℂ)
  let D : ℕ := s.sup Polynomial.natDegree
  have hbound : ∀ q ∈ Submodule.span ℂ (s : Set (Polynomial ℂ)), q.natDegree ≤ D := by
    intro q hq
    refine Submodule.span_induction (fun x hx ↦ Finset.le_sup hx) (by simp)
      (fun x y _ _ hx hy ↦ (Polynomial.natDegree_add_le x y).trans (max_le hx hy))
      (fun c x _ hx ↦ (Polynomial.natDegree_smul_le c x).trans hx) hq
  have hXD : (Polynomial.X : Polynomial ℂ) ^ (D + 1) ∈
      Submodule.span ℂ (s : Set (Polynomial ℂ)) := hs ▸ Submodule.mem_top
  have hle := hbound _ hXD
  rw [Polynomial.natDegree_X_pow] at hle
  omega

/-- **Sharpness of Finiteness of `W` (Non-Integrality).** Under `infiniteScalingAction`,
`Polynomial ℂ` is not integral over its fixed subalgebra. -/
theorem not_isIntegral_infiniteScalingAction :
    ¬ Algebra.IsIntegral (fixedSubalgebra infiniteScalingAction) (Polynomial ℂ) := by
  intro _
  have _ : Algebra.FiniteType (fixedSubalgebra infiniteScalingAction) (Polynomial ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ
      (fixedSubalgebra infiniteScalingAction) (Polynomial ℂ)
  exact not_finite_infiniteScalingAction Algebra.IsIntegral.finite

end InfiniteScalingSharpness

end PaperLib.OsborneWeyl
