/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.End.Cyclic

import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.LinearAlgebra.End.CyclicVector

/-!
# Relative Minimal Polynomial of a Linear Endomorphism at a Vector

Given a field $K$, a $K$-vector space $V$, a linear endomorphism $f \in \mathrm{End}_K(V)$, and a
vector $v \in V$, the **minimal polynomial of $f$ relative to $v$** (also called the minimal
annihilating polynomial of $v$ under $f$), `Module.End.relativeMinpoly f v : K[X]`, is defined as
the global minimal polynomial `minpoly K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))` of
the restriction of $f$ to the Krylov orbit submodule $K_f(v) \le V$.

Because $\langle v, \dots \rangle$ is unconditionally cyclic for the restricted endomorphism on
$K_f(v)$, whenever `f.krylovSubmodule v` admits an annihilating monic polynomial (for example,
when `V` or `f.krylovSubmodule v` is finite-dimensional, or when `v` is a finite sum of
eigenvectors), `f.relativeMinpoly v` is the unique monic generator of `f.krylovAnnihilator v`, has
degree equal to $\dim_K K_f(v)$, divides `minpoly K f`, and equals `∏ i ∈ s, (X - C (μ i))`
when $v = \sum_{i \in s} c_i w_i$ is a nontrivial combination of eigenvectors for pairwise distinct
eigenvalues $\mu(i)$.

## Main declarations

- `Module.End.relativeMinpoly`, `Module.End.relativeMinpoly_def`: minimal polynomial of `f`
  relative to `v`, defined via the restriction of `f` to `f.krylovSubmodule v`.
- `Module.End.isIntegral_restrict_krylovSubmodule_iff`,
  `Module.End.isIntegral_restrict_krylovSubmodule`: integrality criteria on the Krylov
  restriction.
- `Module.End.monic_relativeMinpoly`, `Module.End.ne_zero_relativeMinpoly`,
  `Module.End.aeval_relativeMinpoly_apply_eq_zero`,
  `Module.End.relativeMinpoly_dvd_of_aeval_apply_eq_zero`,
  `Module.End.relativeMinpoly_dvd_iff_aeval_apply_eq_zero`,
  `Module.End.mem_krylovAnnihilator_iff_relativeMinpoly_dvd`,
  `Module.End.krylovAnnihilator_eq_span_relativeMinpoly`,
  `Module.End.eq_relativeMinpoly_of_monic_of_aeval_eq_zero`,
  `Module.End.eq_relativeMinpoly_of_monic_of_degree_le`,
  `Module.End.eq_relativeMinpoly_of_linearIndependent`: ideal-generator, divisibility, and
  minimal-degree characterizations.
- `Module.End.natDegree_relativeMinpoly_eq_finrank`, `Module.End.relativeMinpoly_eq_one_iff`,
  `Module.End.relativeMinpoly_zero_vec`, `Module.End.relativeMinpoly_smul_of_ne_zero`,
  `Module.End.relativeMinpoly_smul_one`, `Module.End.relativeMinpoly_add_dvd_mul`,
  `Module.End.relativeMinpoly_dvd_minpoly`,
  `Module.End.IsCyclicVector.relativeMinpoly_eq_minpoly`,
  `Module.End.relativeMinpoly_conj`: dimension formula, invariance, and divisibility.
- `Module.End.relativeMinpoly_eq_prod_sub_C_of_eigenvectors`,
  `Module.End.natDegree_relativeMinpoly_eq_card_of_eigenvectors`,
  `Module.End.finrank_krylovSubmodule_eq_card_of_eigenvectors`: exact factorization and Krylov
  dimension formula for finite eigenvector expansions with distinct eigenvalues.
-/

public section

open Polynomial

namespace Module.End

section Field

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private abbrev krylovRestrict (f : End K V) (v : V) : End K (f.krylovSubmodule v) :=
  f.restrict (f.krylovSubmodule_mem_invtSubmodule v)

private def krylovBase (f : End K V) (v : V) : f.krylovSubmodule v :=
  ⟨v, f.mem_krylovSubmodule_self v⟩

private theorem pow_krylovRestrict_krylovBase (f : End K V) (v : V) (n : ℕ) :
    ((krylovRestrict f v ^ n) (krylovBase f v) : V) = (f ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    exact congrArg f ih

private theorem aeval_krylovRestrict_krylovBase (f : End K V) (v : V) (p : K[X]) :
    (aeval (krylovRestrict f v) p (krylovBase f v) : V) = aeval f p v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower, pow_krylovRestrict_krylovBase]

private theorem isCyclicVector_krylovBase (f : End K V) (v : V) :
    (krylovRestrict f v).IsCyclicVector (krylovBase f v) := by
  rw [isCyclicVector_def, eq_top_iff]
  rintro ⟨x, hx⟩ -
  rw [mem_krylovSubmodule_iff_exists_aeval] at hx ⊢
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, Subtype.ext ((aeval_krylovRestrict_krylovBase f v p).trans hp)⟩

private theorem aeval_krylovRestrict_eq_zero_iff (f : End K V) (v : V) (p : K[X]) :
    aeval (krylovRestrict f v) p = 0 ↔ aeval f p v = 0 := by
  rw [(isCyclicVector_krylovBase f v).aeval_eq_zero_iff_krylovEval_eq_zero, krylovEval_apply,
    Subtype.ext_iff, aeval_krylovRestrict_krylovBase, Submodule.coe_zero]

/-- The minimal polynomial of `f : End K V` relative to `v : V`, defined as the minimal polynomial
of the restriction `f.restrict (f.krylovSubmodule_mem_invtSubmodule v)` on the Krylov orbit
submodule `f.krylovSubmodule v`. -/
@[expose] noncomputable def relativeMinpoly (f : End K V) (v : V) : K[X] :=
  minpoly K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))

/-- Definitional unfolding of `Module.End.relativeMinpoly`. -/
theorem relativeMinpoly_def (f : End K V) (v : V) :
    f.relativeMinpoly v = minpoly K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v)) :=
  rfl

/-- The restriction of `f` to `f.krylovSubmodule v` is integral over `K` if and only if there
exists a nonzero polynomial `p : K[X]` such that `aeval f p v = 0`. -/
theorem isIntegral_restrict_krylovSubmodule_iff (f : End K V) (v : V) :
    IsIntegral K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v)) ↔
      ∃ p : K[X], p ≠ 0 ∧ aeval f p v = 0 := by
  constructor
  · rintro ⟨p, hp_mon, hp_eval⟩
    exact ⟨p, hp_mon.ne_zero, (aeval_krylovRestrict_eq_zero_iff f v p).mp hp_eval⟩
  · rintro ⟨p, hp_ne, hp_eval⟩
    refine ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp_ne, ?_⟩
    change aeval (krylovRestrict f v) (p * C p.leadingCoeff⁻¹) = 0
    rw [map_mul, (aeval_krylovRestrict_eq_zero_iff f v p).mpr hp_eval, zero_mul]

/-- The restriction of `f` to `f.krylovSubmodule v` is integral whenever `V` is finite-dimensional
over `K`. -/
theorem isIntegral_restrict_krylovSubmodule [FiniteDimensional K V] (f : End K V) (v : V) :
    IsIntegral K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v)) :=
  LinearMap.isIntegral _

/-- Whenever the Krylov restriction is integral (in particular, when `FiniteDimensional K V`),
`f.relativeMinpoly v` is monic. -/
theorem monic_relativeMinpoly {f : End K V} {v : V}
    (hint : IsIntegral K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))) :
    (f.relativeMinpoly v).Monic :=
  minpoly.monic hint

/-- Whenever the Krylov restriction is integral, `f.relativeMinpoly v` is nonzero. -/
theorem ne_zero_relativeMinpoly {f : End K V} {v : V}
    (hint : IsIntegral K (f.restrict (f.krylovSubmodule_mem_invtSubmodule v))) :
    f.relativeMinpoly v ≠ 0 :=
  minpoly.ne_zero hint

/-- The relative minimal polynomial of `f` at `v` annihilates `v`:
`aeval f (f.relativeMinpoly v) v = 0`. -/
@[simp, grind =]
theorem aeval_relativeMinpoly_apply_eq_zero (f : End K V) (v : V) :
    aeval f (f.relativeMinpoly v) v = 0 := by
  rw [← aeval_krylovRestrict_eq_zero_iff, relativeMinpoly_def]
  exact minpoly.aeval K _

/-- Every polynomial `p` satisfying `aeval f p v = 0` is divisible by `f.relativeMinpoly v`. -/
theorem relativeMinpoly_dvd_of_aeval_apply_eq_zero {f : End K V} {v : V} {p : K[X]}
    (hp : aeval f p v = 0) :
    f.relativeMinpoly v ∣ p :=
  minpoly.dvd K _ ((aeval_krylovRestrict_eq_zero_iff f v p).mpr hp)

/-- Divisibility characterization: `f.relativeMinpoly v ∣ p ↔ aeval f p v = 0`. -/
theorem relativeMinpoly_dvd_iff_aeval_apply_eq_zero (f : End K V) (v : V) (p : K[X]) :
    f.relativeMinpoly v ∣ p ↔ aeval f p v = 0 := by
  rw [relativeMinpoly_def, minpoly.dvd_iff, aeval_krylovRestrict_eq_zero_iff]

/-- Membership in `f.krylovAnnihilator v` is equivalent to divisibility by `f.relativeMinpoly v`. -/
theorem mem_krylovAnnihilator_iff_relativeMinpoly_dvd {f : End K V} {v : V} {p : K[X]} :
    p ∈ f.krylovAnnihilator v ↔ f.relativeMinpoly v ∣ p := by
  rw [mem_krylovAnnihilator_iff, relativeMinpoly_dvd_iff_aeval_apply_eq_zero]

/-- The Krylov annihilator ideal `f.krylovAnnihilator v` is generated by `f.relativeMinpoly v`. -/
theorem krylovAnnihilator_eq_span_relativeMinpoly (f : End K V) (v : V) :
    f.krylovAnnihilator v = Ideal.span {f.relativeMinpoly v} := by
  ext p
  rw [mem_krylovAnnihilator_iff_relativeMinpoly_dvd, Ideal.mem_span_singleton]

/-- Uniqueness characterization: a monic polynomial `p` annihilating `v` that divides every other
annihilator of `v` equals `f.relativeMinpoly v`. -/
theorem eq_relativeMinpoly_of_monic_of_aeval_eq_zero {f : End K V} {v : V} {p : K[X]}
    (hp_mon : p.Monic) (hp_eval : aeval f p v = 0)
    (hp_min : ∀ q : K[X], aeval f q v = 0 → p ∣ q) :
    p = f.relativeMinpoly v := by
  refine eq_of_monic_of_associated hp_mon (monic_relativeMinpoly
    ((isIntegral_restrict_krylovSubmodule_iff f v).mpr ⟨p, hp_mon.ne_zero, hp_eval⟩)) ?_
  exact associated_of_dvd_dvd (hp_min _ (aeval_relativeMinpoly_apply_eq_zero f v))
    (relativeMinpoly_dvd_of_aeval_apply_eq_zero hp_eval)

/-- Minimal-degree characterization: a monic polynomial `p` annihilating `v` whose degree is at
most the degree of every nonzero annihilator of `v` equals `f.relativeMinpoly v`. -/
theorem eq_relativeMinpoly_of_monic_of_degree_le {f : End K V} {v : V} {p : K[X]}
    (hp_mon : p.Monic) (hp_eval : aeval f p v = 0)
    (hp_deg : ∀ q : K[X], q ≠ 0 → aeval f q v = 0 → p.degree ≤ q.degree) :
    p = f.relativeMinpoly v := by
  refine minpoly.unique K (krylovRestrict f v) hp_mon
    ((aeval_krylovRestrict_eq_zero_iff f v p).mpr hp_eval) fun q hqm hqe ↦ ?_
  exact hp_deg q hqm.ne_zero ((aeval_krylovRestrict_eq_zero_iff f v q).mp hqe)

/-- Krylov-independence characterization: if a monic polynomial `p` of degree `n` satisfies
`aeval f p v = 0` and `(f ^ i) v` (`i < n`) are linearly independent, then
`f.relativeMinpoly v = p`. -/
theorem eq_relativeMinpoly_of_linearIndependent {f : End K V} {v : V} {p : K[X]}
    (hp_mon : p.Monic) (hp_eval : aeval f p v = 0) (n : ℕ) (hpn : p.degree = n)
    (hind : LinearIndependent K fun i : Fin n ↦ (f ^ (i : ℕ)) v) :
    f.relativeMinpoly v = p := by
  refine minpoly.eq_of_linearIndependent K (krylovRestrict f v) hp_mon
    ((aeval_krylovRestrict_eq_zero_iff f v p).mpr hp_eval) n hpn ?_
  let ψ : End K (f.krylovSubmodule v) →ₗ[K] V :=
    (f.krylovSubmodule v).subtype ∘ₗ LinearMap.applyₗ (krylovBase f v)
  have hinj : LinearIndependent K
      (ψ ∘ fun i : Fin n ↦ krylovRestrict f v ^ (i : ℕ)) := by
    convert hind using 1
    ext i
    exact pow_krylovRestrict_krylovBase f v i
  exact hinj.of_comp ψ

/-- When the Krylov submodule `f.krylovSubmodule v` is finite-dimensional over `K`, the degree of
`f.relativeMinpoly v` equals `Module.finrank K (f.krylovSubmodule v)`. -/
theorem natDegree_relativeMinpoly_eq_finrank (f : End K V) (v : V)
    [FiniteDimensional K (f.krylovSubmodule v)] :
    (f.relativeMinpoly v).natDegree = Module.finrank K (f.krylovSubmodule v) :=
  (isCyclicVector_krylovBase f v).natDegree_minpoly_eq_finrank

/-- On `0 : V`, the relative minimal polynomial is `1` (degree `0`). -/
@[simp]
theorem relativeMinpoly_zero_vec (f : End K V) : f.relativeMinpoly 0 = 1 :=
  (eq_relativeMinpoly_of_monic_of_aeval_eq_zero monic_one (by simp) fun q _ ↦ one_dvd q).symm

/-- `f.relativeMinpoly v = 1` if and only if `v = 0`. -/
theorem relativeMinpoly_eq_one_iff (f : End K V) (v : V) :
    f.relativeMinpoly v = 1 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact f.relativeMinpoly_zero_vec⟩
  have heval := f.aeval_relativeMinpoly_apply_eq_zero v
  rwa [h, map_one, one_apply_eq_self] at heval

/-- Nonzero scalar scaling of `v` preserves `f.relativeMinpoly v`. -/
@[simp]
theorem relativeMinpoly_smul_of_ne_zero (f : End K V) {c : K} (hc : c ≠ 0) (v : V) :
    f.relativeMinpoly (c • v) = f.relativeMinpoly v := by
  have hint_v : IsIntegral K (krylovRestrict f v) ↔ IsIntegral K (krylovRestrict f (c • v)) := by
    simp only [isIntegral_restrict_krylovSubmodule_iff, map_smul, smul_eq_zero, hc, false_or]
  by_cases hv : IsIntegral K (krylovRestrict f v)
  · refine (eq_relativeMinpoly_of_monic_of_aeval_eq_zero (monic_relativeMinpoly hv)
      (by rw [map_smul, aeval_relativeMinpoly_apply_eq_zero, smul_zero])
      fun q hq ↦ relativeMinpoly_dvd_of_aeval_apply_eq_zero ?_).symm
    rw [map_smul, smul_eq_zero] at hq
    exact hq.resolve_left hc
  · have hv' : ¬ IsIntegral K (krylovRestrict f (c • v)) := fun h ↦ hv (hint_v.mpr h)
    rw [relativeMinpoly_def, minpoly.eq_zero hv', relativeMinpoly_def, minpoly.eq_zero hv]

/-- For any nonzero vector `v`, the relative minimal polynomial of `c • (1 : End K V)` at `v` is
`X - C c`. -/
theorem relativeMinpoly_smul_one (c : K) {v : V} (hv : v ≠ 0) :
    (c • (1 : End K V)).relativeMinpoly v = X - C c := by
  symm
  refine eq_relativeMinpoly_of_monic_of_aeval_eq_zero (monic_X_sub_C c) ?_ fun q hqv ↦ ?_
  · simp [sub_self]
  · have halg : c • (1 : End K V) = algebraMap K (End K V) c := by
      rw [Algebra.algebraMap_eq_smul_one]
    have heval : q.eval c • v = 0 := by
      rw [halg, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        one_apply_eq_self] at hqv
      exact hqv
    exact dvd_iff_isRoot.mpr ((smul_eq_zero.mp heval).resolve_right hv)

/-- Annihilating the sum: `f.relativeMinpoly (v₁ + v₂)` divides
`f.relativeMinpoly v₁ * f.relativeMinpoly v₂`. -/
theorem relativeMinpoly_add_dvd_mul (f : End K V) (v₁ v₂ : V) :
    f.relativeMinpoly (v₁ + v₂) ∣ f.relativeMinpoly v₁ * f.relativeMinpoly v₂ := by
  refine relativeMinpoly_dvd_of_aeval_apply_eq_zero ?_
  have h1 : (aeval f (f.relativeMinpoly v₁ * f.relativeMinpoly v₂)) v₁ = 0 := by
    rw [mul_comm, map_mul, mul_apply_eq_comp, aeval_relativeMinpoly_apply_eq_zero, map_zero]
  have h2 : (aeval f (f.relativeMinpoly v₁ * f.relativeMinpoly v₂)) v₂ = 0 := by
    rw [map_mul, mul_apply_eq_comp, aeval_relativeMinpoly_apply_eq_zero, map_zero]
  rw [map_add, h1, h2, add_zero]

/-- `f.relativeMinpoly v` divides `minpoly K f`. -/
theorem relativeMinpoly_dvd_minpoly (f : End K V) (v : V) :
    f.relativeMinpoly v ∣ minpoly K f :=
  relativeMinpoly_dvd_of_aeval_apply_eq_zero (by rw [minpoly.aeval, LinearMap.zero_apply])

/-- When `v` is a cyclic vector for `f`, `f.relativeMinpoly v = minpoly K f`. -/
theorem IsCyclicVector.relativeMinpoly_eq_minpoly {f : End K V} {v : V}
    (hv : f.IsCyclicVector v) (hint : IsIntegral K f) :
    f.relativeMinpoly v = minpoly K f := by
  symm
  refine eq_relativeMinpoly_of_monic_of_aeval_eq_zero (minpoly.monic hint)
    (by rw [minpoly.aeval, LinearMap.zero_apply]) fun q hq ↦ ?_
  have hmem : q ∈ RingHom.ker (Polynomial.aeval f) := by
    rw [← hv.krylovAnnihilator_eq_ker_aeval, mem_krylovAnnihilator_iff]
    exact hq
  exact minpoly.dvd K f (RingHom.mem_ker.mp hmem)

/-- Conjugation by a linear equivalence `e : V ≃ₗ[K] W` preserves `relativeMinpoly`. -/
@[simp]
theorem relativeMinpoly_conj (e : V ≃ₗ[K] W) (f : End K V) (v : V) :
    (e.conj f).relativeMinpoly (e v) = f.relativeMinpoly v := by
  have hconj : ∀ q : K[X], aeval (e.conj f) q (e v) = e (aeval f q v) := fun q ↦ by
    simpa [LinearEquiv.conj_apply] using LinearMap.congr_fun (f.krylovEval_conj e v) q
  have hint_iff : IsIntegral K (krylovRestrict f v) ↔
      IsIntegral K (krylovRestrict (e.conj f) (e v)) := by
    simp only [isIntegral_restrict_krylovSubmodule_iff, hconj, e.map_eq_zero_iff]
  by_cases hint : IsIntegral K (krylovRestrict f v)
  · symm
    refine eq_relativeMinpoly_of_monic_of_aeval_eq_zero (monic_relativeMinpoly hint)
      (by rw [hconj, aeval_relativeMinpoly_apply_eq_zero, map_zero]) fun q hq ↦ ?_
    exact relativeMinpoly_dvd_of_aeval_apply_eq_zero (e.injective (by rw [← hconj, hq, map_zero]))
  · have hint' : ¬ IsIntegral K (krylovRestrict (e.conj f) (e v)) := fun h ↦ hint (hint_iff.mpr h)
    rw [relativeMinpoly_def, minpoly.eq_zero hint', relativeMinpoly_def, minpoly.eq_zero hint]

end Field

section Eigenvectors

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem aeval_eq_eval_smul_of_eigenvector {f : End K V} {μ : K} {w : V}
    (hw : f w = μ • w) (p : K[X]) :
    aeval f p w = p.eval μ • w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, eval_add, add_smul, hp, hq]
  | monomial n c =>
    have hpow : (f ^ n) w = μ ^ n • w := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw, smul_smul, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, hpow, smul_smul, eval_monomial, mul_comm c (μ ^ n)]

private theorem linearIndependent_of_eigenvectors {f : End K V} {s : Finset ι} {μ : ι → K}
    {w : ι → V} (hw_eig : ∀ i ∈ s, f (w i) = μ i • w i) (hw_ne : ∀ i ∈ s, w i ≠ 0)
    (hμ : Set.InjOn μ s) :
    LinearIndependent K (fun i : s ↦ w i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  induction s using Finset.induction_on with
  | empty => rintro ⟨i, hi⟩; exact absurd hi (Finset.notMem_empty i)
  | insert a t ha ih =>
    intro ⟨i, hi⟩
    have ha_eig : f (w a) = μ a • w a := hw_eig a (Finset.mem_insert_self a t)
    have ht_eig : ∀ j ∈ t, f (w j) = μ j • w j := fun j hj ↦
      hw_eig j (Finset.mem_insert_of_mem hj)
    have ht_ne : ∀ j ∈ t, w j ≠ 0 := fun j hj ↦ hw_ne j (Finset.mem_insert_of_mem hj)
    have ht_inj : Set.InjOn μ t := hμ.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hsum : g ⟨a, Finset.mem_insert_self a t⟩ • w a +
        ∑ j : t, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • w j.1 = 0 := by
      have hpart := Finset.sum_insert (s := t) (a := a) ha
        (f := fun k ↦ (if hk : k ∈ insert a t then g ⟨k, hk⟩ else 0) • w k)
      have hconv : (∑ x : ↑(insert a t), g x • w x.1) =
          ∑ k ∈ insert a t, (if hk : k ∈ insert a t then g ⟨k, hk⟩ else 0) • w k := by
        rw [← Finset.sum_coe_sort (insert a t)]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
      rw [hconv, hpart] at hg
      have ha_dite : (if hk : a ∈ insert a t then g ⟨a, hk⟩ else 0) =
          g ⟨a, Finset.mem_insert_self a t⟩ := by
        split_ifs with h
        · rfl
        · exact absurd (Finset.mem_insert_self a t) h
      rw [ha_dite] at hg
      have htsum : (∑ k ∈ t, (if hk : k ∈ insert a t then g ⟨k, hk⟩ else 0) • w k) =
          ∑ j : t, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • w j.1 := by
        rw [← Finset.sum_coe_sort t]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.mem_insert_of_mem j.2]
      rwa [htsum] at hg
    let T : End K V := f - μ a • (1 : End K V)
    have hTsum : T (g ⟨a, Finset.mem_insert_self a t⟩ • w a +
        ∑ j : t, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • w j.1) = 0 := by rw [hsum, map_zero]
    have hTa : T (w a) = 0 := by simp [T, ha_eig]
    have hTt : ∑ j : t, ((μ j.1 - μ a) * g ⟨j.1, Finset.mem_insert_of_mem j.2⟩) • w j.1 = 0 := by
      rw [map_add, map_smul, hTa, smul_zero, zero_add, map_sum] at hTsum
      refine hTsum.symm ▸ (Finset.sum_congr rfl fun j _ ↦ ?_).symm
      rw [map_smul, show T (w j.1) = (μ j.1 - μ a) • w j.1 by
        simp [T, ht_eig j.1 j.2, sub_smul], smul_smul, mul_comm]
    have hgt : ∀ j : t, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = 0 := fun j ↦ by
      have hmul := ih ht_eig ht_ne ht_inj (fun j ↦ (μ j.1 - μ a) *
        g ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hTt j
      have hne_μ : μ j.1 - μ a ≠ 0 := sub_ne_zero.mpr fun heq ↦ ha (by
        have hja : j.1 = a := hμ (Finset.mem_insert_of_mem j.2) (Finset.mem_insert_self a t) heq
        exact hja ▸ j.2)
      exact (mul_eq_zero.mp hmul).resolve_left hne_μ
    rcases Finset.mem_insert.mp hi with rfl | hit
    · have hzero : g ⟨i, Finset.mem_insert_self i t⟩ • w i = 0 := by
        have hsum0 : ∑ j : t, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • w j.1 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hgt j, zero_smul]
        simpa only [hsum0, add_zero] using hsum
      exact (smul_eq_zero.mp hzero).resolve_right (hw_ne i (Finset.mem_insert_self i t))
    · exact hgt ⟨i, hit⟩

/-- **Eigenvector spectral formula for the relative minimal polynomial**: if
$v = \sum_{i \in s} c_i w_i$ where each $w_i \ne 0$ is an eigenvector of $f$ with pairwise
distinct eigenvalues $\mu_i$ and $c_i \ne 0$, then
`f.relativeMinpoly v = ∏ i ∈ s, (X - C (μ i))`. -/
theorem relativeMinpoly_eq_prod_sub_C_of_eigenvectors {f : End K V}
    {s : Finset ι} {c μ : ι → K} {w : ι → V}
    (hw_eig : ∀ i ∈ s, f (w i) = μ i • w i) (hw_ne : ∀ i ∈ s, w i ≠ 0)
    (hc : ∀ i ∈ s, c i ≠ 0) (hμ : Set.InjOn μ s) :
    f.relativeMinpoly (∑ i ∈ s, c i • w i) = ∏ i ∈ s, (X - C (μ i)) := by
  classical
  set P : K[X] := ∏ i ∈ s, (X - C (μ i))
  have hP_mon : P.Monic := monic_prod_of_monic s _ fun _ _ ↦ monic_X_sub_C _
  have hP_eval : aeval f P (∑ i ∈ s, c i • w i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, aeval_eq_eval_smul_of_eigenvector (hw_eig i hi)]
    have heval_P : P.eval (μ i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    rw [heval_P, zero_smul, smul_zero]
  have hind := linearIndependent_of_eigenvectors hw_eig hw_ne hμ
  symm
  refine eq_relativeMinpoly_of_monic_of_aeval_eq_zero hP_mon hP_eval fun q hq ↦ ?_
  have hq_sum : ∑ i : s, (c i.1 * q.eval (μ i.1)) • w i.1 = 0 := by
    rw [map_sum] at hq
    have hq_coe : (∑ i : s, c i.1 • aeval f q (w i.1)) = 0 := by
      rw [Finset.sum_coe_sort s (fun i ↦ c i • aeval f q (w i))]
      simpa only [map_smul] using hq
    refine hq_coe ▸ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aeval_eq_eval_smul_of_eigenvector (hw_eig i.1 i.2), smul_smul, mul_comm]
  have hroots : ∀ i ∈ s, q.eval (μ i) = 0 := fun i hi ↦ by
    have h0 := Fintype.linearIndependent_iff.mp hind (fun j ↦ c j.1 * q.eval (μ j.1))
      hq_sum ⟨i, hi⟩
    exact (mul_eq_zero.mp h0).resolve_left (hc i hi)
  have hcop : Set.Pairwise (s : Set ι) fun i j ↦ IsCoprime (X - C (μ i)) (X - C (μ j)) :=
    fun i hi j hj hij ↦ isCoprime_X_sub_C_of_isUnit_sub <|
      sub_ne_zero.mpr (fun heq ↦ hij (hμ hi hj heq)) |>.isUnit
  exact Finset.prod_dvd_of_coprime hcop fun i hi ↦ dvd_iff_isRoot.mpr (hroots i hi)

/-- Degree formula for `relativeMinpoly` on a finite eigenvector expansion with distinct
eigenvalues: `(f.relativeMinpoly (∑ i ∈ s, c i • w i)).natDegree = s.card`. -/
theorem natDegree_relativeMinpoly_eq_card_of_eigenvectors {f : End K V}
    {s : Finset ι} {c μ : ι → K} {w : ι → V}
    (hw_eig : ∀ i ∈ s, f (w i) = μ i • w i) (hw_ne : ∀ i ∈ s, w i ≠ 0)
    (hc : ∀ i ∈ s, c i ≠ 0) (hμ : Set.InjOn μ s) :
    (f.relativeMinpoly (∑ i ∈ s, c i • w i)).natDegree = s.card := by
  rw [relativeMinpoly_eq_prod_sub_C_of_eigenvectors hw_eig hw_ne hc hμ,
    natDegree_prod_of_monic s _ fun _ _ ↦ monic_X_sub_C _]
  simp

/-- Dimension of the Krylov submodule generated by a finite combination of eigenvectors for
distinct eigenvalues equals the number of active eigencomponents `s.card`. -/
theorem finrank_krylovSubmodule_eq_card_of_eigenvectors {f : End K V} {s : Finset ι} {c μ : ι → K}
    {w : ι → V} (hw_eig : ∀ i ∈ s, f (w i) = μ i • w i) (hw_ne : ∀ i ∈ s, w i ≠ 0)
    (hc : ∀ i ∈ s, c i ≠ 0) (hμ : Set.InjOn μ s) :
    Module.finrank K (f.krylovSubmodule (∑ i ∈ s, c i • w i)) = s.card := by
  classical
  let v := ∑ i ∈ s, c i • w i
  have hrel : f.relativeMinpoly v = ∏ i ∈ s, (X - C (μ i)) :=
    relativeMinpoly_eq_prod_sub_C_of_eigenvectors hw_eig hw_ne hc hμ
  have hP_mon : (f.relativeMinpoly v).Monic := by
    rw [hrel]
    exact monic_prod_of_monic s _ fun _ _ ↦ monic_X_sub_C _
  have hspan := krylovSubmodule_eq_span_fin_of_aeval_eq_zero hP_mon
    (aeval_relativeMinpoly_apply_eq_zero f v)
  have hfin : FiniteDimensional K (f.krylovSubmodule v) := by
    rw [hspan]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  rw [← natDegree_relativeMinpoly_eq_finrank f v,
    natDegree_relativeMinpoly_eq_card_of_eigenvectors hw_eig hw_ne hc hμ]

end Eigenvectors

end Module.End
