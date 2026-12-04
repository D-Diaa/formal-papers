/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Module.AscentDescent

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.LinearAlgebra.End.RangePow

/-!
# Fitting Kernel-Range Decomposition and Ascent-One Anisotropic Operators

This module develops Fitting kernel and range cores (`fittingKernelCore`, `fittingRangeCore`),
Kaashoek–Taylor stage equivalence, complementary Fitting projections and Jordan-Fitting core
operators (`fittingKernelProj`, `fittingRangeProj`, `fittingNilpotentCoreOp`,
`fittingInvertibleCoreOp`), and square-anisotropic ascent-one criteria for module endomorphisms.

## Main definitions

- `PaperLib.Algebra.Module.fittingKernelCore`, `PaperLib.Algebra.Module.fittingRangeCore`: the
  Fitting kernel core `⨆ k, ker (T ^ k)` and range core `⨅ k, range (T ^ k)` (with definitional
  unfoldings `fittingKernelCore_def`, `fittingRangeCore_def`).
- `PaperLib.Algebra.Module.fittingDirectSumEquiv`: canonical linear equivalence
  `M ≃ₗ[R] fittingKernelCore T × fittingRangeCore T` for finite ascent and descent (unfolded by
  `fittingDirectSumEquiv_def`, with `fittingDirectSumEquiv_symm_apply`,
  `fittingDirectSumEquiv_of_mem`).
- `PaperLib.Algebra.Module.fittingKernelProj`, `PaperLib.Algebra.Module.fittingRangeProj`,
  `PaperLib.Algebra.Module.fittingNilpotentCoreOp`,
  `PaperLib.Algebra.Module.fittingInvertibleCoreOp`: complementary Fitting idempotents and core
  operators (with definitional unfoldings `fittingKernelProj_def`, `fittingRangeProj_def`,
  `fittingNilpotentCoreOp_def`, `fittingInvertibleCoreOp_def`).

## Main results

- **Fitting cores and stabilization**: `ker_pow_le_fittingKernelCore`,
  `fittingRangeCore_le_range_pow`, `mem_fittingKernelCore_iff`, `mem_fittingRangeCore_iff`,
  `fittingKernelCore_eq_ker_pow_of_hasAscentAt`, `fittingRangeCore_eq_range_pow_of_hasDescentAt`,
  `mapsTo_fittingKernelCore`, `mapsTo_fittingRangeCore`, `fittingKernelCore_one`,
  `fittingRangeCore_one`, `fittingKernelCore_zero`, `fittingRangeCore_zero`,
  `fittingKernelCore_conjRingEquiv`, `fittingRangeCore_conjRingEquiv`, and
  `fittingKernelCore_eq_ker_pow_of_isNoetherian`.
- **Kaashoek–Taylor equivalence and Fitting projections**:
  `hasAscentAt_iff_hasDescentAt_of_finite`, `isCompl_fittingCores_of_hasAscentAt_of_hasDescentAt`,
  `hasAscentDescent_fittingDirectSum_split`, `fittingKernelProj_add_fittingRangeProj`,
  `fittingRangeProj_eq_one_sub`, `fittingKernelProj_mul_self`, `fittingRangeProj_mul_self`,
  `fittingKernelProj_mul_fittingRangeProj`, `fittingRangeProj_mul_fittingKernelProj`,
  `commute_fittingKernelProj`, `commute_fittingRangeProj`,
  `fittingNilpotentCoreOp_add_fittingInvertibleCoreOp`,
  `fittingNilpotentCoreOp_mul_fittingInvertibleCoreOp`,
  `fittingInvertibleCoreOp_mul_fittingNilpotentCoreOp`,
  `commute_fittingNilpotentCoreOp_fittingInvertibleCoreOp`,
  `fittingNilpotentCoreOp_pow_succ_eq_zero`, `isNilpotent_fittingNilpotentCoreOp`, and
  `fittingDirectSum_of_isNoetherian_isArtinian`.
- **Ascent-one criteria and square-zero ascent/descent**:
  `hasAscentAt_one_iff_ker_sq_eq_ker`, `eq_zero_of_hasAscentAt_one_of_isNilpotent`,
  `hasAscentAt_one_hasDescentAt_one_fitting_split`, `ascent_eq_two_of_sq_eq_zero`, and
  `descent_eq_two_of_sq_eq_zero`.

## References

- H. Fitting, *Die Theorie der Automorphismenringe Abelscher Gruppen und ihr Analogon bei nicht
  kommutativen Gruppen*, Mathematische Annalen 107 (1933), 514–542.
- A. E. Taylor, *Theorems on ascent, descent, nullity and defect of linear operators*,
  Mathematische Annalen 163 (1966), 18–49.
- M. A. Kaashoek, *Ascent, descent, nullity and defect, a note on a paper by A. E. Taylor*,
  Mathematische Annalen 172 (1967), 105–115.
- S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, New York,
  2002, Chapter X.

## Tags

Fitting decomposition, ascent, descent, endomorphism, idempotent projection, nilpotent
-/

public section

namespace PaperLib.Algebra.Module

section FittingCores

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The *Fitting kernel core* $\bigcup_{k \in \mathbb{N}} \ker(T^k)$ of an endomorphism
$T \in \mathrm{End}_R(M)$. -/
@[expose] def fittingKernelCore (T : Module.End R M) : Submodule R M :=
  ⨆ k : ℕ, LinearMap.ker (T ^ k)

/-- Definitional expansion of `fittingKernelCore`. -/
theorem fittingKernelCore_def (T : Module.End R M) :
    fittingKernelCore T = ⨆ k : ℕ, LinearMap.ker (T ^ k) :=
  rfl

/-- The *Fitting range core* $\bigcap_{k \in \mathbb{N}} \mathrm{im}(T^k)$ of an endomorphism
$T \in \mathrm{End}_R(M)$. -/
@[expose] def fittingRangeCore (T : Module.End R M) : Submodule R M :=
  ⨅ k : ℕ, LinearMap.range (T ^ k)

/-- Definitional expansion of `fittingRangeCore`. -/
theorem fittingRangeCore_def (T : Module.End R M) :
    fittingRangeCore T = ⨅ k : ℕ, LinearMap.range (T ^ k) :=
  rfl

/-- Every finite kernel $\ker(T^k)$ lies inside `fittingKernelCore T`. -/
theorem ker_pow_le_fittingKernelCore (T : Module.End R M) (k : ℕ) :
    LinearMap.ker (T ^ k) ≤ fittingKernelCore T :=
  le_iSup (fun n : ℕ ↦ LinearMap.ker (T ^ n)) k

/-- `fittingRangeCore T` lies inside every finite range $\mathrm{im}(T^k)$. -/
theorem fittingRangeCore_le_range_pow (T : Module.End R M) (k : ℕ) :
    fittingRangeCore T ≤ LinearMap.range (T ^ k) :=
  iInf_le (fun n : ℕ ↦ LinearMap.range (T ^ n)) k

/-- Membership characterization of `fittingKernelCore T`. -/
@[grind =]
theorem mem_fittingKernelCore_iff (T : Module.End R M) (x : M) :
    x ∈ fittingKernelCore T ↔ ∃ k : ℕ, (T ^ k) x = 0 := by
  have hdir : Directed (· ≤ ·) fun n : ℕ ↦ LinearMap.ker (T ^ n) :=
    Monotone.directed_le fun a b hab ↦ T.iterateKer.monotone hab
  rw [fittingKernelCore_def, Submodule.mem_iSup_of_directed _ hdir]
  simp only [LinearMap.mem_ker]

/-- Membership characterization of `fittingRangeCore T`. -/
@[grind =]
theorem mem_fittingRangeCore_iff (T : Module.End R M) (x : M) :
    x ∈ fittingRangeCore T ↔ ∀ k : ℕ, x ∈ LinearMap.range (T ^ k) := by
  rw [fittingRangeCore_def, Submodule.mem_iInf]

/-- Stabilization of the Fitting kernel core under `T.HasAscentAt p`. -/
theorem fittingKernelCore_eq_ker_pow_of_hasAscentAt {T : Module.End R M} {p : ℕ}
    (ha : T.HasAscentAt p) : fittingKernelCore T = LinearMap.ker (T ^ p) := by
  refine le_antisymm ?_ (ker_pow_le_fittingKernelCore T p)
  rw [fittingKernelCore_def, iSup_le_iff]
  intro k
  rcases le_total k p with hkp | hpk
  · exact T.iterateKer.monotone hkp
  · exact (ha.ker_pow_eq_of_le hpk).le

/-- Stabilization of the Fitting range core under `T.HasDescentAt q`. -/
theorem fittingRangeCore_eq_range_pow_of_hasDescentAt {T : Module.End R M} {q : ℕ}
    (hd : T.HasDescentAt q) : fittingRangeCore T = LinearMap.range (T ^ q) := by
  refine le_antisymm (fittingRangeCore_le_range_pow T q) ?_
  rw [fittingRangeCore_def, le_iInf_iff]
  intro k
  rcases le_total k q with hkq | hqk
  · exact (LinearMap.range_pow_antitone T) hkq
  · exact (hd.range_pow_eq_of_le hqk).ge

/-- `T` maps `fittingKernelCore T` into itself. -/
theorem mapsTo_fittingKernelCore (T : Module.End R M) :
    Set.MapsTo T (fittingKernelCore T) (fittingKernelCore T) := by
  intro x hx
  obtain ⟨k, hk⟩ := (mem_fittingKernelCore_iff T x).mp hx
  refine (mem_fittingKernelCore_iff T (T x)).mpr ⟨k, ?_⟩
  have hx' : x ∈ LinearMap.ker (T ^ k) := LinearMap.mem_ker.mpr hk
  exact LinearMap.mem_ker.mp (LinearMap.mapsTo_ker_pow T k hx')

/-- `T` maps `fittingRangeCore T` into itself. -/
theorem mapsTo_fittingRangeCore (T : Module.End R M) :
    Set.MapsTo T (fittingRangeCore T) (fittingRangeCore T) := by
  intro x hx
  refine (mem_fittingRangeCore_iff T (T x)).mpr fun k ↦ ?_
  exact LinearMap.mapsTo_range_pow T k ((mem_fittingRangeCore_iff T x).mp hx k)

/-- The unit endomorphism has trivial Fitting kernel core. -/
@[simp, grind =]
theorem fittingKernelCore_one : fittingKernelCore (1 : Module.End R M) = ⊥ := by
  rw [fittingKernelCore_eq_ker_pow_of_hasAscentAt (T := (1 : Module.End R M)) (p := 0) (by
    rw [Module.End.hasAscentAt_iff, pow_zero, pow_one, Module.End.one_eq_id, LinearMap.ker_id])]
  rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]

/-- The unit endomorphism has full Fitting range core. -/
@[simp, grind =]
theorem fittingRangeCore_one : fittingRangeCore (1 : Module.End R M) = ⊤ := by
  rw [fittingRangeCore_eq_range_pow_of_hasDescentAt (T := (1 : Module.End R M)) (q := 0) (by
    rw [Module.End.hasDescentAt_iff, pow_zero, pow_one, Module.End.one_eq_id, LinearMap.range_id])]
  rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]

/-- The zero endomorphism has full Fitting kernel core. -/
@[simp, grind =]
theorem fittingKernelCore_zero : fittingKernelCore (0 : Module.End R M) = ⊤ := by
  ext x
  simp only [mem_fittingKernelCore_iff, Submodule.mem_top, iff_true]
  exact ⟨1, by simp⟩

/-- The zero endomorphism has trivial Fitting range core. -/
@[simp, grind =]
theorem fittingRangeCore_zero : fittingRangeCore (0 : Module.End R M) = ⊥ := by
  ext x
  simp only [mem_fittingRangeCore_iff, Submodule.mem_bot]
  refine ⟨fun h ↦ ?_, fun h k ↦ by subst h; simp⟩
  have h1 := h 1
  simpa using h1

/-- Linear conjugation transports `fittingKernelCore` via `Submodule.map`. -/
theorem fittingKernelCore_conjRingEquiv (e : M ≃ₗ[R] N) (T : Module.End R M) :
    fittingKernelCore (e.conjRingEquiv T) = (fittingKernelCore T).map (e : M →ₗ[R] N) := by
  ext y
  simp only [mem_fittingKernelCore_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨e.symm y, ⟨k, ?_⟩, e.apply_symm_apply y⟩
    have hpow : ((e.conjRingEquiv T) ^ k) y = e ((T ^ k) (e.symm y)) := by
      rw [← map_pow e.conjRingEquiv]
      rfl
    rw [hpow, map_eq_zero_iff e e.injective] at hk
    exact hk
  · rintro ⟨x, ⟨k, hx⟩, rfl⟩
    refine ⟨k, ?_⟩
    have hpow : ((e.conjRingEquiv T) ^ k) (e x) = e ((T ^ k) x) := by
      rw [← map_pow e.conjRingEquiv]
      change e ((T ^ k) (e.symm (e x))) = e ((T ^ k) x)
      rw [e.symm_apply_apply]
    rw [hpow, hx, map_zero]

/-- Linear conjugation transports `fittingRangeCore` via `Submodule.map`. -/
theorem fittingRangeCore_conjRingEquiv (e : M ≃ₗ[R] N) (T : Module.End R M) :
    fittingRangeCore (e.conjRingEquiv T) = (fittingRangeCore T).map (e : M →ₗ[R] N) := by
  ext y
  simp only [mem_fittingRangeCore_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hy
    refine ⟨e.symm y, fun k ↦ ?_, e.apply_symm_apply y⟩
    obtain ⟨z, hz⟩ := hy k
    have hpow : ((e.conjRingEquiv T) ^ k) z = e ((T ^ k) (e.symm z)) := by
      rw [← map_pow e.conjRingEquiv]
      rfl
    rw [hpow] at hz
    exact ⟨e.symm z, (e.symm_apply_eq.mpr hz.symm).symm⟩
  · rintro ⟨x, hx, rfl⟩ k
    obtain ⟨z, hz⟩ := hx k
    refine ⟨e z, ?_⟩
    have hpow : ((e.conjRingEquiv T) ^ k) (e z) = e ((T ^ k) z) := by
      rw [← map_pow e.conjRingEquiv]
      change e ((T ^ k) (e.symm (e z))) = e ((T ^ k) z)
      rw [e.symm_apply_apply]
    rw [hpow, hz]

end FittingCores

section FittingNoetherian

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- On any Noetherian module over a ring, `fittingKernelCore T` stabilizes at a finite kernel
power matching the maximal generalized zero eigenspace. -/
theorem fittingKernelCore_eq_ker_pow_of_isNoetherian [IsNoetherian R M] (T : Module.End R M) :
    ∃ p : ℕ, T.HasAscentAt p ∧ fittingKernelCore T = LinearMap.ker (T ^ p) := by
  have hev := LinearMap.eventually_iSup_ker_pow_eq T
  obtain ⟨p, hp⟩ := Filter.eventually_atTop.mp hev
  have hpp : T.HasAscentAt p := by
    rw [Module.End.hasAscentAt_iff, ← hp p le_rfl, ← hp (p + 1) (Nat.le_succ p)]
  refine ⟨p, hpp, ?_⟩
  rw [fittingKernelCore_eq_ker_pow_of_hasAscentAt hpp]

end FittingNoetherian

section FittingSplitting

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Kaashoek–Taylor stage equivalence: if `T` has finite ascent and finite descent over a ring
`R`, then for every `n : ℕ`, `T` has ascent at `n` if and only if `T` has descent at `n`. -/
theorem hasAscentAt_iff_hasDescentAt_of_finite {T : Module.End R M}
    (ha : T.HasFiniteAscent) (hd : T.HasFiniteDescent) (n : ℕ) :
    T.HasAscentAt n ↔ T.HasDescentAt n := by
  rw [← Module.End.ascent_le_natCast_iff, ← Module.End.descent_le_natCast_iff,
    Module.End.ascent_eq_descent ha hd]

/-- If `T` has ascent at `p` and descent at `q`, then the Fitting kernel and range cores are
complementary in `M`. -/
theorem isCompl_fittingCores_of_hasAscentAt_of_hasDescentAt {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q) :
    IsCompl (fittingKernelCore T) (fittingRangeCore T) := by
  have ha' : T.HasAscentAt (max p q) := ha.mono (le_max_left p q)
  have hd' : T.HasDescentAt (max p q) := hd.mono (le_max_right p q)
  rw [fittingKernelCore_eq_ker_pow_of_hasAscentAt ha',
    fittingRangeCore_eq_range_pow_of_hasDescentAt hd']
  exact Module.End.isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha' hd'

/-- **Fitting kernel-range stabilization and direct-sum splitting**: whenever `T : Module.End R M`
over a ring `R` has ascent at `p` and descent at `q`, at stage `n = max p q` both chains stabilize,
`ker (T ^ n)` and `im (T ^ n)` form a complementary direct-sum splitting matching the Fitting
cores, `T` restricts to a nilpotent operator on `ker (T ^ n)`, and `T` restricts to a bijection
on `im (T ^ n)`. -/
theorem hasAscentDescent_fittingDirectSum_split {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q) :
    T.HasAscentAt (max p q) ∧ T.HasDescentAt (max p q) ∧
      IsCompl (LinearMap.ker (T ^ max p q)) (LinearMap.range (T ^ max p q)) ∧
      fittingKernelCore T = LinearMap.ker (T ^ max p q) ∧
      fittingRangeCore T = LinearMap.range (T ^ max p q) ∧
      IsNilpotent (T.restrict (LinearMap.mapsTo_ker_pow T (max p q))) ∧
      Function.Bijective (T.restrict (LinearMap.mapsTo_range_pow T (max p q))) := by
  have ha' : T.HasAscentAt (max p q) := ha.mono (le_max_left p q)
  have hd' : T.HasDescentAt (max p q) := hd.mono (le_max_right p q)
  have hcompl : IsCompl (LinearMap.ker (T ^ max p q)) (LinearMap.range (T ^ max p q)) :=
    Module.End.isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha' hd'
  have hnil : IsNilpotent (T.restrict (LinearMap.mapsTo_ker_pow T (max p q))) :=
    ⟨max p q, LinearMap.pow_restrict_ker_pow_eq_zero T (max p q)⟩
  have hbij : Function.Bijective (T.restrict (LinearMap.mapsTo_range_pow T (max p q))) :=
    LinearMap.bijective_restrict_range_pow_of_stable T (max p q) ha'.symm hd'.symm
  exact ⟨ha', hd', hcompl, fittingKernelCore_eq_ker_pow_of_hasAscentAt ha',
    fittingRangeCore_eq_range_pow_of_hasDescentAt hd', hnil, hbij⟩

/-- Canonical Fitting direct-sum equivalence
$M \simeq_R \mathrm{FitKer}(T) \times \mathrm{FitIm}(T)$ when `T` has ascent at `p` and descent
at `q`. -/
@[expose] noncomputable def fittingDirectSumEquiv {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q) :
    M ≃ₗ[R] fittingKernelCore T × fittingRangeCore T :=
  ((fittingKernelCore T).prodEquivOfIsCompl (fittingRangeCore T)
    (isCompl_fittingCores_of_hasAscentAt_of_hasDescentAt ha hd)).symm

/-- Definitional expansion of `fittingDirectSumEquiv`. -/
theorem fittingDirectSumEquiv_def {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q) :
    fittingDirectSumEquiv ha hd =
      ((fittingKernelCore T).prodEquivOfIsCompl (fittingRangeCore T)
        (isCompl_fittingCores_of_hasAscentAt_of_hasDescentAt ha hd)).symm :=
  rfl

/-- Inverse evaluation formula for `fittingDirectSumEquiv`. -/
@[simp, grind =]
theorem fittingDirectSumEquiv_symm_apply {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q)
    (uv : fittingKernelCore T × fittingRangeCore T) :
    (fittingDirectSumEquiv ha hd).symm uv = (uv.1 : M) + (uv.2 : M) :=
  rfl

/-- Evaluating `fittingDirectSumEquiv` on `u + v` with `u ∈ fittingKernelCore T` and
`v ∈ fittingRangeCore T`. -/
theorem fittingDirectSumEquiv_of_mem {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q) {u v : M}
    (hu : u ∈ fittingKernelCore T) (hv : v ∈ fittingRangeCore T) :
    fittingDirectSumEquiv ha hd (u + v) = (⟨u, hu⟩, ⟨v, hv⟩) :=
  (fittingDirectSumEquiv ha hd).toEquiv.eq_symm_apply.mp rfl

/-- The idempotent projection onto `fittingKernelCore T` along `fittingRangeCore T`. -/
@[expose] noncomputable def fittingKernelProj {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) : Module.End R M :=
  (fittingKernelCore T).projection (fittingRangeCore T) hcompl

/-- Definitional expansion of `fittingKernelProj`. -/
theorem fittingKernelProj_def {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingKernelProj hcompl = (fittingKernelCore T).projection (fittingRangeCore T) hcompl :=
  rfl

/-- The idempotent projection onto `fittingRangeCore T` along `fittingKernelCore T`. -/
@[expose] noncomputable def fittingRangeProj {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) : Module.End R M :=
  (fittingRangeCore T).projection (fittingKernelCore T) hcompl.symm

/-- Definitional expansion of `fittingRangeProj`. -/
theorem fittingRangeProj_def {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingRangeProj hcompl =
      (fittingRangeCore T).projection (fittingKernelCore T) hcompl.symm :=
  rfl

/-- The nilpotent Jordan-Fitting core endomorphism `T * fittingKernelProj hcompl`. -/
@[expose] noncomputable def fittingNilpotentCoreOp {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) : Module.End R M :=
  T * fittingKernelProj hcompl

/-- Definitional expansion of `fittingNilpotentCoreOp`. -/
theorem fittingNilpotentCoreOp_def {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingNilpotentCoreOp hcompl = T * fittingKernelProj hcompl :=
  rfl

/-- The invertible-on-core Jordan-Fitting endomorphism `T * fittingRangeProj hcompl`. -/
@[expose] noncomputable def fittingInvertibleCoreOp {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) : Module.End R M :=
  T * fittingRangeProj hcompl

/-- Definitional expansion of `fittingInvertibleCoreOp`. -/
theorem fittingInvertibleCoreOp_def {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingInvertibleCoreOp hcompl = T * fittingRangeProj hcompl :=
  rfl

/-- Complementary Fitting projections sum to the identity `1`. -/
@[simp, grind =]
theorem fittingKernelProj_add_fittingRangeProj {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingKernelProj hcompl + fittingRangeProj hcompl = 1 :=
  Submodule.projection_add_projection_eq_id hcompl

/-- `fittingRangeProj hcompl` equals `1 - fittingKernelProj hcompl`. -/
theorem fittingRangeProj_eq_one_sub {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingRangeProj hcompl = 1 - fittingKernelProj hcompl :=
  Submodule.projection_eq_id_sub_projection hcompl

/-- `fittingKernelProj hcompl` is idempotent. -/
@[simp, grind =]
theorem fittingKernelProj_mul_self {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingKernelProj hcompl * fittingKernelProj hcompl = fittingKernelProj hcompl :=
  (Submodule.isIdempotentElem_projection hcompl).eq

/-- `fittingRangeProj hcompl` is idempotent. -/
@[simp, grind =]
theorem fittingRangeProj_mul_self {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingRangeProj hcompl * fittingRangeProj hcompl = fittingRangeProj hcompl := by
  rw [fittingRangeProj_eq_one_sub]
  exact (Submodule.isIdempotentElem_projection hcompl).one_sub.eq

/-- The Fitting projections are mutually orthogonal (`P_K * P_R = 0`). -/
@[simp, grind =]
theorem fittingKernelProj_mul_fittingRangeProj {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingKernelProj hcompl * fittingRangeProj hcompl = 0 := by
  rw [fittingRangeProj_eq_one_sub]
  exact (Submodule.isIdempotentElem_projection hcompl).mul_one_sub_self

/-- The Fitting projections are mutually orthogonal (`P_R * P_K = 0`). -/
@[simp, grind =]
theorem fittingRangeProj_mul_fittingKernelProj {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingRangeProj hcompl * fittingKernelProj hcompl = 0 := by
  rw [fittingRangeProj_eq_one_sub]
  exact (Submodule.isIdempotentElem_projection hcompl).one_sub_mul_self

/-- `T` commutes with the Fitting kernel projection `fittingKernelProj hcompl`. -/
theorem commute_fittingKernelProj {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    Commute T (fittingKernelProj hcompl) := by
  ext x
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
  have hsum : (fittingKernelProj hcompl x) + (fittingRangeProj hcompl x) = x :=
    Submodule.projection_add_projection_eq_self hcompl x
  have h1 : T (fittingKernelProj hcompl x) ∈ fittingKernelCore T :=
    mapsTo_fittingKernelCore T (Submodule.projection_apply_mem hcompl x)
  have h2 : T (fittingRangeProj hcompl x) ∈ fittingRangeCore T :=
    mapsTo_fittingRangeCore T (Submodule.projection_apply_mem hcompl.symm x)
  conv_rhs => rw [← hsum, map_add, map_add]
  rw [fittingKernelProj_def] at h1 ⊢
  rw [Submodule.projection_apply_of_mem_left hcompl h1,
    Submodule.projection_apply_of_mem_right hcompl h2, add_zero]

/-- `T` commutes with the Fitting range projection `fittingRangeProj hcompl`. -/
theorem commute_fittingRangeProj {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    Commute T (fittingRangeProj hcompl) := by
  rw [fittingRangeProj_eq_one_sub]
  exact (Commute.one_right T).sub_right (commute_fittingKernelProj hcompl)

/-- Additive Jordan-Fitting core decomposition:
`fittingNilpotentCoreOp hcompl + fittingInvertibleCoreOp hcompl = T`. -/
@[simp, grind =]
theorem fittingNilpotentCoreOp_add_fittingInvertibleCoreOp {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingNilpotentCoreOp hcompl + fittingInvertibleCoreOp hcompl = T := by
  rw [fittingNilpotentCoreOp_def, fittingInvertibleCoreOp_def, ← mul_add,
    fittingKernelProj_add_fittingRangeProj, mul_one]

/-- Orthogonality of the Jordan-Fitting core components (`N_Fit * S_Fit = 0`). -/
@[simp, grind =]
theorem fittingNilpotentCoreOp_mul_fittingInvertibleCoreOp {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingNilpotentCoreOp hcompl * fittingInvertibleCoreOp hcompl = 0 := by
  rw [fittingNilpotentCoreOp_def, fittingInvertibleCoreOp_def, mul_assoc,
    ← mul_assoc (fittingKernelProj hcompl) T, (commute_fittingKernelProj hcompl).symm.eq,
    mul_assoc T (fittingKernelProj hcompl), fittingKernelProj_mul_fittingRangeProj, mul_zero,
    mul_zero]

/-- Orthogonality of the Jordan-Fitting core components (`S_Fit * N_Fit = 0`). -/
@[simp, grind =]
theorem fittingInvertibleCoreOp_mul_fittingNilpotentCoreOp {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    fittingInvertibleCoreOp hcompl * fittingNilpotentCoreOp hcompl = 0 := by
  rw [fittingNilpotentCoreOp_def, fittingInvertibleCoreOp_def, mul_assoc,
    ← mul_assoc (fittingRangeProj hcompl) T, (commute_fittingRangeProj hcompl).symm.eq,
    mul_assoc T (fittingRangeProj hcompl), fittingRangeProj_mul_fittingKernelProj, mul_zero,
    mul_zero]

/-- The nilpotent and invertible Jordan-Fitting core operators commute. -/
theorem commute_fittingNilpotentCoreOp_fittingInvertibleCoreOp {T : Module.End R M}
    (hcompl : IsCompl (fittingKernelCore T) (fittingRangeCore T)) :
    Commute (fittingNilpotentCoreOp hcompl) (fittingInvertibleCoreOp hcompl) :=
  (fittingNilpotentCoreOp_mul_fittingInvertibleCoreOp hcompl).trans
    (fittingInvertibleCoreOp_mul_fittingNilpotentCoreOp hcompl).symm

/-- When `T` has ascent at `p` and descent at `q`,
`(fittingNilpotentCoreOp hcompl) ^ (max p q + 1) = 0`. -/
theorem fittingNilpotentCoreOp_pow_succ_eq_zero {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q) :
    fittingNilpotentCoreOp (isCompl_fittingCores_of_hasAscentAt_of_hasDescentAt ha hd) ^
      (max p q + 1) = 0 := by
  set hcompl := isCompl_fittingCores_of_hasAscentAt_of_hasDescentAt ha hd
  have ha' : T.HasAscentAt (max p q) := ha.mono (le_max_left p q)
  have ha'' : T.HasAscentAt (max p q + 1) := ha'.mono (Nat.le_succ _)
  have hK : fittingKernelCore T = LinearMap.ker (T ^ (max p q + 1)) :=
    fittingKernelCore_eq_ker_pow_of_hasAscentAt ha''
  have hpow_proj : ∀ m : ℕ, fittingKernelProj hcompl ^ (m + 1) = fittingKernelProj hcompl := by
    intro m
    induction m with
    | zero => exact pow_one _
    | succ k ih => rw [pow_succ, ih, fittingKernelProj_mul_self]
  rw [fittingNilpotentCoreOp_def, (commute_fittingKernelProj hcompl).mul_pow, hpow_proj]
  ext x
  rw [_root_.mul_apply_eq_comp, LinearMap.zero_apply]
  have hx : fittingKernelProj hcompl x ∈ fittingKernelCore T :=
    Submodule.projection_apply_mem hcompl x
  rw [hK, LinearMap.mem_ker] at hx
  exact hx

/-- `fittingNilpotentCoreOp` is nilpotent whenever `T` has finite ascent and finite descent. -/
theorem isNilpotent_fittingNilpotentCoreOp {T : Module.End R M} {p q : ℕ}
    (ha : T.HasAscentAt p) (hd : T.HasDescentAt q) :
    IsNilpotent
      (fittingNilpotentCoreOp (isCompl_fittingCores_of_hasAscentAt_of_hasDescentAt ha hd)) :=
  ⟨max p q + 1, fittingNilpotentCoreOp_pow_succ_eq_zero ha hd⟩

/-- On any module that is both Noetherian and Artinian, every endomorphism `T` admits finite
ascent, finite descent, and a Fitting direct-sum splitting of `fittingKernelCore T` and
`fittingRangeCore T`. -/
theorem fittingDirectSum_of_isNoetherian_isArtinian [IsNoetherian R M] [IsArtinian R M]
    (T : Module.End R M) :
    T.HasFiniteAscent ∧ T.HasFiniteDescent ∧
      IsCompl (fittingKernelCore T) (fittingRangeCore T) :=
  ⟨Module.End.hasFiniteAscent_of_isNoetherian T,
    Module.End.hasFiniteDescent_of_isArtinian T,
    LinearMap.isCompl_iSup_ker_pow_iInf_range_pow T⟩

end FittingSplitting

section AscentOneAndSquareZero

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An endomorphism $T$ has ascent at $1$ if and only if it is square-anisotropic:
$\forall x \in M,\; T(T(x)) = 0 \implies T(x) = 0$. -/
theorem hasAscentAt_one_iff_ker_sq_eq_ker (T : Module.End R M) :
    T.HasAscentAt 1 ↔ ∀ x : M, T (T x) = 0 → T x = 0 := by
  rw [Module.End.hasAscentAt_iff, pow_one, show (1 + 1 : ℕ) = 2 by decide, sq]
  constructor
  · intro h x hx
    have hx2 : x ∈ LinearMap.ker (T * T) := LinearMap.mem_ker.mpr hx
    rw [← h, LinearMap.mem_ker] at hx2
    exact hx2
  · intro h
    refine le_antisymm (LinearMap.ker_pow_le_succ T 1) fun x hx ↦ ?_
    rw [LinearMap.mem_ker]
    exact h x (LinearMap.mem_ker.mp hx)

/-- Every ascent-one nilpotent endomorphism vanishes identically. -/
theorem eq_zero_of_hasAscentAt_one_of_isNilpotent {T : Module.End R M}
    (ha : T.HasAscentAt 1) (hnil : IsNilpotent T) : T = 0 := by
  obtain ⟨k, hk⟩ := hnil
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [pow_zero] at hk
    have h1 : (1 : Module.End R M) = 0 := hk
    ext x
    calc
      T x = (1 : Module.End R M) (T x) := rfl
      _ = (0 : Module.End R M) (T x) := by rw [h1]
      _ = 0 := rfl
  · have hker : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ 1) := ha.ker_pow_eq_of_le hkpos
    ext x
    have hx : x ∈ LinearMap.ker (T ^ k) := by
      rw [hk, LinearMap.ker_zero]; exact Submodule.mem_top
    rw [hker, pow_one, LinearMap.mem_ker] at hx
    exact hx

/-- Index-$\le 1$ Fitting splitting: if `T` has ascent at `1` and descent at `1`, then $\ker(T)$
and $\mathrm{im}(T)$ are complementary, `fittingKernelCore T = ker T`, `fittingRangeCore T = im T`,
and `T` restricts to a bijection on `im T`. -/
theorem hasAscentAt_one_hasDescentAt_one_fitting_split {T : Module.End R M}
    (ha : T.HasAscentAt 1) (hd : T.HasDescentAt 1) :
    IsCompl (LinearMap.ker T) (LinearMap.range T) ∧
      fittingKernelCore T = LinearMap.ker T ∧
      fittingRangeCore T = LinearMap.range T ∧
      Function.Bijective (T.restrict (LinearMap.mapsTo_range_pow T 1)) := by
  have h := hasAscentDescent_fittingDirectSum_split ha hd
  rw [max_self] at h
  refine ⟨?_, ?_, ?_, h.2.2.2.2.2.2⟩
  · simpa only [pow_one] using h.2.2.1
  · simpa only [pow_one] using h.2.2.2.1
  · simpa only [pow_one] using h.2.2.2.2.1

/-- Any nonzero square-zero endomorphism has exact ascent `2`. -/
theorem ascent_eq_two_of_sq_eq_zero {f : Module.End R M} (hf2 : f ^ 2 = 0) {v : M}
    (hfv : f v ≠ 0) : f.ascent = 2 := by
  have hf3 : f ^ 3 = 0 := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ', hf2, mul_zero]
  have hasc : f.HasAscentAt 2 := by rw [Module.End.hasAscentAt_iff, hf2, hf3]
  refine (Module.End.ascent_eq_natCast_iff f 2).mpr ⟨hasc, fun m hm heq ↦ ?_⟩
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · have hmem : f v ∈ LinearMap.ker (f ^ 1) := by
      rw [LinearMap.mem_ker, pow_one]
      have h2 := LinearMap.congr_fun hf2 v
      rwa [sq, _root_.mul_apply_eq_comp, LinearMap.zero_apply] at h2
    rw [← heq, pow_zero, Module.End.one_eq_id, LinearMap.mem_ker, LinearMap.id_apply] at hmem
    exact hfv hmem
  · have hmem : v ∈ LinearMap.ker (f ^ 2) := by
      rw [LinearMap.mem_ker, hf2, LinearMap.zero_apply]
    rw [← heq, pow_one, LinearMap.mem_ker] at hmem
    exact hfv hmem

/-- Any nonzero square-zero endomorphism has exact descent `2`. -/
theorem descent_eq_two_of_sq_eq_zero {f : Module.End R M} (hf2 : f ^ 2 = 0) {v : M}
    (hfv : f v ≠ 0) : f.descent = 2 := by
  have hf3 : f ^ 3 = 0 := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ', hf2, mul_zero]
  have hdsc : f.HasDescentAt 2 := by rw [Module.End.hasDescentAt_iff, hf2, hf3]
  refine (Module.End.descent_eq_natCast_iff f 2).mpr ⟨hdsc, fun m hm heq ↦ ?_⟩
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · have hmem : v ∈ LinearMap.range (f ^ 1) := by
      rw [← heq, pow_zero, Module.End.one_eq_id, LinearMap.range_id]; exact Submodule.mem_top
    obtain ⟨w, hw⟩ := hmem
    rw [pow_one] at hw
    have h2 : (f ^ 2) w = f v := by rw [sq, _root_.mul_apply_eq_comp, hw]
    rw [hf2, LinearMap.zero_apply] at h2
    exact hfv h2.symm
  · have hmem : f v ∈ LinearMap.range (f ^ 2) := by rw [← heq, pow_one]; exact ⟨v, rfl⟩
    rw [hf2, LinearMap.range_zero, Submodule.mem_bot] at hmem
    exact hfv hmem

end AscentOneAndSquareZero

end PaperLib.Algebra.Module

end
