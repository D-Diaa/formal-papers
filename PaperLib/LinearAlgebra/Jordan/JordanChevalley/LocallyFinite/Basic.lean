module

public import PaperLib.LinearAlgebra.End.LocallyFiniteCriteria
public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Functoriality

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Invariants
import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Semisimple.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Locally Finite Additive Jordan–Chevalley Decomposition: Existence, Uniqueness, and Functoriality

For a locally finite linear endomorphism $f \in \mathrm{End}_K(V)$ of an arbitrary (possibly
infinite-dimensional) vector space $V$ over a perfect field $K$, restricting $f$ to its
finite-dimensional Krylov orbit submodules $K_f(x)$ yields compatible finite-dimensional
Jordan–Chevalley decompositions whose pointwise limits define canonical global endomorphisms
$f_{\mathrm{nil}}$ (locally nilpotent) and $f_{\mathrm{ss}}$ (semisimple) satisfying
$f = f_{\mathrm{nil}} + f_{\mathrm{ss}}$ and $f_{\mathrm{nil}} \circ f_{\mathrm{ss}} =
f_{\mathrm{ss}} \circ f_{\mathrm{nil}}$.

Over any field $K$, semisimple endomorphisms are automatically locally finite
(`PaperLib.Module.End.IsSemisimple.isLocallyFinite`), and conversely a locally finite, finitely
semisimple endomorphism over a commutative ring is globally semisimple
(`PaperLib.Module.End.IsSemisimple.of_isLocallyFinite_of_isFinitelySemisimple`). Consequently, over
a perfect field $K$, commuting sums, differences, and products of arbitrary (possibly
infinite-dimensional) semisimple endomorphisms remain semisimple, and the locally finite additive
Jordan–Chevalley decomposition is unique, functorial under intertwiners, compatible with commuting
operators and base change, and agrees with `PaperLib.Module.End.nilpotentPart` and
`PaperLib.Module.End.semisimplePart` in finite dimension.

## Main declarations

* `PaperLib.Module.End.IsLocallyFiniteAdditiveJordanDecomposition`,
  `PaperLib.Module.End.isLocallyFiniteAdditiveJordanDecomposition_def`: predicate asserting
  `IsLocallyNilpotent n ∧ s.IsSemisimple ∧ Commute n s ∧ f = n + s`.
* `PaperLib.Module.End.IsSemisimple.of_isLocallyFinite_of_isFinitelySemisimple`,
  `PaperLib.Module.End.IsSemisimple.isLocallyFinite`,
  `PaperLib.Module.End.isSemisimple_iff_isLocallyFinite_and_isFinitelySemisimple`,
  `PaperLib.Module.End.IsSemisimple.add_of_commute_infinite`,
  `PaperLib.Module.End.IsSemisimple.sub_of_commute_infinite`,
  `PaperLib.Module.End.IsSemisimple.mul_of_commute_infinite`: equivalence between global
  semisimplicity and local finiteness plus finite semisimplicity over fields, and commuting closure
  without finite dimensionality over perfect fields.
* `PaperLib.LinearEquiv.isLocallyFiniteAdditiveJordanDecomposition_conj_iff`: conjugation
  invariance under linear equivalences.
* `PaperLib.Module.End.lfNilpotentPart`, `PaperLib.Module.End.lfSemisimplePart`,
  `PaperLib.Module.End.lfNilpotentPart_apply_of_mem_invtSubmodule`,
  `PaperLib.Module.End.lfSemisimplePart_apply_of_mem_invtSubmodule`: canonical locally finite
  additive Jordan–Chevalley parts over a perfect field, agreeing on every finite-dimensional
  invariant subspace with the finite-dimensional Jordan–Chevalley parts.
* `PaperLib.Module.End.isLocallyFiniteAdditiveJordanDecomposition_lf`,
  `PaperLib.Module.End.exists_isLocallyFiniteAdditiveJordanDecomposition`,
  `PaperLib.Module.End.isLocallyFiniteAdditiveJordanDecomposition_unique`,
  `PaperLib.Module.End.eq_lfJordanDecomposition_iff`: existence and uniqueness of the locally
  finite additive Jordan–Chevalley decomposition over a perfect field.
* `PaperLib.Module.End.comp_lfNilpotentPart_eq_of_comp_eq`,
  `PaperLib.Module.End.comp_lfSemisimplePart_eq_of_comp_eq`,
  `PaperLib.Module.End.commute_lfNilpotentPart_of_commute`,
  `PaperLib.Module.End.commute_lfSemisimplePart_of_commute`,
  `PaperLib.Module.End.lfNilpotentPart_one_sub`,
  `PaperLib.Module.End.lfSemisimplePart_one_sub`,
  `PaperLib.Module.End.lfNilpotentPart_add_of_commute`,
  `PaperLib.Module.End.lfSemisimplePart_add_of_commute`,
  `PaperLib.Module.End.lfNilpotentPart_baseChange`,
  `PaperLib.Module.End.lfSemisimplePart_baseChange`: intertwiner naturality, double-centralizer
  invariance, commuting operations, and scalar extension.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer,
  New York (1991), doi:10.1007/978-1-4612-0941-6.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Modern Birkhäuser Classics, Birkhäuser
  Boston (1998), doi:10.1007/978-0-8176-4840-4.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer-Verlag,
  New York (1975), doi:10.1007/978-1-4684-9443-3.
* P. Tauvel and R. W. T. Yu, *Lie Algebras and Algebraic Groups*, Springer Monographs in
  Mathematics, Springer, Berlin (2005), doi:10.1007/b139060.
-/

public section

namespace PaperLib

open _root_.Module _root_.Polynomial
open scoped TensorProduct

namespace Module.End

open _root_.Module.End

/-! ### 1. Locally finite Jordan–Chevalley predicate and semisimple local finiteness -/

section CommRingPredicate

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An ordered pair `(n, s)` of `R`-linear endomorphisms of `M` is a *locally finite additive
Jordan–Chevalley decomposition* of `f` if `n` is locally nilpotent, `s` is semisimple, `n` and `s`
commute, and `f = n + s`. -/
@[expose]
def IsLocallyFiniteAdditiveJordanDecomposition (f n s : End R M) : Prop :=
  n.IsLocallyNilpotent ∧ s.IsSemisimple ∧ Commute n s ∧ f = n + s

/-- Unfolding characterization of
`PaperLib.Module.End.IsLocallyFiniteAdditiveJordanDecomposition`. -/
theorem isLocallyFiniteAdditiveJordanDecomposition_def (f n s : End R M) :
    IsLocallyFiniteAdditiveJordanDecomposition f n s ↔
      n.IsLocallyNilpotent ∧ s.IsSemisimple ∧ Commute n s ∧ f = n + s :=
  Iff.rfl

/-- The first component `n` of a locally finite additive Jordan–Chevalley decomposition is locally
nilpotent. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.isLocallyNilpotent
    {f n s : End R M} (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    n.IsLocallyNilpotent :=
  h.1

/-- The second component `s` of a locally finite additive Jordan–Chevalley decomposition is
semisimple. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.isSemisimple
    {f n s : End R M} (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    s.IsSemisimple :=
  h.2.1

/-- The locally nilpotent and semisimple components commute. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.commute
    {f n s : End R M} (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    Commute n s :=
  h.2.2.1

/-- An endomorphism equals the sum `n + s` of its locally finite Jordan–Chevalley components. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.eq_add
    {f n s : End R M} (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    f = n + s :=
  h.2.2.2

/-- An endomorphism commutes with the nilpotent part of its locally finite Jordan–Chevalley
decomposition. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.commute_left
    {f n s : End R M} (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    Commute f n :=
  h.eq_add ▸ (Commute.refl n).add_left h.commute.symm

/-- An endomorphism commutes with the semisimple part of its locally finite Jordan–Chevalley
decomposition. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.commute_right
    {f n s : End R M} (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    Commute f s :=
  h.eq_add ▸ h.commute.add_left (Commute.refl s)

/-- Every finite-dimensional additive Jordan–Chevalley decomposition is a locally finite additive
Jordan–Chevalley decomposition. -/
theorem IsAdditiveJordanDecomposition.isLocallyFiniteAdditiveJordanDecomposition
    {f n s : End R M} (h : IsAdditiveJordanDecomposition f n s) :
    IsLocallyFiniteAdditiveJordanDecomposition f n s :=
  ⟨h.isNilpotent.isLocallyNilpotent, h.isSemisimple, h.commute, h.eq_add⟩

/-- Every semisimple endomorphism `s` admits `(0, s)` as a locally finite additive
Jordan–Chevalley decomposition. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.of_isSemisimple {s : End R M}
    (hs : s.IsSemisimple) : IsLocallyFiniteAdditiveJordanDecomposition s 0 s :=
  ⟨isLocallyNilpotent_zero, hs, Commute.zero_left s, (zero_add s).symm⟩

/-- On a semisimple module, every locally nilpotent endomorphism `n` admits `(n, 0)` as a locally
finite additive Jordan–Chevalley decomposition. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.of_isLocallyNilpotent [IsSemisimpleModule R M]
    {n : End R M} (hn : n.IsLocallyNilpotent) :
    IsLocallyFiniteAdditiveJordanDecomposition n n 0 :=
  ⟨hn, isSemisimple_zero, Commute.zero_right n, (add_zero n).symm⟩

/-- Locally finite additive Jordan–Chevalley decompositions are closed under simultaneous negation.
-/
@[simp, grind =]
theorem isLocallyFiniteAdditiveJordanDecomposition_neg_iff {f n s : End R M} :
    IsLocallyFiniteAdditiveJordanDecomposition (-f) (-n) (-s) ↔
      IsLocallyFiniteAdditiveJordanDecomposition f n s := by
  simp only [isLocallyFiniteAdditiveJordanDecomposition_def, isLocallyNilpotent_neg_iff,
    isSemisimple_neg, Commute.neg_left_iff, Commute.neg_right_iff, ← neg_add, neg_inj]

/-- Shifting by `μ • 1` preserves locally finite additive Jordan–Chevalley decompositions. -/
@[simp, grind =]
theorem isLocallyFiniteAdditiveJordanDecomposition_sub_algebraMap_iff
    {f n s : End R M} (μ : R) :
    IsLocallyFiniteAdditiveJordanDecomposition (f - algebraMap R (End R M) μ) n
        (s - algebraMap R (End R M) μ) ↔
      IsLocallyFiniteAdditiveJordanDecomposition f n s := by
  simp only [isLocallyFiniteAdditiveJordanDecomposition_def, isSemisimple_sub_algebraMap_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcomm : Commute n (algebraMap R (End R M) μ) := Algebra.commute_algebraMap_right μ n
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨by simpa [hcomm.eq] using hc.add_right (Algebra.commute_algebraMap_right μ n), ?_⟩
    exact sub_left_inj.mp (by rw [h, add_sub_assoc])
  · rintro ⟨hc, h⟩
    refine ⟨hc.sub_right hcomm, ?_⟩
    rw [h, add_sub_assoc]

/-- Componentwise product of locally finite additive Jordan–Chevalley decompositions. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.prodMap
    {N : Type*} [AddCommGroup N] [Module R N]
    {f₁ n₁ s₁ : End R M} {f₂ n₂ s₂ : End R N}
    (h₁ : IsLocallyFiniteAdditiveJordanDecomposition f₁ n₁ s₁)
    (h₂ : IsLocallyFiniteAdditiveJordanDecomposition f₂ n₂ s₂) :
    IsLocallyFiniteAdditiveJordanDecomposition (f₁.prodMap f₂) (n₁.prodMap n₂) (s₁.prodMap s₂) :=
  ⟨h₁.isLocallyNilpotent.prodMap h₂.isLocallyNilpotent,
    isSemisimple_prodMap_iff.mpr ⟨h₁.isSemisimple, h₂.isSemisimple⟩,
    by rw [Commute, SemiconjBy, _root_.LinearMap.prodMap_mul, _root_.LinearMap.prodMap_mul,
      h₁.commute.eq, h₂.commute.eq],
    by rw [h₁.eq_add, h₂.eq_add, _root_.LinearMap.prodMap_add]⟩

/-- Over any commutative ring, a locally finite and finitely semisimple endomorphism is globally
semisimple. -/
theorem IsSemisimple.of_isLocallyFinite_of_isFinitelySemisimple {s : End R M}
    (hlf : s.IsLocallyFinite) (hfss : s.IsFinitelySemisimple) : s.IsSemisimple := by
  rw [IsSemisimple]
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun x : M ↦ AEval.mapSubmodule R M s
      ⟨(isLocallyFinite_iff.mp hlf x).choose,
        (mem_invtSubmodule (f := s) (p := (isLocallyFinite_iff.mp hlf x).choose)).mpr
          (isLocallyFinite_iff.mp hlf x).choose_spec.2.2⟩) ?_ ?_
  · intro x
    let U := (isLocallyFinite_iff.mp hlf x).choose
    have hUFG := (isLocallyFinite_iff.mp hlf x).choose_spec.1
    have hUinv : U ∈ s.invtSubmodule :=
      (mem_invtSubmodule (f := s) (p := U)).mpr (isLocallyFinite_iff.mp hlf x).choose_spec.2.2
    have hfin : _root_.Module.Finite R U := _root_.Module.Finite.iff_fg.mpr hUFG
    have hss_p : IsSemisimple (s.restrict hUinv) := hfss U hUinv hfin
    have : IsSemisimpleModule R[X] (AEval' (s.restrict hUinv)) := hss_p
    exact (AEval.restrict_equiv_mapSubmodule s U hUinv).isSemisimpleModule_iff.mp this
  · rw [Submodule.eq_top_iff']
    intro v
    refine Submodule.mem_iSup_of_mem ((AEval'.of s).symm v) ?_
    rw [AEval.mem_mapSubmodule_apply]
    exact (isLocallyFinite_iff.mp hlf _).choose_spec.2.1

end CommRingPredicate

end Module.End

section Equivalence

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Conjugation by a linear equivalence preserves locally finite additive Jordan–Chevalley
decompositions. -/
@[simp, grind =]
theorem LinearEquiv.isLocallyFiniteAdditiveJordanDecomposition_conj_iff
    (e : M ≃ₗ[R] N) {f n s : End R M} :
    Module.End.IsLocallyFiniteAdditiveJordanDecomposition (e.conj f) (e.conj n) (e.conj s) ↔
      Module.End.IsLocallyFiniteAdditiveJordanDecomposition f n s := by
  simp only [Module.End.isLocallyFiniteAdditiveJordanDecomposition_def,
    _root_.LinearEquiv.isLocallyNilpotent_conj_iff]
  have hs : (e.conj s).IsSemisimple ↔ s.IsSemisimple :=
    (e.isSemisimple_iff s (e.conj s) (by ext x; simp)).symm
  have hc : Commute (e.conj n) (e.conj s) ↔ Commute n s := by
    constructor
    · intro h
      ext x
      have h1 := congrArg e.symm (_root_.LinearMap.congr_fun h.eq (e x))
      simpa [_root_.mul_apply_eq_comp, _root_.LinearEquiv.conj_apply] using h1
    · intro h
      ext y
      have h1 := congrArg e (_root_.LinearMap.congr_fun h.eq (e.symm y))
      simpa [_root_.mul_apply_eq_comp, _root_.LinearEquiv.conj_apply] using h1
  have heq : e.conj f = e.conj n + e.conj s ↔ f = n + s := by
    rw [← map_add]
    exact e.conj.injective.eq_iff
  rw [hs, hc, heq]

end Equivalence

namespace Module.End

open _root_.Module.End

section FieldSemisimple

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, every semisimple endomorphism is locally finite: every element of a
semisimple $K[X]$-module lies in a finite sum of cyclic simple submodules $K[X]/(p)$ with
$p \neq 0$. -/
theorem IsSemisimple.isLocallyFinite {s : End K V} (hs : s.IsSemisimple) :
    s.IsLocallyFinite := by
  rw [isLocallyFinite_iff_exists_ne_zero_aeval_apply_eq_zero]
  have : IsSemisimpleModule K[X] (AEval' s) := hs
  have hsmul : ∀ (p : K[X]) (w : AEval' s),
      (AEval'.of s).symm (p • w) = aeval s p ((AEval'.of s).symm w) := fun p w ↦
    (_root_.LinearEquiv.symm_apply_eq (AEval'.of s)).mpr
      (AEval.of_aeval_smul s p ((AEval'.of s).symm w)).symm
  have hsimple : ∀ (S : Submodule K[X] (AEval' s)), IsSimpleModule K[X] S →
      ∀ w ∈ S, ∃ p : K[X], p ≠ 0 ∧ aeval s p ((AEval'.of s).symm w) = 0 := by
    intro S hS w hw
    by_cases hw0 : (AEval'.of s).symm w = 0
    · exact ⟨1, one_ne_zero, by rw [hw0, map_zero]⟩
    · have hwS : (⟨w, hw⟩ : S) ≠ 0 :=
        fun h ↦ hw0 (congrArg (fun z : S ↦ (AEval'.of s).symm z.1) h)
      let φ : K[X] →ₗ[K[X]] S := _root_.LinearMap.toSpanSingleton K[X] S ⟨w, hw⟩
      have hsurj : Function.Surjective φ := by
        have hrange : _root_.LinearMap.range φ = ⊤ :=
          (hS.eq_bot_or_eq_top (_root_.LinearMap.range φ)).resolve_left fun hbot ↦ hwS <| by
            have hmem : (⟨w, hw⟩ : S) ∈ _root_.LinearMap.range φ := ⟨1, by simp [φ]⟩
            rwa [hbot, Submodule.mem_bot] at hmem
        exact _root_.LinearMap.range_eq_top.mp hrange
      have hne_bot : _root_.LinearMap.ker φ ≠ ⊥ := by
        intro hbot
        let e : K[X] ≃ₗ[K[X]] S :=
          _root_.LinearEquiv.ofBijective φ ⟨_root_.LinearMap.ker_eq_bot.mp hbot, hsurj⟩
        have hsimpR : IsSimpleModule K[X] K[X] := IsSimpleModule.congr e
        have hX_ne_bot : Ideal.span ({X} : Set K[X]) ≠ ⊥ := by
          rw [Submodule.ne_bot_iff]
          exact ⟨X, Ideal.subset_span rfl, X_ne_zero⟩
        have hX_eq_top : Ideal.span ({X} : Set K[X]) = ⊤ :=
          (hsimpR.eq_bot_or_eq_top (Ideal.span ({X} : Set K[X]))).resolve_left hX_ne_bot
        rw [Ideal.span_singleton_eq_top] at hX_eq_top
        exact Polynomial.not_isUnit_X hX_eq_top
      obtain ⟨p, hpker, hp0⟩ := Submodule.ne_bot_iff (_root_.LinearMap.ker φ) |>.mp hne_bot
      refine ⟨p, hp0, ?_⟩
      have hval :=
        congrArg (fun z : S ↦ (AEval'.of s).symm z.1) (_root_.LinearMap.mem_ker.mp hpker)
      simpa [φ, hsmul] using hval
  have hsup : ⨆ S : {m : Submodule K[X] (AEval' s) // IsSimpleModule K[X] m}, S.1 = ⊤ := by
    have hsSup := IsSemisimpleModule.sSup_simples_eq_top K[X] (AEval' s)
    rw [← hsSup, sSup_eq_iSup']
    rfl
  intro v
  let T : Submodule K[X] (AEval' s) :=
    { carrier := {x : AEval' s | ∃ p : K[X], p ≠ 0 ∧ aeval s p ((AEval'.of s).symm x) = 0}
      add_mem' := by
        rintro a b ⟨p, hp0, hpa⟩ ⟨q, hq0, hqb⟩
        refine ⟨p * q, mul_ne_zero hp0 hq0, ?_⟩
        rw [map_add (AEval'.of s).symm, map_add, map_mul]
        have h1 : (aeval s p * aeval s q) ((AEval'.of s).symm a) = 0 := by
          rw [← map_mul, mul_comm p q, map_mul, _root_.mul_apply_eq_comp, hpa, map_zero]
        have h2 : (aeval s p * aeval s q) ((AEval'.of s).symm b) = 0 := by
          rw [_root_.mul_apply_eq_comp, hqb, map_zero]
        rw [h1, h2, add_zero]
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      smul_mem' := by
        rintro r a ⟨p, hp0, hpa⟩
        refine ⟨p, hp0, ?_⟩
        rw [hsmul, ← _root_.mul_apply_eq_comp, ← map_mul, mul_comm, map_mul,
          _root_.mul_apply_eq_comp, hpa, map_zero] }
  have hle :
      (⨆ S : {m : Submodule K[X] (AEval' s) // IsSimpleModule K[X] m}, S.1) ≤ T := by
    refine iSup_le fun S x hx ↦ ?_
    exact hsimple S.1 S.2 x hx
  obtain ⟨p, hp0, hpv⟩ := hle (hsup ▸ Submodule.mem_top : AEval'.of s v ∈ _)
  exact ⟨p, hp0, by simpa using hpv⟩

/-- Over a field $K$, global semisimplicity is equivalent to local finiteness together with finite
semisimplicity. -/
theorem isSemisimple_iff_isLocallyFinite_and_isFinitelySemisimple {s : End K V} :
    s.IsSemisimple ↔ s.IsLocallyFinite ∧ s.IsFinitelySemisimple :=
  ⟨fun hs ↦ ⟨IsSemisimple.isLocallyFinite hs, hs.isFinitelySemisimple⟩,
   fun ⟨hlf, hfss⟩ ↦ IsSemisimple.of_isLocallyFinite_of_isFinitelySemisimple hlf hfss⟩

/-- Over a field $K$, if `(n, s)` is a locally finite additive Jordan–Chevalley decomposition
of `f`, then `f` is locally finite. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.isLocallyFinite {f n s : End K V}
    (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) : f.IsLocallyFinite := by
  rw [h.eq_add]
  exact h.isLocallyNilpotent.isLocallyFinite.add
    (IsSemisimple.isLocallyFinite h.isSemisimple) h.commute

/-- Over a field $K$ in finite dimension, locally finite additive Jordan–Chevalley decompositions
coincide with finite-dimensional additive Jordan–Chevalley decompositions. -/
theorem isLocallyFiniteAdditiveJordanDecomposition_iff_isAdditiveJordanDecomposition
    [FiniteDimensional K V] {f n s : End K V} :
    IsLocallyFiniteAdditiveJordanDecomposition f n s ↔
      IsAdditiveJordanDecomposition f n s := by
  simp only [isLocallyFiniteAdditiveJordanDecomposition_def, isAdditiveJordanDecomposition_def,
    isLocallyNilpotent_iff_isNilpotent]

end FieldSemisimple

section PerfectCommutingSemisimple

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]

omit [PerfectField K] in
private lemma isSemisimple_of_commute_finite_cover {s₁ s₂ f : End K V}
    (hs₁ : s₁.IsSemisimple) (hs₂ : s₂.IsSemisimple) (hcomm : Commute s₁ s₂)
    (hinv : ∀ (W : Submodule K V), W ∈ s₁.invtSubmodule → W ∈ s₂.invtSubmodule →
      _root_.Module.Finite K W →
      ∃ (hWf : W ∈ f.invtSubmodule), IsSemisimple (f.restrict hWf : End K W)) :
    f.IsSemisimple := by
  classical
  let witness : V → Submodule K V := fun v ↦
    (exists_finite_invtSubmodule_mem_pair (IsSemisimple.isLocallyFinite hs₁)
      (IsSemisimple.isLocallyFinite hs₂) hcomm v).choose
  have hw_spec (v : V) :=
    (exists_finite_invtSubmodule_mem_pair (IsSemisimple.isLocallyFinite hs₁)
      (IsSemisimple.isLocallyFinite hs₂) hcomm v).choose_spec
  have hwf (v : V) : witness v ∈ f.invtSubmodule :=
    (hinv (witness v) (hw_spec v).2.1 (hw_spec v).2.2.1 (hw_spec v).2.2.2).choose
  rw [IsSemisimple]
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun v : V ↦ AEval.mapSubmodule K V f ⟨witness v, hwf v⟩) ?_ ?_
  · intro v
    have hss : IsSemisimple (f.restrict (hwf v) : End K (witness v)) :=
      (hinv (witness v) (hw_spec v).2.1 (hw_spec v).2.2.1 (hw_spec v).2.2.2).choose_spec
    have : IsSemisimpleModule K[X] (AEval' (f.restrict (hwf v) : End K (witness v))) := hss
    exact (AEval.restrict_equiv_mapSubmodule f (witness v) (hwf v)).isSemisimpleModule_iff.mp this
  · rw [Submodule.eq_top_iff']
    intro z
    refine Submodule.mem_iSup_of_mem ((AEval'.of f).symm z) ?_
    rw [AEval.mem_mapSubmodule_apply]
    exact (hw_spec ((AEval'.of f).symm z)).1

/-- Over a perfect field $K$, the sum of two commuting semisimple endomorphisms of any (possibly
infinite-dimensional) vector space is semisimple. -/
theorem IsSemisimple.add_of_commute_infinite {s₁ s₂ : End K V} (hs₁ : s₁.IsSemisimple)
    (hs₂ : s₂.IsSemisimple) (hcomm : Commute s₁ s₂) : (s₁ + s₂).IsSemisimple :=
  isSemisimple_of_commute_finite_cover hs₁ hs₂ hcomm fun W hW₁ hW₂ _ ↦
    ⟨invtSubmodule_inf_invtSubmodule_le_invtSubmodule_add s₁ s₂ ⟨hW₁, hW₂⟩, by
      have hcommW : Commute (s₁.restrict hW₁ : End K W) (s₂.restrict hW₂ : End K W) := by
        refine _root_.LinearMap.ext fun ⟨u, _⟩ ↦ Subtype.ext ?_
        have hu := _root_.LinearMap.congr_fun hcomm.eq u
        simp only [_root_.mul_apply_eq_comp] at hu
        exact hu
      have hrest : ((s₁ + s₂).restrict
          (invtSubmodule_inf_invtSubmodule_le_invtSubmodule_add s₁ s₂ ⟨hW₁, hW₂⟩) : End K W) =
          (s₁.restrict hW₁ : End K W) + (s₂.restrict hW₂ : End K W) := by
        ext ⟨u, _⟩; rfl
      rw [hrest]
      exact (hs₁.restrict hW₁).add_of_commute hcommW (hs₂.restrict hW₂)⟩

/-- Over a perfect field $K$, the difference of two commuting semisimple endomorphisms of any
(possibly infinite-dimensional) vector space is semisimple. -/
theorem IsSemisimple.sub_of_commute_infinite {s₁ s₂ : End K V} (hs₁ : s₁.IsSemisimple)
    (hs₂ : s₂.IsSemisimple) (hcomm : Commute s₁ s₂) : (s₁ - s₂).IsSemisimple := by
  rw [sub_eq_add_neg]
  exact IsSemisimple.add_of_commute_infinite hs₁ (isSemisimple_neg.mpr hs₂) hcomm.neg_right

/-- Over a perfect field $K$, the product of two commuting semisimple endomorphisms of any
(possibly infinite-dimensional) vector space is semisimple. -/
theorem IsSemisimple.mul_of_commute_infinite {s₁ s₂ : End K V} (hs₁ : s₁.IsSemisimple)
    (hs₂ : s₂.IsSemisimple) (hcomm : Commute s₁ s₂) : (s₁ * s₂).IsSemisimple :=
  isSemisimple_of_commute_finite_cover hs₁ hs₂ hcomm fun W hW₁ hW₂ _ ↦
    ⟨fun x hx ↦ hW₁ (hW₂ hx), by
      have hcommW : Commute (s₁.restrict hW₁ : End K W) (s₂.restrict hW₂ : End K W) := by
        refine _root_.LinearMap.ext fun ⟨u, _⟩ ↦ Subtype.ext ?_
        have hu := _root_.LinearMap.congr_fun hcomm.eq u
        simp only [_root_.mul_apply_eq_comp] at hu
        exact hu
      have hrest : ((s₁ * s₂).restrict (fun x hx ↦ hW₁ (hW₂ hx)) : End K W) =
          (s₁.restrict hW₁ : End K W) * (s₂.restrict hW₂ : End K W) := by
        ext ⟨u, _⟩; rfl
      rw [hrest]
      exact (hs₁.restrict hW₁).mul_of_commute hcommW (hs₂.restrict hW₂)⟩

end PerfectCommutingSemisimple

/-! ### 2. Canonical locally finite parts over a perfect field -/

section FieldHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma restrict_comp_inclusion {f : End K V} {W₁ W₂ : Submodule K V}
    (hW₁ : W₁ ∈ f.invtSubmodule) (hW₂ : W₂ ∈ f.invtSubmodule) (hle : W₁ ≤ W₂) :
    Submodule.inclusion hle ∘ₗ (f.restrict hW₁ : End K W₁) =
      (f.restrict hW₂ : End K W₂) ∘ₗ Submodule.inclusion hle :=
  rfl

end FieldHelpers

section PerfectFieldDefs

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]

private lemma semisimplePart_restrict_eq_of_le {f : End K V} {W₁ W₂ : Submodule K V}
    (hW₁ : W₁ ∈ f.invtSubmodule) (hW₂ : W₂ ∈ f.invtSubmodule)
    [FiniteDimensional K W₁] [FiniteDimensional K W₂] (hle : W₁ ≤ W₂) (x : W₁) :
    (semisimplePart (f.restrict hW₁ : End K W₁) x : V) =
      (semisimplePart (f.restrict hW₂ : End K W₂) (Submodule.inclusion hle x) : V) := by
  have hinter := comp_semisimplePart_eq_of_comp_eq (restrict_comp_inclusion hW₁ hW₂ hle)
  exact congrArg Subtype.val (_root_.LinearMap.congr_fun hinter x)

private lemma nilpotentPart_restrict_eq_of_le {f : End K V} {W₁ W₂ : Submodule K V}
    (hW₁ : W₁ ∈ f.invtSubmodule) (hW₂ : W₂ ∈ f.invtSubmodule)
    [FiniteDimensional K W₁] [FiniteDimensional K W₂] (hle : W₁ ≤ W₂) (x : W₁) :
    (nilpotentPart (f.restrict hW₁ : End K W₁) x : V) =
      (nilpotentPart (f.restrict hW₂ : End K W₂) (Submodule.inclusion hle x) : V) := by
  have hinter := comp_nilpotentPart_eq_of_comp_eq (restrict_comp_inclusion hW₁ hW₂ hle)
  exact congrArg Subtype.val (_root_.LinearMap.congr_fun hinter x)

private noncomputable def lfSemisimpleFun (f : End K V) (hf : f.IsLocallyFinite) (x : V) : V :=
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  (semisimplePart (f.restrict (f.krylovSubmodule_mem_invtSubmodule x) :
    End K (f.krylovSubmodule x)) ⟨x, f.mem_krylovSubmodule_self x⟩ : V)

private noncomputable def lfNilpotentFun (f : End K V) (hf : f.IsLocallyFinite) (x : V) : V :=
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  (nilpotentPart (f.restrict (f.krylovSubmodule_mem_invtSubmodule x) :
    End K (f.krylovSubmodule x)) ⟨x, f.mem_krylovSubmodule_self x⟩ : V)

private lemma lfSemisimpleFun_eq_of_mem_invtSubmodule (f : End K V) (hf : f.IsLocallyFinite)
    {W : Submodule K V} (hW : W ∈ f.invtSubmodule) [FiniteDimensional K W]
    {x : V} (hx : x ∈ W) :
    lfSemisimpleFun f hf x =
      (semisimplePart (f.restrict hW : End K W) ⟨x, hx⟩ : V) := by
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have hle : f.krylovSubmodule x ≤ W := (f.krylovSubmodule_le_iff_mem hW).mpr hx
  exact semisimplePart_restrict_eq_of_le (f.krylovSubmodule_mem_invtSubmodule x) hW hle
    ⟨x, f.mem_krylovSubmodule_self x⟩

private lemma lfNilpotentFun_eq_of_mem_invtSubmodule (f : End K V) (hf : f.IsLocallyFinite)
    {W : Submodule K V} (hW : W ∈ f.invtSubmodule) [FiniteDimensional K W]
    {x : V} (hx : x ∈ W) :
    lfNilpotentFun f hf x =
      (nilpotentPart (f.restrict hW : End K W) ⟨x, hx⟩ : V) := by
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have hle : f.krylovSubmodule x ≤ W := (f.krylovSubmodule_le_iff_mem hW).mpr hx
  exact nilpotentPart_restrict_eq_of_le (f.krylovSubmodule_mem_invtSubmodule x) hW hle
    ⟨x, f.mem_krylovSubmodule_self x⟩

omit [PerfectField K] in
private lemma linearMap_mk_of_restrict
    (part : ∀ (W : Submodule K V) [FiniteDimensional K W], End K W → End K W)
    (funFn : ∀ (f : End K V), f.IsLocallyFinite → V → V)
    (hagree : ∀ (f : End K V) (hf : f.IsLocallyFinite) (W : Submodule K V)
      (hW : W ∈ f.invtSubmodule) [FiniteDimensional K W] {x : V} (hx : x ∈ W),
      funFn f hf x = (part W (f.restrict hW : End K W) ⟨x, hx⟩ : V))
    (f : End K V) (hf : f.IsLocallyFinite) :
    (∀ x y : V, funFn f hf (x + y) = funFn f hf x + funFn f hf y) ∧
      (∀ (c : K) (x : V), funFn f hf (c • x) = c • funFn f hf x) := by
  refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
  · let W := f.krylovSubmodule x ⊔ f.krylovSubmodule y
    have hWf : W ∈ f.invtSubmodule :=
      f.invtSubmodule.sup_mem (f.krylovSubmodule_mem_invtSubmodule x)
        (f.krylovSubmodule_mem_invtSubmodule y)
    have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
    have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf y
    have : FiniteDimensional K W := Submodule.finite_sup _ _
    have hxW : x ∈ W := Submodule.mem_sup_left (f.mem_krylovSubmodule_self x)
    have hyW : y ∈ W := Submodule.mem_sup_right (f.mem_krylovSubmodule_self y)
    have hxyW : x + y ∈ W := W.add_mem hxW hyW
    rw [hagree f hf W hWf hxyW, hagree f hf W hWf hxW, hagree f hf W hWf hyW,
      show (⟨x + y, hxyW⟩ : W) = ⟨x, hxW⟩ + ⟨y, hyW⟩ from rfl, map_add, Submodule.coe_add]
  · have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
    let W := f.krylovSubmodule x
    have hWf : W ∈ f.invtSubmodule := f.krylovSubmodule_mem_invtSubmodule x
    have hxW : x ∈ W := f.mem_krylovSubmodule_self x
    have hcxW : c • x ∈ W := W.smul_mem c hxW
    rw [hagree f hf W hWf hcxW, hagree f hf W hWf hxW,
      show (⟨c • x, hcxW⟩ : W) = c • ⟨x, hxW⟩ from rfl, map_smul, Submodule.coe_smul]

/-- **Canonical locally finite semisimple part** of a locally finite endomorphism `f : End K V` over
a perfect field `K`, defined pointwise on the finite-dimensional Krylov orbit submodules
`f.krylovSubmodule x`. -/
noncomputable def lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) : End K V where
  toFun := lfSemisimpleFun f hf
  map_add' :=
    (linearMap_mk_of_restrict (fun _ _ g ↦ semisimplePart g) lfSemisimpleFun
      (fun g hg _ hW _ _ hx ↦ lfSemisimpleFun_eq_of_mem_invtSubmodule g hg hW hx) f hf).1
  map_smul' :=
    (linearMap_mk_of_restrict (fun _ _ g ↦ semisimplePart g) lfSemisimpleFun
      (fun g hg _ hW _ _ hx ↦ lfSemisimpleFun_eq_of_mem_invtSubmodule g hg hW hx) f hf).2

/-- **Canonical locally finite nilpotent part** of a locally finite endomorphism `f : End K V` over
a perfect field `K`, defined pointwise on the finite-dimensional Krylov orbit submodules
`f.krylovSubmodule x`. -/
noncomputable def lfNilpotentPart (f : End K V) (hf : f.IsLocallyFinite) : End K V where
  toFun := lfNilpotentFun f hf
  map_add' :=
    (linearMap_mk_of_restrict (fun _ _ g ↦ nilpotentPart g) lfNilpotentFun
      (fun g hg _ hW _ _ hx ↦ lfNilpotentFun_eq_of_mem_invtSubmodule g hg hW hx) f hf).1
  map_smul' :=
    (linearMap_mk_of_restrict (fun _ _ g ↦ nilpotentPart g) lfNilpotentFun
      (fun g hg _ hW _ _ hx ↦ lfNilpotentFun_eq_of_mem_invtSubmodule g hg hW hx) f hf).2

/-- On any finite-dimensional `f`-invariant subspace `W`, `f.lfSemisimplePart hf` agrees with the
finite-dimensional semisimple part of `f|_W`. -/
theorem lfSemisimplePart_apply_of_mem_invtSubmodule (f : End K V) (hf : f.IsLocallyFinite)
    {W : Submodule K V} (hW : W ∈ f.invtSubmodule) [FiniteDimensional K W]
    {x : V} (hx : x ∈ W) :
    lfSemisimplePart f hf x = (semisimplePart (f.restrict hW : End K W) ⟨x, hx⟩ : V) :=
  lfSemisimpleFun_eq_of_mem_invtSubmodule f hf hW hx

/-- On any finite-dimensional `f`-invariant subspace `W`, `f.lfNilpotentPart hf` agrees with the
finite-dimensional nilpotent part of `f|_W`. -/
theorem lfNilpotentPart_apply_of_mem_invtSubmodule (f : End K V) (hf : f.IsLocallyFinite)
    {W : Submodule K V} (hW : W ∈ f.invtSubmodule) [FiniteDimensional K W]
    {x : V} (hx : x ∈ W) :
    lfNilpotentPart f hf x = (nilpotentPart (f.restrict hW : End K W) ⟨x, hx⟩ : V) :=
  lfNilpotentFun_eq_of_mem_invtSubmodule f hf hW hx

/-- `f.lfNilpotentPart hf` maps every `f`-invariant subspace into itself. -/
theorem mem_invtSubmodule_lfNilpotentPart_of_mem_invtSubmodule (f : End K V)
    (hf : f.IsLocallyFinite) {W : Submodule K V} (hW : W ∈ f.invtSubmodule) :
    W ∈ (lfNilpotentPart f hf).invtSubmodule := by
  intro x hx
  rw [Submodule.mem_comap]
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have hle : f.krylovSubmodule x ≤ W := (f.krylovSubmodule_le_iff_mem hW).mpr hx
  have hxK : x ∈ f.krylovSubmodule x := f.mem_krylovSubmodule_self x
  change lfNilpotentPart f hf x ∈ W
  rw [lfNilpotentPart_apply_of_mem_invtSubmodule f hf (f.krylovSubmodule_mem_invtSubmodule x) hxK]
  exact hle (nilpotentPart
    (f.restrict (f.krylovSubmodule_mem_invtSubmodule x) : End K (f.krylovSubmodule x))
    ⟨x, hxK⟩).2

/-- `f.lfSemisimplePart hf` maps every `f`-invariant subspace into itself. -/
theorem mem_invtSubmodule_lfSemisimplePart_of_mem_invtSubmodule (f : End K V)
    (hf : f.IsLocallyFinite) {W : Submodule K V} (hW : W ∈ f.invtSubmodule) :
    W ∈ (lfSemisimplePart f hf).invtSubmodule := by
  intro x hx
  rw [Submodule.mem_comap]
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have hle : f.krylovSubmodule x ≤ W := (f.krylovSubmodule_le_iff_mem hW).mpr hx
  have hxK : x ∈ f.krylovSubmodule x := f.mem_krylovSubmodule_self x
  change lfSemisimplePart f hf x ∈ W
  rw [lfSemisimplePart_apply_of_mem_invtSubmodule f hf (f.krylovSubmodule_mem_invtSubmodule x) hxK]
  exact hle (semisimplePart
    (f.restrict (f.krylovSubmodule_mem_invtSubmodule x) : End K (f.krylovSubmodule x))
    ⟨x, hxK⟩).2

/-- `f.lfNilpotentPart hf + f.lfSemisimplePart hf = f`. -/
@[simp, grind =]
theorem lfNilpotentPart_add_lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) :
    lfNilpotentPart f hf + lfSemisimplePart f hf = f := by
  ext x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have hW := f.krylovSubmodule_mem_invtSubmodule x
  have hx := f.mem_krylovSubmodule_self x
  rw [_root_.LinearMap.add_apply, lfNilpotentPart_apply_of_mem_invtSubmodule f hf hW hx,
    lfSemisimplePart_apply_of_mem_invtSubmodule f hf hW hx]
  have hsum := _root_.LinearMap.congr_fun
    (nilpotentPart_add_semisimplePart (f.restrict hW : End K (f.krylovSubmodule x))) ⟨x, hx⟩
  exact congrArg Subtype.val hsum

/-- Subtracting `f.lfSemisimplePart hf` from `f` recovers `f.lfNilpotentPart hf`. -/
theorem sub_lfSemisimplePart_eq_lfNilpotentPart (f : End K V) (hf : f.IsLocallyFinite) :
    f - lfSemisimplePart f hf = lfNilpotentPart f hf :=
  (eq_sub_of_add_eq (lfNilpotentPart_add_lfSemisimplePart f hf)).symm

/-- Subtracting `f.lfNilpotentPart hf` from `f` recovers `f.lfSemisimplePart hf`. -/
theorem sub_lfNilpotentPart_eq_lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) :
    f - lfNilpotentPart f hf = lfSemisimplePart f hf :=
  (eq_sub_of_add_eq' (lfNilpotentPart_add_lfSemisimplePart f hf)).symm

/-- `f.lfNilpotentPart hf` is locally nilpotent. -/
theorem isLocallyNilpotent_lfNilpotentPart (f : End K V) (hf : f.IsLocallyFinite) :
    (lfNilpotentPart f hf).IsLocallyNilpotent := by
  intro x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have hW := f.krylovSubmodule_mem_invtSubmodule x
  have hWn : ∀ y ∈ f.krylovSubmodule x, lfNilpotentPart f hf y ∈ f.krylovSubmodule x :=
    fun y hy ↦ mem_invtSubmodule_lfNilpotentPart_of_mem_invtSubmodule f hf hW hy
  have hrest : ((lfNilpotentPart f hf).restrict hWn : End K (f.krylovSubmodule x)) =
      nilpotentPart (f.restrict hW : End K (f.krylovSubmodule x)) := by
    ext ⟨y, hy⟩
    exact lfNilpotentPart_apply_of_mem_invtSubmodule f hf hW hy
  obtain ⟨k, hk⟩ := isNilpotent_nilpotentPart (f.restrict hW : End K (f.krylovSubmodule x))
  refine ⟨k, ?_⟩
  have hpow : ((lfNilpotentPart f hf) ^ k) x =
      (((lfNilpotentPart f hf).restrict hWn ^ k) ⟨x, f.mem_krylovSubmodule_self x⟩ : V) := by
    rw [pow_restrict, _root_.LinearMap.coe_restrict_apply]
  rw [hpow]
  have hpow2 : (((lfNilpotentPart f hf).restrict hWn : End K (f.krylovSubmodule x)) ^ k)
      ⟨x, f.mem_krylovSubmodule_self x⟩ = 0 := by
    rw [hrest, hk, _root_.LinearMap.zero_apply]
  rw [hpow2, Submodule.coe_zero]

/-- `f.lfNilpotentPart hf` is locally finite. -/
theorem isLocallyFinite_lfNilpotentPart (f : End K V) (hf : f.IsLocallyFinite) :
    (lfNilpotentPart f hf).IsLocallyFinite :=
  (isLocallyNilpotent_lfNilpotentPart f hf).isLocallyFinite

/-- `f.lfSemisimplePart hf` is globally semisimple on `V`. -/
theorem isSemisimple_lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) :
    (lfSemisimplePart f hf).IsSemisimple := by
  rw [IsSemisimple]
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun x : V ↦ AEval.mapSubmodule K V (lfSemisimplePart f hf)
      ⟨f.krylovSubmodule x,
        mem_invtSubmodule_lfSemisimplePart_of_mem_invtSubmodule f hf
          (f.krylovSubmodule_mem_invtSubmodule x)⟩) ?_ ?_
  · intro x
    have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
    let W := f.krylovSubmodule x
    have hW := f.krylovSubmodule_mem_invtSubmodule x
    have hWs := mem_invtSubmodule_lfSemisimplePart_of_mem_invtSubmodule f hf hW
    have hrest : ((lfSemisimplePart f hf).restrict hWs : End K W) =
        semisimplePart (f.restrict hW : End K W) := by
      ext ⟨y, hy⟩
      exact lfSemisimplePart_apply_of_mem_invtSubmodule f hf hW hy
    have hss : IsSemisimple ((lfSemisimplePart f hf).restrict hWs : End K W) := by
      rw [hrest]
      exact isSemisimple_semisimplePart (f.restrict hW : End K W)
    have : IsSemisimpleModule K[X] (AEval' ((lfSemisimplePart f hf).restrict hWs : End K W)) :=
      hss
    exact (AEval.restrict_equiv_mapSubmodule (lfSemisimplePart f hf) W
      hWs).isSemisimpleModule_iff.mp this
  · rw [Submodule.eq_top_iff']
    intro v
    refine Submodule.mem_iSup_of_mem ((AEval'.of (lfSemisimplePart f hf)).symm v) ?_
    rw [AEval.mem_mapSubmodule_apply]
    exact f.mem_krylovSubmodule_self _

/-- `f.lfSemisimplePart hf` is locally finite. -/
theorem isLocallyFinite_lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) :
    (lfSemisimplePart f hf).IsLocallyFinite :=
  IsSemisimple.isLocallyFinite (isSemisimple_lfSemisimplePart f hf)

/-- `f.lfNilpotentPart hf` and `f.lfSemisimplePart hf` commute. -/
theorem commute_lfNilpotentPart_lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) :
    Commute (lfNilpotentPart f hf) (lfSemisimplePart f hf) := by
  ext x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have hW := f.krylovSubmodule_mem_invtSubmodule x
  have hcomm := _root_.LinearMap.congr_fun
    (commute_nilpotentPart_semisimplePart (f.restrict hW : End K (f.krylovSubmodule x))).eq
    ⟨x, f.mem_krylovSubmodule_self x⟩
  have hn1 : lfNilpotentPart f hf (lfSemisimplePart f hf x) =
      (nilpotentPart (f.restrict hW : End K (f.krylovSubmodule x))
        (semisimplePart (f.restrict hW : End K (f.krylovSubmodule x))
          ⟨x, f.mem_krylovSubmodule_self x⟩) : V) := by
    rw [lfSemisimplePart_apply_of_mem_invtSubmodule f hf hW (f.mem_krylovSubmodule_self x)]
    exact lfNilpotentPart_apply_of_mem_invtSubmodule f hf hW
      (semisimplePart (f.restrict hW : End K (f.krylovSubmodule x))
        ⟨x, f.mem_krylovSubmodule_self x⟩).2
  have hs1 : lfSemisimplePart f hf (lfNilpotentPart f hf x) =
      (semisimplePart (f.restrict hW : End K (f.krylovSubmodule x))
        (nilpotentPart (f.restrict hW : End K (f.krylovSubmodule x))
          ⟨x, f.mem_krylovSubmodule_self x⟩) : V) := by
    rw [lfNilpotentPart_apply_of_mem_invtSubmodule f hf hW (f.mem_krylovSubmodule_self x)]
    exact lfSemisimplePart_apply_of_mem_invtSubmodule f hf hW
      (nilpotentPart (f.restrict hW : End K (f.krylovSubmodule x))
        ⟨x, f.mem_krylovSubmodule_self x⟩).2
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, hn1, hs1]
  exact congrArg Subtype.val hcomm

/-- `f` commutes with `f.lfNilpotentPart hf`. -/
theorem commute_self_lfNilpotentPart (f : End K V) (hf : f.IsLocallyFinite) :
    Commute f (lfNilpotentPart f hf) := by
  have hsum := lfNilpotentPart_add_lfSemisimplePart f hf
  conv_lhs => rw [← hsum]
  exact (Commute.refl _).add_left (commute_lfNilpotentPart_lfSemisimplePart f hf).symm

/-- `f` commutes with `f.lfSemisimplePart hf`. -/
theorem commute_self_lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) :
    Commute f (lfSemisimplePart f hf) := by
  have hsum := lfNilpotentPart_add_lfSemisimplePart f hf
  conv_lhs => rw [← hsum]
  exact (commute_lfNilpotentPart_lfSemisimplePart f hf).add_left (Commute.refl _)

/-- `(f.lfNilpotentPart hf, f.lfSemisimplePart hf)` is a locally finite additive Jordan–Chevalley
decomposition of `f`. -/
theorem isLocallyFiniteAdditiveJordanDecomposition_lf (f : End K V) (hf : f.IsLocallyFinite) :
    IsLocallyFiniteAdditiveJordanDecomposition f (lfNilpotentPart f hf)
      (lfSemisimplePart f hf) :=
  ⟨isLocallyNilpotent_lfNilpotentPart f hf, isSemisimple_lfSemisimplePart f hf,
    commute_lfNilpotentPart_lfSemisimplePart f hf,
    (lfNilpotentPart_add_lfSemisimplePart f hf).symm⟩

/-- Every locally finite endomorphism over a perfect field admits a locally finite additive
Jordan–Chevalley decomposition. -/
theorem exists_isLocallyFiniteAdditiveJordanDecomposition (f : End K V)
    (hf : f.IsLocallyFinite) :
    ∃ n s : End K V, IsLocallyFiniteAdditiveJordanDecomposition f n s :=
  ⟨lfNilpotentPart f hf, lfSemisimplePart f hf,
    isLocallyFiniteAdditiveJordanDecomposition_lf f hf⟩

/-! ### 3. Intertwiner functoriality, uniqueness, and algebraic properties -/

/-- Any linear map intertwining two locally finite endomorphisms over a perfect field also
intertwines their canonical locally finite nilpotent parts. -/
theorem comp_lfNilpotentPart_eq_of_comp_eq {W : Type*} [AddCommGroup W] [Module K W]
    {f : End K V} {g : End K W} (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite)
    {φ : V →ₗ[K] W} (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    φ ∘ₗ lfNilpotentPart f hf = lfNilpotentPart g hg ∘ₗ φ := by
  ext x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hg (φ x)
  let U := f.krylovSubmodule x
  let P := g.krylovSubmodule (φ x)
  have hU := f.krylovSubmodule_mem_invtSubmodule x
  have hP := g.krylovSubmodule_mem_invtSubmodule (φ x)
  have hmap : U.map φ = P := map_krylovSubmodule_of_intertwine hφ x
  let φUP : U →ₗ[K] P :=
    (φ ∘ₗ U.subtype).codRestrict P fun u ↦ hmap ▸ Submodule.mem_map_of_mem u.2
  have hinter : φUP ∘ₗ (f.restrict hU : End K U) = (g.restrict hP : End K P) ∘ₗ φUP := by
    ext ⟨u, hu⟩
    exact _root_.LinearMap.congr_fun hφ u
  have hnil := comp_nilpotentPart_eq_of_comp_eq hinter
  have hxU : x ∈ U := f.mem_krylovSubmodule_self x
  have hφxP : φ x ∈ P := g.mem_krylovSubmodule_self (φ x)
  rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply,
    lfNilpotentPart_apply_of_mem_invtSubmodule f hf hU hxU,
    lfNilpotentPart_apply_of_mem_invtSubmodule g hg hP hφxP]
  have hval := congrArg Subtype.val (_root_.LinearMap.congr_fun hnil ⟨x, hxU⟩)
  rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply] at hval
  have h1 : ∀ z : U, (φUP z : W) = φ z.1 := fun _ ↦ rfl
  have h2 : φUP ⟨x, hxU⟩ = ⟨φ x, hφxP⟩ := rfl
  rw [h1, h2] at hval
  exact hval

/-- Any linear map intertwining two locally finite endomorphisms over a perfect field also
intertwines their canonical locally finite semisimple parts. -/
theorem comp_lfSemisimplePart_eq_of_comp_eq {W : Type*} [AddCommGroup W] [Module K W]
    {f : End K V} {g : End K W} (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite)
    {φ : V →ₗ[K] W} (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    φ ∘ₗ lfSemisimplePart f hf = lfSemisimplePart g hg ∘ₗ φ := by
  ext x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hg (φ x)
  let U := f.krylovSubmodule x
  let P := g.krylovSubmodule (φ x)
  have hU := f.krylovSubmodule_mem_invtSubmodule x
  have hP := g.krylovSubmodule_mem_invtSubmodule (φ x)
  have hmap : U.map φ = P := map_krylovSubmodule_of_intertwine hφ x
  let φUP : U →ₗ[K] P :=
    (φ ∘ₗ U.subtype).codRestrict P fun u ↦ hmap ▸ Submodule.mem_map_of_mem u.2
  have hinter : φUP ∘ₗ (f.restrict hU : End K U) = (g.restrict hP : End K P) ∘ₗ φUP := by
    ext ⟨u, hu⟩
    exact _root_.LinearMap.congr_fun hφ u
  have hss := comp_semisimplePart_eq_of_comp_eq hinter
  have hxU : x ∈ U := f.mem_krylovSubmodule_self x
  have hφxP : φ x ∈ P := g.mem_krylovSubmodule_self (φ x)
  rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply,
    lfSemisimplePart_apply_of_mem_invtSubmodule f hf hU hxU,
    lfSemisimplePart_apply_of_mem_invtSubmodule g hg hP hφxP]
  have hval := congrArg Subtype.val (_root_.LinearMap.congr_fun hss ⟨x, hxU⟩)
  rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply] at hval
  have h1 : ∀ z : U, (φUP z : W) = φ z.1 := fun _ ↦ rfl
  have h2 : φUP ⟨x, hxU⟩ = ⟨φ x, hφxP⟩ := rfl
  rw [h1, h2] at hval
  exact hval

/-- Every endomorphism commuting with a locally finite `f` commutes with `f.lfNilpotentPart hf`. -/
theorem commute_lfNilpotentPart_of_commute {f g : End K V} (hf : f.IsLocallyFinite)
    (hgf : Commute g f) : Commute g (lfNilpotentPart f hf) :=
  comp_lfNilpotentPart_eq_of_comp_eq hf hf hgf.eq

/-- Every endomorphism commuting with a locally finite `f` commutes with `f.lfSemisimplePart hf`.
-/
theorem commute_lfSemisimplePart_of_commute {f g : End K V} (hf : f.IsLocallyFinite)
    (hgf : Commute g f) : Commute g (lfSemisimplePart f hf) :=
  comp_lfSemisimplePart_eq_of_comp_eq hf hf hgf.eq

/-- **Uniqueness of locally finite additive Jordan–Chevalley decomposition**: over a perfect field
$K$, if `f = n + s` with `f` locally finite, `n` locally nilpotent, `s` finitely semisimple, and
`Commute n s`, then `n = f.lfNilpotentPart hf` and `s = f.lfSemisimplePart hf`. -/
theorem isLocallyFiniteAdditiveJordanDecomposition_unique {f n s : End K V}
    (hf : f.IsLocallyFinite) (hn : n.IsLocallyNilpotent) (hs : s.IsFinitelySemisimple)
    (hns : Commute n s) (hadd : f = n + s) :
    n = lfNilpotentPart f hf ∧ s = lfSemisimplePart f hf := by
  let n₀ := lfNilpotentPart f hf
  let s₀ := lfSemisimplePart f hf
  have hfn : Commute f n := hadd ▸ (Commute.refl n).add_left hns.symm
  have hfs : Commute f s := hadd ▸ hns.add_left (Commute.refl s)
  have hs_lf : s.IsLocallyFinite := by
    rw [show s = f - n by rw [hadd, add_sub_cancel_left]]
    exact hf.sub hn.isLocallyFinite hfn
  have hss₀ : Commute s s₀ := commute_lfSemisimplePart_of_commute hf hfs.symm
  have hnn₀ : Commute n n₀ := commute_lfNilpotentPart_of_commute hf hfn.symm
  have hs_eq : s = s₀ := by
    ext x
    obtain ⟨W, hxW, hWs, hWs₀, hWfin⟩ :=
      exists_finite_invtSubmodule_mem_pair hs_lf (isLocallyFinite_lfSemisimplePart f hf) hss₀ x
    have hdiff : W ∈ (s - s₀).invtSubmodule := fun y hy ↦ by
      rw [Submodule.mem_comap, _root_.LinearMap.sub_apply]
      exact W.sub_mem (hWs hy) (hWs₀ hy)
    have hrest_sub : ((s - s₀).restrict hdiff : End K W) =
        (s.restrict hWs : End K W) - (s₀.restrict hWs₀ : End K W) := by
      ext ⟨y, hy⟩; rfl
    have hss_W : IsSemisimple (s.restrict hWs : End K W) := hs W hWs hWfin
    have hss₀_W : IsSemisimple (s₀.restrict hWs₀ : End K W) :=
      (isSemisimple_lfSemisimplePart f hf).restrict hWs₀
    have hcommW : Commute (s.restrict hWs : End K W) (s₀.restrict hWs₀ : End K W) := by
      refine _root_.LinearMap.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
      have hy_eq := _root_.LinearMap.congr_fun hss₀.eq y
      simp only [_root_.mul_apply_eq_comp] at hy_eq
      exact hy_eq
    have hss_diff : IsSemisimple ((s - s₀).restrict hdiff : End K W) := by
      rw [hrest_sub]
      exact hss_W.sub_of_commute hcommW hss₀_W
    have hsub_nil : (s - s₀).IsLocallyNilpotent := by
      have heq : s - s₀ = n₀ - n := by
        have hf₀ := lfNilpotentPart_add_lfSemisimplePart f hf
        have hf₁ : n + s = n₀ + s₀ := hadd.symm.trans hf₀.symm
        exact eq_sub_of_add_eq (by
          calc (s - s₀) + n = n + (s - s₀) := add_comm _ _
            _ = (n + s) - s₀ := (add_sub_assoc n s s₀).symm
            _ = (n₀ + s₀) - s₀ := by rw [hf₁]
            _ = n₀ := add_sub_cancel_right n₀ s₀)
      rw [heq]
      exact (isLocallyNilpotent_lfNilpotentPart f hf).sub hn hnn₀.symm
    have hnil_W : IsNilpotent ((s - s₀).restrict hdiff : End K W) :=
      isLocallyNilpotent_iff_isNilpotent.mp (hsub_nil.restrict hdiff)
    have hzero := eq_zero_of_isNilpotent_isSemisimple hnil_W hss_diff
    have hx0 := congrArg Subtype.val (_root_.LinearMap.congr_fun hzero ⟨x, hxW⟩)
    exact sub_eq_zero.mp hx0
  refine ⟨?_, hs_eq⟩
  rw [← sub_lfSemisimplePart_eq_lfNilpotentPart f hf, ← show s = lfSemisimplePart f hf from hs_eq,
    hadd, add_sub_cancel_right]

/-- Any `IsLocallyFiniteAdditiveJordanDecomposition f n s` over a perfect field has `n` equal to
`f.lfNilpotentPart hf`. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.lfNilpotentPart_eq {f n s : End K V}
    (hf : f.IsLocallyFinite) (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    n = lfNilpotentPart f hf :=
  (isLocallyFiniteAdditiveJordanDecomposition_unique hf h.isLocallyNilpotent
    h.isSemisimple.isFinitelySemisimple h.commute h.eq_add).1

/-- Any `IsLocallyFiniteAdditiveJordanDecomposition f n s` over a perfect field has `s` equal to
`f.lfSemisimplePart hf`. -/
theorem IsLocallyFiniteAdditiveJordanDecomposition.lfSemisimplePart_eq {f n s : End K V}
    (hf : f.IsLocallyFinite) (h : IsLocallyFiniteAdditiveJordanDecomposition f n s) :
    s = lfSemisimplePart f hf :=
  (isLocallyFiniteAdditiveJordanDecomposition_unique hf h.isLocallyNilpotent
    h.isSemisimple.isFinitelySemisimple h.commute h.eq_add).2

/-- Characterization of `(n, s) = (f.lfNilpotentPart hf, f.lfSemisimplePart hf)` over a perfect
field. -/
theorem eq_lfJordanDecomposition_iff {f n s : End K V} (hf : f.IsLocallyFinite) :
    (n = lfNilpotentPart f hf ∧ s = lfSemisimplePart f hf) ↔
      IsLocallyFiniteAdditiveJordanDecomposition f n s :=
  ⟨fun ⟨hn, hs⟩ ↦ hn ▸ hs ▸ isLocallyFiniteAdditiveJordanDecomposition_lf f hf,
   fun h ↦ ⟨h.lfNilpotentPart_eq hf, h.lfSemisimplePart_eq hf⟩⟩

/-- Uniqueness of locally finite additive Jordan–Chevalley decompositions over a perfect field. -/
theorem isLocallyFiniteAdditiveJordanDecomposition_unique' {f n₁ s₁ n₂ s₂ : End K V}
    (h₁ : IsLocallyFiniteAdditiveJordanDecomposition f n₁ s₁)
    (h₂ : IsLocallyFiniteAdditiveJordanDecomposition f n₂ s₂) :
    n₁ = n₂ ∧ s₁ = s₂ := by
  have hf := h₁.isLocallyFinite
  rw [h₁.lfNilpotentPart_eq hf, h₁.lfSemisimplePart_eq hf,
    h₂.lfNilpotentPart_eq hf, h₂.lfSemisimplePart_eq hf]
  exact ⟨rfl, rfl⟩

/-- In finite dimensions over a perfect field, `lfNilpotentPart` agrees with `nilpotentPart`. -/
theorem lfNilpotentPart_eq_nilpotentPart [FiniteDimensional K V] (f : End K V)
    (hf : f.IsLocallyFinite := isLocallyFinite_of_finite f) :
    lfNilpotentPart f hf = nilpotentPart f :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f)
    |>.isLocallyFiniteAdditiveJordanDecomposition.lfNilpotentPart_eq hf).symm

/-- In finite dimensions over a perfect field, `lfSemisimplePart` agrees with `semisimplePart`. -/
theorem lfSemisimplePart_eq_semisimplePart [FiniteDimensional K V] (f : End K V)
    (hf : f.IsLocallyFinite := isLocallyFinite_of_finite f) :
    lfSemisimplePart f hf = semisimplePart f :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f)
    |>.isLocallyFiniteAdditiveJordanDecomposition.lfSemisimplePart_eq hf).symm

/-- `f.lfNilpotentPart hf = 0` if and only if `f` is semisimple. -/
theorem lfNilpotentPart_eq_zero_iff (f : End K V) (hf : f.IsLocallyFinite) :
    lfNilpotentPart f hf = 0 ↔ f.IsSemisimple :=
  ⟨fun h ↦ by
    rw [← lfNilpotentPart_add_lfSemisimplePart f hf, h, zero_add]
    exact isSemisimple_lfSemisimplePart f hf,
   fun hs ↦ (IsLocallyFiniteAdditiveJordanDecomposition.of_isSemisimple hs).lfNilpotentPart_eq
     hf |>.symm⟩

/-- `f.lfSemisimplePart hf = f` if and only if `f` is semisimple. -/
theorem lfSemisimplePart_eq_self_iff (f : End K V) (hf : f.IsLocallyFinite) :
    lfSemisimplePart f hf = f ↔ f.IsSemisimple :=
  ⟨fun h ↦ h ▸ isSemisimple_lfSemisimplePart f hf,
   fun hs ↦ (IsLocallyFiniteAdditiveJordanDecomposition.of_isSemisimple hs).lfSemisimplePart_eq
     hf |>.symm⟩

/-- `f.lfSemisimplePart hf = 0` if and only if `f` is locally nilpotent. -/
theorem lfSemisimplePart_eq_zero_iff (f : End K V) (hf : f.IsLocallyFinite) :
    lfSemisimplePart f hf = 0 ↔ f.IsLocallyNilpotent :=
  ⟨fun h ↦ by
    rw [← lfNilpotentPart_add_lfSemisimplePart f hf, h, add_zero]
    exact isLocallyNilpotent_lfNilpotentPart f hf,
   fun hn ↦ (IsLocallyFiniteAdditiveJordanDecomposition.of_isLocallyNilpotent
     hn).lfSemisimplePart_eq hf |>.symm⟩

/-- `f.lfNilpotentPart hf = f` if and only if `f` is locally nilpotent. -/
theorem lfNilpotentPart_eq_self_iff (f : End K V) (hf : f.IsLocallyFinite) :
    lfNilpotentPart f hf = f ↔ f.IsLocallyNilpotent :=
  ⟨fun h ↦ h ▸ isLocallyNilpotent_lfNilpotentPart f hf,
   fun hn ↦ (IsLocallyFiniteAdditiveJordanDecomposition.of_isLocallyNilpotent
     hn).lfNilpotentPart_eq hf |>.symm⟩

/-- Negation commutes with `lfNilpotentPart`. -/
theorem lfNilpotentPart_neg (f : End K V) (hf : f.IsLocallyFinite) :
    lfNilpotentPart (-f) hf.neg = -lfNilpotentPart f hf :=
  ((isLocallyFiniteAdditiveJordanDecomposition_neg_iff.mpr
    (isLocallyFiniteAdditiveJordanDecomposition_lf f hf)).lfNilpotentPart_eq hf.neg).symm

/-- Negation commutes with `lfSemisimplePart`. -/
theorem lfSemisimplePart_neg (f : End K V) (hf : f.IsLocallyFinite) :
    lfSemisimplePart (-f) hf.neg = -lfSemisimplePart f hf :=
  ((isLocallyFiniteAdditiveJordanDecomposition_neg_iff.mpr
    (isLocallyFiniteAdditiveJordanDecomposition_lf f hf)).lfSemisimplePart_eq hf.neg).symm

/-- `lfNilpotentPart` of `1 - f` equals `-f.lfNilpotentPart hf`. -/
theorem lfNilpotentPart_one_sub (f : End K V) (hf : f.IsLocallyFinite)
    (hsub : (1 - f).IsLocallyFinite := isLocallyFinite_one.sub hf (Commute.one_left f)) :
    lfNilpotentPart (1 - f) hsub = -lfNilpotentPart f hf := by
  have h1 := isLocallyFiniteAdditiveJordanDecomposition_neg_iff.mpr
    (isLocallyFiniteAdditiveJordanDecomposition_lf f hf)
  have h2 := (isLocallyFiniteAdditiveJordanDecomposition_sub_algebraMap_iff (-1 : K)).mpr h1
  have hsub_eq : -f - algebraMap K (End K V) (-1) = 1 - f := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  rw [hsub_eq] at h2
  exact (h2.lfNilpotentPart_eq hsub).symm

/-- `lfSemisimplePart` of `1 - f` equals `1 - f.lfSemisimplePart hf`. -/
theorem lfSemisimplePart_one_sub (f : End K V) (hf : f.IsLocallyFinite)
    (hsub : (1 - f).IsLocallyFinite := isLocallyFinite_one.sub hf (Commute.one_left f)) :
    lfSemisimplePart (1 - f) hsub = 1 - lfSemisimplePart f hf := by
  have h1 := isLocallyFiniteAdditiveJordanDecomposition_neg_iff.mpr
    (isLocallyFiniteAdditiveJordanDecomposition_lf f hf)
  have h2 := (isLocallyFiniteAdditiveJordanDecomposition_sub_algebraMap_iff (-1 : K)).mpr h1
  have hsub_eq : -f - algebraMap K (End K V) (-1) = 1 - f := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  have hs_eq :
      -lfSemisimplePart f hf - algebraMap K (End K V) (-1) = 1 - lfSemisimplePart f hf := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  rw [hsub_eq, hs_eq] at h2
  exact (h2.lfSemisimplePart_eq hsub).symm

/-- Semisimple part of a sum of commuting locally finite endomorphisms. -/
theorem lfSemisimplePart_add_of_commute {f g : End K V}
    (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite) (hfg : Commute f g) :
    lfSemisimplePart (f + g) (hf.add hg hfg) =
      lfSemisimplePart f hf + lfSemisimplePart g hg := by
  have hsf : Commute f (lfSemisimplePart g hg) := commute_lfSemisimplePart_of_commute hg hfg
  have hnf : Commute f (lfNilpotentPart g hg) := commute_lfNilpotentPart_of_commute hg hfg
  have hss : Commute (lfSemisimplePart f hf) (lfSemisimplePart g hg) :=
    (commute_lfSemisimplePart_of_commute hf hsf.symm).symm
  have hnn : Commute (lfNilpotentPart f hf) (lfNilpotentPart g hg) :=
    (commute_lfNilpotentPart_of_commute hf hnf.symm).symm
  have hns : Commute (lfNilpotentPart f hf) (lfSemisimplePart g hg) :=
    (commute_lfNilpotentPart_of_commute hf hsf.symm).symm
  have hsn : Commute (lfSemisimplePart f hf) (lfNilpotentPart g hg) :=
    (commute_lfSemisimplePart_of_commute hf hnf.symm).symm
  have hnil : (lfNilpotentPart f hf + lfNilpotentPart g hg).IsLocallyNilpotent :=
    (isLocallyNilpotent_lfNilpotentPart f hf).add (isLocallyNilpotent_lfNilpotentPart g hg) hnn
  have hss_sum : (lfSemisimplePart f hf + lfSemisimplePart g hg).IsSemisimple :=
    IsSemisimple.add_of_commute_infinite (isSemisimple_lfSemisimplePart f hf)
      (isSemisimple_lfSemisimplePart g hg) hss
  have hcomm : Commute (lfNilpotentPart f hf + lfNilpotentPart g hg)
      (lfSemisimplePart f hf + lfSemisimplePart g hg) :=
    ((commute_lfNilpotentPart_lfSemisimplePart f hf).add_right hns).add_left
      (hsn.symm.add_right (commute_lfNilpotentPart_lfSemisimplePart g hg))
  have hadd : f + g = (lfNilpotentPart f hf + lfNilpotentPart g hg) +
      (lfSemisimplePart f hf + lfSemisimplePart g hg) := by
    have h1 := lfNilpotentPart_add_lfSemisimplePart f hf
    have h2 := lfNilpotentPart_add_lfSemisimplePart g hg
    calc f + g
        = (lfNilpotentPart f hf + lfSemisimplePart f hf) +
            (lfNilpotentPart g hg + lfSemisimplePart g hg) := by rw [h1, h2]
      _ = (lfNilpotentPart f hf + lfNilpotentPart g hg) +
            (lfSemisimplePart f hf + lfSemisimplePart g hg) := add_add_add_comm _ _ _ _
  exact (isLocallyFiniteAdditiveJordanDecomposition_unique (hf.add hg hfg) hnil
    hss_sum.isFinitelySemisimple hcomm hadd).2.symm

/-- Nilpotent part of a sum of commuting locally finite endomorphisms. -/
theorem lfNilpotentPart_add_of_commute {f g : End K V}
    (hf : f.IsLocallyFinite) (hg : g.IsLocallyFinite) (hfg : Commute f g) :
    lfNilpotentPart (f + g) (hf.add hg hfg) =
      lfNilpotentPart f hf + lfNilpotentPart g hg := by
  have h0 := sub_lfSemisimplePart_eq_lfNilpotentPart (f + g) (hf.add hg hfg)
  have h1 := lfNilpotentPart_add_lfSemisimplePart f hf
  have h2 := lfNilpotentPart_add_lfSemisimplePart g hg
  have hs := lfSemisimplePart_add_of_commute hf hg hfg
  calc lfNilpotentPart (f + g) (hf.add hg hfg)
      = (f + g) - lfSemisimplePart (f + g) (hf.add hg hfg) := h0.symm
    _ = ((lfNilpotentPart f hf + lfSemisimplePart f hf) +
          (lfNilpotentPart g hg + lfSemisimplePart g hg)) -
          (lfSemisimplePart f hf + lfSemisimplePart g hg) := by rw [hs, h1, h2]
    _ = lfNilpotentPart f hf + lfNilpotentPart g hg := by
          rw [add_add_add_comm, add_sub_cancel_right]

/-- Between perfect fields `K` and `L`, `lfSemisimplePart` commutes with `baseChange`. -/
theorem lfSemisimplePart_baseChange (L : Type*) [Field L] [PerfectField L] [Algebra K L]
    (f : End K V) (hf : f.IsLocallyFinite) :
    lfSemisimplePart (f.baseChange L : End L (L ⊗[K] V)) (hf.baseChange L) =
      (lfSemisimplePart f hf).baseChange L := by
  apply _root_.LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s v =>
    have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf v
    let U := f.krylovSubmodule v
    have hU := f.krylovSubmodule_mem_invtSubmodule v
    let fU : End K U := f.restrict hU
    let φ : L ⊗[K] U →ₗ[L] L ⊗[K] V := U.subtype.baseChange L
    have hinter : φ ∘ₗ (fU.baseChange L : End L (L ⊗[K] U)) =
        (f.baseChange L : End L (L ⊗[K] V)) ∘ₗ φ := by
      apply _root_.LinearMap.ext
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul r u => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    have hcomp := comp_lfSemisimplePart_eq_of_comp_eq
      (isLocallyFinite_of_finite (fU.baseChange L : End L (L ⊗[K] U)))
      (hf.baseChange L) hinter
    have hv := _root_.LinearMap.congr_fun hcomp (s ⊗ₜ[K] ⟨v, f.mem_krylovSubmodule_self v⟩)
    rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply,
      lfSemisimplePart_eq_semisimplePart (fU.baseChange L : End L (L ⊗[K] U)),
      semisimplePart_baseChange] at hv
    have hlhs : φ (((semisimplePart fU).baseChange L)
        (s ⊗ₜ[K] ⟨v, f.mem_krylovSubmodule_self v⟩)) =
        ((lfSemisimplePart f hf).baseChange L) (s ⊗ₜ[K] v) := by
      simp only [φ, _root_.LinearMap.baseChange_tmul, Submodule.coe_subtype]
      rfl
    have hrhs : φ (s ⊗ₜ[K] ⟨v, f.mem_krylovSubmodule_self v⟩) = s ⊗ₜ[K] v := rfl
    rw [hlhs, hrhs] at hv
    exact hv.symm
  | add x y hx hy => simp [map_add, hx, hy]

/-- Between perfect fields `K` and `L`, `lfNilpotentPart` commutes with `baseChange`. -/
theorem lfNilpotentPart_baseChange (L : Type*) [Field L] [PerfectField L] [Algebra K L]
    (f : End K V) (hf : f.IsLocallyFinite) :
    lfNilpotentPart (f.baseChange L : End L (L ⊗[K] V)) (hf.baseChange L) =
      (lfNilpotentPart f hf).baseChange L := by
  have hsub := sub_lfSemisimplePart_eq_lfNilpotentPart
    (f.baseChange L : End L (L ⊗[K] V)) (hf.baseChange L)
  have hsubf := sub_lfSemisimplePart_eq_lfNilpotentPart f hf
  rw [← hsub, lfSemisimplePart_baseChange L f hf, ← hsubf, _root_.LinearMap.baseChange_sub]

end PerfectFieldDefs

end Module.End

end PaperLib
