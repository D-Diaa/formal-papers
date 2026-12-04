module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Countable.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.PowerBasis
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.RingTheory.PowerBasis

/-!
# Algebras of Locally Bounded Degree, Amitsur's Theorem, and Simple-Extension Trace

Let `K` be a field and `A` be a (not necessarily commutative) associative unital `K`-algebra.
An algebraic `K`-algebra `A` is *of locally bounded degree* (`Algebra.IsLocallyBoundedDegree K A`)
if every finite subset `S : Finset A` spans a `K`-submodule on which minimal-polynomial degrees
`(minpoly K x).natDegree` are uniformly bounded.

This module develops:
1. **Locally bounded degree (`Algebra.IsLocallyBoundedDegree`)**: finitely generated submodule
   characterizations (`isLocallyBoundedDegree_iff_fg`), inheritance along injective `K`-algebra
   homomorphisms and subalgebras (`IsLocallyBoundedDegree.of_injective_algHom`,
   `IsLocallyBoundedDegree.subalgebra`), and invariance under `AlgEquiv`
   (`isLocallyBoundedDegree_congr`).
2. **Sufficient conditions under standard Lean axioms**:
   - finite-dimensional algebras (`IsLocallyBoundedDegree.of_finiteDimensional`),
   - locally finite algebras (`IsLocallyBoundedDegree.of_forall_finiteDimensional_adjoin`),
   - arbitrary commutative algebraic algebras (`IsLocallyBoundedDegree.of_commRing`),
   - **Amitsur's theorem** (S. A. Amitsur 1956, *Proc. Amer. Math. Soc.* 7, 35–48, Theorem 5):
     every algebraic `K`-algebra over an uncountable field `K` has locally bounded degree
     (`IsLocallyBoundedDegree.of_uncountable`).
3. **Simple-extension degree and element trace (`Algebra.elementTrace`)**:
   - `finrank_adjoin_singleton_eq_natDegree_minpoly`:
     `Module.finrank K (Algebra.adjoin K ({x} : Set A)) = (minpoly K x).natDegree` for any
     `K`-algebra `A`,
   - `elementTrace_eq_neg_nextCoeff`:
     `Algebra.elementTrace K x = -(minpoly K x).nextCoeff` unconditionally for every `x : A`,
   - `elementTrace_algebraMap`, `elementTrace_zero`, `elementTrace_one`,
   - `elementTrace_eq_sum_roots_algebraicClosure`: sum of Galois/algebraic conjugates in
     `AlgebraicClosure K`,
   - `isIntegral_int_elementTrace_of_pow_eq_one`: `ℤ`-integrality in `AlgebraicClosure K` of the
     element trace of any multiplicative torsion element `θ ^ n = 1` (`1 ≤ n`).

## Main declarations

- `Algebra.IsLocallyBoundedDegree`, `Algebra.isLocallyBoundedDegree_iff`,
  `Algebra.IsLocallyBoundedDegree.exists_natDegree_minpoly_le_of_fg`,
  `Algebra.isLocallyBoundedDegree_iff_fg`
- `Algebra.IsLocallyBoundedDegree.of_injective_algHom`,
  `Algebra.IsLocallyBoundedDegree.subalgebra`,
  `Algebra.IsLocallyBoundedDegree.of_algEquiv`, `Algebra.isLocallyBoundedDegree_congr`
- `Algebra.IsLocallyBoundedDegree.of_finiteDimensional`,
  `Algebra.IsLocallyBoundedDegree.of_forall_finiteDimensional_adjoin`,
  `Algebra.IsLocallyBoundedDegree.of_commRing`,
  `Algebra.IsLocallyBoundedDegree.of_uncountable`
- `Algebra.elementTrace`, `Algebra.elementTrace_def`,
  `Algebra.finrank_adjoin_singleton_eq_natDegree_minpoly`,
  `Algebra.elementTrace_eq_neg_nextCoeff`, `Algebra.elementTrace_algebraMap`,
  `Algebra.elementTrace_zero`, `Algebra.elementTrace_one`,
  `Algebra.elementTrace_eq_sum_roots_algebraicClosure`,
  `Algebra.isIntegral_int_elementTrace_of_pow_eq_one`
-/

public section

open Polynomial

namespace Algebra

/-! ### 1. Power basis and `finrank` of a monogenic subalgebra -/

/-- In a subsingleton `K`-algebra, the minimal polynomial of every element is `1`. -/
private theorem minpoly_eq_one_of_subsingleton {K A : Type*} [Field K] [Ring A] [Subsingleton A]
    [Algebra K A] (x : A) : minpoly K x = 1 := by
  have hx : IsIntegral K x := ⟨1, Polynomial.monic_one, Subsingleton.elim _ _⟩
  have hdvd : minpoly K x ∣ (1 : K[X]) := minpoly.dvd K x (Subsingleton.elim _ _)
  have hdeg : (minpoly K x).natDegree = 0 :=
    Nat.eq_zero_of_le_zero
      ((Polynomial.natDegree_le_of_dvd hdvd one_ne_zero).trans Polynomial.natDegree_one.le)
  exact Polynomial.eq_one_of_monic_natDegree_zero (minpoly.monic hx) hdeg

private theorem nextCoeff_one_eq_zero {K : Type*} [Semiring K] : (1 : K[X]).nextCoeff = 0 := by
  simpa using Polynomial.nextCoeff_C_eq_zero (1 : K)

private theorem nextCoeff_zero_eq_zero {K : Type*} [Semiring K] : (0 : K[X]).nextCoeff = 0 := by
  simpa using Polynomial.nextCoeff_C_eq_zero (0 : K)

/-- Internal basis `1, x, ..., x ^ (d - 1)` of `Algebra.adjoin K ({x} : Set A)` inside an
arbitrary `K`-algebra `A` when `x` is integral over `K`. -/
private noncomputable def adjoinSingletonBasis {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {x : A} (hx : IsIntegral K x) :
    Module.Basis (Fin (minpoly K x).natDegree) K (Algebra.adjoin K ({x} : Set A)) := by
  let B := Algebra.adjoin K ({x} : Set A)
  let x₀ : B := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  have hx₀ : IsIntegral K x₀ := (isIntegral_algHom_iff B.val Subtype.coe_injective).mp hx
  have hmin : minpoly K x₀ = minpoly K x :=
    (minpoly.algHom_eq B.val Subtype.coe_injective x₀).symm
  have hli : LinearIndependent K (fun i : Fin (minpoly K x).natDegree ↦ x₀ ^ (i : ℕ)) := by
    have hli₀ : LinearIndependent K (fun i : Fin (minpoly K x₀).natDegree ↦ x₀ ^ (i : ℕ)) :=
      linearIndependent_pow x₀
    rwa [hmin] at hli₀
  have hspan : ⊤ ≤ Submodule.span K
      (Set.range fun i : Fin (minpoly K x).natDegree ↦ x₀ ^ (i : ℕ)) := by
    rintro ⟨y, hy⟩ -
    have hy' : y ∈ (aeval x : K[X] →ₐ[K] A).range := by
      rwa [← Algebra.adjoin_singleton_eq_range_aeval]
    obtain ⟨f, rfl⟩ := hy'
    have hmem := hx₀.mem_span_pow (y := ⟨aeval x f, hy⟩)
      ⟨f, Subtype.ext (Polynomial.aeval_algHom_apply B.val x₀ f)⟩
    rwa [hmin] at hmem
  exact Module.Basis.mk hli hspan

private theorem adjoinSingletonBasis_apply {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {x : A} (hx : IsIntegral K x) (i : Fin (minpoly K x).natDegree) :
    adjoinSingletonBasis hx i =
      (⟨x, Algebra.self_mem_adjoin_singleton K x⟩ : Algebra.adjoin K ({x} : Set A)) ^ (i : ℕ) := by
  unfold adjoinSingletonBasis
  rw [Module.Basis.mk_apply]

/-- Internal power basis `1, x, ..., x ^ (d - 1)` of `Algebra.adjoin K ({x} : Set A)` inside an
arbitrary `K`-algebra `A` when `x` is integral over `K`. -/
private noncomputable def adjoinSingletonPowerBasis {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {x : A} (hx : IsIntegral K x) :
    PowerBasis K (Algebra.adjoin K ({x} : Set A)) where
  gen := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  dim := (minpoly K x).natDegree
  basis := adjoinSingletonBasis hx
  basis_eq_pow := adjoinSingletonBasis_apply hx

/-- In any `K`-algebra `A` over a field `K`, the `K`-vector space dimension of the subalgebra
`K[x]` generated by `x : A` equals `(minpoly K x).natDegree` (with both sides equal to `0` when
`A` is trivial or `x` is transcendental over `K`). -/
theorem finrank_adjoin_singleton_eq_natDegree_minpoly (K : Type*) {A : Type*} [Field K] [Ring A]
    [Algebra K A] (x : A) :
    Module.finrank K (Algebra.adjoin K ({x} : Set A)) = (minpoly K x).natDegree := by
  by_cases hx : IsIntegral K x
  · exact (adjoinSingletonPowerBasis hx).finrank
  · rw [minpoly.eq_zero hx, Polynomial.natDegree_zero]
    apply Module.finrank_of_not_finite
    intro hfin
    let B := Algebra.adjoin K ({x} : Set A)
    exact hx ((isIntegral_algHom_iff B.val Subtype.coe_injective).mpr
      (Algebra.IsIntegral.isIntegral (⟨x, Algebra.self_mem_adjoin_singleton K x⟩ : B)))

/-! ### 2. Algebras of locally bounded degree and basic permanence -/

/-- An associative `K`-algebra `A` over a field `K` is *of locally bounded degree* if `A` is
algebraic over `K` and every finite subset `S : Finset A` spans a `K`-submodule on which minimal
polynomial degrees `(minpoly K x).natDegree` are uniformly bounded. -/
class IsLocallyBoundedDegree (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop
    extends Algebra.IsAlgebraic K A where
  /-- Every finite subset of `A` spans a `K`-submodule with bounded minimal-polynomial degrees. -/
  exists_natDegree_minpoly_le :
    ∀ S : Finset A, ∃ d : ℕ, ∀ x ∈ Submodule.span K (S : Set A), (minpoly K x).natDegree ≤ d

/-- Unfolding characterization of `Algebra.IsLocallyBoundedDegree`. -/
theorem isLocallyBoundedDegree_iff (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    IsLocallyBoundedDegree K A ↔
      Algebra.IsAlgebraic K A ∧
        ∀ S : Finset A, ∃ d : ℕ,
          ∀ x ∈ Submodule.span K (S : Set A), (minpoly K x).natDegree ≤ d :=
  ⟨fun h ↦ ⟨h.toIsAlgebraic, h.exists_natDegree_minpoly_le⟩,
    fun ⟨halg, hbd⟩ ↦ { toIsAlgebraic := halg, exists_natDegree_minpoly_le := hbd }⟩

/-- Every finitely generated `K`-submodule of an algebra of locally bounded degree has uniformly
bounded minimal-polynomial degrees. -/
theorem IsLocallyBoundedDegree.exists_natDegree_minpoly_le_of_fg {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [IsLocallyBoundedDegree K A] {M : Submodule K A} (hM : M.FG) :
    ∃ d : ℕ, ∀ x ∈ M, (minpoly K x).natDegree ≤ d := by
  obtain ⟨S, rfl⟩ := hM
  exact IsLocallyBoundedDegree.exists_natDegree_minpoly_le S

/-- Characterization of `Algebra.IsLocallyBoundedDegree` via finitely generated `K`-submodules. -/
theorem isLocallyBoundedDegree_iff_fg (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    IsLocallyBoundedDegree K A ↔
      Algebra.IsAlgebraic K A ∧
        ∀ M : Submodule K A, M.FG → ∃ d : ℕ, ∀ x ∈ M, (minpoly K x).natDegree ≤ d := by
  rw [isLocallyBoundedDegree_iff]
  refine and_congr_right fun _ ↦ ⟨fun h M hM ↦ ?_, fun h S ↦ h _ (Submodule.fg_span S.finite_toSet)⟩
  obtain ⟨S, rfl⟩ := hM
  exact h S

/-- Locally bounded degree pulls back along any injective `K`-algebra homomorphism. -/
theorem IsLocallyBoundedDegree.of_injective_algHom {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] [IsLocallyBoundedDegree K B] (f : A →ₐ[K] B)
    (hf : Function.Injective f) : IsLocallyBoundedDegree K A := by
  classical
  refine
    { isAlgebraic := fun a ↦ ?_
      exists_natDegree_minpoly_le := fun S ↦ ?_ }
  · obtain ⟨p, hp0, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (f a)
    exact ⟨p, hp0, hf (by rw [map_zero, ← Polynomial.aeval_algHom_apply, hpa])⟩
  · obtain ⟨d, hd⟩ := IsLocallyBoundedDegree.exists_natDegree_minpoly_le (K := K) (S.image f)
    refine ⟨d, fun x hx ↦ ?_⟩
    rw [← minpoly.algHom_eq f hf x]
    apply hd (f x)
    rw [Finset.coe_image]
    exact Submodule.apply_mem_span_image_of_mem_span f.toLinearMap hx

/-- Every `K`-subalgebra of an algebra of locally bounded degree has locally bounded degree. -/
instance IsLocallyBoundedDegree.subalgebra {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [IsLocallyBoundedDegree K A] (B : Subalgebra K A) : IsLocallyBoundedDegree K B :=
  IsLocallyBoundedDegree.of_injective_algHom B.val Subtype.coe_injective

/-- Transport of `Algebra.IsLocallyBoundedDegree` along a `K`-algebra equivalence. -/
theorem IsLocallyBoundedDegree.of_algEquiv {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] [IsLocallyBoundedDegree K A] (e : A ≃ₐ[K] B) :
    IsLocallyBoundedDegree K B :=
  IsLocallyBoundedDegree.of_injective_algHom e.symm.toAlgHom e.symm.injective

/-- `Algebra.IsLocallyBoundedDegree` is invariant under `K`-algebra isomorphism. -/
theorem isLocallyBoundedDegree_congr {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    IsLocallyBoundedDegree K A ↔ IsLocallyBoundedDegree K B :=
  ⟨fun _ ↦ IsLocallyBoundedDegree.of_algEquiv e,
    fun _ ↦ IsLocallyBoundedDegree.of_algEquiv e.symm⟩

/-! ### 3. Finite-dimensional, locally finite, and commutative sufficient conditions -/

/-- Every finite-dimensional `K`-algebra is of locally bounded degree over `K`, with uniform bound
`Module.finrank K A`. -/
instance IsLocallyBoundedDegree.of_finiteDimensional {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] : IsLocallyBoundedDegree K A where
  toIsAlgebraic := Algebra.IsAlgebraic.of_finite K A
  exists_natDegree_minpoly_le _ := by
    refine ⟨Module.finrank K A, fun x _ ↦ ?_⟩
    rw [← finrank_adjoin_singleton_eq_natDegree_minpoly K x]
    exact Submodule.finrank_le (Algebra.adjoin K ({x} : Set A)).toSubmodule

/-- Every locally finite `K`-algebra (in which every finite subset generates a finite-dimensional
`K`-subalgebra) is of locally bounded degree over `K`. -/
theorem IsLocallyBoundedDegree.of_forall_finiteDimensional_adjoin {K A : Type*} [Field K] [Ring A]
    [Algebra K A] (h : ∀ S : Finset A, FiniteDimensional K (Algebra.adjoin K (S : Set A))) :
    IsLocallyBoundedDegree K A := by
  refine
    { isAlgebraic := fun x ↦ ?_
      exists_natDegree_minpoly_le := fun S ↦ ?_ }
  · let B := Algebra.adjoin K ({x} : Set A)
    have hB_eq : Algebra.adjoin K (({x} : Finset A) : Set A) = B := by simp [B]
    have : FiniteDimensional K B := hB_eq ▸ h {x}
    have halg : IsAlgebraic K (⟨x, Algebra.self_mem_adjoin_singleton K x⟩ : B) :=
      Algebra.IsAlgebraic.isAlgebraic _
    obtain ⟨p, hp0, hpx⟩ := halg
    refine ⟨p, hp0, ?_⟩
    have hval := congrArg B.val hpx
    simpa [Polynomial.aeval_algHom_apply] using hval
  · let B := Algebra.adjoin K (S : Set A)
    have : FiniteDimensional K B := h S
    refine ⟨Module.finrank K B, fun x hx ↦ ?_⟩
    have hxB : x ∈ B :=
      (Submodule.span_le (p := B.toSubmodule)).mpr
        (Algebra.subset_adjoin (R := K) (s := (S : Set A))) hx
    have hdeg : (minpoly K (⟨x, hxB⟩ : B)).natDegree ≤ Module.finrank K B := by
      rw [← finrank_adjoin_singleton_eq_natDegree_minpoly K (⟨x, hxB⟩ : B)]
      exact Submodule.finrank_le (Algebra.adjoin K ({(⟨x, hxB⟩ : B)} : Set B)).toSubmodule
    have hmin : minpoly K x = minpoly K (⟨x, hxB⟩ : B) :=
      minpoly.algHom_eq B.val Subtype.coe_injective ⟨x, hxB⟩
    rwa [hmin]

/-- Every commutative algebraic `K`-algebra is locally finite and hence of locally bounded degree
over `K`. -/
theorem IsLocallyBoundedDegree.of_commRing {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.IsAlgebraic K A] : IsLocallyBoundedDegree K A :=
  IsLocallyBoundedDegree.of_forall_finiteDimensional_adjoin fun S ↦
    Module.Finite.iff_fg.mpr
      (fg_adjoin_of_finite S.finite_toSet fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)

/-! ### 4. Amitsur's theorem over uncountable fields -/

/-- If `K` is an uncountable field and `(ℱ n)_{n : ℕ}` is a countable family of polynomial sets in
`MvPolynomial (Fin r) K` whose common zero loci cover `Fin r → K`, then some `ℱ n` vanishes
identically on `Fin r → K`. -/
private theorem exists_forall_eval_eq_zero_of_uncountable {K : Type*} [Field K] [Uncountable K] :
    ∀ (r : ℕ) (ℱ : ℕ → Set (MvPolynomial (Fin r) K)),
      (∀ v : Fin r → K, ∃ n : ℕ, ∀ p ∈ ℱ n, MvPolynomial.eval v p = 0) →
      ∃ n : ℕ, ∀ v : Fin r → K, ∀ p ∈ ℱ n, MvPolynomial.eval v p = 0
  | 0, ℱ, h => by
      obtain ⟨n, hn⟩ := h 0
      exact ⟨n, fun v p hp ↦ by rw [Subsingleton.elim v 0]; exact hn p hp⟩
  | r + 1, ℱ, h => by
      classical
      by_contra! hnot
      choose v p hp_mem hp_ne using hnot
      have hex_coeff : ∀ n : ℕ, ∃ i : ℕ,
          MvPolynomial.eval (Fin.tail (v n)) ((MvPolynomial.finSuccEquiv K r (p n)).coeff i) ≠ 0 :=
        fun n ↦ by
          by_contra! hall
          apply hp_ne n
          rw [← Fin.cons_self_tail (v n), MvPolynomial.eval_eq_eval_mv_eval']
          have hmap :
              Polynomial.map (MvPolynomial.eval (Fin.tail (v n)))
                (MvPolynomial.finSuccEquiv K r (p n)) = 0 := by
            ext i
            simp [hall i]
          simp [hmap]
      choose idx hidx using hex_coeff
      let c : ℕ → MvPolynomial (Fin r) K :=
        fun n ↦ (MvPolynomial.finSuccEquiv K r (p n)).coeff (idx n)
      have hnot_ih : ¬ ∃ n : ℕ, ∀ s : Fin r → K, ∀ q ∈ ({c n} : Set (MvPolynomial (Fin r) K)),
          MvPolynomial.eval s q = 0 := by
        rintro ⟨n, hn⟩
        exact hidx n (hn (Fin.tail (v n)) (c n) rfl)
      have hex_s₀ : ∃ s₀ : Fin r → K, ∀ n : ℕ, MvPolynomial.eval s₀ (c n) ≠ 0 := by
        by_contra! hcover
        exact hnot_ih (exists_forall_eval_eq_zero_of_uncountable r (fun n ↦ {c n})
          fun s ↦ by
            obtain ⟨n, hn⟩ := hcover s
            exact ⟨n, fun q hq ↦ hq.symm ▸ hn⟩)
      obtain ⟨s₀, hs₀⟩ := hex_s₀
      let q : ℕ → K[X] :=
        fun n ↦ Polynomial.map (MvPolynomial.eval s₀) (MvPolynomial.finSuccEquiv K r (p n))
      have hq_ne : ∀ n : ℕ, q n ≠ 0 := fun n h0 ↦
        hs₀ n (by simpa [q] using congrArg (fun f : K[X] ↦ f.coeff (idx n)) h0)
      have huniv : (Set.univ : Set K) = ⋃ n : ℕ, {y : K | Polynomial.eval y (q n) = 0} := by
        ext y
        refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ y⟩
        obtain ⟨n, hn⟩ := h (Fin.cons y s₀)
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        have hy := hn (p n) (hp_mem n)
        rwa [MvPolynomial.eval_eq_eval_mv_eval'] at hy
      have hcnt : (Set.univ : Set K).Countable := by
        rw [huniv]
        refine Set.countable_iUnion fun n ↦ ?_
        refine ((q n).roots.toFinset.finite_toSet.subset fun y hy ↦ ?_).countable
        simpa [Polynomial.mem_roots (hq_ne n)] using hy
      exact not_countable (Set.countable_univ_iff.mp hcnt)

/-- Row linear independence of an `m × N` matrix over a field is equivalent to nonvanishing of at
least one `m × m` column minor. -/
private theorem linearIndependent_rows_iff_exists_submatrix_det_ne_zero {K : Type*} [Field K] :
    ∀ {m N : ℕ} (M : Matrix (Fin m) (Fin N) K),
      LinearIndependent K (fun j : Fin m ↦ M j) ↔
        ∃ g : Fin m → Fin N, (M.submatrix _root_.id g).det ≠ 0
  | 0, N, M => by
      refine ⟨fun _ ↦ ⟨Fin.elim0, by simp⟩, fun _ ↦ linearIndependent_empty_type⟩
  | m + 1, N, M => by
      refine ⟨fun hli ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
      · have hli' : LinearIndependent K (fun j : Fin m ↦ (M.submatrix Fin.succ _root_.id) j) :=
          hli.comp Fin.succ (Fin.succ_injective m)
        obtain ⟨g', hg'⟩ :=
          (linearIndependent_rows_iff_exists_submatrix_det_ne_zero
            (M.submatrix Fin.succ _root_.id)).mp hli'
        by_contra! hall
        let c : Fin (m + 1) → K := fun j ↦
          (-1 : K) ^ (j : ℕ) * ((M.submatrix _root_.id g').submatrix j.succAbove _root_.id).det
        have hc0 : c 0 ≠ 0 := by
          simpa [c, Fin.succAbove_zero, Matrix.submatrix_submatrix] using hg'
        have hsum : ∑ j : Fin (m + 1), c j • M j = 0 := by
          ext l
          have hdet := hall (Fin.cons l g')
          rw [Matrix.det_succ_column_zero] at hdet
          have hterm : ∀ j : Fin (m + 1),
              (-1 : K) ^ (j : ℕ) * (M.submatrix _root_.id (Fin.cons l g')) j 0 *
                ((M.submatrix _root_.id (Fin.cons l g')).submatrix j.succAbove Fin.succ).det =
              c j * M j l := fun j ↦ by
            have hsub :
                (M.submatrix _root_.id (Fin.cons l g')).submatrix j.succAbove Fin.succ =
                  (M.submatrix _root_.id g').submatrix j.succAbove _root_.id := by
              ext a b
              simp
            rw [hsub]
            simp [c, mul_right_comm]
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          simpa only [hterm] using hdet
        exact hc0 (Fintype.linearIndependent_iff.mp hli c hsum 0)
      · have hli_sub :
            LinearIndependent K (fun j : Fin (m + 1) ↦ (M.submatrix _root_.id g) j) :=
          Matrix.linearIndependent_rows_of_det_ne_zero hg
        exact LinearIndependent.of_comp (LinearMap.funLeft K K g) hli_sub

/-- Noncommutative expansion of `(∑ i : Fin r, v i • e i) ^ j` over word tuples `Fin j → Fin r`. -/
private theorem pow_sum_smul_eq_sum_pi {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {r : ℕ} (v : Fin r → K) (e : Fin r → A) :
    ∀ j : ℕ,
      (∑ i : Fin r, v i • e i) ^ j =
        ∑ f : Fin j → Fin r, (∏ k : Fin j, v (f k)) • (List.ofFn fun k ↦ e (f k)).prod
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ', pow_sum_smul_eq_sum_pi v e j, Finset.sum_mul]
      have hdist :
          (∑ x : Fin r,
            v x • e x * ∑ f : Fin j → Fin r,
              (∏ k : Fin j, v (f k)) • (List.ofFn fun k ↦ e (f k)).prod) =
          ∑ p : Fin r × (Fin j → Fin r),
            (v p.1 * ∏ k : Fin j, v (p.2 k)) • (e p.1 * (List.ofFn fun k ↦ e (p.2 k)).prod) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [hdist]
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (j + 1) ↦ Fin r) _ _ fun p ↦ ?_
      simp [Fin.prod_univ_succ, List.ofFn_succ]

/-- **Amitsur's theorem** (S. A. Amitsur 1956, *Proc. Amer. Math. Soc.* 7, 35–48, Theorem 5):
every algebraic `K`-algebra over an uncountable field `K` is of locally bounded degree over `K`. -/
theorem IsLocallyBoundedDegree.of_uncountable {K A : Type*} [Field K] [Uncountable K] [Ring A]
    [Algebra K A] [Algebra.IsAlgebraic K A] : IsLocallyBoundedDegree K A where
  toIsAlgebraic := inferInstance
  exists_natDegree_minpoly_le S := by
    classical
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · refine ⟨0, fun x _ ↦ ?_⟩
      rw [minpoly_eq_one_of_subsingleton, Polynomial.natDegree_one]
    let r := S.card
    let e : Fin r → A := fun i ↦ (S.equivFin.symm i).1
    let xOf : (Fin r → K) → A := fun v ↦ ∑ i : Fin r, v i • e i
    let I : ℕ → Type _ := fun d ↦ Σ j : Fin (d + 1), (Fin j.1 → Fin r)
    let w : ∀ d : ℕ, I d → A := fun d u ↦ (List.ofFn fun k ↦ e (u.2 k)).prod
    let W : ∀ d : ℕ, Submodule K A := fun d ↦ Submodule.span K (Set.range (w d))
    have hWfin : ∀ d : ℕ, Module.Finite K (W d) := fun d ↦
      Module.Finite.span_of_finite K (Set.finite_range (w d))
    let N : ℕ → ℕ := fun d ↦ Module.finrank K (W d)
    let b : ∀ d : ℕ, Module.Basis (Fin (N d)) K (W d) := fun d ↦ Module.finBasis K (W d)
    let wElem : ∀ d : ℕ, I d → W d :=
      fun d u ↦ ⟨w d u, Submodule.subset_span (Set.mem_range_self u)⟩
    let coord : ∀ (d : ℕ) (_ : Fin (N d)), W d →ₗ[K] K :=
      fun d l ↦ (LinearMap.proj l).comp (b d).equivFun.toLinearMap
    have hxpow_mem : ∀ (d : ℕ) (v : Fin r → K) (j : Fin (d + 1)), (xOf v) ^ (j : ℕ) ∈ W d := by
      intro d v j
      rw [pow_sum_smul_eq_sum_pi]
      refine Submodule.sum_mem (W d) fun f _ ↦ Submodule.smul_mem (W d) _ ?_
      exact (wElem d ⟨j, f⟩).2
    let P : ∀ d : ℕ, Fin (d + 1) → I d → MvPolynomial (Fin r) K :=
      fun d j u ↦ if u.1 = j then ∏ k : Fin u.1.1, MvPolynomial.X (u.2 k) else 0
    let Q : ∀ d : ℕ, Matrix (Fin (d + 1)) (Fin (N d)) (MvPolynomial (Fin r) K) :=
      fun d j l ↦ ∑ u : I d, P d j u * MvPolynomial.C (coord d l (wElem d u))
    have hQ_eval : ∀ (d : ℕ) (v : Fin r → K) (j : Fin (d + 1)) (l : Fin (N d)),
        MvPolynomial.eval v (Q d j l) =
          coord d l ⟨(xOf v) ^ (j : ℕ), hxpow_mem d v j⟩ := by
      intro d v j l
      have hvec : (⟨(xOf v) ^ (j : ℕ), hxpow_mem d v j⟩ : W d) =
          ∑ u : I d, MvPolynomial.eval v (P d j u) • wElem d u := by
        apply Subtype.ext
        push_cast
        rw [pow_sum_smul_eq_sum_pi]
        symm
        rw [Fintype.sum_sigma]
        simp only [P]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, map_prod, MvPolynomial.eval_X]
          rfl
        · intro j' _ hj'
          simp [hj']
        · simp
      rw [hvec, map_sum]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, map_smul, smul_eq_mul]
    let ℱ : ℕ → Set (MvPolynomial (Fin r) K) := fun d ↦
      Set.range fun g : Fin (d + 1) → Fin (N d) ↦ ((Q d).submatrix _root_.id g).det
    have hdep_iff : ∀ (d : ℕ) (v : Fin r → K),
        (¬ LinearIndependent K (fun j : Fin (d + 1) ↦ (xOf v) ^ (j : ℕ))) ↔
          ∀ p ∈ ℱ d, MvPolynomial.eval v p = 0 := by
      intro d v
      let Mv : Matrix (Fin (d + 1)) (Fin (N d)) K :=
        fun j l ↦ coord d l ⟨(xOf v) ^ (j : ℕ), hxpow_mem d v j⟩
      have hli_eq : LinearIndependent K (fun j : Fin (d + 1) ↦ (xOf v) ^ (j : ℕ)) ↔
          LinearIndependent K (fun j : Fin (d + 1) ↦ Mv j) := by
        have h1 : LinearIndependent K (fun j : Fin (d + 1) ↦ (xOf v) ^ (j : ℕ)) ↔
            LinearIndependent K
              (fun j : Fin (d + 1) ↦ (⟨(xOf v) ^ (j : ℕ), hxpow_mem d v j⟩ : W d)) :=
          ⟨fun h ↦ LinearIndependent.of_comp (W d).subtype h,
            fun h ↦ h.map' (W d).subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)⟩
        have h2 : LinearIndependent K
              (fun j : Fin (d + 1) ↦ (⟨(xOf v) ^ (j : ℕ), hxpow_mem d v j⟩ : W d)) ↔
            LinearIndependent K (fun j : Fin (d + 1) ↦ Mv j) :=
          ⟨fun h ↦ h.map' (b d).equivFun.toLinearMap
              (LinearMap.ker_eq_bot.mpr (b d).equivFun.injective),
            fun h ↦ LinearIndependent.of_comp (b d).equivFun.toLinearMap h⟩
        exact h1.trans h2
      rw [hli_eq, linearIndependent_rows_iff_exists_submatrix_det_ne_zero]
      push Not
      have hmap_det : ∀ g : Fin (d + 1) → Fin (N d),
          MvPolynomial.eval v (((Q d).submatrix _root_.id g).det) =
            (Mv.submatrix _root_.id g).det := fun g ↦ by
        rw [RingHom.map_det (MvPolynomial.eval v)]
        congr 1
        ext a k
        exact hQ_eval d v a (g k)
      refine ⟨fun hall p hp ↦ ?_, fun hall g ↦ ?_⟩
      · obtain ⟨g, rfl⟩ := hp
        rw [hmap_det g, hall g]
      · rw [← hmap_det g]
        exact hall _ ⟨g, rfl⟩
    have hcover : ∀ v : Fin r → K, ∃ d : ℕ, ∀ p ∈ ℱ d, MvPolynomial.eval v p = 0 := by
      intro v
      let d := (minpoly K (xOf v)).natDegree
      refine ⟨d, (hdep_iff d v).mp ?_⟩
      intro hli
      have hx_int : IsIntegral K (xOf v) := (Algebra.IsAlgebraic.isAlgebraic (xOf v)).isIntegral
      have hmonic : (minpoly K (xOf v)).Monic := minpoly.monic hx_int
      have haeval : aeval (xOf v) (minpoly K (xOf v)) = 0 := minpoly.aeval K (xOf v)
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d),
        ← Fin.sum_univ_eq_sum_range] at haeval
      have hc : (minpoly K (xOf v)).coeff (Fin.last d : ℕ) ≠ 0 := by
        change (minpoly K (xOf v)).coeff d ≠ 0
        rw [← Polynomial.leadingCoeff, hmonic.leadingCoeff]
        exact one_ne_zero
      exact hc (Fintype.linearIndependent_iff.mp hli
        (fun j : Fin (d + 1) ↦ (minpoly K (xOf v)).coeff j) haeval (Fin.last d))
    obtain ⟨d, hd⟩ := exists_forall_eval_eq_zero_of_uncountable r ℱ hcover
    refine ⟨d, fun x hx ↦ ?_⟩
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨φ, _, rfl⟩ := hx
    let v : Fin r → K := fun i ↦ φ (e i)
    have hx_eq : ∑ a ∈ S, φ a • a = xOf v := by
      rw [← Finset.sum_attach S]
      exact Fintype.sum_equiv S.equivFin _ _ fun a ↦ by simp [v, e]
    rw [hx_eq]
    have hdep : ¬ LinearIndependent K (fun j : Fin (d + 1) ↦ (xOf v) ^ (j : ℕ)) :=
      (hdep_iff d v).mpr (hd v)
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, j₀, hcj₀⟩ := hdep
    let f : K[X] := ∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ) (c j)
    have hf_ne : f ≠ 0 := by
      intro hf0
      have hcoeff : f.coeff (j₀ : ℕ) = c j₀ := by
        simp [f, Finsupp.single_apply, Fin.val_inj]
      exact hcj₀ (hcoeff ▸ by simp [hf0])
    have hf_aeval : aeval (xOf v) f = 0 := by
      simpa [f, map_sum, aeval_monomial, ← Algebra.smul_def] using hsum
    have hf_deg : f.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      exact (Polynomial.natDegree_monomial_le (c j)).trans (Nat.le_of_lt_succ j.2)
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K (xOf v) hf_aeval) hf_ne).trans hf_deg

/-! ### 5. Simple-extension trace (`Algebra.elementTrace`) and cyclotomic integrality -/

/-- The *element trace* $\mathrm{Tr}_{K[x]/K}(x)$ of an element `x : A` of a `K`-algebra `A`,
defined as the `K`-linear operator trace of left multiplication by `x` on the generated subalgebra
`Algebra.adjoin K ({x} : Set A)`. -/
noncomputable def elementTrace (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    (x : A) : K :=
  LinearMap.trace K (Algebra.adjoin K ({x} : Set A))
    (LinearMap.mulLeft K ⟨x, Algebra.self_mem_adjoin_singleton K x⟩)

/-- Unfolding identity for `Algebra.elementTrace`. -/
theorem elementTrace_def (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] (x : A) :
    elementTrace K x =
      LinearMap.trace K (Algebra.adjoin K ({x} : Set A))
        (LinearMap.mulLeft K ⟨x, Algebra.self_mem_adjoin_singleton K x⟩) := by
  rfl

/-- Unconditionally for any element `x` of any `K`-algebra `A`, `Algebra.elementTrace K x` equals
`-(minpoly K x).nextCoeff`. -/
theorem elementTrace_eq_neg_nextCoeff (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    (x : A) : elementTrace K x = -(minpoly K x).nextCoeff := by
  classical
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · rw [elementTrace_def, minpoly_eq_one_of_subsingleton, nextCoeff_one_eq_zero, neg_zero]
    have : Subsingleton (Algebra.adjoin K ({x} : Set A)) := inferInstance
    let b : Module.Basis Empty K (Algebra.adjoin K ({x} : Set A)) :=
      Module.Basis.empty (Algebra.adjoin K ({x} : Set A))
    rw [LinearMap.trace_eq_matrix_trace K b]
    simp
  · by_cases hx : IsIntegral K x
    · let B := Algebra.adjoin K ({x} : Set A)
      let pb := adjoinSingletonPowerBasis hx
      have hfree : Module.Free K B := Module.Free.of_basis pb.basis
      have hfin : Module.Finite K B := Module.Finite.of_basis pb.basis
      have hchar :
          (LinearMap.mulLeft K (⟨x, Algebra.self_mem_adjoin_singleton K x⟩ : B)).charpoly =
            minpoly K x := by
        have hlmul : LinearMap.mulLeft K pb.gen = Algebra.lmul K B pb.gen :=
          LinearMap.ext fun _ ↦ rfl
        change (LinearMap.mulLeft K pb.gen).charpoly = minpoly K x
        rw [hlmul]
        exact (PowerBasis.charpoly_lmul_gen pb).trans
          (minpoly.algHom_eq B.val Subtype.coe_injective pb.gen).symm
      rw [elementTrace_def, LinearMap.trace_eq_matrix_trace K pb.basis,
        Matrix.trace_eq_neg_charpoly_nextCoeff,
        LinearMap.charpoly_toMatrix (LinearMap.mulLeft K _) pb.basis, hchar]
    · rw [elementTrace_def, minpoly.eq_zero hx, nextCoeff_zero_eq_zero, neg_zero]
      let B := Algebra.adjoin K ({x} : Set A)
      have hnotfin : ¬ Module.Finite K B := fun hfin ↦
        hx ((isIntegral_algHom_iff B.val Subtype.coe_injective).mpr
          (Algebra.IsIntegral.isIntegral (⟨x, Algebra.self_mem_adjoin_singleton K x⟩ : B)))
      have htr0 : LinearMap.trace K B = 0 :=
        TauCeti.LinearMap.trace_eq_zero_of_not_finite hnotfin
      exact DFunLike.congr_fun htr0 _

/-- In a nontrivial `K`-algebra `A`, the element trace of a base scalar `algebraMap K A c` is `c`.
-/
@[simp]
theorem elementTrace_algebraMap (K : Type*) {A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] (c : K) : elementTrace K (algebraMap K A c) = c := by
  rw [elementTrace_eq_neg_nextCoeff,
    minpoly.eq_X_sub_C_of_algebraMap_inj c (algebraMap K A).injective,
    Polynomial.nextCoeff_X_sub_C, neg_neg]

/-- The element trace of `0 : A` is `0`. -/
@[simp]
theorem elementTrace_zero (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] :
    elementTrace K (0 : A) = 0 := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · simp [elementTrace_eq_neg_nextCoeff, minpoly_eq_one_of_subsingleton, nextCoeff_one_eq_zero]
  · simpa using elementTrace_algebraMap K (A := A) 0

/-- In a nontrivial `K`-algebra `A`, `elementTrace K (1 : A) = 1`. -/
@[simp]
theorem elementTrace_one (K : Type*) {A : Type*} [Field K] [Ring A] [Nontrivial A] [Algebra K A] :
    elementTrace K (1 : A) = 1 := by
  simpa using elementTrace_algebraMap K (A := A) 1

/-- Over `AlgebraicClosure K`, `algebraMap K (AlgebraicClosure K) (elementTrace K x)` equals the
multiset sum of the roots of `(minpoly K x).map (algebraMap K (AlgebraicClosure K))`. -/
theorem elementTrace_eq_sum_roots_algebraicClosure (K : Type*) {A : Type*} [Field K] [Ring A]
    [Algebra K A] (x : A) :
    algebraMap K (AlgebraicClosure K) (elementTrace K x) =
      ((minpoly K x).map (algebraMap K (AlgebraicClosure K))).roots.sum := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · simp [elementTrace_eq_neg_nextCoeff, minpoly_eq_one_of_subsingleton, nextCoeff_one_eq_zero]
  · by_cases hx : IsIntegral K x
    · have hmonic : ((minpoly K x).map (algebraMap K (AlgebraicClosure K))).Monic :=
        (minpoly.monic hx).map (algebraMap K (AlgebraicClosure K))
      have hsplits : ((minpoly K x).map (algebraMap K (AlgebraicClosure K))).Splits :=
        IsAlgClosed.splits _
      rw [elementTrace_eq_neg_nextCoeff, map_neg,
        ← Polynomial.nextCoeff_map (algebraMap K (AlgebraicClosure K)).injective,
        hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonic, neg_neg]
    · simp [elementTrace_eq_neg_nextCoeff, minpoly.eq_zero hx, nextCoeff_zero_eq_zero]

/-- Finite multiset sums preserve integrality over a commutative ring. -/
private theorem isIntegral_multiset_sum {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (s : Multiset S) (hs : ∀ x ∈ s, IsIntegral R x) : IsIntegral R s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using isIntegral_zero
  | cons a t ih =>
      rw [Multiset.sum_cons]
      exact (hs a (Multiset.mem_cons_self a t)).add
        (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))

/-- If `θ : A` is a multiplicative torsion element satisfying `θ ^ n = 1` for some `1 ≤ n`, then
`θ` is algebraic of minimal-polynomial degree at most `n` over `K`, and the image of
`Algebra.elementTrace K θ` in `AlgebraicClosure K` is integral over `ℤ`. -/
theorem isIntegral_int_elementTrace_of_pow_eq_one (K : Type*) {A : Type*} [Field K] [Ring A]
    [Algebra K A] {θ : A} {n : ℕ} (hn : 1 ≤ n) (hθ : θ ^ n = 1) :
    (minpoly K θ).natDegree ≤ n ∧
      IsIntegral ℤ (algebraMap K (AlgebraicClosure K) (elementTrace K θ)) := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨by simp [minpoly_eq_one_of_subsingleton], ?_⟩
    simpa [elementTrace_eq_neg_nextCoeff, minpoly_eq_one_of_subsingleton, nextCoeff_one_eq_zero]
      using (isIntegral_zero : IsIntegral ℤ (0 : AlgebraicClosure K))
  have hmonic : (X ^ n - 1 : K[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn)
  have haeval : aeval θ (X ^ n - 1 : K[X]) = 0 := by simp [hθ]
  have hdvd : minpoly K θ ∣ (X ^ n - 1 : K[X]) := minpoly.dvd K θ haeval
  have hdeg : (minpoly K θ).natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd hdvd hmonic.ne_zero).trans
      (by simpa using (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : K))).le)
  refine ⟨hdeg, ?_⟩
  rw [elementTrace_eq_sum_roots_algebraicClosure]
  have hdvd_map :
      (minpoly K θ).map (algebraMap K (AlgebraicClosure K)) ∣
        (X ^ n - 1 : (AlgebraicClosure K)[X]) := by
    simpa using Polynomial.map_dvd (algebraMap K (AlgebraicClosure K)) hdvd
  refine isIntegral_multiset_sum _ fun α hα ↦ ?_
  have hroot_min :
      Polynomial.IsRoot ((minpoly K θ).map (algebraMap K (AlgebraicClosure K))) α :=
    Polynomial.isRoot_of_mem_roots hα
  obtain ⟨q, hq⟩ := hdvd_map
  have hroot_pow : Polynomial.eval α (X ^ n - 1 : (AlgebraicClosure K)[X]) = 0 := by
    rw [hq, Polynomial.eval_mul, hroot_min.eq_zero, zero_mul]
  refine ⟨(X ^ n - 1 : ℤ[X]), Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn), ?_⟩
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hroot_pow

end Algebra
