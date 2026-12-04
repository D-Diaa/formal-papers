/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.SpectralResidue
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
public import TauCeti.Algebra.Module.LinearMap.Index

import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.BoundedPhase
import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.IndexTransgression
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

/-!
# Connes--Moscovici Local Index Formula, Compressed Chiral Dirac Index, and $K_0$-Integrality

This module formalizes the Connes--Moscovici local index theorem for unital even regular finitely
summable spectral triples $(\mathcal{A}, \mathcal{H}, D, \gamma)$ with discrete dimension spectrum
and separable $C^*$-closure, together with its algebraic Fredholm and compressed chiral Dirac
operator infrastructure, its standard consequences (uniqueness of the local residue cocycle,
two-term dimension-$\le 2$ local index formula, dimension-$0$ formula, integrality,
$K_0$-divisibility obstructions under dense matrix spectral invariance, and Sz.-Nagy norm
stability), and base-case witnesses and hypothesis-sharpness counterexamples.

## Main declarations

* Algebraic Fredholm maps and $C^*$-closure:
  `TauCeti.IsFredholmLinearMap`, `TauCeti.isFredholmLinearMap_of_finiteDimensional`,
  `TauCeti.isFredholmLinearMap_zero_iff`, `TauCeti.index_eq_finrank_sub_of_finiteDimensional`,
  `TauCeti.SpectralTriple.cstarClosure`,
  `TauCeti.SpectralTriple.separableSpace_cstarClosure_of_finiteDimensional`.
* Compressed chiral Dirac operator $e (D_+ \otimes 1_r) e$:
  `TauCeti.SpectralTriple.matrixLinearMap`, `TauCeti.EvenSpectralTriple.chiralPlusDomain`,
  `TauCeti.EvenSpectralTriple.chiralMinusProj`, `TauCeti.EvenSpectralTriple.compressedPlusDomain`,
  `TauCeti.EvenSpectralTriple.compressedMinusSpace`,
  `TauCeti.EvenSpectralTriple.compressedChiralDirac`,
  `TauCeti.EvenSpectralTriple.index_compressedChiralDirac_finOne_of_grading_eq_one`,
  `TauCeti.EvenSpectralTriple.index_compressedChiralDirac_finTwo_of_diag_grading`.
* $K_0$-pairing helpers: `TauCeti.not_divisible_of_intValued_k0Hom`,
  `TauCeti.ne_zero_of_k0Hom_ne_int_mul`, `TauCeti.k0Hom_k0OfProj_map_eq_of_norm_sub_lt_one`.
* Main theorem: `TauCeti.connes_moscovici_local_index`.
* Corollaries: `TauCeti.existsUnique_connesMoscoviciCocycle`,
  `TauCeti.connesMoscovici_index_eq_chernConnesPairing`,
  `TauCeti.connesMoscovici_two_dim_local_index`, `TauCeti.connesMoscovici_zero_dim_local_index`,
  `TauCeti.exists_intValued_k0Pairing_with_divisibility_obstruction`.
* Base-case witnesses and sharpness counterexamples:
  `TauCeti.connesMoscovici_posGradingFinOne_pureZFC`,
  `TauCeti.connesMoscovici_zeroDiracFinTwo_pureZFC`,
  `TauCeti.sharpness_compactResolvent_zero_l2_pureZFC`,
  `TauCeti.sharpness_holomorphicClosure_polynomial_circle_pureZFC`,
  `TauCeti.sharpness_trivialGrading_forces_dirac_zero_pureZFC`.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap PaperLib
open scoped Matrix ComplexOrder lp

namespace TauCeti

/-! ### 1. standard Lean axioms Algebraic Fredholm Maps, $C^*$-Closure, and Compressed Chiral
Dirac Operator -/

section AlgebraicFredholm

variable {R V W : Type*} [DivisionRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A linear map `T : V →ₗ[R] W` over a division ring `R` is **algebraically Fredholm** if both
its kernel `LinearMap.ker T` and cokernel `W ⧸ LinearMap.range T` are finite-dimensional. Its
Fredholm index is Mathlib's `LinearMap.index T`. -/
def IsFredholmLinearMap (T : V →ₗ[R] W) : Prop :=
  FiniteDimensional R (LinearMap.ker T) ∧ FiniteDimensional R (W ⧸ LinearMap.range T)

theorem isFredholmLinearMap_def (T : V →ₗ[R] W) :
    IsFredholmLinearMap T =
      (FiniteDimensional R (LinearMap.ker T) ∧
        FiniteDimensional R (W ⧸ LinearMap.range T)) := by
  rw [IsFredholmLinearMap]

@[simp, grind =] theorem isFredholmLinearMap_iff (T : V →ₗ[R] W) :
    IsFredholmLinearMap T ↔
      FiniteDimensional R (LinearMap.ker T) ∧ FiniteDimensional R (W ⧸ LinearMap.range T) :=
  Iff.rfl

/-- Every linear map between finite-dimensional vector spaces is algebraically Fredholm. -/
theorem isFredholmLinearMap_of_finiteDimensional [FiniteDimensional R V] [FiniteDimensional R W]
    (T : V →ₗ[R] W) : IsFredholmLinearMap T :=
  ⟨inferInstance, inferInstance⟩

/-- Every linear map between subsingleton vector spaces is algebraically Fredholm. -/
theorem isFredholmLinearMap_of_subsingleton [Subsingleton V] [Subsingleton W] (T : V →ₗ[R] W) :
    IsFredholmLinearMap T :=
  isFredholmLinearMap_of_finiteDimensional T

/-- Every bijective linear map is algebraically Fredholm. -/
theorem isFredholmLinearMap_of_bijective {T : V →ₗ[R] W} (hT : Function.Bijective T) :
    IsFredholmLinearMap T := by
  rw [isFredholmLinearMap_iff, LinearMap.ker_eq_bot.mpr hT.injective,
    LinearMap.range_eq_top.mpr hT.surjective]
  exact ⟨inferInstance, inferInstance⟩

/-- Between finite-dimensional vector spaces, the Fredholm index of any linear map depends only on
the dimensions of the domain and codomain: `T.index = dim V - dim W`. -/
theorem index_eq_finrank_sub_of_finiteDimensional [FiniteDimensional R V] [FiniteDimensional R W]
    (T : V →ₗ[R] W) :
    T.index = (Module.finrank R V : ℤ) - (Module.finrank R W : ℤ) := by
  have hdom : Module.finrank R (LinearMap.range T) + Module.finrank R (LinearMap.ker T) =
      Module.finrank R V := LinearMap.finrank_range_add_finrank_ker T
  have hcod : Module.finrank R (W ⧸ LinearMap.range T) + Module.finrank R (LinearMap.range T) =
      Module.finrank R W := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
  rw [LinearMap.index_eq_finrank_sub]
  omega

end AlgebraicFredholm

/-- The zero linear map `0 : V →ₗ[R] W` is algebraically Fredholm iff both `V` and `W` are
finite-dimensional. -/
theorem isFredholmLinearMap_zero_iff {R : Type*} [DivisionRing R]
    (V W : Type*) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] :
    IsFredholmLinearMap (0 : V →ₗ[R] W) ↔
      FiniteDimensional R V ∧ FiniteDimensional R W := by
  rw [isFredholmLinearMap_iff, LinearMap.ker_zero, LinearMap.range_zero]
  refine ⟨fun ⟨hV, hW⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩⟩
  exact ⟨(Submodule.topEquiv (R := R) (M := V)).finiteDimensional,
    (Submodule.quotEquivOfEqBot (⊥ : Submodule R W) rfl).finiteDimensional⟩

section CStarClosureAndCompressedDirac

variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace SpectralTriple

/-- The norm closure $\overline{\pi(\mathcal{A})} \subseteq \mathcal{B}(H)$ of the representation
range of a spectral triple as a closed non-unital `⋆`-subalgebra of `H →L[ℂ] H`. -/
def cstarClosure [NonUnitalSemiring A] [Module ℂ A] [Star A] (S : SpectralTriple A H) :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) :=
  S.rep.range.topologicalClosure

theorem cstarClosure_def [NonUnitalSemiring A] [Module ℂ A] [Star A] (S : SpectralTriple A H) :
    S.cstarClosure = S.rep.range.topologicalClosure := by
  rw [cstarClosure]

@[simp, grind =] theorem mem_cstarClosure_iff [NonUnitalSemiring A] [Module ℂ A] [Star A]
    (S : SpectralTriple A H) {T : H →L[ℂ] H} :
    T ∈ S.cstarClosure ↔ T ∈ closure (Set.range S.rep) :=
  Iff.rfl

/-- Every represented element `S.rep a` lies in `S.cstarClosure`. -/
theorem rep_mem_cstarClosure [NonUnitalSemiring A] [Module ℂ A] [Star A]
    (S : SpectralTriple A H) (a : A) : S.rep a ∈ S.cstarClosure :=
  subset_closure ⟨a, rfl⟩

/-- `S.cstarClosure` is norm-closed in `H →L[ℂ] H`. -/
theorem isClosed_cstarClosure [NonUnitalSemiring A] [Module ℂ A] [Star A]
    (S : SpectralTriple A H) : IsClosed (S.cstarClosure : Set (H →L[ℂ] H)) :=
  isClosed_closure

/-- On a finite-dimensional Hilbert space, `S.cstarClosure` is separable. -/
theorem separableSpace_cstarClosure_of_finiteDimensional [NonUnitalSemiring A] [Module ℂ A]
    [Star A] [FiniteDimensional ℂ H] (S : SpectralTriple A H) :
    TopologicalSpace.SeparableSpace S.cstarClosure := by
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  have : SecondCountableTopology (H →L[ℂ] H) := inferInstance
  infer_instance

/-- Matrix amplification action of `X : Matrix (Fin r) (Fin r) A` on `Fin r → H` via `S.rep`. -/
def matrixLinearMap [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] (S : SpectralTriple A H)
    (r : ℕ) (X : Matrix (Fin r) (Fin r) A) : (Fin r → H) →ₗ[ℂ] (Fin r → H) where
  toFun v i := ∑ j : Fin r, S.rep (X i j) (v j)
  map_add' u v := by ext i; simp [Finset.sum_add_distrib]
  map_smul' c v := by ext i; simp [Finset.smul_sum]

@[simp, grind =] theorem matrixLinearMap_apply [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    (S : SpectralTriple A H) (r : ℕ) (X : Matrix (Fin r) (Fin r) A)
    (v : Fin r → H) (i : Fin r) :
    S.matrixLinearMap r X v i = ∑ j : Fin r, S.rep (X i j) (v j) := by
  rw [matrixLinearMap]; rfl

@[simp] theorem matrixLinearMap_zero [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    (S : SpectralTriple A H) (r : ℕ) :
    S.matrixLinearMap r (0 : Matrix (Fin r) (Fin r) A) = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp [matrixLinearMap_apply]

/-- When `S.rep 1 = 1`, the identity matrix acts as `LinearMap.id` on `Fin r → H`. -/
theorem matrixLinearMap_one [Semiring A] [Module ℂ A] [Star A] (S : SpectralTriple A H)
    (h1 : S.rep 1 = 1) (r : ℕ) :
    S.matrixLinearMap r (1 : Matrix (Fin r) (Fin r) A) = LinearMap.id := by
  classical
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp only [matrixLinearMap_apply, Matrix.one_apply, LinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · simp [h1]
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- On a finite-dimensional Hilbert space, `S.dirac.domain = ⊤` (since every dense subspace of a
finite-dimensional normed space is the whole space). -/
theorem dirac_domain_eq_top_of_finiteDimensional [NonUnitalNonAssocSemiring A] [Module ℂ A]
    [Star A] [FiniteDimensional ℂ H] (S : SpectralTriple A H) :
    S.dirac.domain = ⊤ := by
  have hcl : IsClosed (S.dirac.domain : Set H) := S.dirac.domain.isClosed_of_finiteDimensional
  have htop : (S.dirac.domain : Set H) = Set.univ := by
    rw [← hcl.closure_eq, S.dense_domain.closure_eq]
  exact SetLike.ext' htop

end SpectralTriple

namespace EvenSpectralTriple

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]

/-- Positive chiral Dirac domain $\mathrm{Dom}(D_+) \otimes \mathbb{C}^r \subseteq H^r$, consisting
of tuples `v : Fin r → H` with each `v i ∈ E.dirac.domain` and `E.grading (v i) = v i`. -/
def chiralPlusDomain (E : EvenSpectralTriple A H) (r : ℕ) : Submodule ℂ (Fin r → H) where
  carrier := {v | ∀ i : Fin r, v i ∈ E.dirac.domain ∧ E.grading (v i) = v i}
  zero_mem' _ := ⟨E.dirac.domain.zero_mem, map_zero E.grading⟩
  add_mem' hu hv i := ⟨E.dirac.domain.add_mem (hu i).1 (hv i).1, by simp [(hu i).2, (hv i).2]⟩
  smul_mem' c _ hv i := ⟨E.dirac.domain.smul_mem c (hv i).1, by simp [(hv i).2]⟩

@[simp, grind =] theorem mem_chiralPlusDomain_iff (E : EvenSpectralTriple A H) (r : ℕ)
    {v : Fin r → H} :
    v ∈ E.chiralPlusDomain r ↔
      ∀ i : Fin r, v i ∈ E.dirac.domain ∧ E.grading (v i) = v i := Iff.rfl

/-- Algebraic negative-chirality projection $\frac{1}{2}(1 - \gamma) : H \to H$ onto $H_-$. -/
def chiralMinusProj (E : EvenSpectralTriple A H) : H →ₗ[ℂ] H :=
  (2⁻¹ : ℂ) • (LinearMap.id - (E.grading : H →ₗ[ℂ] H))

theorem chiralMinusProj_def (E : EvenSpectralTriple A H) :
    E.chiralMinusProj = (2⁻¹ : ℂ) • (LinearMap.id - (E.grading : H →ₗ[ℂ] H)) := by
  rw [chiralMinusProj]

@[simp, grind =] theorem chiralMinusProj_apply (E : EvenSpectralTriple A H) (x : H) :
    E.chiralMinusProj x = (2⁻¹ : ℂ) • (x - E.grading x) := by
  rw [chiralMinusProj_def]; rfl

/-- The negative-chirality projection acts as the identity on the `-1`-eigenspace of `E.grading`. -/
theorem chiralMinusProj_eq_self_of_grading_eq_neg (E : EvenSpectralTriple A H) {x : H}
    (hx : E.grading x = -x) : E.chiralMinusProj x = x := by
  rw [chiralMinusProj_apply, hx, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]; norm_num

/-- Oddness of `E.dirac`: if `E.grading x = x` on `E.dirac.domain`, then
`E.grading (E.dirac x) = -E.dirac x`. -/
theorem grading_dirac_of_grading_eq_self (E : EvenSpectralTriple A H) {x : E.dirac.domain}
    (hx : E.grading x = x) : E.grading (E.dirac x) = -E.dirac x := by
  have h := E.dirac_grading x
  have hgx : (⟨E.grading x, E.grading_mem_domain x⟩ : E.dirac.domain) = x := Subtype.ext hx
  rw [hgx] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Compressed positive chiral domain $e(\mathrm{Dom}(D_+) \otimes \mathbb{C}^r)$ for a matrix
`e : Matrix (Fin r) (Fin r) A`. -/
def compressedPlusDomain (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) : Submodule ℂ (Fin r → H) :=
  E.chiralPlusDomain r ⊓ LinearMap.range (E.toSpectralTriple.matrixLinearMap r e)

theorem compressedPlusDomain_def (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) :
    E.compressedPlusDomain r e =
      E.chiralPlusDomain r ⊓ LinearMap.range (E.toSpectralTriple.matrixLinearMap r e) := by
  rw [compressedPlusDomain]

@[simp, grind =] theorem mem_compressedPlusDomain_iff (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) {v : Fin r → H} :
    v ∈ E.compressedPlusDomain r e ↔
      (∀ i : Fin r, v i ∈ E.dirac.domain ∧ E.grading (v i) = v i) ∧
        v ∈ LinearMap.range (E.toSpectralTriple.matrixLinearMap r e) := Iff.rfl

/-- Compressed negative chiral target space $e(H_- \otimes \mathbb{C}^r)$ for a matrix
`e : Matrix (Fin r) (Fin r) A`. -/
def compressedMinusSpace (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) : Submodule ℂ (Fin r → H) :=
  LinearMap.range ((E.toSpectralTriple.matrixLinearMap r e).comp
    (LinearMap.pi fun i ↦ E.chiralMinusProj.comp (LinearMap.proj i)))

theorem compressedMinusSpace_def (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) :
    E.compressedMinusSpace r e =
      LinearMap.range ((E.toSpectralTriple.matrixLinearMap r e).comp
        (LinearMap.pi fun i ↦ E.chiralMinusProj.comp (LinearMap.proj i))) := by
  rw [compressedMinusSpace]

@[simp, grind =] theorem mem_compressedMinusSpace_iff (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) {w : Fin r → H} :
    w ∈ E.compressedMinusSpace r e ↔
      ∃ u : Fin r → H,
        E.toSpectralTriple.matrixLinearMap r e (fun i ↦ E.chiralMinusProj (u i)) = w := Iff.rfl

/-- The **compressed chiral Dirac operator**
$e(D_+ \otimes 1_r)e : e(\mathrm{Dom}(D_+) \otimes \mathbb{C}^r) \to e(H_- \otimes \mathbb{C}^r)$
associated with an even spectral triple `E` and matrix `e : Matrix (Fin r) (Fin r) A`. -/
def compressedChiralDirac (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) :
    E.compressedPlusDomain r e →ₗ[ℂ] E.compressedMinusSpace r e where
  toFun v :=
    ⟨E.toSpectralTriple.matrixLinearMap r e
        fun i ↦ E.chiralMinusProj
          (E.dirac ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩),
      ⟨fun i ↦ E.dirac ⟨v.1 i,
        (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩, rfl⟩⟩
  map_add' u v := by
    apply Subtype.ext
    have hfun : (fun i : Fin r ↦ E.chiralMinusProj (E.dirac
          ⟨(u + v).1 i, (((E.mem_compressedPlusDomain_iff r e).mp (u + v).2).1 i).1⟩)) =
        (fun i : Fin r ↦ E.chiralMinusProj (E.dirac
          ⟨u.1 i, (((E.mem_compressedPlusDomain_iff r e).mp u.2).1 i).1⟩)) +
          fun i : Fin r ↦ E.chiralMinusProj (E.dirac
            ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩) := by
      ext i
      have hd : E.dirac
            ⟨(u + v).1 i, (((E.mem_compressedPlusDomain_iff r e).mp (u + v).2).1 i).1⟩ =
          E.dirac ⟨u.1 i, (((E.mem_compressedPlusDomain_iff r e).mp u.2).1 i).1⟩ +
            E.dirac ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩ :=
        E.dirac.map_add ⟨u.1 i, (((E.mem_compressedPlusDomain_iff r e).mp u.2).1 i).1⟩
          ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩
      rw [Pi.add_apply, hd, map_add]
    exact (congrArg (E.toSpectralTriple.matrixLinearMap r e) hfun).trans
      (map_add (E.toSpectralTriple.matrixLinearMap r e) _ _)
  map_smul' c v := by
    apply Subtype.ext
    have hfun : (fun i : Fin r ↦ E.chiralMinusProj (E.dirac
          ⟨(c • v).1 i, (((E.mem_compressedPlusDomain_iff r e).mp (c • v).2).1 i).1⟩)) =
        c • fun i : Fin r ↦ E.chiralMinusProj (E.dirac
          ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩) := by
      ext i
      have hd : E.dirac
            ⟨(c • v).1 i, (((E.mem_compressedPlusDomain_iff r e).mp (c • v).2).1 i).1⟩ =
          c • E.dirac ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩ :=
        E.dirac.map_smul c ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩
      rw [Pi.smul_apply, hd, map_smul]
    exact (congrArg (E.toSpectralTriple.matrixLinearMap r e) hfun).trans
      (map_smul (E.toSpectralTriple.matrixLinearMap r e) c _)

/-- Underlying vector value of `E.compressedChiralDirac r e`: since `D` anticommutes with `γ`,
`E.dirac` already maps `H_+ ∩ Dom(D)` into `H_-`. -/
@[simp, grind =] theorem compressedChiralDirac_apply (E : EvenSpectralTriple A H) (r : ℕ)
    (e : Matrix (Fin r) (Fin r) A) (v : E.compressedPlusDomain r e) :
    (E.compressedChiralDirac r e v : Fin r → H) =
      E.toSpectralTriple.matrixLinearMap r e
        fun i ↦ E.dirac ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩ := by
  change E.toSpectralTriple.matrixLinearMap r e
      (fun i ↦ E.chiralMinusProj
        (E.dirac ⟨v.1 i, (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).1⟩)) = _
  congr 1; funext i
  exact E.chiralMinusProj_eq_self_of_grading_eq_neg
    (E.grading_dirac_of_grading_eq_self (((E.mem_compressedPlusDomain_iff r e).mp v.2).1 i).2)

/-- At matrix size `r = 0`, `E.compressedChiralDirac 0 e` is Fredholm. -/
theorem isFredholmLinearMap_compressedChiralDirac_zero (E : EvenSpectralTriple A H)
    (e : Matrix (Fin 0) (Fin 0) A) : IsFredholmLinearMap (E.compressedChiralDirac 0 e) :=
  isFredholmLinearMap_of_subsingleton _

/-- At matrix size `r = 0`, `E.compressedChiralDirac 0 e` has Fredholm index `0`. -/
@[simp] theorem index_compressedChiralDirac_zero (E : EvenSpectralTriple A H)
    (e : Matrix (Fin 0) (Fin 0) A) : (E.compressedChiralDirac 0 e).index = 0 := by
  rw [LinearMap.index_eq_finrank_sub]
  simp [Module.finrank_zero_of_subsingleton]

/-- On a finite-dimensional Hilbert space, `E.compressedChiralDirac r e` is Fredholm. -/
theorem isFredholmLinearMap_compressedChiralDirac_of_finiteDimensional [FiniteDimensional ℂ H]
    (E : EvenSpectralTriple A H) (r : ℕ) (e : Matrix (Fin r) (Fin r) A) :
    IsFredholmLinearMap (E.compressedChiralDirac r e) :=
  isFredholmLinearMap_of_finiteDimensional _

/-- If `E.dirac` vanishes everywhere on `E.dirac.domain`, then `E.compressedChiralDirac r e = 0`. -/
theorem compressedChiralDirac_eq_zero_of_dirac_eq_zero (E : EvenSpectralTriple A H)
    (hD : ∀ x : E.dirac.domain, E.dirac x = 0) (r : ℕ) (e : Matrix (Fin r) (Fin r) A) :
    E.compressedChiralDirac r e = 0 := by
  ext v i
  simp [compressedChiralDirac_apply, hD]

/-- **Under standard Lean axioms, compressed Dirac index on `EuclideanSpace ℂ (Fin 1)` with
positive grading**:
for any unital even spectral triple `E` on `EuclideanSpace ℂ (Fin 1)` with `E.grading = 1`,
`E.compressedChiralDirac r 1` is Fredholm of index `r`. -/
theorem index_compressedChiralDirac_finOne_of_grading_eq_one
    (E : EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 1)))
    (h1 : E.rep 1 = 1) (hγ : E.grading = 1) (r : ℕ) :
    IsFredholmLinearMap (E.compressedChiralDirac r 1) ∧
      (E.compressedChiralDirac r 1).index = (r : ℤ) := by
  have hdom : E.dirac.domain = ⊤ := E.toSpectralTriple.dirac_domain_eq_top_of_finiteDimensional
  have htop : E.compressedPlusDomain r 1 = ⊤ := by
    rw [compressedPlusDomain_def, E.toSpectralTriple.matrixLinearMap_one h1,
      LinearMap.range_id, inf_top_eq]
    ext v
    simp only [mem_chiralPlusDomain_iff, hdom, Submodule.mem_top, hγ, one_apply_eq_self,
      and_self, implies_true]
  have hbot : E.compressedMinusSpace r 1 = ⊥ := by
    ext w
    simp only [mem_compressedMinusSpace_iff, Submodule.mem_bot]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hw ↦ ⟨0, by
      have h0 : (fun i : Fin r ↦
          E.chiralMinusProj ((0 : Fin r → EuclideanSpace ℂ (Fin 1)) i)) = 0 := by
        ext i; simp
      rw [h0, map_zero, hw]⟩⟩
    have h0 : (fun i : Fin r ↦ E.chiralMinusProj (u i)) = 0 := by
      ext i; simp [chiralMinusProj_apply, hγ]
    rw [h0, map_zero] at hu
    exact hu.symm
  have hplus : Module.finrank ℂ (E.compressedPlusDomain r 1) = r := by
    rw [htop, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, finrank_euclideanSpace_fin, mul_one]
  have hminus : Module.finrank ℂ (E.compressedMinusSpace r 1) = 0 := by rw [hbot, finrank_bot]
  refine ⟨E.isFredholmLinearMap_compressedChiralDirac_of_finiteDimensional r 1, ?_⟩
  rw [index_eq_finrank_sub_of_finiteDimensional, hplus, hminus]
  simp

private lemma diag_grading_apply (x : EuclideanSpace ℂ (Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]) x) 0 = x 0 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]) x) 1 = -x 1 := by
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- **Under standard Lean axioms, compressed Dirac index on `EuclideanSpace ℂ (Fin 2)` with
balanced grading**:
for any unital even spectral triple `E` on `EuclideanSpace ℂ (Fin 2)` with
`E.grading = diag(1, -1)`, `E.compressedChiralDirac r 1` is Fredholm of index `0`. -/
theorem index_compressedChiralDirac_finTwo_of_diag_grading
    (E : EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 2)))
    (h1 : E.rep 1 = 1)
    (hγ : E.grading = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]))
    (r : ℕ) :
    IsFredholmLinearMap (E.compressedChiralDirac r 1) ∧
      (E.compressedChiralDirac r 1).index = 0 := by
  have hdom : E.dirac.domain = ⊤ := E.toSpectralTriple.dirac_domain_eq_top_of_finiteDimensional
  have hgx : ∀ x : EuclideanSpace ℂ (Fin 2),
      E.grading x 0 = x 0 ∧ E.grading x 1 = -x 1 := fun x ↦ by
    rw [hγ]; exact diag_grading_apply x
  let ePlus : E.compressedPlusDomain r 1 ≃ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun v i ↦ v.1 i 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦
        ⟨fun i ↦ WithLp.toLp 2 ![c i, 0], by
          rw [mem_compressedPlusDomain_iff, E.toSpectralTriple.matrixLinearMap_one h1,
            LinearMap.range_id]
          refine ⟨fun i ↦ ⟨by rw [hdom]; exact Submodule.mem_top, ?_⟩, Submodule.mem_top⟩
          ext k
          fin_cases k
          · exact (hgx _).1
          · change E.grading (WithLp.toLp 2 ![c i, 0]) 1 = (WithLp.toLp 2 ![c i, 0] : _) 1
            rw [(hgx _).2]; simp⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; ext i k
        fin_cases k
        · rfl
        · have hv := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1)
            (((E.mem_compressedPlusDomain_iff r 1).mp v.2).1 i).2
          rw [(hgx _).2] at hv
          have h2 : (2 : ℂ) * v.1 i 1 = 0 := by linear_combination -hv
          have h0 : v.1 i 1 = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
          simp [h0]
      right_inv := fun _ ↦ by ext i; rfl }
  let eMinus : E.compressedMinusSpace r 1 ≃ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun w i ↦ w.1 i 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦
        ⟨fun i ↦ WithLp.toLp 2 ![0, c i], by
          rw [mem_compressedMinusSpace_iff, E.toSpectralTriple.matrixLinearMap_one h1]
          refine ⟨fun i ↦ WithLp.toLp 2 ![0, c i], ?_⟩
          ext i k
          simp only [LinearMap.id_apply, chiralMinusProj_apply, PiLp.smul_apply, PiLp.sub_apply]
          fin_cases k
          · change (2⁻¹ : ℂ) * (0 - E.grading (WithLp.toLp 2 ![0, c i]) 0) = 0
            rw [(hgx _).1]; simp
          · change (2⁻¹ : ℂ) * (c i - E.grading (WithLp.toLp 2 ![0, c i]) 1) = c i
            rw [(hgx _).2]; change (2⁻¹ : ℂ) * (c i - -c i) = c i; ring⟩
      left_inv := fun w ↦ by
        obtain ⟨u, hu⟩ := (E.mem_compressedMinusSpace_iff r 1).mp w.2
        rw [E.toSpectralTriple.matrixLinearMap_one h1, LinearMap.id_apply] at hu
        apply Subtype.ext; ext i k
        fin_cases k
        · have hw0 := congrArg (fun f : Fin r → EuclideanSpace ℂ (Fin 2) ↦ f i 0) hu.symm
          simp only [chiralMinusProj_apply, PiLp.smul_apply, PiLp.sub_apply,
            (hgx _).1, sub_self, smul_zero] at hw0
          simp [hw0]
        · rfl
      right_inv := fun _ ↦ by ext i; rfl }
  have hplus : Module.finrank ℂ (E.compressedPlusDomain r 1) = r := by
    rw [ePlus.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
  have hminus : Module.finrank ℂ (E.compressedMinusSpace r 1) = r := by
    rw [eMinus.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
  refine ⟨E.isFredholmLinearMap_compressedChiralDirac_of_finiteDimensional r 1, ?_⟩
  rw [index_eq_finrank_sub_of_finiteDimensional, hplus, hminus, sub_self]

end EvenSpectralTriple

end CStarClosureAndCompressedDirac

section StandardAxiomsK0Helpers

/-- **Under standard Lean axioms, divisibility obstruction**: if an additive homomorphism
`Λ : StarProjection.OrderedK0 A →+ ℂ` takes values in `ℤ ⊆ ℂ` and `Λ x ∉ mℤ`, then `x` is not
divisible by `m` in `StarProjection.OrderedK0 A`. -/
theorem not_divisible_of_intValued_k0Hom {A : Type*} [NonUnitalSemiring A] [StarRing A]
    (Λ : StarProjection.OrderedK0 A →+ ℂ)
    (hint : ∀ y : StarProjection.OrderedK0 A, ∃ n : ℤ, Λ y = (n : ℂ))
    {x : StarProjection.OrderedK0 A} {m : ℤ}
    (hnot : ∀ k : ℤ, Λ x ≠ (m : ℂ) * (k : ℂ)) :
    ¬ ∃ y : StarProjection.OrderedK0 A, x = m • y := by
  rintro ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := hint y
  exact hnot k (by rw [map_zsmul, hk, zsmul_eq_mul])

/-- **Under standard Lean axioms, non-vanishing obstruction**: if `Λ x ∉ mℤ` for an additive
homomorphism
`Λ : StarProjection.OrderedK0 A →+ ℂ`, then `x ≠ 0`. -/
theorem ne_zero_of_k0Hom_ne_int_mul {A : Type*} [NonUnitalSemiring A] [StarRing A]
    (Λ : StarProjection.OrderedK0 A →+ ℂ) {x : StarProjection.OrderedK0 A} {m : ℤ}
    (hnot : ∀ k : ℤ, Λ x ≠ (m : ℂ) * (k : ℂ)) : x ≠ 0 := by
  rintro rfl
  exact hnot 0 (by simp)

/-- **standard Lean axioms Sz.-Nagy invariance for mapped projections**: any additive
homomorphism
`Λ : StarProjection.OrderedK0 A →+ ℂ` assigns equal values to matrix star projections over `𝒜`
whose images in `M_r(A)` satisfy `‖ι(e₁) - ι(e₂)‖ < 1`. -/
theorem k0Hom_k0OfProj_map_eq_of_norm_sub_lt_one {𝒜 A : Type*} [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ι : 𝒜 →⋆ₐ[ℂ] A) (Λ : StarProjection.OrderedK0 A →+ ℂ) {r : ℕ}
    {e₁ e₂ : Matrix (Fin r) (Fin r) 𝒜} (he₁ : IsStarProjection e₁)
    (he₂ : IsStarProjection e₂)
    (hnorm : ‖(CStarMatrix.ofMatrix (e₁.map ι) : CStarMatrix (Fin r) (Fin r) A) -
      CStarMatrix.ofMatrix (e₂.map ι)‖ < 1) :
    Λ (StarProjection.k0OfProj (e₁.map ι)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix ι he₁)) =
      Λ (StarProjection.k0OfProj (e₂.map ι)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix ι he₂)) :=
  congrArg Λ (k0OfProj_eq_of_norm_sub_lt_one
    (StarProjection.MatrixProjection.isStarProjection_map_matrix ι he₁)
    (StarProjection.MatrixProjection.isStarProjection_map_matrix ι he₂) hnorm)

end StandardAxiomsK0Helpers

/-! ### 2. Connes--Moscovici Local Index Formula -/

section LocalIndexFormula

private lemma isFredholm_and_index_compressedChiralDirac_eq_projChiralDirac
    {𝒜 H : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : EvenSpectralTriple 𝒜 H) (r : ℕ) (e : Matrix (Fin r) (Fin r) 𝒜)
    (he : IsStarProjection e) :
    let E_r := ConnesMoscovici.evenMatrixAmplify E r
    let P := ConnesMoscovici.matrixSpectralRep E.toSpectralTriple r e
    let hP_idemp : P * P = P := by
      change ConnesMoscovici.matrixSpectralRep E.toSpectralTriple r e *
          ConnesMoscovici.matrixSpectralRep E.toSpectralTriple r e = _
      rw [← map_mul, he.isIdempotentElem.eq]
    let hγP : Commute E_r.grading P := by
      simpa only [E_r, P, ConnesMoscovici.evenMatrixAmplify_toSpectralTriple,
        ConnesMoscovici.matrixAmplifySpectral_rep] using E_r.commute_grading_rep e
    (FiniteDimensional ℂ (LinearMap.ker (ConnesMoscovici.projChiralDirac E_r P hP_idemp hγP)) ∧
      FiniteDimensional ℂ
        (ConnesMoscovici.projMinusSpace E_r P ⧸
          LinearMap.range (ConnesMoscovici.projChiralDirac E_r P hP_idemp hγP))) →
    IsFredholmLinearMap (E.compressedChiralDirac r e) ∧
      (E.compressedChiralDirac r e).index =
        (ConnesMoscovici.projChiralDirac E_r P hP_idemp hγP).index := by
  intro E_r P hP_idemp hγP ⟨hker, hcoker⟩
  have hPv : ∀ (v : Fin r → H) (i : Fin r),
      P (WithLp.toLp 2 v) i = E.toSpectralTriple.matrixLinearMap r e v i := fun v i ↦ by
    simp [P, ConnesMoscovici.matrixSpectralRep_apply, SpectralTriple.matrixLinearMap_apply]
  have hP_of : ∀ (x : PiLp 2 (fun _ : Fin r ↦ H)) (i : Fin r),
      E.toSpectralTriple.matrixLinearMap r e (WithLp.ofLp x) i = P x i := fun x i ↦ by
    simp [P, ConnesMoscovici.matrixSpectralRep_apply, SpectralTriple.matrixLinearMap_apply]
  have hrange_iff : ∀ v : Fin r → H,
      v ∈ LinearMap.range (E.toSpectralTriple.matrixLinearMap r e) ↔
        P (WithLp.toLp 2 v) = WithLp.toLp 2 v := fun v ↦ by
    constructor
    · rintro ⟨u, rfl⟩
      ext i
      have hu : WithLp.toLp 2 (E.toSpectralTriple.matrixLinearMap r e u) =
          P (WithLp.toLp 2 u) := by
        ext j; exact (hPv u j).symm
      rw [hu, ← mul_apply_eq_comp, hP_idemp]
    · intro hv
      refine ⟨v, funext fun i ↦ ?_⟩
      rw [← hPv]
      exact congrArg (fun x : PiLp 2 (fun _ : Fin r ↦ H) ↦ x i) hv
  have hgrad_apply : ∀ (x : PiLp 2 (fun _ : Fin r ↦ H)) (i : Fin r),
      E_r.grading x i = E.grading (x i) := fun x i ↦ by
    simp [E_r, ConnesMoscovici.evenMatrixAmplify_grading]
  have hdom_iff : ∀ x : PiLp 2 (fun _ : Fin r ↦ H),
      x ∈ E_r.dirac.domain ↔ ∀ i : Fin r, x i ∈ E.dirac.domain := fun x ↦ by
    simp [E_r, ConnesMoscovici.evenMatrixAmplify_toSpectralTriple,
      ConnesMoscovici.matrixAmplifySpectral_dirac]
  let ePlus : E.compressedPlusDomain r e ≃ₗ[ℂ] ConnesMoscovici.projPlusDomain E_r P :=
    { toFun := fun v ↦ ⟨WithLp.toLp 2 v.1, by
        have hv := (E.mem_compressedPlusDomain_iff r e).mp v.2
        refine ⟨(hdom_iff _).mpr fun i ↦ (hv.1 i).1, ?_, (hrange_iff v.1).mp hv.2⟩
        ext i
        rw [hgrad_apply]
        exact (hv.1 i).2⟩
      invFun := fun x ↦ ⟨WithLp.ofLp x.1, by
        have hx := (ConnesMoscovici.mem_projPlusDomain_iff E_r P).mp x.2
        refine ⟨fun i ↦ ⟨(hdom_iff _).mp hx.1 i, ?_⟩, (hrange_iff _).mpr hx.2.2⟩
        have hg := congrArg (fun z : PiLp 2 (fun _ : Fin r ↦ H) ↦ z i) hx.2.1
        rwa [hgrad_apply] at hg⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext (by ext i; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i; rfl) }
  have hminus_grad : ∀ x : H, E.grading (E.chiralMinusProj x) = -E.chiralMinusProj x := fun x ↦ by
    rw [E.chiralMinusProj_apply, map_smul, map_sub]
    have hsq : E.grading (E.grading x) = x := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun E.grading_mul_grading x
    rw [hsq, ← smul_neg, neg_sub]
  let eMinus : E.compressedMinusSpace r e ≃ₗ[ℂ] ConnesMoscovici.projMinusSpace E_r P :=
    { toFun := fun w ↦ ⟨WithLp.toLp 2 w.1, by
        obtain ⟨u, hu⟩ := (E.mem_compressedMinusSpace_iff r e).mp w.2
        refine ⟨?_, (hrange_iff w.1).mp ⟨fun i ↦ E.chiralMinusProj (u i), hu⟩⟩
        let y : PiLp 2 (fun _ : Fin r ↦ H) := WithLp.toLp 2 fun i ↦ E.chiralMinusProj (u i)
        have hwy : WithLp.toLp 2 w.1 = P y := by
          ext i; rw [hPv, hu]
        have hgy : E_r.grading y = -y := by
          ext i; rw [hgrad_apply]; exact hminus_grad (u i)
        have hcomm : E_r.grading (P y) = P (E_r.grading y) := by
          simpa [mul_apply_eq_comp] using DFunLike.congr_fun hγP.eq y
        rw [hwy, hcomm, hgy, map_neg]⟩
      invFun := fun y ↦ ⟨WithLp.ofLp y.1, by
        have hy := (ConnesMoscovici.mem_projMinusSpace_iff E_r P).mp y.2
        refine ⟨WithLp.ofLp y.1, funext fun i ↦ ?_⟩
        have hfun : (fun j ↦ E.chiralMinusProj (y.1 j)) = WithLp.ofLp y.1 :=
          funext fun j ↦ E.chiralMinusProj_eq_self_of_grading_eq_neg (by
            have hg := congrArg (fun z : PiLp 2 (fun _ : Fin r ↦ H) ↦ z j) hy.1
            rwa [hgrad_apply] at hg)
        change E.toSpectralTriple.matrixLinearMap r e (fun j ↦ E.chiralMinusProj (y.1 j)) i =
          y.1 i
        rw [hfun, hP_of, hy.2]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext (by ext i; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i; rfl) }
  have hsq : (eMinus : _ →ₗ[ℂ] _).comp (E.compressedChiralDirac r e) =
      (ConnesMoscovici.projChiralDirac E_r P hP_idemp hγP).comp (ePlus : _ →ₗ[ℂ] _) := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    ext i
    change (E.compressedChiralDirac r e v : Fin r → H) i =
      (ConnesMoscovici.projChiralDirac E_r P hP_idemp hγP (ePlus v) :
        PiLp 2 (fun _ : Fin r ↦ H)) i
    rw [E.compressedChiralDirac_apply, ConnesMoscovici.projChiralDirac_apply_val,
      SpectralTriple.matrixLinearMap_apply, ConnesMoscovici.matrixSpectralRep_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (E.rep (e i j)) ?_
    have hD : E_r.dirac = ConnesMoscovici.matrixDirac E.dirac r := by
      simp only [E_r, ConnesMoscovici.evenMatrixAmplify_toSpectralTriple,
        ConnesMoscovici.matrixAmplifySpectral_dirac]
    have hD_eq : ∀ (D₁ D₂ : PiLp 2 (fun _ : Fin r ↦ H) →ₗ.[ℂ] PiLp 2 (fun _ : Fin r ↦ H))
        (h : D₁ = D₂) (x : D₁.domain), D₁ x = D₂ ⟨x.1, h ▸ x.2⟩ := by
      rintro D _ rfl _; rfl
    have happ := congrArg (fun z : PiLp 2 (fun _ : Fin r ↦ H) ↦ z j)
      (hD_eq E_r.dirac (ConnesMoscovici.matrixDirac E.dirac r) hD ⟨(ePlus v).1, (ePlus v).2.1⟩)
    exact (happ.trans rfl).symm
  let T₁ := E.compressedChiralDirac r e
  let T₂ := ConnesMoscovici.projChiralDirac E_r P hP_idemp hγP
  have hker_eq : LinearMap.ker T₁ = (LinearMap.ker T₂).comap (ePlus : _ →ₗ[ℂ] _) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe, T₁, T₂]
    have hv := LinearMap.congr_fun hsq v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hv
    rw [← hv, map_eq_zero_iff eMinus eMinus.injective]
  have hker₁ : FiniteDimensional ℂ (LinearMap.ker T₁) := by
    let eKer : LinearMap.ker T₁ ≃ₗ[ℂ] LinearMap.ker T₂ :=
      { toFun := fun x ↦ ⟨ePlus x.1, (SetLike.ext_iff.mp hker_eq x.1).mp x.2⟩
        invFun := fun y ↦ ⟨ePlus.symm y.1, by
          rw [hker_eq, Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          exact y.2⟩
        left_inv := fun _ ↦ Subtype.ext (ePlus.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (ePlus.apply_symm_apply _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    exact eKer.symm.finiteDimensional
  have hrange_map : (LinearMap.range T₁).map (eMinus : _ →ₗ[ℂ] _) = LinearMap.range T₂ := by
    rw [← LinearMap.range_comp, hsq, LinearMap.range_comp_of_range_eq_top _ ePlus.range]
  have hcoker₁ : FiniteDimensional ℂ (E.compressedMinusSpace r e ⧸ LinearMap.range T₁) := by
    let eCoker : (E.compressedMinusSpace r e ⧸ LinearMap.range T₁) ≃ₗ[ℂ]
        (ConnesMoscovici.projMinusSpace E_r P ⧸ LinearMap.range T₂) :=
      Submodule.Quotient.equiv (LinearMap.range T₁) (LinearMap.range T₂) eMinus hrange_map
    exact eCoker.symm.finiteDimensional
  refine ⟨⟨hker₁, hcoker₁⟩, ?_⟩
  calc T₁.index = ((eMinus : _ →ₗ[ℂ] _).comp T₁).index :=
        (LinearMap.index_equiv_comp T₁ eMinus).symm
    _ = (T₂.comp (ePlus : _ →ₗ[ℂ] _)).index := congrArg LinearMap.index hsq
    _ = T₂.index := LinearMap.index_comp_equiv T₂ ePlus

/-- **Connes--Moscovici Local Index Formula for Regular Spectral Triples**
(Connes--Moscovici 1995, *Geom. Funct. Anal.* 5(2), 174--243, Thm. II.3;
Higson 2004, *J. Inst. Math. Jussieu* 3, 557--576):
for every unital (`E.rep 1 = 1`) even regular spectral triple `E : EvenSpectralTriple 𝒜 H` of
spectral dimension `≤ p` with discrete dimension spectrum `spec : Set ℂ` and separable
$C^*$-closure `E.toSpectralTriple.cstarClosure`:

1. There exists a normalized even periodic `(b, B)`-cocycle
   `φ : normalizedPeriodicCocycles ℂ 𝒜 ℂ 0` satisfying `IsConnesMoscoviciCocycle E p φ.1`;
2. For every `r ≥ 1` and self-adjoint projection `e : Matrix (Fin r) (Fin r) 𝒜`, the compressed
   chiral Dirac operator `E.compressedChiralDirac r e` is Fredholm and its index satisfies
   `((E.compressedChiralDirac r e).index : ℂ) = chernConnesPairing φ.1 e`;
3. For every unital $C^*$-algebra `A` and dense matrix-spectrally-invariant `⋆`-subalgebra
   inclusion `ι : 𝒜 →⋆ₐ[ℂ] A` (so `E.rep` is contractive for the $C^*$-norm of `A` and extends
   continuously to a bounded Fredholm module over `A`), the pairing extends to an additive
   homomorphism `Λ : StarProjection.OrderedK0 A →+ ℂ` taking values in `ℤ ⊆ ℂ` and satisfying
   `Λ [e.map ι]_0 = chernConnesPairing φ.1 e` for all `r ≥ 1` and star projections
   `e ∈ M_r(𝒜)`. -/
theorem connes_moscovici_local_index.{u, v, w}
    {𝒜 : Type u} {H : Type v} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : EvenSpectralTriple 𝒜 H) {p : ℝ} {spec : Set ℂ}
    (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (hsep : TopologicalSpace.SeparableSpace E.toSpectralTriple.cstarClosure) :
    ∃ φ : normalizedPeriodicCocycles ℂ 𝒜 ℂ 0,
      IsConnesMoscoviciCocycle E p φ.1 ∧
      (∀ (r : ℕ), 1 ≤ r → ∀ (e : Matrix (Fin r) (Fin r) 𝒜), IsStarProjection e →
        IsFredholmLinearMap (E.compressedChiralDirac r e) ∧
          ((E.compressedChiralDirac r e).index : ℂ) = chernConnesPairing φ.1 e) ∧
      (∀ (A : Type w) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        (ι : 𝒜 →⋆ₐ[ℂ] A), IsDenseMatrixSpectrallyInvariantSubalgebra ι →
        ∃ Λ : StarProjection.OrderedK0 A →+ ℂ,
          (∀ (r : ℕ), 1 ≤ r →
            ∀ (e : Matrix (Fin r) (Fin r) 𝒜) (he : IsStarProjection e),
            Λ (StarProjection.k0OfProj (e.map ι)
              (StarProjection.MatrixProjection.isStarProjection_map_matrix ι he)) =
                chernConnesPairing φ.1 e) ∧
          ∀ x : StarProjection.OrderedK0 A, ∃ n : ℤ, Λ x = (n : ℂ)) := by
  have _ := hsep
  obtain ⟨φ, hcoc⟩ := ConnesMoscovici.exists_connesMoscovici_cocycle E h1 hdisc
  refine ⟨φ, hcoc, ?_, ?_⟩
  · intro r _ e he
    obtain ⟨hker, hcoker, hind⟩ :=
      ConnesMoscovici.isFredholm_and_index_projChiralDirac_eq_chernConnesPairing
        E h1 hdisc hcoc r e he
    obtain ⟨hfred, hidx⟩ :=
      isFredholm_and_index_compressedChiralDirac_eq_projChiralDirac E r e he ⟨hker, hcoker⟩
    exact ⟨hfred, by rw [hidx, hind]⟩
  · intro A _ _ _ ι hι
    let S := E.toSpectralTriple
    have hdisc_to :
        PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum S p spec {E.grading} :=
      (PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff E p spec).mp hdisc
    have hdiscS :=
      (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff S p spec {E.grading}).mp hdisc_to
    have hdim := (PaperLib.SpectralTriple.hasSpectralDimensionLe_iff S p).mp hdiscS.2.1
    have hc : S.IsCompact := hdim.2.1
    obtain ⟨κ, b, lam, heig⟩ :=
      E.isSelfAdjoint_dirac.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
    have hfin : {k : κ | lam k = 0}.Finite :=
      (ConnesMoscovici.finite_abs_eigenvalues_le S hc b lam heig 0).subset fun k hk ↦ by
        have h0 : lam k = 0 := hk; simp [h0]
    set s₀ : ℝ := p + 1
    have hs₀ : 0 ≤ s₀ := by dsimp [s₀]; linarith [hdim.1]
    have hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s₀)) :=
      ConnesMoscovici.summable_eigenvalue_rpow_neg S hdisc_to b lam heig (by dsimp [s₀]; linarith)
    let M_A := ConnesMoscovici.evenFredholmModuleOfSpectralTriple E h1 hc b lam heig ι hι
    refine ⟨ConnesMoscovici.k0IndexPairingHom M_A, fun r _ e he ↦ ?_,
      ConnesMoscovici.k0IndexPairingHom_mem_int M_A⟩
    rw [ConnesMoscovici.k0IndexPairingHom_k0OfProj]
    have hpair := ConnesMoscovici.indexPairing_evenFredholmMatrixAmplify_eq_index_projChiralDirac
      E h1 hc b lam heig hfin hs₀ hsumm ι hι r e he
    have hind := (ConnesMoscovici.isFredholm_and_index_projChiralDirac_eq_chernConnesPairing
      E h1 hdisc hcoc r e he).2.2
    exact (congrArg (Int.cast (R := ℂ)) hpair).trans hind

end LocalIndexFormula

/-! ### 3. Corollaries -/

section Corollaries

universe u v w

variable {𝒜 : Type u} {H : Type v} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Existence and uniqueness of the Connes--Moscovici normalized periodic `(b, B)`-cocycle**. -/
theorem existsUnique_connesMoscoviciCocycle (E : EvenSpectralTriple 𝒜 H) {p : ℝ} {spec : Set ℂ}
    (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (hsep : TopologicalSpace.SeparableSpace E.toSpectralTriple.cstarClosure) :
    ∃! φ : normalizedPeriodicCocycles ℂ 𝒜 ℂ 0, IsConnesMoscoviciCocycle E p φ.1 := by
  obtain ⟨φ, hcoc, _, _⟩ := connes_moscovici_local_index.{u, v, 0} E h1 hdisc hsep
  exact ⟨φ, hcoc, fun ψ hψ ↦ Subtype.ext (eq_of_isConnesMoscoviciCocycle hψ hcoc)⟩

/-- **Unrestricted matrix-size local index identity**: for any `r : ℕ` (including `r = 0`), any
self-adjoint projection `e : Matrix (Fin r) (Fin r) 𝒜`, and the Connes--Moscovici cocycle `φ`,
`E.compressedChiralDirac r e` is Fredholm and its index equals `chernConnesPairing φ.1 e`. -/
theorem connesMoscovici_index_eq_chernConnesPairing (E : EvenSpectralTriple 𝒜 H) {p : ℝ}
    {spec : Set ℂ} (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (hsep : TopologicalSpace.SeparableSpace E.toSpectralTriple.cstarClosure)
    {φ : normalizedPeriodicCocycles ℂ 𝒜 ℂ 0} (hcoc : IsConnesMoscoviciCocycle E p φ.1)
    (r : ℕ) (e : Matrix (Fin r) (Fin r) 𝒜) (he : IsStarProjection e) :
    IsFredholmLinearMap (E.compressedChiralDirac r e) ∧
      ((E.compressedChiralDirac r e).index : ℂ) = chernConnesPairing φ.1 e := by
  obtain ⟨φ₀, hcoc₀, hfred, _⟩ := connes_moscovici_local_index.{u, v, 0} E h1 hdisc hsep
  rw [eq_of_isConnesMoscoviciCocycle hcoc hcoc₀]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have he0 : e = 0 := Subsingleton.elim e 0
    subst he0
    exact ⟨E.isFredholmLinearMap_compressedChiralDirac_zero 0, by simp⟩
  · exact hfred r hr e he

/-- **Two-term local index formula in spectral dimension `≤ 2`**
(`cor:w2m012-two-dim-local-index`): for any spectral dimension `p ≤ 2`, all components of degree
`2q` (`q ≥ 2`) and all degree-`2` multi-index summands with `1 ≤ ∑ k_i` vanish, and for every
`r : ℕ` and self-adjoint projection `e : Matrix (Fin r) (Fin r) 𝒜`, `E.compressedChiralDirac r e`
is Fredholm with index given by the exact two-term residue formula. -/
theorem connesMoscovici_two_dim_local_index (E : EvenSpectralTriple 𝒜 H) {p : ℝ} {spec : Set ℂ}
    (hp : p ≤ 2) (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (hsep : TopologicalSpace.SeparableSpace E.toSpectralTriple.cstarClosure) :
    ∃ φ : normalizedPeriodicCocycles ℂ 𝒜 ℂ 0,
      IsConnesMoscoviciCocycle E 2 φ.1 ∧
      (∀ q : ℕ, 2 ≤ q → φ.1 (evenPeriodicDeg q) = 0) ∧
      (∀ (a : Fin 3 → 𝒜) (k : Fin 2 → ℕ),
        1 ≤ ∑ i, k i → PaperLib.EvenSpectralTriple.cmHigherSummand E 1 a k = 0) ∧
      ∀ (r : ℕ) (e : Matrix (Fin r) (Fin r) 𝒜), IsStarProjection e →
        IsFredholmLinearMap (E.compressedChiralDirac r e) ∧
          ((E.compressedChiralDirac r e).index : ℂ) =
            PaperLib.EvenSpectralTriple.cmZeroTerm E (Matrix.trace e) -
              ∑ idx : Fin 3 → Fin r,
                Contour.residue (fun z ↦ Complex.Gamma (z + 1) *
                  PaperLib.SpectralTriple.spectralZeta E.toSpectralTriple
                    (((E.grading * E.rep ((e - (2⁻¹ : ℂ) • 1) (idx 0) (idx 1)) *
                      (E.toSpectralTriple.commutator (e (idx 1) (idx 2)) *
                        E.toSpectralTriple.commutator (e (idx 2) (idx 0))) : H →L[ℂ] H) :
                      H →ₗ[ℂ] H).toPMap ⊤) (2 + 2 * z)) 0 := by
  have hdisc2 : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E 2 spec :=
    PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum.mono hp hdisc
  obtain ⟨φ, hcoc, _, _⟩ := connes_moscovici_local_index.{u, v, 0} E h1 hdisc2 hsep
  refine ⟨φ, hcoc, fun q hq ↦ ((isConnesMoscoviciCocycle_iff E 2 φ.1).mp hcoc).1 q (by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith),
    fun a k hk ↦ PaperLib.EvenSpectralTriple.cmHigherSummand_eq_zero_of_dim_two_pos E
      (spec := spec) hdisc2 a hk,
    fun r e he ↦ ?_⟩
  obtain ⟨hfred, hind⟩ :=
    connesMoscovici_index_eq_chernConnesPairing E h1 hdisc2 hsep hcoc r e he
  exact ⟨hfred, hind.trans (chernConnesPairing_dim_two_eq hdisc2 hcoc e)⟩

/-- **Zero-dimensional local index formula**: in spectral dimension `0`, every positive-degree
component of the Connes--Moscovici cocycle vanishes and
`((E.compressedChiralDirac r e).index : ℂ)` equals
`PaperLib.EvenSpectralTriple.cmZeroTerm E (Matrix.trace e)`. -/
theorem connesMoscovici_zero_dim_local_index (E : EvenSpectralTriple 𝒜 H) {spec : Set ℂ}
    (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E 0 spec)
    (hsep : TopologicalSpace.SeparableSpace E.toSpectralTriple.cstarClosure)
    (r : ℕ) (e : Matrix (Fin r) (Fin r) 𝒜) (he : IsStarProjection e) :
    IsFredholmLinearMap (E.compressedChiralDirac r e) ∧
      ((E.compressedChiralDirac r e).index : ℂ) =
        PaperLib.EvenSpectralTriple.cmZeroTerm E (Matrix.trace e) := by
  obtain ⟨φ, hcoc, _, _⟩ := connes_moscovici_local_index.{u, v, 0} E h1 hdisc hsep
  obtain ⟨hfred, hind⟩ :=
    connesMoscovici_index_eq_chernConnesPairing E h1 hdisc hsep hcoc r e he
  refine ⟨hfred, hind.trans ?_⟩
  have hcoc' := (isConnesMoscoviciCocycle_iff E 0 φ.1).mp hcoc
  have hdeg0 : ∀ q : ℕ, 1 ≤ q → φ.1 (evenPeriodicDeg q) = 0 := fun q hq ↦
    hcoc'.1 q (by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith)
  rw [chernConnesPairing_of_degZero hdeg0 e, hcoc'.2.1]

/-- **Full `OrderedK0 A` integrality, divisibility obstruction, and Sz.-Nagy local constancy**
(`cor:w2m012-integrality-cyclic-pairing`): for a dense matrix-spectrally-invariant inclusion
`ι : 𝒜 →⋆ₐ[ℂ] A`, there exists an extended `ℤ`-valued additive homomorphism
`Λ : StarProjection.OrderedK0 A →+ ℂ` agreeing with `chernConnesPairing φ.1` on all matrix star
projections (including `r = 0`), obstructing `m`-divisibility and vanishing for every class
`x : StarProjection.OrderedK0 A` with `Λ x ∉ mℤ`, and guaranteeing equality of pairings and
compressed chiral Dirac indices whenever `‖ι(e₁) - ι(e₂)‖ < 1`. -/
theorem exists_intValued_k0Pairing_with_divisibility_obstruction (E : EvenSpectralTriple 𝒜 H)
    {p : ℝ} {spec : Set ℂ} (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (hsep : TopologicalSpace.SeparableSpace E.toSpectralTriple.cstarClosure)
    {φ : normalizedPeriodicCocycles ℂ 𝒜 ℂ 0} (hcoc : IsConnesMoscoviciCocycle E p φ.1)
    {A : Type w} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ι : 𝒜 →⋆ₐ[ℂ] A) (hhol : IsDenseMatrixSpectrallyInvariantSubalgebra ι) :
    ∃ Λ : StarProjection.OrderedK0 A →+ ℂ,
      (∀ (r : ℕ) (e : Matrix (Fin r) (Fin r) 𝒜) (he : IsStarProjection e),
        Λ (StarProjection.k0OfProj (e.map ι)
          (StarProjection.MatrixProjection.isStarProjection_map_matrix ι he)) =
            chernConnesPairing φ.1 e) ∧
      (∀ x : StarProjection.OrderedK0 A, ∃ n : ℤ, Λ x = (n : ℂ)) ∧
      (∀ (x : StarProjection.OrderedK0 A) (m : ℤ),
        (∀ k : ℤ, Λ x ≠ (m : ℂ) * (k : ℂ)) →
          (¬ ∃ y : StarProjection.OrderedK0 A, x = m • y) ∧ x ≠ 0) ∧
      (∀ {r : ℕ} {e₁ e₂ : Matrix (Fin r) (Fin r) 𝒜},
        IsStarProjection e₁ → IsStarProjection e₂ →
        ‖(CStarMatrix.ofMatrix (e₁.map ι) : CStarMatrix (Fin r) (Fin r) A) -
          CStarMatrix.ofMatrix (e₂.map ι)‖ < 1 →
        chernConnesPairing φ.1 e₁ = chernConnesPairing φ.1 e₂ ∧
          (E.compressedChiralDirac r e₁).index = (E.compressedChiralDirac r e₂).index) := by
  obtain ⟨φ₀, hcoc₀, _, hK0⟩ := connes_moscovici_local_index.{u, v, w} E h1 hdisc hsep
  obtain ⟨Λ, hΛproj', hΛint⟩ := hK0 A ι hhol
  have hΛproj : ∀ (r : ℕ) (e : Matrix (Fin r) (Fin r) 𝒜) (he : IsStarProjection e),
      Λ (StarProjection.k0OfProj (e.map ι)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix ι he)) =
          chernConnesPairing φ.1 e := by
    intro r e he
    rw [eq_of_isConnesMoscoviciCocycle hcoc hcoc₀]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have he0 : e = 0 := Subsingleton.elim e 0
      subst he0
      have hmap0 : (0 : Matrix (Fin 0) (Fin 0) 𝒜).map ι = 0 := Subsingleton.elim _ _
      simp only [hmap0, StarProjection.k0OfProj_zero, map_zero, chernConnesPairing_zero]
    · exact hΛproj' r hr e he
  refine ⟨Λ, hΛproj, hΛint, fun _ _ hnot ↦
    ⟨not_divisible_of_intValued_k0Hom Λ hΛint hnot, ne_zero_of_k0Hom_ne_int_mul Λ hnot⟩,
    fun {r e₁ e₂} he₁ he₂ hnorm ↦ ?_⟩
  have hpair : chernConnesPairing φ.1 e₁ = chernConnesPairing φ.1 e₂ := by
    rw [← hΛproj r e₁ he₁, ← hΛproj r e₂ he₂]
    exact k0Hom_k0OfProj_map_eq_of_norm_sub_lt_one ι Λ he₁ he₂ hnorm
  have hind₁ := (connesMoscovici_index_eq_chernConnesPairing E h1 hdisc hsep hcoc r e₁ he₁).2
  have hind₂ := (connesMoscovici_index_eq_chernConnesPairing E h1 hdisc hsep hcoc r e₂ he₂).2
  exact ⟨hpair, Int.cast_injective (α := ℂ) (hind₁.trans (hpair.trans hind₂.symm))⟩

end Corollaries

/-! ### 4. Unmarked Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness
Counterexamples -/

section StandardAxiomsBaseCasesAndSharpness

/-- **Base case (under standard Lean axioms) (positive grading on `EuclideanSpace ℂ (Fin 1)`, index
`r`)**:
1. `posGradingFinOneEvenTriple` admits an explicit normalized periodic `(b, B)`-cocycle
   `φ : normalizedPeriodicCocycles ℂ ℂ ℂ 0` satisfying
   `IsConnesMoscoviciCocycle posGradingFinOneEvenTriple 0 φ.1` with
   `IsFredholmLinearMap (posGradingFinOneEvenTriple.compressedChiralDirac r 1)` and
   `chernConnesPairing φ.1 1 = r` for every `r : ℕ`;
2. The explicit unital finite-dimensional triple `E₁` on `EuclideanSpace ℂ (Fin 1)` with
   `D = 0`, `γ = 1` satisfies `(E₁.compressedChiralDirac r 1).index = r = chernConnesPairing φ.1 1`.
-/
theorem connesMoscovici_posGradingFinOne_pureZFC :
    ∃ (φ : normalizedPeriodicCocycles ℂ ℂ ℂ 0)
      (E₁ : EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 1))),
      IsConnesMoscoviciCocycle posGradingFinOneEvenTriple 0 φ.1 ∧
      E₁.rep 1 = 1 ∧ E₁.grading = 1 ∧
      ∀ r : ℕ,
        IsFredholmLinearMap (posGradingFinOneEvenTriple.compressedChiralDirac r 1) ∧
          IsFredholmLinearMap (E₁.compressedChiralDirac r 1) ∧
          ((E₁.compressedChiralDirac r 1).index : ℂ) =
            chernConnesPairing φ.1 (1 : Matrix (Fin r) (Fin r) ℂ) ∧
          chernConnesPairing φ.1 (1 : Matrix (Fin r) (Fin r) ℂ) = (r : ℂ) := by
  obtain ⟨φ₀, hcoc, hpair⟩ := exists_isConnesMoscoviciCocycle_posGradingFinOne
  have hcyc : φ₀ ∈ normalizedPeriodicCocycles ℂ ℂ ℂ 0 := by
    rw [mem_normalizedPeriodicCocycles_iff]
    change normalizedPeriodicDifferential ℂ ℂ ℂ 0 1 φ₀ = 0
    exact Subsingleton.elim _ _
  let φ : normalizedPeriodicCocycles ℂ ℂ ℂ 0 := ⟨φ₀, hcyc⟩
  let E₁ : EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 1)) :=
    EvenSpectralTriple.ofFiniteDimensional
      (StarAlgHom.ofId ℂ (EuclideanSpace ℂ (Fin 1) →L[ℂ] _)).toNonUnitalStarAlgHom
      0 (IsSelfAdjoint.zero _) 1 (IsSelfAdjoint.one _) (mul_one 1)
      (fun _ ↦ Commute.one_left _) (by simp)
  have hE1_rep : E₁.rep 1 = 1 :=
    map_one (StarAlgHom.ofId ℂ (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
  have hE1_γ : E₁.grading = 1 := rfl
  refine ⟨φ, E₁, hcoc, hE1_rep, hE1_γ, fun r ↦ ?_⟩
  obtain ⟨hfred₁, hind₁⟩ :=
    E₁.index_compressedChiralDirac_finOne_of_grading_eq_one hE1_rep hE1_γ r
  exact ⟨posGradingFinOneEvenTriple.isFredholmLinearMap_compressedChiralDirac_of_finiteDimensional
      r 1, hfred₁, by rw [hind₁, hpair r]; simp, hpair r⟩

/-- **Base case (under standard Lean axioms) (balanced grading on `EuclideanSpace ℂ (Fin 2)`, index
`0`)**:
1. `zeroDiracFinTwoEvenTriple` has simple dimension spectrum `∅`, separable $C^*$-closure, and
   `IsConnesMoscoviciCocycle zeroDiracFinTwoEvenTriple 0 0` with `chernConnesPairing 0 1 = 0` and
   `IsFredholmLinearMap (zeroDiracFinTwoEvenTriple.compressedChiralDirac r 1)`;
2. The explicit unital finite-dimensional triple `E₂` on `EuclideanSpace ℂ (Fin 2)` with
   `D = 0`, `γ = diag(1, -1)` satisfies
   `(E₂.compressedChiralDirac r 1).index = 0 = chernConnesPairing 0 1`. -/
theorem connesMoscovici_zeroDiracFinTwo_pureZFC :
    PaperLib.EvenSpectralTriple.HasSimpleDimensionSpectrum zeroDiracFinTwoEvenTriple 0 ∅ ∧
    TopologicalSpace.SeparableSpace zeroDiracFinTwoEvenTriple.toSpectralTriple.cstarClosure ∧
    IsConnesMoscoviciCocycle zeroDiracFinTwoEvenTriple 0
      (0 : normalizedPeriodicCocycles ℂ ℂ ℂ 0).1 ∧
    ∃ E₂ : EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 2)),
      E₂.rep 1 = 1 ∧
      E₂.grading = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]) ∧
      ∀ r : ℕ,
        IsFredholmLinearMap (zeroDiracFinTwoEvenTriple.compressedChiralDirac r 1) ∧
          IsFredholmLinearMap (E₂.compressedChiralDirac r 1) ∧
          ((E₂.compressedChiralDirac r 1).index : ℂ) =
            chernConnesPairing (0 : normalizedPeriodicCocycles ℂ ℂ ℂ 0).1
              (1 : Matrix (Fin r) (Fin r) ℂ) ∧
          chernConnesPairing (0 : normalizedPeriodicCocycles ℂ ℂ ℂ 0).1
            (1 : Matrix (Fin r) (Fin r) ℂ) = 0 := by
  have hcoc : IsConnesMoscoviciCocycle zeroDiracFinTwoEvenTriple 0
      (0 : normalizedPeriodicCocycles ℂ ℂ ℂ 0).1 :=
    (isConnesMoscoviciCocycle_iff ..).mpr
      ⟨fun _ _ ↦ rfl, fun a ↦ by simp [cmZeroTerm_zeroDiracFinTwoEvenTriple],
        fun q hq hle _ ↦ False.elim (by
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith)⟩
  let E₂ : EvenSpectralTriple ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EvenSpectralTriple.ofFiniteDimensional
      (StarAlgHom.ofId ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] _)).toNonUnitalStarAlgHom
      0 (IsSelfAdjoint.zero _)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]))
      (IsSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2))
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]))
      (by
        have hsq : Matrix.diagonal (fun i : Fin 2 ↦
            (![1, -1] : Fin 2 → ℂ) i * ![1, -1] i) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
        rw [← map_mul, Matrix.diagonal_mul_diagonal, hsq, map_one])
      (fun a ↦ (Algebra.commutes a _).symm) (by simp)
  have hE2_rep : E₂.rep 1 = 1 :=
    map_one (StarAlgHom.ofId ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
  have hE2_γ :
      E₂.grading =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![1, -1]) := rfl
  refine ⟨hasSimpleDimensionSpectrum_zeroDiracFinTwoEvenTriple,
    zeroDiracFinTwoEvenTriple.toSpectralTriple.separableSpace_cstarClosure_of_finiteDimensional,
    hcoc, E₂, hE2_rep, hE2_γ, fun r ↦ ?_⟩
  obtain ⟨hfred₂, hind₂⟩ :=
    E₂.index_compressedChiralDirac_finTwo_of_diag_grading hE2_rep hE2_γ r
  have hpair : chernConnesPairing (0 : normalizedPeriodicCocycles ℂ ℂ ℂ 0).1
      (1 : Matrix (Fin r) (Fin r) ℂ) = 0 := by
    rw [chernConnesPairing_of_degZero (fun _ _ ↦ rfl)]; rfl
  exact ⟨zeroDiracFinTwoEvenTriple.isFredholmLinearMap_compressedChiralDirac_of_finiteDimensional
      r 1, hfred₂, by rw [hind₂, hpair]; simp, hpair⟩

/-- **Sharpness counterexample (compact resolvent / finite summability cannot be dropped)**:
on `ℓ^2(ℕ, ℂ)`, `D = 0` fails `HasCompactResolvent`, and the zero operator
`0 : ℓ^2(ℕ, ℂ) →ₗ[ℂ] (Fin 0 → ℂ)` fails `IsFredholmLinearMap` because its kernel `ℓ^2(ℕ, ℂ)`
is infinite-dimensional. -/
theorem sharpness_compactResolvent_zero_l2_pureZFC :
    ¬ ((0 : ℓ^2(ℕ, ℂ) →ₗ[ℂ] ℓ^2(ℕ, ℂ)).toPMap ⊤).HasCompactResolvent ∧
      ¬ IsFredholmLinearMap (0 : ℓ^2(ℕ, ℂ) →ₗ[ℂ] (Fin 0 → ℂ)) := by
  refine ⟨not_hasCompactResolvent_zero_l2, fun hfred ↦ ?_⟩
  have _ : FiniteDimensional ℂ ℓ^2(ℕ, ℂ) :=
    ((isFredholmLinearMap_zero_iff ℓ^2(ℕ, ℂ) (Fin 0 → ℂ)).mp hfred).1
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) :=
    linearIndependent_iff'.mpr fun s c hc m hm ↦ by
      have h0 := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ f m) hc
      simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul] at h0
      rwa [Finset.sum_eq_single m
        (fun n _ hnm ↦ by rw [lp.single_apply_ne _ _ _ hnm.symm, mul_zero])
        (fun h ↦ absurd hm h), lp.single_apply_self, mul_one] at h0
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- **Sharpness counterexample (holomorphic closure cannot be replaced by density)**:
the trigonometric polynomial `⋆`-subalgebra generated by `circleCoord` in `C(Circle, ℂ)` is
dense by Stone--Weierstrass, yet `trigPolyCircle.subtype` fails
`IsDenseMatrixSpectrallyInvariantSubalgebra` and `polynomialCircleEval` fails
`IsMatrixSpectrallyInvariant`. -/
theorem sharpness_holomorphicClosure_polynomial_circle_pureZFC :
    DenseRange (StarAlgebra.adjoin ℂ ({circleCoord} : Set C(Circle, ℂ))).subtype ∧
    ¬ IsMatrixSpectrallyInvariant polynomialCircleEval ∧
    ¬ IsDenseMatrixSpectrallyInvariantSubalgebra trigPolyCircle.subtype := by
  let S : StarSubalgebra ℂ C(Circle, ℂ) := StarAlgebra.adjoin ℂ {circleCoord}
  have hsep : S.SeparatesPoints := fun z w hzw ↦
    ⟨circleCoord, ⟨circleCoord, StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton circleCoord),
      rfl⟩, fun h ↦ hzw (Subtype.ext (by simpa [circleCoord_apply] using h))⟩
  have hdense : DenseRange S.subtype := by
    have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
    intro f
    have hmem : f ∈ S.topologicalClosure := by
      rw [htop]; exact StarSubalgebra.mem_top
    have hcl : f ∈ closure (S : Set C(Circle, ℂ)) := hmem
    simpa [Subtype.range_val] using hcl
  exact ⟨hdense, not_isMatrixSpectrallyInvariant_polynomialCircleEval,
    not_isDenseMatrixSpectrallyInvariantSubalgebra_polynomial_circle⟩

/-- **Sharpness counterexample (nontrivial grading is essential)**: if `E.grading = 1`, then
`E.dirac` vanishes identically on `E.dirac.domain`, `E.chiralMinusProj = 0`,
`E.compressedMinusSpace r e = ⊥`, and `E.compressedChiralDirac r e = 0` for all `r` and `e`. -/
theorem sharpness_trivialGrading_forces_dirac_zero_pureZFC {A H : Type*}
    [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : EvenSpectralTriple A H) (hγ : E.grading = 1) :
    (∀ x : E.dirac.domain, E.dirac x = 0) ∧
    E.chiralMinusProj = 0 ∧
    ∀ (r : ℕ) (e : Matrix (Fin r) (Fin r) A),
      E.compressedMinusSpace r e = ⊥ ∧ E.compressedChiralDirac r e = 0 := by
  have hD : ∀ x : E.dirac.domain, E.dirac x = 0 :=
    PaperLib.EvenSpectralTriple.dirac_eq_zero_of_grading_eq_one E hγ
  have hP : E.chiralMinusProj = 0 := by
    ext x; simp [EvenSpectralTriple.chiralMinusProj_apply, hγ]
  refine ⟨hD, hP, fun r e ↦ ⟨?_, E.compressedChiralDirac_eq_zero_of_dirac_eq_zero hD r e⟩⟩
  ext w
  simp only [EvenSpectralTriple.mem_compressedMinusSpace_iff, hP, LinearMap.zero_apply,
    Submodule.mem_bot]
  have hfun0 : (fun _ : Fin r ↦ (0 : H)) = 0 := rfl
  exact ⟨fun ⟨_, hu⟩ ↦ by rw [hfun0, map_zero] at hu; exact hu.symm,
    fun hw ↦ ⟨0, by rw [hfun0, map_zero, hw]⟩⟩

end StandardAxiomsBaseCasesAndSharpness

end TauCeti
end
