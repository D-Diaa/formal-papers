module

public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.EvenTateCohomology
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# $\mathrm{GL}_N$ Étale Chern Classes, $B\mathrm{GL}_N$ Pullbacks, and Projective Bundles

This module develops classifying-space pullbacks, projective-bundle Grothendieck relations,
$p$-adic $\mathrm{GL}_N$ étale Chern class compatibilities, and small-étale scheme Kummer Chern
classes under standard Lean axioms, building on `EvenTateCohomology` and
`PaperLib.AlgebraicGeometry.Sites.Kummer`:

1. **Projective-bundle Grothendieck Chern polynomial and relations**:
   `grothendieckChernRelPoly`, `grothendieckChernRelPoly_monic`, `grothendieckBundleRing`,
   `grothendieckBundleGenerator`, `grothendieckBundleRelation`, the splitting factorization
   `grothendieckChernRelPoly_eq_prod_X_sub_C`, and specializations `evenModMGrothendieckPoly` /
   `evenPadicGrothendieckPoly` compatible with `evenPadicTateProjRingHom`.
2. **$B\mathrm{GL}_N$ classifying spaces, diagonal tori, and group cohomology pullbacks**:
   `bglClassifyingSpace`, `bTorusClassifyingSpace`, `diagTorGLHom`, `stabilizeGLHom`,
   `blockDiagGLHom`, `glConjHom`, `bglSingularCohomologyPullback`,
   naturality with `groupCohomology.map`, stabilization composition laws, and block-diagonal vs
   diagonal torus compatibility.
3. **Split / diagonal-representation Chern classes and $p$-adic projective compatibility**:
   stabilization (`glPadicFirstChern_stabilizeGL`), block-diagonal multiplicativity, conjugation
   invariance, trivial-line stabilization (`padicTateSplittingChernClass_snoc_zero`), and
   `padicTateCohomologyProj` compatibility for higher splitting classes.
4. **Scheme small-étale Kummer first Chern classes**:
   `schemeDetToAdditive`, `schemeKummerFirstChern`, and `schemePicFirstChern`
   ($H_{\mathrm{ét}}^1(S, \mathbb{G}_m) \to H_{\mathrm{ét}}^2(S, \mu_m)$).
5. **Non-vacuity and sharpness witnesses** over $\mathbb{Z}$, $\mathbb{Q}$,
$\mathrm{Spec}\,\mathbb{Q}$,
   and $\mathbb{F}_p(t)$.
-/

public section

open CategoryTheory AlgebraicTopology AlgebraicGeometry
open TauCeti (AbsoluteGaloisGroup)
open scoped DirectSum Polynomial

universe u

namespace NumberTheory.SouleEtaleChernMultiplicativity

/-! ### 1. Projective-Bundle Grothendieck Relation and Étale Cohomology Evaluation -/

section ProjectiveBundleGrothendieck

section UniversalRing

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The monic **Grothendieck projective-bundle polynomial**
$P_c(T) = T^N + \sum_{k=0}^{N-1} (-1)^{k+1} c_k \, T^{N - (k+1)} \in A[T]$
attached to Chern classes $c : \mathrm{Fin}\,N \to A$. -/
@[expose] noncomputable def grothendieckChernRelPoly {N : ℕ} (c : Fin N → A) : Polynomial A :=
  Polynomial.X ^ N +
    ∑ k : Fin N, Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) * Polynomial.X ^ (N - (k.val + 1))

theorem grothendieckChernRelPoly_def {N : ℕ} (c : Fin N → A) :
    grothendieckChernRelPoly c = Polynomial.X ^ N +
      ∑ k : Fin N,
        Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) * Polynomial.X ^ (N - (k.val + 1)) := rfl

private theorem grothendieckChernRelPoly_sum_natDegree_lt {N : ℕ} (c : Fin N → A) :
    (∑ k : Fin N, Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) *
      Polynomial.X ^ (N - (k.val + 1))).natDegree < N ∨ N = 0 := by
  by_cases hN : N = 0
  · exact Or.inr hN
  · left
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := N - 1) fun k _ ↦ ?_).trans_lt ?_
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · omega

/-- `grothendieckChernRelPoly c` is monic of degree $N$. -/
theorem grothendieckChernRelPoly_monic {N : ℕ} (c : Fin N → A) :
    (grothendieckChernRelPoly c).Monic := by
  rw [grothendieckChernRelPoly_def]
  rcases grothendieckChernRelPoly_sum_natDegree_lt c with hlt | rfl
  · have hdeg :
        (∑ k : Fin N, Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) *
          Polynomial.X ^ (N - (k.val + 1))).degree < (N : WithBot ℕ) := by
      by_cases hp :
          (∑ k : Fin N, Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) *
            Polynomial.X ^ (N - (k.val + 1))) = 0
      · rw [hp, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe N
      · rw [Polynomial.degree_eq_natDegree hp]
        exact WithBot.coe_lt_coe.mpr hlt
    exact Polynomial.monic_X_pow_add hdeg
  · simp

/-- Natural degree of `grothendieckChernRelPoly c` is $N$ over any nontrivial commutative ring. -/
@[simp, grind =] theorem natDegree_grothendieckChernRelPoly [Nontrivial A] {N : ℕ}
    (c : Fin N → A) :
    (grothendieckChernRelPoly c).natDegree = N := by
  rw [grothendieckChernRelPoly_def]
  rcases grothendieckChernRelPoly_sum_natDegree_lt c with hlt | rfl
  · have hlt' :
        (∑ k : Fin N, Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) *
          Polynomial.X ^ (N - (k.val + 1))).natDegree <
            (Polynomial.X ^ N : Polynomial A).natDegree := by
      rw [Polynomial.natDegree_X_pow]; exact hlt
    rw [add_comm, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt',
      Polynomial.natDegree_X_pow]
  · simp

/-- Functoriality of `grothendieckChernRelPoly` under ring homomorphisms $f : A \to+* B$. -/
theorem map_grothendieckChernRelPoly (f : A →+* B) {N : ℕ} (c : Fin N → A) :
    (grothendieckChernRelPoly c).map f = grothendieckChernRelPoly (f ∘ c) := by
  simp only [grothendieckChernRelPoly_def, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_neg, Polynomial.map_one, map_mul, map_pow, map_neg, map_one,
    Function.comp_apply]

/-- **Splitting factorization of the Grothendieck polynomial**: for formal Chern roots
$x : \mathrm{Fin}\,N \to A$,
$P_{c(x)}(T) = \prod_{j=0}^{N-1} (T - x_j)$. -/
theorem grothendieckChernRelPoly_eq_prod_X_sub_C {N : ℕ} (x : Fin N → A) :
    grothendieckChernRelPoly (fun k : Fin N ↦ chernClass x (k.val + 1)) =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (x j)) := by
  classical
  have hprod :
      (∏ j : Fin N, (Polynomial.X - Polynomial.C (x j))) =
        ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
          Polynomial.C ((-1 : A) ^ t.card * ∏ j ∈ t, x j) * Polynomial.X ^ (N - t.card) := by
    have hrewrite :
        (∏ j : Fin N, (Polynomial.X - Polynomial.C (x j))) =
          ∏ j : Fin N, (Polynomial.C (-x j) + Polynomial.X) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sub_eq_add_neg, add_comm, map_neg]
    rw [hrewrite, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcard : (Finset.univ \ t).card = N - t.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [← map_prod Polynomial.C, Finset.prod_neg, Finset.prod_const, hcard]
  have hfib :
      (∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
          Polynomial.C ((-1 : A) ^ t.card * ∏ j ∈ t, x j) * Polynomial.X ^ (N - t.card)) =
        ∑ k ∈ Finset.range (N + 1),
          ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            Polynomial.C ((-1 : A) ^ t.card * ∏ j ∈ t, x j) * Polynomial.X ^ (N - t.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (s := (Finset.univ : Finset (Fin N)).powerset) (t := Finset.range (N + 1))
      (fun t _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ t)))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp [Finset.mem_powersetCard]
  have hsum :
      (∑ k ∈ Finset.range (N + 1),
          ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            Polynomial.C ((-1 : A) ^ t.card * ∏ j ∈ t, x j) * Polynomial.X ^ (N - t.card)) =
        Polynomial.X ^ N +
          ∑ m ∈ Finset.range N,
            Polynomial.C ((-1 : A) ^ (m + 1) *
              chernClass x (m + 1)) * Polynomial.X ^ (N - (m + 1)) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp [Finset.powersetCard_zero]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcard : ∀ t ∈ (Finset.univ : Finset (Fin N)).powersetCard (m + 1),
          Polynomial.C ((-1 : A) ^ t.card * ∏ j ∈ t, x j) * Polynomial.X ^ (N - t.card) =
            Polynomial.C ((-1 : A) ^ (m + 1) * ∏ j ∈ t, x j) * Polynomial.X ^ (N - (m + 1)) :=
        fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]
      rw [Finset.sum_congr rfl hcard, ← Finset.sum_mul, ← map_sum Polynomial.C,
        ← Finset.mul_sum, ← chernClass_eq_sum_powersetCard]
  rw [hprod, hfib, hsum, grothendieckChernRelPoly_def]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ Polynomial.C ((-1 : A) ^ (k + 1) * chernClass x (k + 1)) *
      Polynomial.X ^ (N - (k + 1))) N

/-- **Grothendieck splitting relation**: every formal Chern root $x_j$ satisfies
$P_{c(x)}(x_j) = 0$. -/
theorem grothendieckChernRelPoly_eval_root {N : ℕ} (x : Fin N → A) (j : Fin N) :
    (grothendieckChernRelPoly (fun k : Fin N ↦ chernClass x (k.val + 1))).eval (x j) =
      0 := by
  rw [grothendieckChernRelPoly_eq_prod_X_sub_C, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- The universal **Grothendieck projective-bundle cohomology algebra** $A[\xi] / (P_c(\xi))$. -/
abbrev grothendieckBundleRing {N : ℕ} (c : Fin N → A) :=
  AdjoinRoot (grothendieckChernRelPoly c)

/-- The canonical tautological hyperplane class $\xi = c_1(\mathcal{O}(1))$ in
`grothendieckBundleRing c`. -/
noncomputable def grothendieckBundleGenerator {N : ℕ} (c : Fin N → A) :
    grothendieckBundleRing c :=
  AdjoinRoot.root (grothendieckChernRelPoly c)

/-- **Grothendieck's projective-bundle relation** in $A[\xi] / (P_c(\xi))$:
$\xi^N + \sum_{k=0}^{N-1} (-1)^{k+1} c_k \xi^{N - (k+1)} = 0$. -/
theorem grothendieckBundleRelation {N : ℕ} (c : Fin N → A) :
    grothendieckBundleGenerator c ^ N +
      ∑ k : Fin N, AdjoinRoot.of (grothendieckChernRelPoly c) ((-1 : A) ^ (k.val + 1) * c k) *
        grothendieckBundleGenerator c ^ (N - (k.val + 1)) = 0 := by
  have hroot := AdjoinRoot.eval₂_root (grothendieckChernRelPoly c)
  change Polynomial.eval₂ (AdjoinRoot.of (grothendieckChernRelPoly c))
      (grothendieckBundleGenerator c) (grothendieckChernRelPoly c) = 0 at hroot
  conv_lhs at hroot => arg 3; rw [grothendieckChernRelPoly_def]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow] at hroot
  have hsum :
      Polynomial.eval₂ (AdjoinRoot.of (grothendieckChernRelPoly c))
          (grothendieckBundleGenerator c)
          (∑ k : Fin N,
            Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) * Polynomial.X ^ (N - (k.val + 1))) =
        ∑ k : Fin N, AdjoinRoot.of (grothendieckChernRelPoly c) ((-1 : A) ^ (k.val + 1) * c k) *
          grothendieckBundleGenerator c ^ (N - (k.val + 1)) := by
    change (Polynomial.eval₂RingHom (AdjoinRoot.of (grothendieckChernRelPoly c))
        (grothendieckBundleGenerator c))
      (∑ k : Fin N,
        Polynomial.C ((-1 : A) ^ (k.val + 1) * c k) * Polynomial.X ^ (N - (k.val + 1))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Polynomial.eval₂ _ _ _ = _
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [hsum] at hroot
  exact hroot

end UniversalRing

section EtaleGrothendieck

variable (F : Type u) [Field F]

/-- The mod-$m$ Galois-cohomology Grothendieck polynomial attached to splitting roots
$x : \mathrm{Fin}\,N \to H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 1})$. -/
noncomputable def evenModMGrothendieckPoly {m N : ℕ} [NeZero m]
    (x : Fin N → continuousCohomology 2 (modMTateTwistRep F m 1)) :
    Polynomial (EvenModMGaloisCohomologyRing F m) :=
  grothendieckChernRelPoly fun k : Fin N ↦
    DirectSum.of (EvenModMTateGrade F m) (k.val + 1) ⟨modMGaloisSplittingChernClass F x (k.val + 1)⟩

/-- The $p$-adic Galois-cohomology Grothendieck polynomial attached to splitting roots
$x : \mathrm{Fin}\,N \to \mathrm{PadicTateCohomologyClass}\,F\,p\,1\,2$. -/
noncomputable def evenPadicGrothendieckPoly {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) :
    Polynomial (EvenPadicTateCohomologyRing F p) :=
  grothendieckChernRelPoly fun k : Fin N ↦
    DirectSum.of (EvenPadicTateGrade F p) (k.val + 1) ⟨padicTateSplittingChernClass F x (k.val + 1)⟩

/-- Projecting `evenPadicGrothendieckPoly F x` to level $r$ via `evenPadicTateProjRingHom`
recovers `evenModMGrothendieckPoly F (fun j ↦ (x j).proj r)`. -/
theorem evenPadicGrothendieckPoly_map_proj {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) (r : ℕ) :
    (evenPadicGrothendieckPoly F x).map (evenPadicTateProjRingHom F p r) =
      evenModMGrothendieckPoly F (fun j ↦ (x j).proj r) := by
  rw [evenPadicGrothendieckPoly, map_grothendieckChernRelPoly (evenPadicTateProjRingHom F p r),
    evenModMGrothendieckPoly]
  congr 1; funext k
  rw [Function.comp_apply, evenPadicTateProjRingHom_of, padicTateSplittingChernClass_proj]

/-- **Étale $p$-adic Grothendieck splitting relation**: every degree-$2$ root class $x_j$
annihilates `evenPadicGrothendieckPoly F x` in `EvenPadicTateCohomologyRing F p`. -/
theorem evenPadicGrothendieckPoly_eval_root {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) (j : Fin N) :
    (evenPadicGrothendieckPoly F x).eval (DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x j⟩) = 0 := by
  have hcomp :
      (fun k : Fin N ↦
        DirectSum.of (EvenPadicTateGrade F p) (k.val + 1)
          ⟨padicTateSplittingChernClass F x (k.val + 1)⟩) =
      fun k : Fin N ↦
        chernClass (fun i ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x i⟩)
          (k.val + 1) := by
    funext k; exact directSum_of_padicTateSplittingChernClass F x (k.val + 1)
  rw [evenPadicGrothendieckPoly, hcomp]
  exact grothendieckChernRelPoly_eval_root
    (fun i ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x i⟩) j

end EtaleGrothendieck

end ProjectiveBundleGrothendieck

/-! ### 2. $B\mathrm{GL}_N$ Classifying Spaces and Group Cohomology Pullbacks -/

section ClassifyingSpacesBGL

/-- Milnor classifying space $B\mathrm{GL}_N(R)$ as an object of `TopCat`. -/
@[expose] noncomputable def bglClassifyingSpace (R : Type u) [Ring R] (N : ℕ) : TopCat.{u} :=
  TopCat.of (TauCeti.classifyingSpace (GL (Fin N) R))

/-- Milnor classifying space $B(\mathbb{G}_m(R)^N) = B(R^\times)^N$ of the split diagonal
torus. -/
@[expose] noncomputable def bTorusClassifyingSpace (R : Type u) [CommRing R] (N : ℕ) :
    TopCat.{u} :=
  TopCat.of (TauCeti.classifyingSpace (Fin N → Rˣ))

/-- Diagonal torus embedding $(R^\times)^N \to_* \mathrm{GL}_N(R)$ via `TauCeti.diagGL`. -/
@[expose] def diagTorGLHom (R : Type u) [CommRing R] (N : ℕ) : (Fin N → Rˣ) →* GL (Fin N) R where
  toFun := TauCeti.diagGL
  map_one' := by ext i j; simp [Matrix.one_apply]
  map_mul' a b := by ext i j; simp

@[simp, grind =] theorem diagTorGLHom_apply (R : Type u) [CommRing R] (N : ℕ) (t : Fin N → Rˣ) :
    diagTorGLHom R N t = TauCeti.diagGL t := rfl

/-- Stabilization homomorphism $\mathrm{GL}_r(R) \to_* \mathrm{GL}_s(R)$ for $r \le s$. -/
@[expose] def stabilizeGLHom (R : Type u) [Ring R] {r s : ℕ} (hrs : r ≤ s) :
    GL (Fin r) R →* GL (Fin s) R :=
  TauCeti.stabilizeGL R hrs

/-- Block-diagonal homomorphism $\mathrm{GL}_r(R) \times \mathrm{GL}_s(R) \to_*
\mathrm{GL}_{r+s}(R)$. -/
@[expose] def blockDiagGLHom (R : Type u) [Ring R] (r s : ℕ) :
    GL (Fin r) R × GL (Fin s) R →* GL (Fin (r + s)) R where
  toFun p := blockDiagGL p.1 p.2
  map_one' := blockDiagGL_one
  map_mul' p q := blockDiagGL_mul p.1 q.1 p.2 q.2

@[simp, grind =] theorem blockDiagGLHom_apply (R : Type u) [Ring R] (r s : ℕ)
    (A : GL (Fin r) R) (B : GL (Fin s) R) :
    blockDiagGLHom R r s (A, B) = blockDiagGL A B := rfl

/-- Inner conjugation automorphism $A \mapsto P A P^{-1}$ on $\mathrm{GL}_N(R)$. -/
@[expose] def glConjHom (R : Type u) [Ring R] (N : ℕ) (P : GL (Fin N) R) :
    GL (Fin N) R →* GL (Fin N) R :=
  MulAut.conj P

@[simp, grind =] theorem glConjHom_apply (R : Type u) [Ring R] (N : ℕ)
    (P A : GL (Fin N) R) : glConjHom R N P A = P * A * P⁻¹ := rfl

/-- Continuous classifying-space pullback $B\varphi : BG \to BH$ induced by $\varphi : G \to_* H$
on singular cohomology $H^n(BH; M) \to H^n(BG; M)$. -/
noncomputable def bglSingularCohomologyPullback {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]
    (n : ℕ) :
    (TopCat.of (TauCeti.classifyingSpace H)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n ⟶
      (TopCat.of (TauCeti.classifyingSpace G)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k M) n :=
  TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
    (TopCat.ofHom φ.classifyingSpaceMap) n

/-- Naturality of `bglSingularCohomologyPullback` under the comparison isomorphism
`Hⁿ(BG; M) ≅ Hⁿ(G, M)` with `groupCohomology.map φ`. -/
theorem bglSingularPullback_iso_groupCohomology {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]
    (n : ℕ) :
    bglSingularCohomologyPullback φ k M n ≫
        (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).hom =
      (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology k H M n).hom ≫
        groupCohomology.map φ (A := Rep.trivial k H M) (B := Rep.trivial k G M)
          (𝟙 (Rep.trivial k G M)) n :=
  φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k M n

private theorem stabilizeGLHom_trans (R : Type u) [Ring R] {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    stabilizeGLHom R (hrs.trans hst) = (stabilizeGLHom R hst).comp (stabilizeGLHom R hrs) :=
  MonoidHom.ext fun A ↦ (TauCeti.stabilizeGL_stabilizeGL hrs hst A).symm

/-- Functoriality of $B\mathrm{GL}$ classifying-space maps along stabilization $r \le s \le t$. -/
theorem bgl_stabilizeGL_classifyingSpaceMap_comp (R : Type u) [Ring R] {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    (stabilizeGLHom R (hrs.trans hst)).classifyingSpaceMap =
      (stabilizeGLHom R hst).classifyingSpaceMap.comp
        (stabilizeGLHom R hrs).classifyingSpaceMap := by
  rw [stabilizeGLHom_trans, MonoidHom.classifyingSpaceMap_comp]

/-- Functoriality of $B\mathrm{GL}$ singular cohomology pullbacks along $r \le s \le t$. -/
theorem bgl_stabilizeGL_pullback_comp (R : Type u) [Ring R] {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) (k : Type u) [CommRing k] (M : Type u)
    [AddCommGroup M] [Module k M] (n : ℕ) :
    bglSingularCohomologyPullback (stabilizeGLHom R (hrs.trans hst)) k M n =
      bglSingularCohomologyPullback (stabilizeGLHom R hst) k M n ≫
        bglSingularCohomologyPullback (stabilizeGLHom R hrs) k M n := by
  rw [bglSingularCohomologyPullback, bglSingularCohomologyPullback, bglSingularCohomologyPullback,
    stabilizeGLHom_trans R hrs hst]
  have hmap :
      TopCat.ofHom ((stabilizeGLHom R hst).comp (stabilizeGLHom R hrs)).classifyingSpaceMap =
        TopCat.ofHom (stabilizeGLHom R hrs).classifyingSpaceMap ≫
          TopCat.ofHom (stabilizeGLHom R hst).classifyingSpaceMap := by
    ext x
    simp [MonoidHom.classifyingSpaceMap_comp]
  rw [hmap, TopCat.singularCohomologyMap_comp]

/-- Diagonal splitting vs block-diagonal compatibility on $B\mathrm{GL}$ maps:
the concatenated diagonal torus embeds into $\mathrm{GL}_{r+s}(R)$ identically whether directly
via `diagTorGLHom` or through `blockDiagGLHom (diagTorGLHom r, diagTorGLHom s)`. -/
theorem bgl_diagGL_blockDiag_classifyingSpaceMap (R : Type u) [CommRing R] (r s : ℕ) :
    let splitEmbed : (Fin r → Rˣ) × (Fin s → Rˣ) →* (Fin (r + s) → Rˣ) :=
      { toFun p := Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
        map_one' := by ext k; obtain ⟨a | b, hk⟩ :=
          Equiv.surjective finSumFinEquiv k <;> simp [← hk]
        map_mul' p q := by
          ext k; obtain ⟨a | b, hk⟩ := Equiv.surjective finSumFinEquiv k <;> simp [← hk] }
    (diagTorGLHom R (r + s)).comp splitEmbed =
      (blockDiagGLHom R r s).comp ((diagTorGLHom R r).prodMap (diagTorGLHom R s)) := by
  intro splitEmbed
  ext p i j
  change (TauCeti.diagGL (Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm) :
      Matrix (Fin (r + s)) (Fin (r + s)) R) i j =
    (blockDiagGL (TauCeti.diagGL p.1) (TauCeti.diagGL p.2) :
      Matrix (Fin (r + s)) (Fin (r + s)) R) i j
  rw [coe_blockDiagGL, Matrix.submatrix_apply]
  obtain ⟨a | a, rfl⟩ := Equiv.surjective finSumFinEquiv i <;>
    obtain ⟨b | b, rfl⟩ := Equiv.surjective finSumFinEquiv j
  · simp [TauCeti.diagGL_apply, Matrix.diagonal_apply]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, TauCeti.diagGL_apply,
      Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, TauCeti.diagGL_coe,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      ite_eq_right_iff]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, TauCeti.diagGL_apply,
      Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, TauCeti.diagGL_coe,
      finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      ite_eq_right_iff]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · simp [TauCeti.diagGL_apply, Matrix.diagonal_apply]

end ClassifyingSpacesBGL

/-! ### 3. Split-Rep Étale Chern Classes and $p$-Adic Projective Compatibility -/

section SplitRepAndPadicCompatibility

variable (F : Type u) [Field F]

/-- Stabilization invariance of `glPadicFirstChern` along `stabilizeGLHom`. -/
@[simp, grind =] theorem glPadicFirstChern_stabilizeGL {p r s : ℕ} [NeZero p]
    (hp : IsUnit (p : F)) (hrs : r ≤ s) (A : GL (Fin r) F) :
    glPadicFirstChern F p s hp (stabilizeGLHom F hrs A) = glPadicFirstChern F p r hp A :=
  glPadicFirstChern_stabilizeGL_eq F hp hrs A

/-- Block-diagonal multiplicativity of `glPadicFirstChern`. -/
@[grind =] theorem glPadicFirstChern_blockDiag {p r s : ℕ} [NeZero p]
    (hp : IsUnit (p : F)) (A : GL (Fin r) F) (B : GL (Fin s) F) :
    glPadicFirstChern F p (r + s) hp (blockDiagGLHom F r s (A, B)) =
      glPadicFirstChern F p r hp A * glPadicFirstChern F p s hp B := by
  rw [glPadicFirstChern_def, blockDiagGLHom_apply, det_blockDiagGL, map_mul,
    glPadicFirstChern_def, glPadicFirstChern_def]

/-- Split / diagonal-torus decomposition of `glPadicFirstChern`: on `diagTorGLHom F N t`,
`glPadicFirstChern` equals the product of the line-bundle classes. -/
@[grind =] theorem glPadicFirstChern_diagGL {p N : ℕ} [NeZero p]
    (hp : IsUnit (p : F)) (t : Fin N → Fˣ) :
    glPadicFirstChern F p N hp (diagTorGLHom F N t) =
      ∏ j : Fin N, kummerPadicFirstChern F p hp (t j) := by
  rw [glPadicFirstChern_def, diagTorGLHom_apply, TauCeti.det_diagGL, map_prod]

/-- Inner conjugation invariance of `glPadicFirstChern`. -/
@[grind =] theorem glPadicFirstChern_conj {p N : ℕ} [NeZero p]
    (hp : IsUnit (p : F)) (P A : GL (Fin N) F) :
    glPadicFirstChern F p N hp (glConjHom F N P A) = glPadicFirstChern F p N hp A := by
  rw [glPadicFirstChern_def, glConjHom_apply]
  simp only [map_mul, map_inv]
  rw [mul_right_comm, mul_inv_cancel, one_mul, glPadicFirstChern_def]

/-- Trivial-line stabilization for higher $p$-adic splitting Chern classes: appending a trivial
zero class (`Fin.snoc x 0`) leaves `padicTateSplittingChernClass` unchanged. -/
@[simp, grind =] theorem padicTateSplittingChernClass_snoc_zero {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) (i : ℕ) :
    padicTateSplittingChernClass F (Fin.snoc x 0) i = padicTateSplittingChernClass F x i := by
  have h :
      DirectSum.of (EvenPadicTateGrade F p) i ⟨padicTateSplittingChernClass F (Fin.snoc x 0) i⟩ =
        DirectSum.of (EvenPadicTateGrade F p) i ⟨padicTateSplittingChernClass F x i⟩ := by
    let y : Fin (N + 1) → PadicTateCohomologyClass F p 1 2 := Fin.snoc x 0
    have hfun :
        (fun j : Fin (N + 1) ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨y j⟩) =
          Fin.snoc (fun j : Fin N ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x j⟩) 0 := by
      funext j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp only [y, Fin.snoc_last]
        change DirectSum.of (EvenPadicTateGrade F p) 1 0 = 0
        exact map_zero (DirectSum.of (EvenPadicTateGrade F p) 1)
      · simp [y, Fin.snoc_castSucc]
    change DirectSum.of (EvenPadicTateGrade F p) i ⟨padicTateSplittingChernClass F y i⟩ =
      DirectSum.of (EvenPadicTateGrade F p) i ⟨padicTateSplittingChernClass F x i⟩
    rw [directSum_of_padicTateSplittingChernClass, directSum_of_padicTateSplittingChernClass,
      hfun, chernClass_def, totalChernPoly_def,
      chernClass_def, totalChernPoly_def, Fin.prod_univ_castSucc,
      Fin.snoc_last, Polynomial.C_0, zero_mul, add_zero, mul_one]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.snoc_castSucc]
  exact congrArg EvenPadicTateGrade.val (DirectSum.of_injective i h)

/-- Compatibility of `padicTateSplittingChernClass` with `padicTateCohomologyProj` across
projective levels $r \le s$: `padicTateCohomologyProj` maps the level-$s$ splitting class to the
level-$r$ splitting class, matching `modMGaloisSplittingChernClass`. -/
theorem padicTateSplittingChernClass_proj_compat {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) {r s : ℕ} (hrs : r ≤ s) (i : ℕ) :
    padicTateCohomologyProj F i (2 * i) hrs
        (modMGaloisSplittingChernClass F (fun j ↦ (x j).proj s) i) =
      modMGaloisSplittingChernClass F (fun j ↦ (x j).proj r) i := by
  rw [← padicTateSplittingChernClass_proj F x s i, ← padicTateSplittingChernClass_proj F x r i]
  exact (padicTateSplittingChernClass F x i).compat hrs

end SplitRepAndPadicCompatibility

/-! ### 4. Scheme Small-Étale Kummer First Chern Classes -/

section SchemeKummerChern

/-- Determinant homomorphism from $\mathrm{GL}_n(\Gamma(S, \mathcal{O}_S))$ to
$\mathrm{Multiplicative}(\mathrm{Additive}\,\Gamma(S, \mathcal{O}_S)^\times)$. -/
@[expose] def schemeDetToAdditive (S : Scheme.{u}) (n : ℕ) :
    GL (Fin n) Γ(S, ⊤) →* Multiplicative (Additive Γ(S, ⊤)ˣ) where
  toFun A := Multiplicative.ofAdd (Additive.ofMul (Matrix.GeneralLinearGroup.det A))
  map_one' := by simp
  map_mul' _ _ := by simp

@[simp, grind =] theorem schemeDetToAdditive_apply (S : Scheme.{u}) (n : ℕ)
    (A : GL (Fin n) Γ(S, ⊤)) :
    schemeDetToAdditive S n A =
      Multiplicative.ofAdd (Additive.ofMul (Matrix.GeneralLinearGroup.det A)) := rfl

/-- The **small étale Kummer first Chern class** on $\mathrm{GL}_n(\Gamma(S, \mathcal{O}_S))$ for
any scheme $S$ and $m$ invertible on $S$, obtained via `Scheme.kummerDelta` and $\det$. -/
@[expose] noncomputable def schemeKummerFirstChern (S : Scheme.{u}) (m n : ℕ)
    (hm : IsUnit (m : Γ(S, ⊤))) :
    GL (Fin n) Γ(S, ⊤) →* Multiplicative ((S.smallEtaleMu m).H 1) :=
  (Scheme.kummerDelta S m hm).toMultiplicative.comp (schemeDetToAdditive S n)

theorem schemeKummerFirstChern_def (S : Scheme.{u}) (m n : ℕ)
    (hm : IsUnit (m : Γ(S, ⊤))) (A : GL (Fin n) Γ(S, ⊤)) :
    Multiplicative.toAdd (schemeKummerFirstChern S m n hm A) =
      Scheme.kummerDelta S m hm (Additive.ofMul (Matrix.GeneralLinearGroup.det A)) := rfl

@[simp, grind =] theorem schemeKummerFirstChern_stabilizeGL (S : Scheme.{u}) {m r s : ℕ}
    (hm : IsUnit (m : Γ(S, ⊤))) (h : r ≤ s) (A : GL (Fin r) Γ(S, ⊤)) :
    schemeKummerFirstChern S m s hm (TauCeti.stabilizeGL Γ(S, ⊤) h A) =
      schemeKummerFirstChern S m r hm A := by
  apply Multiplicative.toAdd.injective
  rw [schemeKummerFirstChern_def, schemeKummerFirstChern_def, TauCeti.det_stabilizeGL]

/-- Kernel characterization of `schemeKummerFirstChern`: the class vanishes if and only if
$\det(A)$ is an $m$-th power in $\Gamma(S, \mathcal{O}_S)^\times$. -/
theorem schemeKummerFirstChern_eq_one_iff (S : Scheme.{u}) (m n : ℕ)
    (hm : IsUnit (m : Γ(S, ⊤))) (A : GL (Fin n) Γ(S, ⊤)) :
    schemeKummerFirstChern S m n hm A = 1 ↔
      ∃ v : Γ(S, ⊤)ˣ, v ^ m = Matrix.GeneralLinearGroup.det A := by
  have h1 : schemeKummerFirstChern S m n hm A = 1 ↔
      Multiplicative.toAdd (schemeKummerFirstChern S m n hm A) = 0 :=
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Multiplicative.toAdd.injective h⟩
  rw [h1, schemeKummerFirstChern_def]
  exact Scheme.kummerDelta_eq_zero_iff S m hm (Additive.ofMul (Matrix.GeneralLinearGroup.det A))

/-- The **étale Kummer first Chern class on line bundles**
$c_1^{\mathrm{ét}} : H_{\mathrm{ét}}^1(S, \mathbb{G}_m) \to_+ H_{\mathrm{ét}}^2(S, \mu_m)$,
defined as the connecting homomorphism $\delta$ of the Kummer short exact sequence
`0 → μ_m → 𝔾_m → 𝔾_m → 0` on `S_ét` when $m \in \Gamma(S, \mathcal{O}_S)^\times$. -/
noncomputable def schemePicFirstChern (S : Scheme.{u}) (m : ℕ)
    (hm : IsUnit (m : Γ(S, ⊤))) :
    S.smallEtaleGm.H 1 →+ (S.smallEtaleMu m).H 2 :=
  Sheaf.H.δ (S.shortExact_smallEtaleKummerShortComplex m hm) 1 2 rfl

/-- Definitional expansion of `schemePicFirstChern`. -/
theorem schemePicFirstChern_def (S : Scheme.{u}) (m : ℕ) (hm : IsUnit (m : Γ(S, ⊤))) :
    schemePicFirstChern S m hm =
      Sheaf.H.δ (S.shortExact_smallEtaleKummerShortComplex m hm) 1 2 rfl := by rfl

/-- Exactness of the Kummer connecting homomorphism on `Pic(S) = H¹_ét(S, 𝔾_m)`: a line-bundle
class maps to `0` in `H²_ét(S, μ_m)` iff it is an `m`-th tensor power in `H¹_ét(S, 𝔾_m)`. -/
theorem schemePicFirstChern_eq_zero_iff (S : Scheme.{u}) (m : ℕ) (hm : IsUnit (m : Γ(S, ⊤)))
    (L : S.smallEtaleGm.H 1) :
    schemePicFirstChern S m hm L = 0 ↔
      ∃ M : S.smallEtaleGm.H 1, Sheaf.H.map (S.smallEtalePowHom m) 1 M = L :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₃' (S.shortExact_smallEtaleKummerShortComplex m hm) 1 2 rfl) L

end SchemeKummerChern

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Grothendieck's relation, $B\mathrm{GL}_2$ pullback naturality, and
split $2$-adic $\mathrm{GL}_2(\mathbb{Q})$ Chern classes:
1. Over $\mathbb{Z}$, `grothendieckChernRelPoly ![2, 3]` is monic of degree $2$ and its root
   $\xi$ in `grothendieckBundleRing` satisfies $\xi^2 - 2\xi + 3 = 0$.
2. Over $\mathbb{Q}$, `glPadicFirstChern ℚ 2 2 _ (diagTorGLHom ℚ 2 ![(-1), 1]) ≠ 1`. -/
theorem glnEtaleChern_rat_witness :
    (grothendieckChernRelPoly (![2, 3] : Fin 2 → ℤ)).Monic ∧
      (grothendieckChernRelPoly (![2, 3] : Fin 2 → ℤ)).natDegree = 2 ∧
      (let ξ := grothendieckBundleGenerator (![2, 3] : Fin 2 → ℤ)
       ξ ^ 2 - 2 * ξ + 3 = 0) ∧
      (let hp : IsUnit ((2 : ℕ) : ℚ) := by norm_num
       glPadicFirstChern ℚ 2 2 hp (diagTorGLHom ℚ 2 ![(-1 : ℚˣ), 1]) ≠ 1) := by
  refine ⟨grothendieckChernRelPoly_monic _, natDegree_grothendieckChernRelPoly _, ?_, ?_⟩
  · dsimp only
    have hrel := grothendieckBundleRelation (![2, 3] : Fin 2 → ℤ)
    rw [Fin.sum_univ_two] at hrel
    simpa [sub_eq_add_neg, add_assoc] using hrel
  · dsimp only
    intro h1
    have hproj := congrArg
      (fun c : Multiplicative (PadicTateCohomologyClass ℚ 2 1 1) ↦
        (Multiplicative.toAdd c).proj 1) h1
    rw [glPadicFirstChern_proj, toAdd_one, PadicTateCohomologyClass.proj_zero,
      diagTorGLHom_apply, glFirstChern_diagGL, Fin.prod_univ_two] at hproj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one] at hproj
    have hneg : glFirstChern ℚ 2 1 (by norm_num) (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1)) =
        1 := by
      rw [glFirstChern_scalar]
      exact Multiplicative.toAdd.injective (by simpa using hproj)
    exact glFirstChern_spec_rat_nontrivial hneg

/-- Over $\mathrm{Spec}\,\mathbb{Q}$ with $m = 2$, `schemeKummerFirstChern` is nontrivial on
$\mathrm{diag}(-1)$. -/
theorem schemeKummerFirstChern_spec_rat_nontrivial :
    let u_neg1 : Γ(Spec (.of ℚ), ⊤)ˣ :=
      Units.map (Scheme.ΓSpecIso (.of ℚ)).inv.hom.toMonoidHom (-1 : ℚˣ)
    schemeKummerFirstChern (Spec (.of ℚ)) 2 1 Scheme.isUnit_two_spec_rat
        (Matrix.GeneralLinearGroup.scalar (Fin 1) u_neg1) ≠ 1 := by
  intro u_neg1 h1
  have h0 : Multiplicative.toAdd (schemeKummerFirstChern (Spec (.of ℚ)) 2 1
      Scheme.isUnit_two_spec_rat (Matrix.GeneralLinearGroup.scalar (Fin 1) u_neg1)) = 0 := by
    simpa using congrArg Multiplicative.toAdd h1
  rw [schemeKummerFirstChern_def, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    pow_one] at h0
  exact Scheme.kummerDelta_neg_one_spec_rat_ne_zero h0

/-- Sharpness witness in characteristic $p$ and $B\mathrm{GL}_N$ pullback cohomology:
1. Over $\mathbb{F}_p(t)$ ($p$ prime), $p$ is not invertible and level-$1$ mod-$p$ cohomology
   collapses to `Subsingleton`.
2. On $B(S_3)$ ($|S_3| = 6$ invertible over $\mathbb{Q}$), degree-$n \ge 1$ singular cohomology
   with $\mathbb{Q}$-coefficients collapses to `Subsingleton`, matching `groupCohomology`. -/
theorem glnEtaleChern_sharpness (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ IsUnit (p : RatFunc (ZMod p)) ∧
      Subsingleton (continuousCohomology 1 (modMTateTwistRep (RatFunc (ZMod p)) p 1)) ∧
      Subsingleton ((TopCat.of (TauCeti.classifyingSpace (Equiv.Perm (Fin 3)))).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (n + 1)) := by
  refine ⟨(subsingleton_modMTateTwistCohomology_charP p).1,
    (subsingleton_modMTateTwistCohomology_charP p).2, ?_⟩
  have hunit : IsUnit (Nat.card (Equiv.Perm (Fin 3)) : ℚ) := by
    rw [Nat.card_perm, Nat.card_fin]
    exact IsUnit.mk0 _ (by norm_num)
  have hsub := groupCohomology.subsingleton_of_isUnit_natCard
    (Rep.trivial ℚ (Equiv.Perm (Fin 3)) ℚ) hunit n
  exact (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    ℚ (Equiv.Perm (Fin 3)) ℚ (n + 1)).toLinearEquiv.toEquiv.subsingleton

end Witnesses

end NumberTheory.SouleEtaleChernMultiplicativity
