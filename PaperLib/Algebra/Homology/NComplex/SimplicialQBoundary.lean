module

public import PaperLib.Algebra.Homology.NComplex.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Simplicial $q$-Boundary Operators and Kapranov $N$-Complexes

For any commutative ring $R$, scalar $q \in R$, and simplicial $R$-module
$M : \mathrm{SimplicialObject}\;(\mathrm{ModuleCat}\;R)$, Kapranov's simplicial $q$-differential
$${}_q b_n = \sum_{i = 0}^{n + 1} q^i \cdot M.\delta_i : M_{n + 1} \longrightarrow M_n$$
satisfies the universal iterated composition identity
$$({}_q b)^m = [m]_q! \cdot \Phi_q(m),$$
where $\Phi_q(m)$ is an explicit $q$-weighted sum of iterated face maps indexed by weakly
increasing face-index sequences of length $m$. Consequently, whenever $[N]_q! = 0$ in $R$ (in
particular when $q$ is a primitive $N$-th root of unity in an integral domain with $N \ge 2$, or
at $q = -1$ and $N = 2$), $(M, {}_q b)$ defines a genuine $N$-complex
`PaperLib.CategoryTheory.NComplex (ModuleCat R) N`, functorially and $R$-linearly in $M$.

At $q = -1$ and $N = 2$, ${}_{-1} b_n$ coincides with the differential of Mathlib's
`AlgebraicTopology.alternatingFaceMapComplex`, and the total homology of the resulting $2$-complex
in degree $n \in \mathbb{N}$ identifies canonically with the ordinary homology of
`((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat R)).obj M)`.

## Main definitions

- `PaperLib.CategoryTheory.NComplex.simplicialQDiff`: Kapranov's simplicial $q$-differential
  ${}_q b_n = \sum_{i = 0}^{n + 1} q^i \cdot M.\delta_i : M_{n + 1} \to M_n$.
- `PaperLib.CategoryTheory.NComplex.simplicialQPhiAux`,
  `PaperLib.CategoryTheory.NComplex.simplicialQPhi`: $q$-weighted iterated face-map operators.
- `PaperLib.CategoryTheory.NComplex.simplicialQComplex`,
  `PaperLib.CategoryTheory.NComplex.simplicialQComplexOfPrimitiveRoot`,
  `PaperLib.CategoryTheory.NComplex.simplicialQComplexMap`,
  `PaperLib.CategoryTheory.NComplex.simplicialQComplexFunctor`: functorial, additive, and $R$-linear
  construction of the simplicial $q$-complex in `NComplex (ModuleCat R) N`.
- `PaperLib.CategoryTheory.NComplex.simplicialQComplexNegOneHomologyOneIso`,
  `PaperLib.CategoryTheory.NComplex.simplicialQComplexNegOneHomologyIso`,
  `PaperLib.CategoryTheory.NComplex.simplicialQComplexNegOneToChainComplexHomologyIso`: canonical
  homology isomorphisms at $q = -1$, $N = 2$ with `AlgebraicTopology.alternatingFaceMapComplex`.
- `PaperLib.CategoryTheory.NComplex.simplicialCoordModule`: coordinate simplicial $R$-module.

## Main results

- `PaperLib.CategoryTheory.NComplex.iterNatMap_simplicialQDiff_eq_qFactorial_smul`,
  `PaperLib.CategoryTheory.NComplex.iterNatLinearMap_simplicialQDiff_eq_qFactorial_smul`:
  Kapranov's $m$-fold composition identity $({}_q b)^m = [m]_q! \cdot \Phi_q(m)$.
- `PaperLib.CategoryTheory.NComplex.qInt_eq_zero_of_isPrimitiveRoot`,
  `PaperLib.CategoryTheory.NComplex.qFactorial_eq_zero_of_isPrimitiveRoot`,
  `PaperLib.CategoryTheory.NComplex.qFactorial_eq_zero_of_qInt_eq_zero`,
  `PaperLib.CategoryTheory.NComplex.qFactorial_neg_one_two`,
  `PaperLib.CategoryTheory.NComplex.iterNatMap_simplicialQDiff_eq_zero`: vanishing criteria for
  $[N]_q$, $[N]_q!$, and $({}_q b)^N$.
- `PaperLib.CategoryTheory.NComplex.simplicialQDiff_const`,
  `PaperLib.CategoryTheory.NComplex.nontrivial_simplicialQComplex_const_totalHomology_zero`,
  `PaperLib.CategoryTheory.NComplex.simplicialQDiff_coord_comp_ne_zero`,
  `PaperLib.CategoryTheory.NComplex.simplicialQComplex_exp_three_iterDiff_two_ne_zero`:
  non-vacuity and sharpness results for $N$-complexes and primitive third roots of unity.

## References

- M. M. Kapranov, *On the $q$-analog of homological algebra*, `doi:10.48550/ARXIV.Q-ALG/9611005`.
- M. Dubois-Violette, *$d^N = 0$: Generalized Homology*, K-Theory **14** (1998), no. 4, 371–404,
  `doi:10.1023/a:1007786403736`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  ISBN `0-521-43500-5`, `doi:10.1017/cbo9781139644136`.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, ISBN `0-387-94370-6`, `doi:10.1007/978-1-4612-0783-2`.

## Tags

homological algebra, simplicial module, N-complex, q-differential, Kapranov
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe v u

namespace PaperLib.CategoryTheory
namespace NComplex

section QRootVanishing

/-- For a primitive $N$-th root of unity $q$ in an integral domain $R$ with $N \ge 2$, the
Gaussian $q$-integer $[N]_q = \sum_{i = 0}^{N - 1} q^i$ vanishes. -/
theorem qInt_eq_zero_of_isPrimitiveRoot {R : Type u} [CommRing R] [IsDomain R] {q : R} {N : ℕ}
    (hN : 2 ≤ N) (hq : IsPrimitiveRoot q N) : QAnalogue.qInt q N = 0 := by
  rw [QAnalogue.qInt_def]
  exact hq.geom_sum_eq_zero (by omega)

/-- Whenever $[N]_q = 0$ with $1 \le N$ in a semiring $R$, the $q$-factorial $[N]_q!$ vanishes. -/
theorem qFactorial_eq_zero_of_qInt_eq_zero {R : Type u} [Semiring R] {q : R} {N : ℕ}
    (hN : 1 ≤ N) (hq : QAnalogue.qInt q N = 0) : QAnalogue.qFactorial q N = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [QAnalogue.qFactorial_succ, hq, mul_zero]

/-- For a primitive $N$-th root of unity $q$ in an integral domain $R$ with $N \ge 2$, the
$q$-factorial $[N]_q!$ vanishes. -/
theorem qFactorial_eq_zero_of_isPrimitiveRoot {R : Type u} [CommRing R] [IsDomain R] {q : R}
    {N : ℕ} (hN : 2 ≤ N) (hq : IsPrimitiveRoot q N) : QAnalogue.qFactorial q N = 0 :=
  qFactorial_eq_zero_of_qInt_eq_zero (by omega) (qInt_eq_zero_of_isPrimitiveRoot hN hq)

/-- At $q = -1$ and $N = 2$, the $q$-factorial $[2]_{-1}!$ vanishes in any ring $R$. -/
@[simp, grind =]
theorem qFactorial_neg_one_two {R : Type u} [Ring R] : QAnalogue.qFactorial (-1 : R) 2 = 0 := by
  rw [QAnalogue.qFactorial_succ, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one,
    add_neg_cancel, mul_zero]

end QRootVanishing

section SimplicialQDiff

variable {R : Type u} [CommRing R]

/-- Kapranov's simplicial $q$-differential
${}_q b_n = \sum_{i = 0}^{n + 1} q^i \cdot M.\delta_i : M_{n + 1} \to M_n$
on a simplicial $R$-module `M : SimplicialObject (ModuleCat R)`. -/
@[expose] def simplicialQDiff (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (n : ℕ) :
    M _⦋n + 1⦌ ⟶ M _⦋n⦌ :=
  ∑ i : Fin (n + 2), q ^ (i : ℕ) • M.δ i

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.simplicialQDiff`. -/
theorem simplicialQDiff_def (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (n : ℕ) :
    simplicialQDiff M q n = ∑ i : Fin (n + 2), q ^ (i : ℕ) • M.δ i := rfl

@[simp, grind =]
theorem simplicialQDiff_apply (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (n : ℕ)
    (x : M _⦋n + 1⦌) :
    (simplicialQDiff M q n).hom x = ∑ i : Fin (n + 2), q ^ (i : ℕ) • (M.δ i).hom x := by
  rw [simplicialQDiff_def, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ModuleCat.hom_smul, LinearMap.smul_apply]

/-- At $q = -1$, `simplicialQDiff` coincides with the alternating face map differential
`AlgebraicTopology.AlternatingFaceMapComplex.objD`. -/
@[simp, grind =]
theorem simplicialQDiff_neg_one_eq_alternatingFaceMapComplex_d
    (M : SimplicialObject (ModuleCat.{v} R)) (n : ℕ) :
    simplicialQDiff M (-1 : R) n = AlgebraicTopology.AlternatingFaceMapComplex.objD M n := by
  rw [simplicialQDiff_def, AlgebraicTopology.AlternatingFaceMapComplex.objD]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext x
  rw [ModuleCat.hom_smul, ModuleCat.hom_zsmul, LinearMap.smul_apply, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul R]
  simp

/-- Naturality of `simplicialQDiff` with respect to morphisms of simplicial $R$-modules. -/
@[reassoc (attr := simp)]
theorem simplicialQDiff_naturality {M M' : SimplicialObject (ModuleCat.{v} R)}
    (f : M ⟶ M') (q : R) (n : ℕ) :
    simplicialQDiff M q n ≫ f.app (op ⦋n⦌) = f.app (op ⦋n + 1⦌) ≫ simplicialQDiff M' q n := by
  simp only [simplicialQDiff_def, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [SimplicialObject.δ_naturality]

end SimplicialQDiff

section KapranovIdentity

variable {R : Type u} [CommRing R]

private lemma eqToHom_simplicial_comp_δ (M : SimplicialObject (ModuleCat.{v} R)) {a b : ℕ}
    (h : a = b) (i : Fin (a + 2)) (j : Fin (b + 2)) (hij : i.1 = j.1) :
    M.δ i ≫ eqToHom (congrArg (fun t ↦ M _⦋t⦌) h) =
      eqToHom (congrArg (fun t ↦ M _⦋t⦌) (congrArg (· + 1) h)) ≫ M.δ j := by
  subst h; cases Fin.ext hij; simp

private lemma eqToHom_simplicial_naturality {M M' : SimplicialObject (ModuleCat.{v} R)}
    (f : M ⟶ M') {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (fun t ↦ M _⦋t⦌) h) ≫ f.app (op ⦋b⦌) =
      f.app (op ⦋a⦌) ≫ eqToHom (congrArg (fun t ↦ M' _⦋t⦌) h) := by
  subst h; simp

/-- Kapranov's bounded canonical face-sum operator
$\Phi_q(k, n, m) : M_{n + k} \to M_n$, summing $q^{i_0 + \cdots + i_{k - 1}} \cdot
(M.\delta_{i_0} \gg \cdots \gg M.\delta_{i_{k - 1}})$ over all weakly increasing sequences
$0 \le i_0 \le \cdots \le i_{k - 1} < m$ for $m \le n + 2$. -/
@[expose] def simplicialQPhiAux (M : SimplicialObject (ModuleCat.{v} R)) (q : R) :
    ∀ (k n m : ℕ), m ≤ n + 2 → (M _⦋n + k⦌ ⟶ M _⦋n⦌)
  | 0, _, _, _ => 𝟙 _
  | k + 1, n, m, hm =>
    ∑ j : Fin m,
      q ^ j.1 •
        (eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 1) = (n + 1) + k)) ≫
          simplicialQPhiAux M q k (n + 1) (j.1 + 1) (by omega) ≫ M.δ ⟨j.1, by omega⟩)

@[simp]
theorem simplicialQPhiAux_zero (M : SimplicialObject (ModuleCat.{v} R)) (q : R)
    (n m : ℕ) (hm : m ≤ n + 2) :
    simplicialQPhiAux M q 0 n m hm = 𝟙 (M _⦋n⦌) := rfl

/-- Recursive step equation for `PaperLib.CategoryTheory.NComplex.simplicialQPhiAux`. -/
theorem simplicialQPhiAux_succ (M : SimplicialObject (ModuleCat.{v} R)) (q : R)
    (k n m : ℕ) (hm : m ≤ n + 2) :
    simplicialQPhiAux M q (k + 1) n m hm =
      ∑ j : Fin m,
        q ^ j.1 •
          (eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 1) = (n + 1) + k)) ≫
            simplicialQPhiAux M q k (n + 1) (j.1 + 1) (by omega) ≫ M.δ ⟨j.1, by omega⟩) := rfl

/-- Kapranov's canonical $m$-step operator $\Phi_q(m, n) : M_{n + m} \to M_n$, summing
$q$-weighted iterated face maps over weakly increasing index sequences of length $m$ in
$\{0, \dots, n + 1\}$. -/
@[expose] def simplicialQPhi (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (m n : ℕ) :
    M _⦋n + m⦌ ⟶ M _⦋n⦌ :=
  simplicialQPhiAux M q m n (n + 2) (le_refl _)

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.simplicialQPhi`. -/
theorem simplicialQPhi_def (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (m n : ℕ) :
    simplicialQPhi M q m n = simplicialQPhiAux M q m n (n + 2) (le_refl _) := rfl

@[simp]
theorem simplicialQPhi_zero (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (n : ℕ) :
    simplicialQPhi M q 0 n = 𝟙 (M _⦋n⦌) := rfl

/-- At step $1$, Kapranov's operator $\Phi_q(1, n)$ coincides with `simplicialQDiff M q n`. -/
@[simp]
theorem simplicialQPhi_one (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (n : ℕ) :
    simplicialQPhi M q 1 n = simplicialQDiff M q n := by
  rw [simplicialQPhi_def, simplicialQPhiAux_succ, simplicialQDiff_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [simplicialQPhiAux_zero, Category.id_comp, eqToHom_refl]

/-- At step $2$, Kapranov's operator $\Phi_q(2, n)$ is the explicit $q$-weighted sum over weakly
increasing pairs $0 \le i \le j \le n + 1$ of $M.\delta_i \gg M.\delta_j$. -/
theorem simplicialQPhi_two (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (n : ℕ) :
    simplicialQPhi M q 2 n =
      ∑ j : Fin (n + 2), ∑ i : Fin (j.1 + 1),
        q ^ (i.1 + j.1) • (M.δ ⟨i.1, by omega⟩ ≫ M.δ j) := by
  rw [simplicialQPhi_def, simplicialQPhiAux_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [simplicialQPhiAux_succ, Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [simplicialQPhiAux_zero, eqToHom_refl, Category.id_comp, Linear.comp_smul,
      Linear.smul_comp, smul_smul, ← pow_add, add_comm j.1 i.1]

private lemma simplicialQPhiAux_naturality {M M' : SimplicialObject (ModuleCat.{v} R)}
    (f : M ⟶ M') (q : R) :
    ∀ (k n m : ℕ) (hm : m ≤ n + 2),
      simplicialQPhiAux M q k n m hm ≫ f.app (op ⦋n⦌) =
        f.app (op ⦋n + k⦌) ≫ simplicialQPhiAux M' q k n m hm
  | 0, _, _, _ => by simp [simplicialQPhiAux_zero]
  | k + 1, n, m, hm => by
    rw [simplicialQPhiAux_succ, simplicialQPhiAux_succ, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    congr 1
    rw [SimplicialObject.δ_naturality, ← Category.assoc (simplicialQPhiAux M q k _ _ _),
      simplicialQPhiAux_naturality f q k (n + 1) (j.1 + 1) (by omega), Category.assoc,
      ← Category.assoc (eqToHom _), eqToHom_simplicial_naturality f (by omega), Category.assoc]

/-- Naturality of Kapranov's operator `simplicialQPhi` in the simplicial $R$-module. -/
@[reassoc]
theorem simplicialQPhi_naturality {M M' : SimplicialObject (ModuleCat.{v} R)}
    (f : M ⟶ M') (q : R) (m n : ℕ) :
    simplicialQPhi M q m n ≫ f.app (op ⦋n⦌) = f.app (op ⦋n + m⦌) ≫ simplicialQPhi M' q m n :=
  simplicialQPhiAux_naturality f q m n (n + 2) (le_refl _)

private lemma δ_comp_simplicialQPhiAux (M : SimplicialObject (ModuleCat.{v} R)) (q : R) :
    ∀ (k n b s : ℕ) (hb : b ≤ n + 2) (hs : s < n + 2) (_hbs : b ≤ s + 1),
      M.δ ⟨s + k, by omega⟩ ≫ simplicialQPhiAux M q k n b hb =
        eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + k + 1 = (n + 1) + k)) ≫
          simplicialQPhiAux M q k (n + 1) b (by omega) ≫ M.δ ⟨s, hs⟩
  | 0, n, _, s, _, hs, _ => by
    simp only [simplicialQPhiAux_zero, eqToHom_refl, Category.id_comp]; rfl
  | k + 1, n, b, s, hb, hs, hbs => by
    rw [simplicialQPhiAux_succ, simplicialQPhiAux_succ, Preadditive.comp_sum,
      Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Linear.comp_smul, Linear.smul_comp]
    congr 1
    have hcast1 := eqToHom_simplicial_comp_δ M (by omega : n + (k + 1) = (n + 1) + k)
      ⟨s + (k + 1), by omega⟩ ⟨(s + 1) + k, by omega⟩ (by dsimp; omega)
    have hih := δ_comp_simplicialQPhiAux M q k (n + 1) (j.1 + 1) (s + 1)
      (by have := j.2; omega) (by omega) (by have := j.2; omega)
    have hδ :
        M.δ (⟨s + 1, by omega⟩ : Fin (n + 3)) ≫ M.δ (⟨j.1, by omega⟩ : Fin (n + 2)) =
          M.δ (⟨j.1, by omega⟩ : Fin (n + 3)) ≫ M.δ (⟨s, hs⟩ : Fin (n + 2)) := by
      have hle : (⟨j.1, by omega⟩ : Fin (n + 2)) ≤ ⟨s, hs⟩ :=
        Fin.mk_le_mk.mpr (by have := j.2; omega)
      simpa [Fin.succ_mk, Fin.castSucc_mk] using M.δ_comp_δ hle
    rw [← Category.assoc, hcast1, Category.assoc, ← Category.assoc (M.δ _), hih, Category.assoc,
      Category.assoc, hδ]
    simp only [Category.assoc, eqToHom_trans_assoc]

private lemma partialQDiff_comp_simplicialQPhiAux (M : SimplicialObject (ModuleCat.{v} R)) (q : R) :
    ∀ (k n m : ℕ) (hm : m ≤ n + 2),
      (∑ r : Fin (m + k), q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin ((n + k) + 2))) ≫
          simplicialQPhiAux M q k n m hm =
        QAnalogue.qInt q (k + 1) • simplicialQPhiAux M q (k + 1) n m hm
  | 0, n, m, hm => by
    simp only [Nat.zero_add, QAnalogue.qInt_one_right, one_smul, simplicialQPhiAux_zero,
      simplicialQPhiAux_succ, eqToHom_refl, Category.id_comp]
    exact Category.comp_id _
  | k + 1, n, m, hm => by
    let term : ∀ (s j : ℕ), s < m → j ≤ s → (M _⦋n + (k + 2)⦌ ⟶ M _⦋n⦌) :=
      fun s j hs hj ↦
        q ^ s • (q ^ j •
          (eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 2) = (n + 1) + (k + 1))) ≫
            eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : (n + 1) + (k + 1) = (n + 2) + k)) ≫
            simplicialQPhiAux M q k (n + 2) (j + 1) (by omega) ≫
            M.δ ⟨j, by omega⟩ ≫ M.δ ⟨s, by omega⟩))
    have hsplit_inner : ∀ j : Fin m,
        (∑ r : Fin (m + (k + 1)), q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin ((n + (k + 1)) + 2))) ≫
            (eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 1) = (n + 1) + k)) ≫
              simplicialQPhiAux M q k (n + 1) (j.1 + 1) (by omega) ≫ M.δ ⟨j.1, by omega⟩) =
          QAnalogue.qInt q (k + 1) •
            (eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 2) = (n + 1) + (k + 1))) ≫
              simplicialQPhiAux M q (k + 1) (n + 1) (j.1 + 1) (by omega) ≫ M.δ ⟨j.1, by omega⟩) +
          ∑ t : Fin (m - j.1),
            q ^ ((j.1 + t.1) + k + 1) •
              (eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 2) = (n + 1) + (k + 1))) ≫
                eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : (n + 1) + (k + 1) = (n + 2) + k)) ≫
                simplicialQPhiAux M q k (n + 2) (j.1 + 1) (by omega) ≫
                M.δ ⟨j.1, by omega⟩ ≫ M.δ ⟨j.1 + t.1, by omega⟩) := by
      intro j
      have hlen : (j.1 + 1 + k) + (m - j.1) = m + (k + 1) := by omega
      have hsum_split :
          (∑ r : Fin (m + (k + 1)), q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin ((n + (k + 1)) + 2))) =
            (∑ r : Fin (j.1 + 1 + k), q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin ((n + (k + 1)) + 2))) +
            (∑ t : Fin (m - j.1), q ^ ((j.1 + t.1) + k + 1) •
                M.δ (⟨(j.1 + t.1) + k + 1, by omega⟩ : Fin ((n + (k + 1)) + 2))) := by
        rw [← Fin.sum_congr' (fun i : Fin (m + (k + 1)) ↦
            q ^ i.1 • M.δ (⟨i.1, by omega⟩ : Fin ((n + (k + 1)) + 2))) hlen, Fin.sum_univ_add]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hval : (Fin.cast hlen (Fin.natAdd (j.1 + 1 + k) t)).1 = (j.1 + t.1) + k + 1 := by
          dsimp; omega
        simp only [hval]
      rw [hsum_split, Preadditive.add_comp]
      congr 1
      · have hmove :
            (∑ r : Fin (j.1 + 1 + k), q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin ((n + (k + 1)) + 2))) ≫
                eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 1) = (n + 1) + k)) =
              eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 2) = (n + 1) + (k + 1))) ≫
                (∑ r : Fin (j.1 + 1 + k),
                  q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin (((n + 1) + k) + 2))) := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [Linear.smul_comp, Linear.comp_smul]
          congr 1
          exact eqToHom_simplicial_comp_δ M (by omega : n + (k + 1) = (n + 1) + k)
            ⟨r.1, by omega⟩ ⟨r.1, by omega⟩ rfl
        rw [← Category.assoc, hmove, Category.assoc,
          ← Category.assoc (∑ r : Fin (j.1 + 1 + k), _),
          partialQDiff_comp_simplicialQPhiAux M q k (n + 1) (j.1 + 1) (by omega)]
        simp only [Linear.smul_comp, Linear.comp_smul]
      · rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Linear.smul_comp]
        congr 1
        have hcast1 := eqToHom_simplicial_comp_δ M (by omega : n + (k + 1) = (n + 1) + k)
          ⟨(j.1 + t.1) + k + 1, by omega⟩ ⟨(j.1 + t.1 + 1) + k, by omega⟩ (by dsimp; omega)
        have hpush := δ_comp_simplicialQPhiAux M q k (n + 1) (j.1 + 1) (j.1 + t.1 + 1)
          (by have := j.2; omega) (by have := t.2; omega) (by omega)
        have hδ :
            M.δ (⟨j.1 + t.1 + 1, by omega⟩ : Fin (n + 3)) ≫ M.δ (⟨j.1, by omega⟩ : Fin (n + 2)) =
              M.δ (⟨j.1, by omega⟩ : Fin (n + 3)) ≫ M.δ (⟨j.1 + t.1, by omega⟩ : Fin (n + 2)) := by
          have hle : (⟨j.1, by omega⟩ : Fin (n + 2)) ≤ ⟨j.1 + t.1, by omega⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          simpa [Fin.succ_mk, Fin.castSucc_mk] using M.δ_comp_δ hle
        rw [← Category.assoc, hcast1, Category.assoc, ← Category.assoc (M.δ _), hpush,
          Category.assoc, Category.assoc, hδ]
    rw [simplicialQPhiAux_succ M q k n m hm, Preadditive.comp_sum]
    have hstep1 :
        (∑ j : Fin m,
          (∑ r : Fin (m + (k + 1)), q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin ((n + (k + 1)) + 2))) ≫
            (q ^ j.1 •
              (eqToHom (congrArg (fun t ↦ M _⦋t⦌) (by omega : n + (k + 1) = (n + 1) + k)) ≫
                simplicialQPhiAux M q k (n + 1) (j.1 + 1) (by omega) ≫ M.δ ⟨j.1, by omega⟩))) =
        QAnalogue.qInt q (k + 1) • simplicialQPhiAux M q (k + 2) n m hm +
          ∑ j : Fin m, ∑ t : Fin (m - j.1),
            q ^ (k + 1) • term (j.1 + t.1) j.1 (by omega) (by omega) := by
      simp_rw [Linear.comp_smul, hsplit_inner, smul_add, Finset.sum_add_distrib]
      congr 1
      · rw [simplicialQPhiAux_succ M q (k + 1) n m hm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, mul_comm]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [term, smul_smul, ← pow_add]
        congr 2; omega
    have hreindex :
        (∑ j : Fin m, ∑ t : Fin (m - j.1),
          q ^ (k + 1) • term (j.1 + t.1) j.1 (by omega) (by omega)) =
        q ^ (k + 1) • simplicialQPhiAux M q (k + 2) n m hm := by
      simp_rw [← Finset.smul_sum]
      congr 1
      have hswap :
          (∑ j : Fin m, ∑ t : Fin (m - j.1), term (j.1 + t.1) j.1 (by omega) (by omega)) =
          ∑ s : Fin m, ∑ j : Fin (s.1 + 1), term s.1 j.1 s.2 (by omega) := by
        rw [← Fintype.sum_sigma (f := fun p : Σ j : Fin m, Fin (m - j.1) ↦
            term (p.1.1 + p.2.1) p.1.1 (by omega) (by omega)),
          ← Fintype.sum_sigma (f := fun p : Σ s : Fin m, Fin (s.1 + 1) ↦
            term p.1.1 p.2.1 p.1.2 (by omega))]
        let e : (Σ j : Fin m, Fin (m - j.1)) ≃ (Σ s : Fin m, Fin (s.1 + 1)) :=
          { toFun := fun p ↦ ⟨⟨p.1.1 + p.2.1, by omega⟩, ⟨p.1.1, by dsimp; omega⟩⟩
            invFun := fun q' ↦ ⟨⟨q'.2.1, by omega⟩, ⟨q'.1.1 - q'.2.1, by dsimp; omega⟩⟩
            left_inv := fun ⟨⟨j, hj⟩, ⟨t, ht⟩⟩ ↦
              Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (by dsimp; omega)))
            right_inv := fun ⟨⟨s, hs⟩, ⟨j, hj⟩⟩ ↦ by
              have hjs : j ≤ s := by dsimp at hj; omega
              refine Sigma.ext (Fin.ext (Nat.add_sub_of_le hjs)) ?_
              exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl }
        exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      rw [hswap, simplicialQPhiAux_succ M q (k + 1) n m hm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [simplicialQPhiAux_succ M q k (n + 1) (s.1 + 1) (by omega), Preadditive.sum_comp,
        Preadditive.comp_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [term, Linear.comp_smul, Linear.smul_comp, Category.assoc]
    rw [hstep1, hreindex, ← add_smul, ← QAnalogue.qInt_succ]

/-- Kapranov's universal $q$-factorial identity for the $m$-fold iterated simplicial
$q$-differential on any simplicial $R$-module `M`:
$$({}_q b)^m_n = [m]_q! \cdot \Phi_q(m, n) : M_{n + m} \longrightarrow M_n.$$ -/
theorem iterNatMap_simplicialQDiff_eq_qFactorial_smul (M : SimplicialObject (ModuleCat.{v} R))
    (q : R) :
    ∀ (m n : ℕ),
      iterNatMap (fun i ↦ M _⦋i⦌) (simplicialQDiff M q) m n =
        QAnalogue.qFactorial q m • simplicialQPhi M q m n
  | 0, n => by simp [iterNatMap_zero, simplicialQPhi_zero]
  | m + 1, n => by
    rw [iterNatMap_succ, iterNatMap_simplicialQDiff_eq_qFactorial_smul M q m n, Linear.comp_smul,
      simplicialQPhi_def]
    have hdiff : simplicialQDiff M q (n + m) =
        ∑ r : Fin ((n + 2) + m), q ^ r.1 • M.δ (⟨r.1, by omega⟩ : Fin ((n + m) + 2)) := by
      rw [simplicialQDiff_def]
      exact Fin.sum_congr' (fun i : Fin ((n + 2) + m) ↦
        q ^ i.1 • M.δ (⟨i.1, by omega⟩ : Fin ((n + m) + 2))) (by omega)
    rw [hdiff, partialQDiff_comp_simplicialQPhiAux M q m n (n + 2) (le_refl _), smul_smul,
      ← QAnalogue.qFactorial_succ, ← simplicialQPhi_def]

/-- Linear-map formulation of Kapranov's $q$-factorial identity for `iterNatLinearMap`. -/
theorem iterNatLinearMap_simplicialQDiff_eq_qFactorial_smul
    (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (m n : ℕ) :
    iterNatLinearMap (M := fun i ↦ (M _⦋i⦌ : Type v)) (fun i ↦ (simplicialQDiff M q i).hom) m n =
      QAnalogue.qFactorial q m • (simplicialQPhi M q m n).hom := by
  have h :
      ModuleCat.ofHom
          (iterNatLinearMap (M := fun i ↦ (M _⦋i⦌ : Type v))
            (fun i ↦ (simplicialQDiff M q i).hom) m n) =
        iterNatMap (fun i ↦ M _⦋i⦌) (simplicialQDiff M q) m n := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterNatMap_succ, ← ih]
      rfl
  rw [← ModuleCat.hom_smul, ← iterNatMap_simplicialQDiff_eq_qFactorial_smul M q m n, ← h]
  rfl

/-- Whenever $[N]_q! = 0$ in $R$, the $N$-fold iterate of `simplicialQDiff M q` vanishes in every
degree $n \in \mathbb{N}$. -/
theorem iterNatMap_simplicialQDiff_eq_zero (M : SimplicialObject (ModuleCat.{v} R)) {q : R}
    {N : ℕ} (hq : QAnalogue.qFactorial q N = 0) (n : ℕ) :
    iterNatMap (fun i ↦ M _⦋i⦌) (simplicialQDiff M q) N n = 0 := by
  rw [iterNatMap_simplicialQDiff_eq_qFactorial_smul, hq, zero_smul]

/-- Linear-map vanishing of the $N$-fold iterate of `simplicialQDiff M q` when $[N]_q! = 0$. -/
theorem iterNatLinearMap_simplicialQDiff_eq_zero (M : SimplicialObject (ModuleCat.{v} R)) {q : R}
    {N : ℕ} (hq : QAnalogue.qFactorial q N = 0) (n : ℕ) :
    iterNatLinearMap (M := fun i ↦ (M _⦋i⦌ : Type v)) (fun i ↦ (simplicialQDiff M q i).hom) N n =
      0 := by
  rw [iterNatLinearMap_simplicialQDiff_eq_qFactorial_smul, hq, zero_smul]

end KapranovIdentity

section SimplicialQComplex

variable {R : Type u} [CommRing R]

/-- The Kapranov $N$-complex in `ModuleCat R` attached to a simplicial $R$-module `M` and scalar
`q : R` satisfying $[N]_q! = 0$, constructed via `extendNatModule` so that degree $n \in \mathbb{N}$
carries $M _⦋n⦌$, degree $n + 1 \to n$ carries `simplicialQDiff M q n`, and negative degrees carry
the zero module `PUnit`. -/
@[expose] def simplicialQComplex (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) : NComplex (ModuleCat.{v} R) N :=
  extendNatModule (fun n ↦ (M _⦋n⦌ : Type v)) (fun n ↦ (simplicialQDiff M q n).hom)
    (iterNatLinearMap_simplicialQDiff_eq_zero M hq)

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.simplicialQComplex`. -/
theorem simplicialQComplex_def (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) :
    simplicialQComplex M q N hq =
      extendNatModule (fun n ↦ (M _⦋n⦌ : Type v)) (fun n ↦ (simplicialQDiff M q n).hom)
        (iterNatLinearMap_simplicialQDiff_eq_zero M hq) := rfl

@[simp]
theorem simplicialQComplex_X_ofNat (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (n : ℕ) :
    (simplicialQComplex M q N hq).X (n : ℤ) = M _⦋n⦌ := rfl

@[simp]
theorem simplicialQComplex_X_negSucc (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (n : ℕ) :
    (simplicialQComplex M q N hq).X (Int.negSucc n) = ModuleCat.of R PUnit.{v + 1} := rfl

/-- Evaluation of the differential of `simplicialQComplex M q N hq` in positive degree `n + 1`. -/
theorem simplicialQComplex_d_ofNat_succ (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (n : ℕ) :
    (simplicialQComplex M q N hq).d ((n + 1 : ℕ) : ℤ) =
      simplicialQDiff M q n ≫ eqToHom (congrArg (simplicialQComplex M q N hq).X
        (by push_cast; omega : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1)) := rfl

@[simp]
theorem simplicialQComplex_d_zero (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) :
    (simplicialQComplex M q N hq).d 0 = 0 := rfl

@[simp]
theorem simplicialQComplex_d_negSucc (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (n : ℕ) :
    (simplicialQComplex M q N hq).d (Int.negSucc n) = 0 := rfl

/-- Explicit evaluation of nonnegative transported iterated differentials of `simplicialQComplex`.
-/
theorem simplicialQComplex_iterDiffTo_ofNat (M : SimplicialObject (ModuleCat.{v} R)) (q : R)
    (N : ℕ) (hq : QAnalogue.qFactorial q N = 0) (k r : ℕ) :
    (simplicialQComplex M q N hq).iterDiffTo k
        (by push_cast; omega : ((r + k : ℕ) : ℤ) - k = (r : ℤ)) =
      QAnalogue.qFactorial q k • simplicialQPhi M q k r := by
  have h1 := extendNatModule_iterDiffTo_ofNat (fun n ↦ (M _⦋n⦌ : Type v))
    (fun n ↦ (simplicialQDiff M q n).hom)
    (iterNatLinearMap_simplicialQDiff_eq_zero M hq) k r
  change _ = ModuleCat.ofHom _ at h1
  rw [iterNatLinearMap_simplicialQDiff_eq_qFactorial_smul] at h1
  exact h1

/-- Convenience constructor for the Kapranov $N$-complex of a simplicial $R$-module `M` over an
integral domain $R$ at a primitive $N$-th root of unity $q \in R$ ($N \ge 2$). -/
@[expose] def simplicialQComplexOfPrimitiveRoot [IsDomain R]
    (M : SimplicialObject (ModuleCat.{v} R))
    (q : R) (N : ℕ) (hN : 2 ≤ N) (hq : IsPrimitiveRoot q N) : NComplex (ModuleCat.{v} R) N :=
  simplicialQComplex M q N (qFactorial_eq_zero_of_isPrimitiveRoot hN hq)

/-- Definitional unfolding of
`PaperLib.CategoryTheory.NComplex.simplicialQComplexOfPrimitiveRoot`. -/
theorem simplicialQComplexOfPrimitiveRoot_def [IsDomain R]
    (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ) (hN : 2 ≤ N)
    (hq : IsPrimitiveRoot q N) :
    simplicialQComplexOfPrimitiveRoot M q N hN hq =
      simplicialQComplex M q N (qFactorial_eq_zero_of_isPrimitiveRoot hN hq) := rfl

/-- The morphism of $N$-complexes `simplicialQComplex M q N hq ⟶ simplicialQComplex M' q N hq`
induced by a morphism `f : M ⟶ M'` of simplicial $R$-modules. -/
@[expose] def simplicialQComplexMap {M M' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (f : M ⟶ M') :
    simplicialQComplex M q N hq ⟶ simplicialQComplex M' q N hq where
  f
    | Int.ofNat n => f.app (op ⦋n⦌)
    | Int.negSucc _ => 0
  comm' n := by
    let φ : ∀ k : ℤ,
        (simplicialQComplex M q N hq).X k ⟶ (simplicialQComplex M' q N hq).X k := fun
      | Int.ofNat k => f.app (op ⦋k⦌)
      | Int.negSucc _ => 0
    change (simplicialQComplex M q N hq).d n ≫ φ (n - 1) =
      φ n ≫ (simplicialQComplex M' q N hq).d n
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        change (simplicialQComplex M q N hq).d 0 ≫ φ (-1) =
          φ 0 ≫ (simplicialQComplex M' q N hq).d 0
        rw [simplicialQComplex_d_zero, simplicialQComplex_d_zero,
          Limits.zero_comp, Limits.comp_zero]
      | succ m =>
        have hcomp : ∀ {a b : ℤ} (hab : a = b),
            eqToHom (congrArg (simplicialQComplex M q N hq).X hab) ≫ φ b =
              φ a ≫ eqToHom (congrArg (simplicialQComplex M' q N hq).X hab) := by
          rintro a _ rfl; simp
        have h1 := hcomp (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1)
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        have h1' := congrArg (fun g : (simplicialQComplex M q N hq).X (m : ℤ) ⟶
            (simplicialQComplex M' q N hq).X (((m + 1 : ℕ) : ℤ) - 1) ↦
          g.hom ((simplicialQDiff M q m).hom x)) h1
        have hnat := congrArg (fun g : M _⦋m + 1⦌ ⟶ M' _⦋m⦌ ↦
          (eqToHom (congrArg (simplicialQComplex M' q N hq).X
            (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1))).hom (g.hom x))
          (simplicialQDiff_naturality f q m)
        exact h1'.trans hnat
    | negSucc m =>
      rw [simplicialQComplex_d_negSucc, simplicialQComplex_d_negSucc, Limits.zero_comp,
        Limits.comp_zero]

@[simp]
theorem simplicialQComplexMap_f_ofNat {M M' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (f : M ⟶ M') (n : ℕ) :
    (simplicialQComplexMap q N hq f).f (n : ℤ) = f.app (op ⦋n⦌) := rfl

@[simp]
theorem simplicialQComplexMap_f_negSucc {M M' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (f : M ⟶ M') (n : ℕ) :
    (simplicialQComplexMap q N hq f).f (Int.negSucc n) = 0 := rfl

@[simp]
theorem simplicialQComplexMap_id (M : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) :
    simplicialQComplexMap q N hq (𝟙 M) = 𝟙 (simplicialQComplex M q N hq) :=
  hom_ext fun
    | Int.ofNat _ => rfl
    | Int.negSucc _ => ModuleCat.hom_ext (LinearMap.ext fun (_ : PUnit.{v + 1}) ↦
        Subsingleton.elim (α := PUnit.{v + 1}) _ _)

@[simp]
theorem simplicialQComplexMap_comp {M M' M'' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (f : M ⟶ M') (g : M' ⟶ M'') :
    simplicialQComplexMap q N hq (f ≫ g) =
      simplicialQComplexMap q N hq f ≫ simplicialQComplexMap q N hq g :=
  hom_ext fun
    | Int.ofNat _ => rfl
    | Int.negSucc _ => by
        rw [comp_f, simplicialQComplexMap_f_negSucc, simplicialQComplexMap_f_negSucc,
          Limits.zero_comp]

@[simp]
theorem simplicialQComplexMap_zero (M M' : SimplicialObject (ModuleCat.{v} R)) (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) :
    simplicialQComplexMap q N hq (0 : M ⟶ M') = 0 :=
  hom_ext fun | Int.ofNat _ => rfl | Int.negSucc _ => rfl

@[simp]
theorem simplicialQComplexMap_add {M M' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (f g : M ⟶ M') :
    simplicialQComplexMap q N hq (f + g) =
      simplicialQComplexMap q N hq f + simplicialQComplexMap q N hq g :=
  hom_ext fun
    | Int.ofNat _ => rfl
    | Int.negSucc _ => by
        rw [add_f, simplicialQComplexMap_f_negSucc, simplicialQComplexMap_f_negSucc,
          simplicialQComplexMap_f_negSucc, add_zero]

@[simp]
theorem simplicialQComplexMap_sub {M M' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (f g : M ⟶ M') :
    simplicialQComplexMap q N hq (f - g) =
      simplicialQComplexMap q N hq f - simplicialQComplexMap q N hq g :=
  hom_ext fun
    | Int.ofNat _ => rfl
    | Int.negSucc _ => by
        rw [sub_f, simplicialQComplexMap_f_negSucc, simplicialQComplexMap_f_negSucc,
          simplicialQComplexMap_f_negSucc, sub_zero]

@[simp]
theorem simplicialQComplexMap_neg {M M' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (f : M ⟶ M') :
    simplicialQComplexMap q N hq (-f) = -simplicialQComplexMap q N hq f :=
  hom_ext fun
    | Int.ofNat _ => rfl
    | Int.negSucc _ => by
        rw [neg_f, simplicialQComplexMap_f_negSucc, simplicialQComplexMap_f_negSucc, neg_zero]

@[simp]
theorem simplicialQComplexMap_smul {M M' : SimplicialObject (ModuleCat.{v} R)} (q : R) (N : ℕ)
    (hq : QAnalogue.qFactorial q N = 0) (r : R) (f : M ⟶ M') :
    simplicialQComplexMap q N hq (r • f) = r • simplicialQComplexMap q N hq f :=
  hom_ext fun
    | Int.ofNat _ => rfl
    | Int.negSucc _ => by
        rw [smul_f, simplicialQComplexMap_f_negSucc, simplicialQComplexMap_f_negSucc, smul_zero]

/-- The Kapranov simplicial $q$-complex functor
`SimplicialObject (ModuleCat R) ⥤ NComplex (ModuleCat R) N` for any scalar $q \in R$ with
$[N]_q! = 0$. -/
@[expose, simps]
def simplicialQComplexFunctor (q : R) (N : ℕ) (hq : QAnalogue.qFactorial q N = 0) :
    SimplicialObject (ModuleCat.{v} R) ⥤ NComplex (ModuleCat.{v} R) N where
  obj M := simplicialQComplex M q N hq
  map f := simplicialQComplexMap q N hq f

instance (q : R) (N : ℕ) (hq : QAnalogue.qFactorial q N = 0) :
    (simplicialQComplexFunctor (R := R) q N hq).Additive where

instance (q : R) (N : ℕ) (hq : QAnalogue.qFactorial q N = 0) :
    (simplicialQComplexFunctor (R := R) q N hq).Linear R where

end SimplicialQComplex

section NegOneComparison

variable {R : Type u} [CommRing R]

/-- Transport of `iterDiffTo` along a source-index equality. -/
theorem iterDiffTo_congr_src {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {N : ℕ}
    (K : NComplex C N) (k : ℕ) {i₁ i₂ j : ℤ} (hi : i₁ = i₂)
    (h₁ : i₁ - k = j) (h₂ : i₂ - k = j) :
    K.iterDiffTo k h₁ = eqToHom (congrArg K.X hi) ≫ K.iterDiffTo k h₂ := by
  subst hi; simp

/-- Canonical isomorphism identifying $H_{\{1, n\}}$ of `simplicialQComplex M (-1) 2 _` with the
$n$-th homology of Mathlib's `AlgebraicTopology.alternatingFaceMapComplex`. -/
@[expose] noncomputable def simplicialQComplexNegOneHomologyOneIso
    (M : SimplicialObject (ModuleCat.{v} R)) (n : ℕ) :
    (simplicialQComplex M (-1 : R) 2 (qFactorial_neg_one_two (R := R))).generalizedHomology 1
        (by omega) (n : ℤ) ≅
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{v} R)).obj M).homology n := by
  let K := simplicialQComplex M (-1 : R) 2 (qFactorial_neg_one_two (R := R))
  let A := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{v} R)).obj M
  change (K.shortComplex 1 (by omega) (n : ℤ)).homology ≅ (A.sc n).homology
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
  have hAf : (A.sc n).f =
      eqToHom (congrArg A.X hprev) ≫ AlgebraicTopology.AlternatingFaceMapComplex.objD M n := by
    have hd : ∀ {p : ℕ} (hp : p = n + 1),
        A.d p n = eqToHom (congrArg A.X hp) ≫ A.d (n + 1) n := by rintro _ rfl; simp
    rw [HomologicalComplex.shortComplexFunctor_obj_f, hd hprev,
      AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  have hKf :
      (K.shortComplex 1 (by omega) (n : ℤ)).f =
        eqToHom (congrArg K.X (by push_cast; omega : (n : ℤ) + (2 - 1 : ℕ) = ((n + 1 : ℕ) : ℤ))) ≫
          AlgebraicTopology.AlternatingFaceMapComplex.objD M n := by
    have h0 := simplicialQComplex_iterDiffTo_ofNat M (-1 : R) 2
      (qFactorial_neg_one_two (R := R)) 1 n
    rw [QAnalogue.qFactorial_one_right, one_smul, simplicialQPhi_one,
      simplicialQDiff_neg_one_eq_alternatingFaceMapComplex_d] at h0
    exact (iterDiffTo_congr_src K 1
      (by push_cast; omega : (n : ℤ) + (2 - 1 : ℕ) = ((n + 1 : ℕ) : ℤ))
      (by omega : ((n : ℤ) + (2 - 1 : ℕ)) - (2 - 1 : ℕ) = (n : ℤ))
      (by push_cast; omega : ((n + 1 : ℕ) : ℤ) - (1 : ℕ) = (n : ℤ))).trans
      (congrArg (eqToHom _ ≫ ·) h0)
  have hXprev : (K.shortComplex 1 (by omega) (n : ℤ)).X₁ = (A.sc n).X₁ :=
    (congrArg K.X (by push_cast; omega : (n : ℤ) + (2 - 1 : ℕ) = ((n + 1 : ℕ) : ℤ))).trans
      (congrArg A.X hprev.symm)
  have hXcur : (K.shortComplex 1 (by omega) (n : ℤ)).X₂ = (A.sc n).X₂ := rfl
  have hf_compat :
      (K.shortComplex 1 (by omega) (n : ℤ)).f ≫ eqToHom hXcur = eqToHom hXprev ≫ (A.sc n).f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact (congrArg (fun g : (K.shortComplex 1 (by omega) (n : ℤ)).X₁ ⟶
        (K.shortComplex 1 (by omega) (n : ℤ)).X₂ ↦ g.hom x) hKf).trans
      ((congrArg (fun g : (K.shortComplex 1 (by omega) (n : ℤ)).X₁ ⟶ M _⦋n + 1⦌ ↦
        (AlgebraicTopology.AlternatingFaceMapComplex.objD M n).hom (g.hom x))
        (eqToHom_trans hXprev (congrArg A.X hprev))).symm.trans
      (congrArg (fun g : (A.sc n).X₁ ⟶ (A.sc n).X₂ ↦ g.hom ((eqToHom hXprev).hom x)) hAf).symm)
  cases n with
  | zero =>
    have hf_compat' :
        (A.sc 0).f ≫ eqToHom hXcur.symm =
          eqToHom hXprev.symm ≫ (K.shortComplex 1 (by omega) (0 : ℤ)).f := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      exact (congrArg (fun g : (A.sc 0).X₁ ⟶ (A.sc 0).X₂ ↦ g.hom x) hAf).trans
        ((congrArg (fun g : (A.sc 0).X₁ ⟶ M _⦋1⦌ ↦
          (AlgebraicTopology.AlternatingFaceMapComplex.objD M 0).hom (g.hom x))
          (eqToHom_trans hXprev.symm (congrArg K.X
            (by omega : (0 : ℤ) + (2 - 1 : ℕ) = ((1 : ℕ) : ℤ))))).symm.trans
        (congrArg (fun g : (K.shortComplex 1 (by omega) (0 : ℤ)).X₁ ⟶
          (K.shortComplex 1 (by omega) (0 : ℤ)).X₂ ↦ g.hom ((eqToHom hXprev.symm).hom x)) hKf).symm)
    have hhom_id : ∀ {S : ShortComplex (ModuleCat.{v} R)} (α : S ⟶ S),
        α.τ₂ = 𝟙 S.X₂ → ShortComplex.homologyMap α = 𝟙 S.homology := by
      intro S α h
      have hcyc : ShortComplex.cyclesMap α = 𝟙 S.cycles := by
        rw [← cancel_mono S.iCycles, ShortComplex.cyclesMap_i, h,
          Category.comp_id, Category.id_comp]
      rw [← cancel_epi S.homologyπ, ShortComplex.homologyπ_naturality, hcyc,
        Category.id_comp, Category.comp_id]
    have hg1 : (K.shortComplex 1 (by omega) (0 : ℤ)).g = 0 := by
      rw [shortComplex_g, iterDiff_one]
      change K.d 0 ≫ _ = 0
      rw [simplicialQComplex_d_zero, Limits.zero_comp]
    have hg2 : (A.sc 0).g = 0 := by
      rw [HomologicalComplex.shortComplexFunctor_obj_g]
      exact A.shape 0 ((ComplexShape.down ℕ).next 0)
        (by rw [ChainComplex.next_nat_zero]; simp [ComplexShape.down_Rel])
    let φ : K.shortComplex 1 (by omega) (0 : ℤ) ⟶ A.sc 0 :=
      { τ₁ := eqToHom hXprev, τ₂ := eqToHom hXcur, τ₃ := 0
        comm₁₂ := hf_compat.symm, comm₂₃ := by rw [hg1, hg2, Limits.zero_comp, Limits.comp_zero] }
    let ψ : A.sc 0 ⟶ K.shortComplex 1 (by omega) (0 : ℤ) :=
      { τ₁ := eqToHom hXprev.symm, τ₂ := eqToHom hXcur.symm, τ₃ := 0
        comm₁₂ := hf_compat'.symm, comm₂₃ := by rw [hg1, hg2, Limits.zero_comp, Limits.comp_zero] }
    exact
      { hom := ShortComplex.homologyMap φ
        inv := ShortComplex.homologyMap ψ
        hom_inv_id := by
          rw [← ShortComplex.homologyMap_comp]
          exact hhom_id (φ ≫ ψ) (by change eqToHom hXcur ≫ eqToHom hXcur.symm = 𝟙 _; simp)
        inv_hom_id := by
          rw [← ShortComplex.homologyMap_comp]
          exact hhom_id (ψ ≫ φ) (by change eqToHom hXcur.symm ≫ eqToHom hXcur = 𝟙 _; simp) }
  | succ m =>
    have hnext : (ComplexShape.down ℕ).next (m + 1) = m := ChainComplex.next_nat_succ m
    have hXnext :
        (K.shortComplex 1 (by omega) ((m + 1 : ℕ) : ℤ)).X₃ = (A.sc (m + 1)).X₃ :=
      (congrArg K.X (by push_cast; omega : ((m + 1 : ℕ) : ℤ) - (1 : ℕ) = (m : ℤ))).trans
        (congrArg A.X hnext.symm)
    have hg1 :
        K.iterDiff 1 ((m + 1 : ℕ) : ℤ) =
          AlgebraicTopology.AlternatingFaceMapComplex.objD M m ≫
            eqToHom (congrArg K.X
              (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - (1 : ℕ))) := by
      have h0 := simplicialQComplex_iterDiffTo_ofNat M (-1 : R) 2
        (qFactorial_neg_one_two (R := R)) 1 m
      rw [QAnalogue.qFactorial_one_right, one_smul, simplicialQPhi_one,
        simplicialQDiff_neg_one_eq_alternatingFaceMapComplex_d, iterDiffTo_def] at h0
      have h2 := congrArg (· ≫ eqToHom (congrArg K.X
        (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - (1 : ℕ)))) h0
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hid :
          eqToHom (congrArg K.X
              (by push_cast; omega : ((m + 1 : ℕ) : ℤ) - (1 : ℕ) = (m : ℤ))) ≫
            eqToHom (congrArg K.X
              (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - (1 : ℕ))) =
            𝟙 (K.X (((m + 1 : ℕ) : ℤ) - (1 : ℕ))) := by simp
      exact (congrArg (fun g : K.X (((m + 1 : ℕ) : ℤ) - (1 : ℕ)) ⟶
          K.X (((m + 1 : ℕ) : ℤ) - (1 : ℕ)) ↦
        g.hom ((K.iterDiff 1 ((m + 1 : ℕ) : ℤ)).hom x)) hid).symm.trans
        (congrArg (fun g : K.X ((m + 1 : ℕ) : ℤ) ⟶ K.X (((m + 1 : ℕ) : ℤ) - (1 : ℕ)) ↦
          g.hom x) h2)
    have hAg :
        (A.sc (m + 1)).g =
          AlgebraicTopology.AlternatingFaceMapComplex.objD M m ≫
            eqToHom (congrArg A.X hnext.symm) := by
      have hd : ∀ {q' : ℕ} (hq' : m = q'),
          A.d (m + 1) q' = A.d (m + 1) m ≫ eqToHom (congrArg A.X hq') := by rintro _ rfl; simp
      rw [HomologicalComplex.shortComplexFunctor_obj_g, hd hnext.symm,
        AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    refine ShortComplex.homologyMapIso
      (ShortComplex.isoMk (eqToIso hXprev) (eqToIso hXcur) (eqToIso hXnext) hf_compat.symm ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact (congrArg (fun g : (A.sc (m + 1)).X₂ ⟶ (A.sc (m + 1)).X₃ ↦ g.hom x) hAg).trans
      ((congrArg (fun g : M _⦋m⦌ ⟶ (A.sc (m + 1)).X₃ ↦
        g.hom ((AlgebraicTopology.AlternatingFaceMapComplex.objD M m).hom x))
        (eqToHom_trans (congrArg K.X
          (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - (1 : ℕ))) hXnext)).symm.trans
      (congrArg (fun g : K.X ((m + 1 : ℕ) : ℤ) ⟶ K.X (((m + 1 : ℕ) : ℤ) - (1 : ℕ)) ↦
        (eqToHom hXnext).hom (g.hom x)) hg1).symm)

/-- At $q = -1$ and $N = 2$, the total homology $H_{\{n\}}$ of `simplicialQComplex M (-1) 2 _`
identifies canonically with the $n$-th homology of Mathlib's
`AlgebraicTopology.alternatingFaceMapComplex`. -/
@[expose] noncomputable def simplicialQComplexNegOneHomologyIso
    (M : SimplicialObject (ModuleCat.{v} R)) (n : ℕ) :
    (simplicialQComplex M (-1 : R) 2 (qFactorial_neg_one_two (R := R))).totalHomology (n : ℤ) ≅
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{v} R)).obj M).homology n :=
  (simplicialQComplex M (-1 : R) 2 (qFactorial_neg_one_two (R := R))).totalHomologyIsoTwo (n : ℤ) ≪≫
    simplicialQComplexNegOneHomologyOneIso M n

/-- At $q = -1$ and $N = 2$, the homology of the $\mathbb{Z}$-indexed chain complex obtained via
`equivChainComplex` from `simplicialQComplex M (-1) 2 _` identifies canonically with the homology
of Mathlib's `AlgebraicTopology.alternatingFaceMapComplex`. -/
@[expose] noncomputable def simplicialQComplexNegOneToChainComplexHomologyIso
    (M : SimplicialObject (ModuleCat.{v} R)) (n : ℕ) :
    (((equivChainComplex (ModuleCat.{v} R)).functor.obj
      (simplicialQComplex M (-1 : R) 2 (qFactorial_neg_one_two (R := R)))).homology (n : ℤ)) ≅
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{v} R)).obj M).homology n :=
  (totalHomologyIsoToChainComplex
    (simplicialQComplex M (-1 : R) 2 (qFactorial_neg_one_two (R := R))) (n : ℤ)).symm ≪≫
    simplicialQComplexNegOneHomologyIso M n

end NegOneComparison

section Witnesses

section ConstantSimplicial

variable {R : Type u} [CommRing R]

/-- On the constant simplicial $R$-module on `X : ModuleCat R`, the simplicial $q$-differential in
degree $n$ acts as scalar multiplication by the Gaussian $q$-integer $[n + 2]_q$. -/
@[simp, grind =]
theorem simplicialQDiff_const (X : ModuleCat.{v} R) (q : R) (n : ℕ) :
    simplicialQDiff ((SimplicialObject.const (ModuleCat.{v} R)).obj X) q n =
      QAnalogue.qInt q (n + 2) • 𝟙 X := by
  rw [simplicialQDiff_def, QAnalogue.qInt_def, Finset.sum_smul]
  have hδ : ∀ i : Fin (n + 2),
      ((SimplicialObject.const (ModuleCat.{v} R)).obj X).δ i = 𝟙 X := fun _ ↦ rfl
  simp_rw [hδ]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i • 𝟙 X) (n + 2)

/-- For every nontrivial commutative ring $R$, every $N \ge 2$, and every $q \in R$ satisfying
$[N]_q! = 0$, the generalized homology $H_{\{1, 0\}}$ of the Kapranov $N$-complex of the constant
simplicial module $R$ is nontrivial. -/
theorem nontrivial_simplicialQComplex_const_generalizedHomology_one [Nontrivial R]
    (q : R) {N : ℕ} (hN : 2 ≤ N) (hq : QAnalogue.qFactorial q N = 0) :
    Nontrivial
      ((simplicialQComplex ((SimplicialObject.const (ModuleCat.{u} R)).obj (ModuleCat.of R R))
        q N hq).generalizedHomology 1 (by omega) 0) := by
  let M := (SimplicialObject.const (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let K := simplicialQComplex M q N hq
  have hker : K.iterDiff 1 0 = 0 := by
    rw [iterDiff_one, simplicialQComplex_d_zero, Limits.zero_comp]
  let z : LinearMap.ker (K.iterDiff 1 0).hom :=
    ⟨(1 : R), by change (K.iterDiff 1 0).hom (1 : R) = 0; rw [hker]; rfl⟩
  refine ⟨⟨K.moduleCatGeneralizedHomologyClass 1 (by omega) 0 z, 0, fun heq ↦ ?_⟩⟩
  rw [moduleCatGeneralizedHomologyClass_eq_zero_iff] at heq
  rcases heq with ⟨x, hx⟩
  have hconst_iter :
      ∀ k : ℕ,
        iterNatMap (fun i ↦ M _⦋i⦌) (simplicialQDiff M q) k 0 =
          QAnalogue.qFactorial q (k + 1) • 𝟙 (ModuleCat.of R R) := by
    intro k
    induction k with
    | zero =>
      change 𝟙 (ModuleCat.of R R) = QAnalogue.qFactorial q 1 • 𝟙 (ModuleCat.of R R)
      rw [QAnalogue.qFactorial_one_right, one_smul]
    | succ k ih =>
      rw [iterNatMap_succ]
      have hdiff : simplicialQDiff M q (0 + k) =
          QAnalogue.qInt q (k + 2) • 𝟙 (ModuleCat.of R R) := by
        simpa only [Nat.zero_add] using simplicialQDiff_const (ModuleCat.of R R) q (0 + k)
      rw [hdiff, ih]
      refine ModuleCat.hom_ext (LinearMap.ext fun (r : R) ↦ ?_)
      change QAnalogue.qFactorial q (k + 1) * (QAnalogue.qInt q (k + 2) * r) =
        QAnalogue.qFactorial q (k + 2) * r
      rw [QAnalogue.qFactorial_succ q (k + 1), mul_assoc]
  have hzero_map :
      K.iterDiffTo (N - 1) (i := (0 : ℤ) + (N - 1 : ℕ)) (j := 0) (by omega) = 0 := by
    have h0 :
        K.iterDiffTo (N - 1) (i := ((0 + (N - 1) : ℕ) : ℤ)) (j := (0 : ℕ)) (by push_cast; omega) =
          QAnalogue.qFactorial q (N - 1) • simplicialQPhi M q (N - 1) 0 :=
      simplicialQComplex_iterDiffTo_ofNat M q N hq (N - 1) 0
    have h1 :
        QAnalogue.qFactorial q (N - 1) • simplicialQPhi M q (N - 1) 0 = 0 := by
      rw [← iterNatMap_simplicialQDiff_eq_qFactorial_smul, hconst_iter (N - 1),
        show (N - 1) + 1 = N by omega, hq, zero_smul]
    have h0' :
        K.iterDiffTo (N - 1) (i := ((0 + (N - 1) : ℕ) : ℤ)) (j := (0 : ℕ)) (by push_cast; omega) =
          (0 : K.X ((0 + (N - 1) : ℕ) : ℤ) ⟶ K.X (0 : ℕ)) := h0.trans h1
    rw [iterDiffTo_congr_src K (N - 1)
      (by push_cast; omega : (0 : ℤ) + (N - 1 : ℕ) = ((0 + (N - 1) : ℕ) : ℤ))
      (by omega) (by push_cast; omega), h0', Limits.comp_zero]
  have h10 : (0 : R) = (1 : R) := by
    have hx' : (K.iterDiffTo (N - 1) (i := (0 : ℤ) + (N - 1 : ℕ)) (j := 0) (by omega)).hom x =
        (1 : R) := hx
    rw [hzero_map] at hx'
    exact hx'
  exact zero_ne_one h10

/-- Non-vacuity witness: for every nontrivial commutative ring $R$, every $N \ge 2$, and every
$q \in R$ with $[N]_q! = 0$, the degree-$0$ total homology of the Kapranov $N$-complex of the
constant simplicial module $R$ is nontrivial. -/
theorem nontrivial_simplicialQComplex_const_totalHomology_zero [Nontrivial R]
    (q : R) {N : ℕ} (hN : 2 ≤ N) (hq : QAnalogue.qFactorial q N = 0) :
    Nontrivial
      ((simplicialQComplex ((SimplicialObject.const (ModuleCat.{u} R)).obj (ModuleCat.of R R))
        q N hq).totalHomology 0) := by
  let M := (SimplicialObject.const (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let K := simplicialQComplex M q N hq
  obtain ⟨x, y, hxy⟩ := nontrivial_simplicialQComplex_const_generalizedHomology_one q hN hq
  let k0 : Fin (N - 1) := ⟨0, by omega⟩
  refine ⟨⟨(K.totalHomologyι 0 k0).hom x, (K.totalHomologyι 0 k0).hom y, fun h ↦ hxy ?_⟩⟩
  have hp := congrArg (K.totalHomologyπ 0 k0).hom h
  simpa [← LinearMap.comp_apply, ← ModuleCat.hom_comp] using hp

end ConstantSimplicial

section SharpnessWitness

/-- The tautological coordinate simplicial $R$-module assigning `Fin (n + 1) → R` to `⦋n⦌`, with
simplicial structure maps acting by precomposition along order-preserving maps. -/
@[expose] def simplicialCoordModule (R : Type u) [CommRing R] :
    SimplicialObject (ModuleCat.{u} R) where
  obj n := ModuleCat.of R (Fin (n.unop.len + 1) → R)
  map f := ModuleCat.ofHom
    { toFun := fun v i ↦ v (f.unop.toOrderHom i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem simplicialCoordModule_δ_apply (R : Type u) [CommRing R] {n : ℕ} (i : Fin (n + 2))
    (v : Fin (n + 2) → R) (k : Fin (n + 1)) :
    ((simplicialCoordModule R).δ i).hom v k = v (i.succAbove k) := rfl

/-- Evaluation of `simplicialQDiff` on `simplicialCoordModule R` at coordinate `k`. -/
theorem simplicialQDiff_coord_apply (R : Type u) [CommRing R] (q : R) (n : ℕ)
    (v : Fin (n + 2) → R) (k : Fin (n + 1)) :
    ((simplicialQDiff (simplicialCoordModule R) q n).hom v) k =
      ∑ i : Fin (n + 2), q ^ (i : ℕ) * v (i.succAbove k) := by
  have h0 := simplicialQDiff_apply (simplicialCoordModule R) q n v
  have h1 := congrArg (fun f : Fin (n + 1) → R ↦ f k) h0
  rw [h1]
  change (∑ i : Fin (n + 2), (fun t : Fin (n + 1) ↦ q ^ (i : ℕ) * v (i.succAbove t))) k = _
  rw [Finset.sum_apply]

/-- Evaluation of the $2$-fold simplicial $q$-differential on `simplicialCoordModule R` at the
third standard basis vector `![0, 0, 1] : Fin 3 → R`: the output equals `1 + q`. -/
theorem simplicialQDiff_coord_comp_apply (R : Type u) [CommRing R] (q : R) :
    ((simplicialQDiff (simplicialCoordModule R) q 1 ≫
        simplicialQDiff (simplicialCoordModule R) q 0).hom
      (![0, 0, (1 : R)] : (simplicialCoordModule R) _⦋2⦌)) 0 = 1 + q := by
  let v : Fin 3 → R := ![0, 0, (1 : R)]
  let w : Fin 2 → R := (simplicialQDiff (simplicialCoordModule R) q 1).hom v
  have hw : ∀ k : Fin 2, w k = ∑ i : Fin 3, q ^ (i : ℕ) * v (i.succAbove k) := fun k ↦
    simplicialQDiff_coord_apply R q 1 v k
  have h0 : ((simplicialQDiff (simplicialCoordModule R) q 0).hom w) 0 =
      ∑ i : Fin 2, q ^ (i : ℕ) * w (i.succAbove 0) :=
    simplicialQDiff_coord_apply R q 0 w 0
  have hs0 : (0 : Fin 2).succAbove 0 = 1 := by decide
  have hs1 : (1 : Fin 2).succAbove 0 = 0 := by decide
  have ht00 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have ht10 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have ht20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have ht01 : (0 : Fin 3).succAbove 1 = 2 := by decide
  have ht11 : (1 : Fin 3).succAbove 1 = 2 := by decide
  have ht21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have hv0 : v 0 = 0 := rfl
  have hv1 : v 1 = 0 := rfl
  have hv2 : v 2 = 1 := rfl
  change ((simplicialQDiff (simplicialCoordModule R) q 0).hom w) 0 = 1 + q
  rw [h0, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, hs0, hs1,
    hw, Fin.sum_univ_three, Fin.val_two, ht00, ht10, ht20, ht01, ht11, ht21,
    hv0, hv1, hv2, mul_zero, mul_one, add_zero]

/-- Sharpness criterion: whenever $1 + q \ne 0$ in a commutative ring $R$, the $2$-fold simplicial
$q$-differential ${}_q b_1 \gg {}_q b_0$ on `simplicialCoordModule R` is nonzero. -/
theorem simplicialQDiff_coord_comp_ne_zero {R : Type u} [CommRing R] {q : R} (hq : 1 + q ≠ 0) :
    simplicialQDiff (simplicialCoordModule R) q 1 ≫
      simplicialQDiff (simplicialCoordModule R) q 0 ≠ 0 := by
  intro h
  have heval := simplicialQDiff_coord_comp_apply R q
  rw [h] at heval
  exact hq heval.symm

/-- For any primitive $3$-rd root of unity $q$ in an integral domain $R$, $1 + q \ne 0$. -/
theorem one_add_ne_zero_of_isPrimitiveRoot_three {R : Type u} [CommRing R] [IsDomain R] {q : R}
    (hq : IsPrimitiveRoot q 3) : 1 + q ≠ 0 := by
  intro h
  have hsum : 1 + q + q ^ 2 = 0 := by
    have h0 := qInt_eq_zero_of_isPrimitiveRoot (by omega : 2 ≤ 3) hq
    simpa [QAnalogue.qInt_def, Finset.sum_range_succ] using h0
  rw [h, zero_add] at hsum
  have hq0 : q = 0 := by
    rw [sq] at hsum
    rcases mul_eq_zero.mp hsum with hq0 | hq0 <;> exact hq0
  exact hq.ne_zero (by omega) hq0

/-- Sharpness witness for any primitive $3$-rd root of unity $q$ in an integral domain $R$: the
Kapranov $3$-complex `simplicialQComplexOfPrimitiveRoot (simplicialCoordModule R) q 3 _ hq` has
nonzero $2$-fold differential at degree $2$, while its $3$-fold differential vanishes. -/
theorem simplicialQComplex_coord_iterDiff_two_ne_zero {R : Type u} [CommRing R] [IsDomain R]
    {q : R} (hq : IsPrimitiveRoot q 3) :
    (simplicialQComplexOfPrimitiveRoot (simplicialCoordModule R) q 3 (by omega) hq).iterDiff 2 2 ≠
      0 := by
  intro h
  let K := simplicialQComplex (simplicialCoordModule R) q 3
    (qFactorial_eq_zero_of_isPrimitiveRoot (by omega) hq)
  have h2 :
      K.iterDiffTo 2 (i := ((0 + 2 : ℕ) : ℤ)) (j := (0 : ℕ)) (by omega) =
        simplicialQDiff (simplicialCoordModule R) q 1 ≫
          simplicialQDiff (simplicialCoordModule R) q 0 := by
    have h0 := simplicialQComplex_iterDiffTo_ofNat (simplicialCoordModule R) q 3
      (qFactorial_eq_zero_of_isPrimitiveRoot (by omega) hq) 2 0
    rw [← iterNatMap_simplicialQDiff_eq_qFactorial_smul, iterNatMap_succ, iterNatMap_succ,
      iterNatMap_zero, Category.comp_id] at h0
    exact h0
  rw [iterDiffTo_def] at h2
  have h' : K.iterDiff 2 2 = 0 := h
  change K.iterDiff 2 2 ≫ _ = _ at h2
  rw [h', Limits.zero_comp] at h2
  exact simplicialQDiff_coord_comp_ne_zero (one_add_ne_zero_of_isPrimitiveRoot_three hq) h2.symm

/-- Concrete complex sharpness witness at $\zeta_3 = \exp(2 \pi i / 3) \in \mathbb{C}$: the
Kapranov $3$-complex on `simplicialCoordModule ℂ` has nonzero $2$-fold differential at degree $2$
(while its $3$-fold differential vanishes). -/
theorem simplicialQComplex_exp_three_iterDiff_two_ne_zero :
    (simplicialQComplexOfPrimitiveRoot (simplicialCoordModule ℂ)
      (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 (by omega)
      (Complex.isPrimitiveRoot_exp 3 (by decide))).iterDiff 2 2 ≠ 0 :=
  simplicialQComplex_coord_iterDiff_two_ne_zero (Complex.isPrimitiveRoot_exp 3 (by decide))

end SharpnessWitness

end Witnesses

end NComplex
end PaperLib.CategoryTheory
