module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Casselman's Iwahori Basis, Gindikin–Karpelevich Factors, and Weyl Alternant Sums

Algebraic theory of the Iwahori-fixed subspace of an unramified principal series representation of
$\mathrm{GL}_n$ over a non-Archimedean local field, following W. Casselman (1980,
*Compos. Math.* 40, 387–406) and W. Casselman and J. Shalika (1980, *Compos. Math.* 41, 207–231,
Thm. 5.4). For every rank $n \ge 0$ and arbitrary base field $K$, this module constructs the left
Weyl action on Satake torus tuples, the positive-root inversion partition of $S_n$, the
Gindikin–Karpelevich $c$-function eigenvalues and adjacent-reflection cocycle step, Casselman's
dual Iwahori basis with its orthogonal rank-one spectral projectors, the Borel half-modulus
character, the all-rank Whittaker intertwining root-partition cancellation identity, the
staircase-Vandermonde factorization of each Casselman–Shalika Weyl term, and the all-rank
Weyl-denominator alternant summation formula assembling the spherical Whittaker expansion.

## Main declarations

* **Weyl action and Satake loci**: `RepresentationTheory.PadicGroups.weylAct`,
  `RepresentationTheory.PadicGroups.IsRegularSatake`,
  `RepresentationTheory.PadicGroups.IsSteinbergFreeSatake`, and closed higher-rank ground witnesses
  (`RepresentationTheory.PadicGroups.regularSatakeRankTwo`,
  `RepresentationTheory.PadicGroups.regularSatakeRankThree`,
  `RepresentationTheory.PadicGroups.degenerateSatakeRankThree`,
  `RepresentationTheory.PadicGroups.steinbergLocusRankThree`).
* **Positive-root inversion partition**: `RepresentationTheory.PadicGroups.posRootSet`,
  `RepresentationTheory.PadicGroups.weylInversionSet`,
  `RepresentationTheory.PadicGroups.weylPreservedSet`,
  `RepresentationTheory.PadicGroups.longestPerm`,
  `RepresentationTheory.PadicGroups.adjacentSwap`,
  `RepresentationTheory.PadicGroups.weylPreservedSet_union_weylInversionSet`,
  `RepresentationTheory.PadicGroups.prod_posRootSet_comp_symm`.
* **Gindikin–Karpelevich $c$-function**: `RepresentationTheory.PadicGroups.gkNumerFactor`,
  `RepresentationTheory.PadicGroups.weylDenomFactor`,
  `RepresentationTheory.PadicGroups.gkRootFactor`,
  `RepresentationTheory.PadicGroups.gkCFunction`,
  `RepresentationTheory.PadicGroups.gkCFunction_adjacentSwap_mul`,
  `RepresentationTheory.PadicGroups.gkCFunction_ne_zero`.
* **Casselman basis and orthogonal projectors**: `RepresentationTheory.PadicGroups.IwahoriSpace`,
  `RepresentationTheory.PadicGroups.casselmanBasis`,
  `RepresentationTheory.PadicGroups.intertwiningEvalLinear`,
  `RepresentationTheory.PadicGroups.casselmanProjector`,
  `RepresentationTheory.PadicGroups.sum_casselmanProjector_eq_id`,
  `RepresentationTheory.PadicGroups.finrank_iwahoriSpace`,
  `RepresentationTheory.PadicGroups.sphericalVector`.
* **Whittaker cancellation and Weyl alternant summation**:
  `RepresentationTheory.PadicGroups.torusHalfModulus`,
  `RepresentationTheory.PadicGroups.torusHalfModulus_const_shift`,
  `RepresentationTheory.PadicGroups.sphericalGKNumerProd`,
  `RepresentationTheory.PadicGroups.whittakerIntertwiningRatio`,
  `RepresentationTheory.PadicGroups.sphericalGKNumerProd_weylAct_mul_eq`,
  `RepresentationTheory.PadicGroups.casselmanWeylTerm`,
  `RepresentationTheory.PadicGroups.casselmanWeylSum`,
  `RepresentationTheory.PadicGroups.prod_glRho_mul_prod_weylDenomFactor`,
  `RepresentationTheory.PadicGroups.casselmanWeylSum_mul_glWeylDenom`,
  `RepresentationTheory.PadicGroups.casselmanWeylSum_eq_div`,
  `RepresentationTheory.PadicGroups.casselmanWhittakerLinear`,
  `RepresentationTheory.PadicGroups.casselmanWhittakerLinear_sphericalVector`.
-/

@[expose] public section

namespace RepresentationTheory.PadicGroups

open Finset

/-! ## Section 1: Weyl Action, Satake Regularity, Positive Roots, and Inversion Partition -/

section WeylAndRoots

section Monoid

variable {K : Type*} [Monoid K]

/-- Left Weyl action of $w \in S_n$ on a Satake torus tuple $\alpha : \mathrm{Fin}\,n \to K^\times$,
given in coordinates by $(w \cdot \alpha)_i = \alpha(w^{-1}(i))$. -/
def weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ) (i : Fin n) : Kˣ :=
  α (w.symm i)

theorem weylAct_def {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ) :
    weylAct w α = fun i => α (w.symm i) :=
  rfl

@[scoped simp]
theorem weylAct_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ) (i : Fin n) :
    weylAct w α i = α (w.symm i) :=
  rfl

/-- The identity permutation acts trivially on Satake $n$-tuples. -/
@[scoped simp]
theorem weylAct_one {n : ℕ} (α : Fin n → Kˣ) :
    weylAct (1 : Equiv.Perm (Fin n)) α = α := by
  ext i
  rfl

/-- Compatibility of `weylAct` with group multiplication in `Equiv.Perm (Fin n)`. -/
theorem weylAct_mul {n : ℕ} (u v : Equiv.Perm (Fin n)) (α : Fin n → Kˣ) :
    weylAct (u * v) α = weylAct u (weylAct v α) := by
  ext i
  simp [weylAct_apply, Equiv.Perm.mul_def]

@[scoped simp]
theorem weylAct_symm_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ)
    (i : Fin n) : weylAct w.symm α i = α (w i) := by
  simp [weylAct_apply]

@[scoped simp]
theorem weylAct_apply_perm {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ)
    (i : Fin n) : weylAct w α (w i) = α i := by
  simp [weylAct_apply]

@[scoped simp]
theorem weylAct_symm_weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ) :
    weylAct w.symm (weylAct w α) = α := by
  ext i
  simp

@[scoped simp]
theorem weylAct_weylAct_symm {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ) :
    weylAct w (weylAct w.symm α) = α := by
  ext i
  simp

/-- Injectivity of a Satake $n$-tuple is preserved under the Weyl group action. -/
@[scoped simp]
theorem weylAct_injective_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (α : Fin n → Kˣ) :
    Function.Injective (weylAct w α) ↔ Function.Injective α := by
  change Function.Injective (α ∘ ⇑w.symm) ↔ Function.Injective α
  exact w.symm.injective_comp α

/-- A Satake parameter tuple $\alpha : \mathrm{Fin}\,n \to K^\times$ is regular if its coordinates
are pairwise distinct. -/
def IsRegularSatake {n : ℕ} (α : Fin n → Kˣ) : Prop :=
  Function.Injective α

theorem isRegularSatake_def {n : ℕ} (α : Fin n → Kˣ) :
    IsRegularSatake α ↔ Function.Injective α :=
  Iff.rfl

/-- Regularity of Satake parameters is invariant under every permutation $w \in S_n$. -/
theorem IsRegularSatake.weylAct {n : ℕ} {α : Fin n → Kˣ} (hα : IsRegularSatake α)
    (w : Equiv.Perm (Fin n)) : IsRegularSatake (weylAct w α) :=
  (weylAct_injective_iff w α).mpr hα

@[scoped simp]
theorem isRegularSatake_weylAct_iff {n : ℕ} (w : Equiv.Perm (Fin n))
    (α : Fin n → Kˣ) : IsRegularSatake (weylAct w α) ↔ IsRegularSatake α :=
  weylAct_injective_iff w α

/-- A Satake parameter tuple $\alpha : \mathrm{Fin}\,n \to K^\times$ is Steinberg-free with respect
to $q \in K^\times$ if no positive root $(i, j)$ ($i < j$) lies on the reducibility hyperplane
$\alpha_i = q \alpha_j$. -/
def IsSteinbergFreeSatake {n : ℕ} (q : Kˣ) (α : Fin n → Kˣ) : Prop :=
  ∀ i j : Fin n, i < j → (α i : K) ≠ (q : K) * (α j : K)

theorem isSteinbergFreeSatake_def {n : ℕ} (q : Kˣ) (α : Fin n → Kˣ) :
    IsSteinbergFreeSatake q α ↔ ∀ i j : Fin n, i < j → (α i : K) ≠ (q : K) * (α j : K) :=
  Iff.rfl

end Monoid

/-- The determinant product $\prod_i \alpha_i$ is invariant under the Weyl action. -/
theorem prod_weylAct {n : ℕ} {K : Type*} [CommMonoid K] (w : Equiv.Perm (Fin n))
    (α : Fin n → Kˣ) : (∏ i : Fin n, weylAct w α i) = ∏ i : Fin n, α i :=
  Equiv.prod_comp w.symm α

/-- Reference residue-cardinality unit $q = 2 \in \mathbb{Q}^\times$ for concrete higher-rank
Satake witnesses. -/
def qParamRat : ℚˣ :=
  ⟨2, 2⁻¹, by norm_num, by norm_num⟩

@[scoped simp]
theorem val_qParamRat : (qParamRat : ℚ) = 2 :=
  rfl

/-- Concrete rank-$2$ regular Steinberg-free Satake tuple $(3, 5)$ over $\mathbb{Q}$. -/
def regularSatakeRankTwo : Fin 2 → ℚˣ :=
  ![⟨3, 3⁻¹, by norm_num, by norm_num⟩, ⟨5, 5⁻¹, by norm_num, by norm_num⟩]

@[scoped simp]
theorem val_regularSatakeRankTwo_zero : (regularSatakeRankTwo 0 : ℚ) = 3 :=
  rfl

@[scoped simp]
theorem val_regularSatakeRankTwo_one : (regularSatakeRankTwo 1 : ℚ) = 5 :=
  rfl

/-- Concrete rank-$3$ regular Steinberg-free Satake tuple $(3, 5, 7)$ over $\mathbb{Q}$. -/
def regularSatakeRankThree : Fin 3 → ℚˣ :=
  ![⟨3, 3⁻¹, by norm_num, by norm_num⟩,
    ⟨5, 5⁻¹, by norm_num, by norm_num⟩,
    ⟨7, 7⁻¹, by norm_num, by norm_num⟩]

/-- Concrete rank-$3$ degenerate (singular root-wall) Satake tuple $(3, 3, 5)$ over $\mathbb{Q}$. -/
def degenerateSatakeRankThree : Fin 3 → ℚˣ :=
  ![⟨3, 3⁻¹, by norm_num, by norm_num⟩,
    ⟨3, 3⁻¹, by norm_num, by norm_num⟩,
    ⟨5, 5⁻¹, by norm_num, by norm_num⟩]

/-- Concrete rank-$3$ Satake tuple $(6, 3, 5)$ over $\mathbb{Q}$ that is regular yet lies on the
Steinberg hyperplane $\alpha_0 = 2 \alpha_1$ for $q = 2$. -/
def steinbergLocusRankThree : Fin 3 → ℚˣ :=
  ![⟨6, 6⁻¹, by norm_num, by norm_num⟩,
    ⟨3, 3⁻¹, by norm_num, by norm_num⟩,
    ⟨5, 5⁻¹, by norm_num, by norm_num⟩]

private theorem injective_fin_three_units {K : Type*} [Monoid K] {α : Fin 3 → Kˣ}
    (h01 : (α 0 : K) ≠ (α 1 : K)) (h02 : (α 0 : K) ≠ (α 2 : K))
    (h12 : (α 1 : K) ≠ (α 2 : K)) : Function.Injective α := by
  intro i j hij
  have hval : (α i : K) = (α j : K) := congrArg Units.val hij
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hval h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hval h02
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hval.symm h01
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hval h12
  | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hval.symm h02
  | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hval.symm h12
  | ⟨2, _⟩, ⟨2, _⟩ => rfl

private theorem forall_lt_fin_three {P : Fin 3 → Fin 3 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2) :
    ∀ i j : Fin 3, i < j → P i j := by
  intro i j hij
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨1, _⟩, ⟨2, _⟩ => exact h12
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)
  | ⟨2, _⟩, ⟨0, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)
  | ⟨2, _⟩, ⟨1, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)
  | ⟨2, _⟩, ⟨2, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)

/-- Ground witness: `regularSatakeRankTwo` is regular and Steinberg-free at $q = 2$. -/
theorem isRegular_and_steinbergFree_regularSatakeRankTwo :
    IsRegularSatake regularSatakeRankTwo ∧
      IsSteinbergFreeSatake qParamRat regularSatakeRankTwo := by
  constructor
  · intro i j hij
    have hval : (regularSatakeRankTwo i : ℚ) = (regularSatakeRankTwo j : ℚ) :=
      congrArg Units.val hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [regularSatakeRankTwo] at hval
      norm_num at hval
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [regularSatakeRankTwo] at hval
      norm_num at hval
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [regularSatakeRankTwo, qParamRat]
      norm_num
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (Fin.lt_def.mp hij) (by norm_num)

/-- Ground witness: `regularSatakeRankThree` is regular and Steinberg-free at $q = 2$. -/
theorem isRegular_and_steinbergFree_regularSatakeRankThree :
    IsRegularSatake regularSatakeRankThree ∧
      IsSteinbergFreeSatake qParamRat regularSatakeRankThree := by
  refine ⟨injective_fin_three_units ?_ ?_ ?_, forall_lt_fin_three ?_ ?_ ?_⟩
  · dsimp [regularSatakeRankThree]
    norm_num
  · dsimp [regularSatakeRankThree]
    norm_num
  · dsimp [regularSatakeRankThree]
    norm_num
  · dsimp [regularSatakeRankThree, qParamRat]
    norm_num
  · dsimp [regularSatakeRankThree, qParamRat]
    norm_num
  · dsimp [regularSatakeRankThree, qParamRat]
    norm_num

/-- Negative ground witness: `degenerateSatakeRankThree` fails `IsRegularSatake` while
`steinbergLocusRankThree` is regular yet fails `IsSteinbergFreeSatake` at $q = 2$. -/
theorem separation_satake_predicates_rankThree :
    ¬ IsRegularSatake degenerateSatakeRankThree ∧
      IsRegularSatake steinbergLocusRankThree ∧
      ¬ IsSteinbergFreeSatake qParamRat steinbergLocusRankThree := by
  refine ⟨?_, injective_fin_three_units ?_ ?_ ?_, ?_⟩
  · intro hreg
    have heq : degenerateSatakeRankThree 0 = degenerateSatakeRankThree 1 := rfl
    have h01 : (0 : Fin 3) = 1 := hreg heq
    exact absurd (congrArg Fin.val h01) (by decide)
  · dsimp [steinbergLocusRankThree]
    norm_num
  · dsimp [steinbergLocusRankThree]
    norm_num
  · dsimp [steinbergLocusRankThree]
    norm_num
  · intro hsf
    have h01 := hsf 0 1 (by decide)
    dsimp [steinbergLocusRankThree, qParamRat] at h01
    norm_num at h01

/-- Finite set of Type A positive root index pairs $\{(i, j) \in \mathrm{Fin}\,n \times
\mathrm{Fin}\,n \mid i < j\}$. -/
def posRootSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

@[scoped simp]
theorem mem_posRootSet {n : ℕ} {p : Fin n × Fin n} :
    p ∈ posRootSet n ↔ p.1 < p.2 := by
  simp [posRootSet]

/-- Rewriting a product over `posRootSet n` as an iterated upper-triangular product over
`i : Fin n` and `j ∈ Ioi i`. -/
theorem prod_posRootSet {M : Type*} [CommMonoid M] (n : ℕ) (F : Fin n → Fin n → M) :
    (∏ p ∈ posRootSet n, F p.1 p.2) = ∏ i : Fin n, ∏ j ∈ Ioi i, F i j := by
  have hsigma : (∏ i : Fin n, ∏ j ∈ Ioi i, F i j) =
      ∏ x ∈ (Finset.univ : Finset (Fin n)).sigma (fun i => Ioi i), F x.1 x.2 :=
    Finset.prod_sigma' Finset.univ (fun i : Fin n => Ioi i) (fun i j => F i j)
  rw [hsigma]
  refine Finset.prod_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_posRootSet] at hp
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and]
    exact hp
  · intro p₁ _ p₂ _ heq
    cases p₁
    cases p₂
    simpa [Sigma.mk.inj_iff] using heq
  · intro x hx
    simp only [Finset.mem_coe, mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    exact ⟨(x.1, x.2), Finset.mem_coe.mpr (mem_posRootSet.mpr hx), rfl⟩
  · intro _ _
    rfl

private theorem sum_Ioi_card_fin (n : ℕ) :
    (∑ i : Fin n, (Ioi i).card) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : Ioi (Fin.last m) = ∅ := by
      ext j
      simp [Fin.le_last j]
    rw [hlast, card_empty, add_zero]
    have hstep : ∀ i : Fin m, (Ioi i.castSucc).card = (Ioi i).card + 1 := by
      intro i
      have hioi : Ioi i.castSucc = insert (Fin.last m) ((Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [mem_Ioi, mem_insert, mem_map, Fin.castSuccEmb_apply]
        refine ⟨fun hj => ?_, fun h => ?_⟩
        · induction j using Fin.lastCases with
          | last => exact Or.inl rfl
          | cast k => exact Or.inr ⟨k, Fin.castSucc_lt_castSucc_iff.mp hj, rfl⟩
        · rcases h with rfl | ⟨k, hk, rfl⟩
          · exact Fin.castSucc_lt_last i
          · exact Fin.castSucc_lt_castSucc_iff.mpr hk
      have hnm : Fin.last m ∉ (Ioi i).map Fin.castSuccEmb := by
        simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        exact fun k _ hk => (Fin.castSucc_lt_last k).ne hk
      rw [hioi, card_insert_of_notMem hnm, card_map]
    simp_rw [hstep]
    rw [sum_add_distrib, ih, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    cases m with
    | zero => simp
    | succ k =>
      obtain ⟨q, hq⟩ := (Nat.even_mul_pred_self (k + 1)).two_dvd
      have hnext : (k + 1 + 1) * (k + 1) = 2 * (q + k + 1) := by
        have hstep_mul : (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) := by
          change (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1)
          ring
        rw [hstep_mul, hq]
        ring
      change (k + 1) * (k + 1 - 1) / 2 + (k + 1) = (k + 1 + 1) * (k + 1) / 2
      rw [hq, hnext]
      omega

/-- The number of positive roots of $\mathrm{GL}_n$ is $n(n - 1)/2$. -/
theorem card_posRootSet (n : ℕ) : (posRootSet n).card = n * (n - 1) / 2 := by
  have hcard : (posRootSet n).card = ∑ i : Fin n, (Ioi i).card := by
    have hprod := prod_posRootSet (M := Multiplicative ℕ) n
      (fun _ _ => Multiplicative.ofAdd (1 : ℕ))
    simpa using congrArg Multiplicative.toAdd hprod
  rw [hcard, sum_Ioi_card_fin]

/-- Subset of positive roots $(i, j)$ ($i < j$) inverted by $w \in S_n$ ($w(j) < w(i)$). -/
def weylInversionSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (posRootSet n).filter fun p => w p.2 < w p.1

/-- Subset of positive roots $(i, j)$ ($i < j$) whose order is preserved by $w \in S_n$
($w(i) < w(j)$). -/
def weylPreservedSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (posRootSet n).filter fun p => w p.1 < w p.2

@[scoped simp]
theorem mem_weylInversionSet {n : ℕ} {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ weylInversionSet w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp [weylInversionSet]

@[scoped simp]
theorem mem_weylPreservedSet {n : ℕ} {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ weylPreservedSet w ↔ p.1 < p.2 ∧ w p.1 < w p.2 := by
  simp [weylPreservedSet]

theorem weylInversionSet_subset_posRootSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    weylInversionSet w ⊆ posRootSet n :=
  filter_subset _ _

theorem weylPreservedSet_subset_posRootSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    weylPreservedSet w ⊆ posRootSet n :=
  filter_subset _ _

/-- For every $w \in S_n$, `weylPreservedSet w` and `weylInversionSet w` are disjoint. -/
theorem disjoint_weylPreservedSet_weylInversionSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Disjoint (weylPreservedSet w) (weylInversionSet w) := by
  rw [Finset.disjoint_left]
  intro p hpres hinv
  rw [mem_weylPreservedSet] at hpres
  rw [mem_weylInversionSet] at hinv
  exact lt_asymm hpres.2 hinv.2

/-- Every positive root of $\mathrm{GL}_n$ is either preserved or inverted by $w \in S_n$. -/
theorem weylPreservedSet_union_weylInversionSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    weylPreservedSet w ∪ weylInversionSet w = posRootSet n := by
  ext p
  simp only [mem_union, mem_weylPreservedSet, mem_weylInversionSet, mem_posRootSet]
  refine ⟨fun h => h.elim And.left And.left, fun hp => ?_⟩
  rcases lt_trichotomy (w p.1) (w p.2) with hlt | heq | hgt
  · exact Or.inl ⟨hp, hlt⟩
  · exact absurd (w.injective heq) hp.ne
  · exact Or.inr ⟨hp, hgt⟩

/-- The identity permutation inverts no positive roots. -/
@[scoped simp]
theorem weylInversionSet_one (n : ℕ) :
    weylInversionSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext p
  simp only [mem_weylInversionSet, Equiv.Perm.coe_one, id_eq, notMem_empty, iff_false, not_and]
  intro hp
  exact lt_asymm hp

@[scoped simp]
theorem weylPreservedSet_one (n : ℕ) :
    weylPreservedSet (1 : Equiv.Perm (Fin n)) = posRootSet n := by
  ext p
  simp

/-- The longest Weyl group element $w_0 \in S_n$, acting by order reversal `Fin.revPerm`. -/
def longestPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Fin.revPerm

theorem longestPerm_def (n : ℕ) : longestPerm n = Fin.revPerm :=
  rfl

@[scoped simp]
theorem longestPerm_apply {n : ℕ} (i : Fin n) : longestPerm n i = i.rev :=
  rfl

/-- The longest element `longestPerm n` is an involution. -/
theorem longestPerm_involutive (n : ℕ) : Function.Involutive (longestPerm n) :=
  Fin.rev_involutive

@[scoped simp]
theorem longestPerm_symm (n : ℕ) : (longestPerm n).symm = longestPerm n :=
  rfl

@[scoped simp]
theorem longestPerm_mul_self (n : ℕ) : longestPerm n * longestPerm n = 1 := by
  ext i
  simp [Equiv.Perm.mul_apply, longestPerm_apply]

/-- The longest permutation $w_0$ inverts every positive root of $\mathrm{GL}_n$. -/
@[scoped simp]
theorem weylInversionSet_longestPerm (n : ℕ) :
    weylInversionSet (longestPerm n) = posRootSet n := by
  ext p
  simp only [mem_weylInversionSet, longestPerm_apply, Fin.rev_lt_rev, mem_posRootSet, and_self]

@[scoped simp]
theorem weylPreservedSet_longestPerm (n : ℕ) :
    weylPreservedSet (longestPerm n) = ∅ := by
  ext p
  simp only [mem_weylPreservedSet, longestPerm_apply, Fin.rev_lt_rev, notMem_empty, iff_false,
    not_and]
  intro hp
  exact lt_asymm hp

/-- **Root-partition reindexing under $v \in S_n$**: reindexing a product over $(a, b) \in
\mathrm{posRootSet}\,n$ along $v^{-1}$ splits into preserved pairs $(i, j)$ in forward order and
inverted pairs $(i, j)$ in reversed order $(j, i)$. -/
theorem prod_posRootSet_comp_symm {M : Type*} [CommMonoid M] {n : ℕ} (v : Equiv.Perm (Fin n))
    (F : Fin n → Fin n → M) :
    (∏ p ∈ posRootSet n, F (v.symm p.1) (v.symm p.2)) =
      (∏ p ∈ weylPreservedSet v, F p.1 p.2) * (∏ p ∈ weylInversionSet v, F p.2 p.1) := by
  have hunion := weylPreservedSet_union_weylInversionSet v
  have hdisj := disjoint_weylPreservedSet_weylInversionSet v
  let φ : Fin n × Fin n → Fin n × Fin n := fun p =>
    if v p.1 < v p.2 then (v p.1, v p.2) else (v p.2, v p.1)
  have hbij : (∏ q ∈ posRootSet n, F (v.symm q.1) (v.symm q.2)) =
      ∏ p ∈ posRootSet n, F (v.symm (φ p).1) (v.symm (φ p).2) := by
    symm
    refine Finset.prod_nbij φ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_posRootSet] at hp ⊢
      dsimp only [φ]
      split_ifs with hlt
      · exact hlt
      · rcases lt_trichotomy (v p.1) (v p.2) with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact absurd (v.injective h2) hp.ne
        · exact h3
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, mem_posRootSet] at hp₁ hp₂
      dsimp only [φ] at heq
      split_ifs at heq with h₁ h₂ h₂
      · cases Prod.mk.inj heq with
        | intro ha hb => exact Prod.ext (v.injective ha) (v.injective hb)
      · cases Prod.mk.inj heq with
        | intro ha hb =>
          have e1 := v.injective ha
          have e2 := v.injective hb
          exact absurd (e1 ▸ e2 ▸ hp₂) (lt_asymm hp₁)
      · cases Prod.mk.inj heq with
        | intro ha hb =>
          have e1 := v.injective ha
          have e2 := v.injective hb
          exact absurd (e2 ▸ e1 ▸ hp₂) (lt_asymm hp₁)
      · cases Prod.mk.inj heq with
        | intro ha hb => exact Prod.ext (v.injective hb) (v.injective ha)
    · intro q hq
      simp only [Finset.mem_coe, mem_posRootSet] at hq
      rcases lt_trichotomy (v.symm q.1) (v.symm q.2) with hlt | heq | hgt
      · refine ⟨(v.symm q.1, v.symm q.2), Finset.mem_coe.mpr (mem_posRootSet.mpr hlt), ?_⟩
        dsimp only [φ]
        simp [hq]
      · exact absurd (v.symm.injective heq) hq.ne
      · refine ⟨(v.symm q.2, v.symm q.1), Finset.mem_coe.mpr (mem_posRootSet.mpr hgt), ?_⟩
        dsimp only [φ]
        have hnot : ¬ q.2 < q.1 := lt_asymm hq
        simp [hnot]
    · intro p _
      rfl
  rw [hbij, ← hunion, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [mem_weylPreservedSet] at hp
    dsimp only [φ]
    simp [hp.2]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [mem_weylInversionSet] at hp
    have hnot : ¬ v p.1 < v p.2 := lt_asymm hp.2
    dsimp only [φ]
    simp [hnot]

/-- Adjacent simple transposition $s_i = (i\ i+1) \in S_n$ for $(i : \mathbb{N}) + 1 < n$. -/
def adjacentSwap {n : ℕ} (i : Fin n) (h : (i : ℕ) + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap i ⟨(i : ℕ) + 1, h⟩

/-- Left multiplication by an adjacent simple reflection $s_i = (i\ i+1)$ adds the single
positive root $(w^{-1}(i), w^{-1}(i+1))$ to `weylInversionSet w` whenever
$w^{-1}(i) < w^{-1}(i+1)$. -/
theorem weylInversionSet_adjacentSwap_mul {n : ℕ} (i : Fin n) (h : (i : ℕ) + 1 < n)
    (w : Equiv.Perm (Fin n)) (hlen : w.symm i < w.symm ⟨(i : ℕ) + 1, h⟩) :
    weylInversionSet (adjacentSwap i h * w) =
      insert (w.symm i, w.symm ⟨(i : ℕ) + 1, h⟩) (weylInversionSet w) ∧
      (w.symm i, w.symm ⟨(i : ℕ) + 1, h⟩) ∉ weylInversionSet w := by
  let j : Fin n := ⟨(i : ℕ) + 1, h⟩
  have hij_lt : i < j := Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ))
  have hnotmem : (w.symm i, w.symm j) ∉ weylInversionSet w := by
    rw [mem_weylInversionSet, not_and]
    intro _
    simp only [Equiv.apply_symm_apply]
    exact lt_asymm hij_lt
  refine ⟨?_, hnotmem⟩
  ext p
  simp only [mem_weylInversionSet, mem_insert, Equiv.Perm.mul_apply, adjacentSwap]
  change (p.1 < p.2 ∧ Equiv.swap i j (w p.2) < Equiv.swap i j (w p.1)) ↔
    p = (w.symm i, w.symm j) ∨ p.1 < p.2 ∧ w p.2 < w p.1
  by_cases hp_eq : p = (w.symm i, w.symm j)
  · subst hp_eq
    simp only [true_or, iff_true]
    refine ⟨hlen, ?_⟩
    simp only [Equiv.apply_symm_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact hij_lt
  · simp only [hp_eq, false_or]
    refine and_congr_right fun hp_lt => ?_
    have hneq_pair : ¬ (w p.1 = i ∧ w p.2 = j) := by
      rintro ⟨h1, h2⟩
      apply hp_eq
      exact Prod.ext (by rw [← h1, w.symm_apply_apply]) (by rw [← h2, w.symm_apply_apply])
    have hneq_rev : ¬ (w p.1 = j ∧ w p.2 = i) := by
      rintro ⟨h1, h2⟩
      have hji : w.symm j < w.symm i := by
        have h1' : w.symm j = p.1 := by rw [← h1, w.symm_apply_apply]
        have h2' : w.symm i = p.2 := by rw [← h2, w.symm_apply_apply]
        rw [h1', h2']
        exact hp_lt
      exact lt_asymm hlen hji
    by_cases h1i : w p.1 = i
    · have h2j : w p.2 ≠ j := fun h2 => hneq_pair ⟨h1i, h2⟩
      have h2i : w p.2 ≠ i := fun h2 => hp_lt.ne (w.injective (h1i.trans h2.symm))
      rw [h1i, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2i h2j]
      simp only [Fin.lt_def]
      have hval2 : (w p.2 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne h2i
      have hval2j : (w p.2 : ℕ) ≠ (i : ℕ) + 1 := Fin.val_ne_of_ne h2j
      change (w p.2 : ℕ) < (i : ℕ) + 1 ↔ (w p.2 : ℕ) < (i : ℕ)
      omega
    · by_cases h1j : w p.1 = j
      · have h2i : w p.2 ≠ i := fun h2 => hneq_rev ⟨h1j, h2⟩
        have h2j : w p.2 ≠ j := fun h2 => hp_lt.ne (w.injective (h1j.trans h2.symm))
        rw [h1j, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2i h2j]
        simp only [Fin.lt_def]
        have hval2 : (w p.2 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne h2i
        have hval2j : (w p.2 : ℕ) ≠ (i : ℕ) + 1 := Fin.val_ne_of_ne h2j
        change (w p.2 : ℕ) < (i : ℕ) ↔ (w p.2 : ℕ) < (i : ℕ) + 1
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1i h1j]
        have hval1i : (w p.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne h1i
        have hval1j : (w p.1 : ℕ) ≠ (i : ℕ) + 1 := Fin.val_ne_of_ne h1j
        by_cases h2i : w p.2 = i
        · rw [h2i, Equiv.swap_apply_left]
          simp only [Fin.lt_def]
          change (i : ℕ) + 1 < (w p.1 : ℕ) ↔ (i : ℕ) < (w p.1 : ℕ)
          omega
        · by_cases h2j : w p.2 = j
          · rw [h2j, Equiv.swap_apply_right]
            simp only [Fin.lt_def]
            change (i : ℕ) < (w p.1 : ℕ) ↔ (i : ℕ) + 1 < (w p.1 : ℕ)
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne h2i h2j]

/-- An adjacent simple transposition $s_i = (i\ i+1)$ has singleton inversion set
$\{(i, i + 1)\}$. -/
@[scoped simp]
theorem weylInversionSet_adjacentSwap {n : ℕ} (i : Fin n) (h : (i : ℕ) + 1 < n) :
    weylInversionSet (adjacentSwap i h) = {(i, ⟨(i : ℕ) + 1, h⟩)} := by
  have hstep := (weylInversionSet_adjacentSwap_mul i h 1
    (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)))).1
  rw [mul_one, weylInversionSet_one, insert_empty_eq] at hstep
  exact hstep

end WeylAndRoots

/-! ## Section 2: Gindikin–Karpelevich $c$-Function and Normalized Intertwining Eigenvalues -/

section GindikinKarpelevich

variable {K : Type*} [Field K]

/-- Single-root Gindikin–Karpelevich numerator factor $1 - q^{-1} x y^{-1}$. -/
def gkNumerFactor (qInv : K) (x y : Kˣ) : K :=
  1 - qInv * (x : K) * (y : K)⁻¹

theorem gkNumerFactor_def (qInv : K) (x y : Kˣ) :
    gkNumerFactor qInv x y = 1 - qInv * (x : K) * (y : K)⁻¹ :=
  rfl

/-- Single-root Weyl denominator factor $1 - x y^{-1}$. -/
def weylDenomFactor (x y : Kˣ) : K :=
  1 - (x : K) * (y : K)⁻¹

theorem weylDenomFactor_def (x y : Kˣ) :
    weylDenomFactor x y = 1 - (x : K) * (y : K)⁻¹ :=
  rfl

/-- Single-root Gindikin–Karpelevich $c$-function ratio
$(1 - q^{-1} x y^{-1}) / (1 - x y^{-1})$. -/
def gkRootFactor (qInv : K) (x y : Kˣ) : K :=
  gkNumerFactor qInv x y / weylDenomFactor x y

theorem gkRootFactor_def (qInv : K) (x y : Kˣ) :
    gkRootFactor qInv x y = gkNumerFactor qInv x y / weylDenomFactor x y :=
  rfl

/-- Clearing the unit $y \in K^\times$ from `weylDenomFactor x y` yields $y - x$. -/
theorem unit_mul_weylDenomFactor (x y : Kˣ) :
    (y : K) * weylDenomFactor x y = (y : K) - (x : K) := by
  rw [weylDenomFactor_def, mul_sub, mul_one]
  congr 1
  rw [mul_comm (x : K), ← mul_assoc, mul_inv_cancel₀ y.ne_zero, one_mul]

/-- The root denominator factor `weylDenomFactor x y` is nonzero iff $x \ne y$. -/
theorem weylDenomFactor_ne_zero_iff (x y : Kˣ) :
    weylDenomFactor x y ≠ 0 ↔ x ≠ y := by
  refine ⟨fun hne hxy => ?_, fun hne hzero => hne ?_⟩
  · subst hxy
    apply hne
    rw [weylDenomFactor_def, mul_inv_cancel₀ x.ne_zero, sub_self]
  · have hy := unit_mul_weylDenomFactor x y
    rw [hzero, mul_zero] at hy
    exact Units.ext (sub_eq_zero.mp hy.symm).symm

/-- For $q \in K^\times$, `gkNumerFactor (q⁻¹) x y` is nonzero iff $x \ne q y$ in $K$. -/
theorem gkNumerFactor_inv_ne_zero_iff (q x y : Kˣ) :
    gkNumerFactor ((q⁻¹ : Kˣ) : K) x y ≠ 0 ↔ (x : K) ≠ (q : K) * (y : K) := by
  rw [gkNumerFactor_def, Units.val_inv_eq_inv_val]
  refine ⟨fun hne heq => hne ?_, fun hne hzero => hne ?_⟩
  · rw [heq]
    have hq : (q : K) ≠ 0 := q.ne_zero
    have hy : (y : K) ≠ 0 := y.ne_zero
    field_simp
    ring
  · have h1 : (q : K)⁻¹ * (x : K) * (y : K)⁻¹ = 1 := (sub_eq_zero.mp hzero).symm
    have hq : (q : K) ≠ 0 := q.ne_zero
    have hy : (y : K) ≠ 0 := y.ne_zero
    calc
      (x : K) = (q : K) * ((q : K)⁻¹ * (x : K) * (y : K)⁻¹) * (y : K) := by
        field_simp
      _ = (q : K) * (y : K) := by rw [h1, mul_one]

/-- Gindikin–Karpelevich $c$-function $c_w(\alpha) = \prod_{(i, j) \in \mathrm{Inv}(w)}
\frac{1 - q^{-1} \alpha_i \alpha_j^{-1}}{1 - \alpha_i \alpha_j^{-1}}$ for $w \in S_n$. -/
def gkCFunction {n : ℕ} (qInv : K) (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) : K :=
  ∏ p ∈ weylInversionSet w, gkRootFactor qInv (α p.1) (α p.2)

theorem gkCFunction_def {n : ℕ} (qInv : K) (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    gkCFunction qInv α w = ∏ p ∈ weylInversionSet w, gkRootFactor qInv (α p.1) (α p.2) :=
  rfl

/-- At $w = 1$, the Gindikin–Karpelevich $c$-function equals $1$. -/
@[scoped simp]
theorem gkCFunction_one {n : ℕ} (qInv : K) (α : Fin n → Kˣ) :
    gkCFunction qInv α (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [gkCFunction]

/-- At the longest permutation $w_0$, `gkCFunction` multiplies `gkRootFactor` over all positive
roots of $\mathrm{GL}_n$. -/
theorem gkCFunction_longestPerm {n : ℕ} (qInv : K) (α : Fin n → Kˣ) :
    gkCFunction qInv α (longestPerm n) =
      (∏ p ∈ posRootSet n, gkNumerFactor qInv (α p.1) (α p.2)) /
        (∏ p ∈ posRootSet n, weylDenomFactor (α p.1) (α p.2)) := by
  rw [gkCFunction_def, weylInversionSet_longestPerm, ← Finset.prod_div_distrib]
  rfl

/-- **Simple-reflection cocycle step for `gkCFunction`**: for $s_i = (i\ i+1)$ and $w \in S_n$
with $w^{-1}(i) < w^{-1}(i+1)$, $c_{s_i w}(\alpha) = c_{s_i}(w \cdot \alpha) \, c_w(\alpha)$. -/
theorem gkCFunction_adjacentSwap_mul {n : ℕ} (qInv : K) (α : Fin n → Kˣ) (i : Fin n)
    (h : (i : ℕ) + 1 < n) (w : Equiv.Perm (Fin n))
    (hlen : w.symm i < w.symm ⟨(i : ℕ) + 1, h⟩) :
    gkCFunction qInv α (adjacentSwap i h * w) =
      gkRootFactor qInv (weylAct w α i) (weylAct w α ⟨(i : ℕ) + 1, h⟩) *
        gkCFunction qInv α w := by
  obtain ⟨hinv, hnotmem⟩ := weylInversionSet_adjacentSwap_mul i h w hlen
  rw [gkCFunction_def, gkCFunction_def, hinv, Finset.prod_insert hnotmem]
  rfl

/-- On an adjacent simple transposition $s_i = (i\ i+1)$, `gkCFunction` reduces to the single
root factor `gkRootFactor qInv (α i) (α (i + 1))`. -/
@[scoped simp]
theorem gkCFunction_adjacentSwap {n : ℕ} (qInv : K) (α : Fin n → Kˣ) (i : Fin n)
    (h : (i : ℕ) + 1 < n) :
    gkCFunction qInv α (adjacentSwap i h) = gkRootFactor qInv (α i) (α ⟨(i : ℕ) + 1, h⟩) := by
  have hstep := gkCFunction_adjacentSwap_mul qInv α i h 1
    (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)))
  rw [mul_one, weylAct_one, gkCFunction_one, mul_one] at hstep
  exact hstep

/-- For every regular and Steinberg-free Satake $n$-tuple $\alpha$, the Gindikin–Karpelevich
eigenvalue $c_w(\alpha)$ is nonzero for every $w \in S_n$. -/
theorem gkCFunction_ne_zero {n : ℕ} {q : Kˣ} {α : Fin n → Kˣ} (hreg : IsRegularSatake α)
    (hsf : IsSteinbergFreeSatake q α) (w : Equiv.Perm (Fin n)) :
    gkCFunction ((q⁻¹ : Kˣ) : K) α w ≠ 0 := by
  rw [gkCFunction_def, Finset.prod_ne_zero_iff]
  intro p hp
  rw [mem_weylInversionSet] at hp
  rw [gkRootFactor_def]
  apply div_ne_zero
  · exact (gkNumerFactor_inv_ne_zero_iff q (α p.1) (α p.2)).mpr (hsf p.1 p.2 hp.1)
  · exact (weylDenomFactor_ne_zero_iff (α p.1) (α p.2)).mpr fun heq => hp.1.ne (hreg heq)

end GindikinKarpelevich

/-! ## Section 3: Casselman's Iwahori Basis, Orthogonal Projectors, and Spherical Vector -/

section CasselmanBasis

/-- Model of the $n!$-dimensional Iwahori-fixed subspace $V^I$ of an unramified principal series
representation of $\mathrm{GL}_n$, indexed by the Weyl group $S_n$. -/
abbrev IwahoriSpace (n : ℕ) (K : Type*) : Type _ :=
  Equiv.Perm (Fin n) → K

section Field

variable (n : ℕ) (K : Type*) [Field K]

/-- Casselman's canonical Iwahori basis $\{f_w\}_{w \in S_n}$ of `IwahoriSpace n K`, dual to the
normalized intertwining evaluation functionals at the identity coset. -/
noncomputable def casselmanBasis : Module.Basis (Equiv.Perm (Fin n)) K (IwahoriSpace n K) :=
  Pi.basisFun K (Equiv.Perm (Fin n))

/-- Linear functional $f \mapsto (T_w f)(1)$ extracting the $w$-th Casselman coordinate on
`IwahoriSpace n K`. -/
def intertwiningEvalLinear (w : Equiv.Perm (Fin n)) : IwahoriSpace n K →ₗ[K] K :=
  LinearMap.proj w

/-- Rank-one Casselman basis projector $P_w(f) = (T_w f)(1) \cdot f_w$ onto the line $K \cdot f_w$
in `IwahoriSpace n K`. -/
noncomputable def casselmanProjector (w : Equiv.Perm (Fin n)) :
    IwahoriSpace n K →ₗ[K] IwahoriSpace n K :=
  (intertwiningEvalLinear n K w).smulRight (casselmanBasis n K w)

variable {n K}

theorem intertwiningEvalLinear_apply (w : Equiv.Perm (Fin n)) (f : IwahoriSpace n K) :
    intertwiningEvalLinear n K w f = f w :=
  rfl

/-- Duality pairing `(T_w f_{w'})(1) = δ_{w, w'}` between `intertwiningEvalLinear` and
`casselmanBasis`. -/
@[scoped simp]
theorem intertwiningEvalLinear_casselmanBasis (w w' : Equiv.Perm (Fin n)) :
    intertwiningEvalLinear n K w (casselmanBasis n K w') = if w = w' then 1 else 0 := by
  rw [intertwiningEvalLinear_apply, casselmanBasis, Pi.basisFun_apply, Pi.single_apply]

theorem casselmanProjector_apply (w : Equiv.Perm (Fin n)) (f : IwahoriSpace n K) :
    casselmanProjector n K w f = intertwiningEvalLinear n K w f • casselmanBasis n K w :=
  rfl

@[scoped simp]
theorem casselmanProjector_casselmanBasis_self (w : Equiv.Perm (Fin n)) :
    casselmanProjector n K w (casselmanBasis n K w) = casselmanBasis n K w := by
  simp [casselmanProjector_apply]

theorem casselmanProjector_casselmanBasis_of_ne {w w' : Equiv.Perm (Fin n)} (hne : w ≠ w') :
    casselmanProjector n K w (casselmanBasis n K w') = 0 := by
  simp [casselmanProjector_apply, hne]

/-- Each Casselman basis projector $P_w$ is idempotent: $P_w \circ P_w = P_w$. -/
@[scoped simp]
theorem casselmanProjector_idempotent (w : Equiv.Perm (Fin n)) :
    casselmanProjector n K w ∘ₗ casselmanProjector n K w = casselmanProjector n K w := by
  apply (casselmanBasis n K).ext
  intro w'
  by_cases h : w = w'
  · subst h
    simp
  · rw [LinearMap.comp_apply, casselmanProjector_casselmanBasis_of_ne h, map_zero]

/-- Distinct Casselman projectors are orthogonal: $w \ne w' \implies P_w \circ P_{w'} = 0$. -/
theorem casselmanProjector_orthogonal {w w' : Equiv.Perm (Fin n)} (hne : w ≠ w') :
    casselmanProjector n K w ∘ₗ casselmanProjector n K w' = 0 := by
  apply (casselmanBasis n K).ext
  intro u
  rw [LinearMap.comp_apply, casselmanProjector_apply w', map_smul,
    casselmanProjector_casselmanBasis_of_ne hne, smul_zero, LinearMap.zero_apply]

variable (n K) in
/-- **Spectral resolution of the identity on $V^I$**: the rank-one Casselman projectors sum to the
identity operator $\sum_{w \in S_n} P_w = \mathrm{id}_{V^I}$. -/
theorem sum_casselmanProjector_eq_id :
    (∑ w : Equiv.Perm (Fin n), casselmanProjector n K w) = LinearMap.id := by
  apply (casselmanBasis n K).ext
  intro w'
  rw [LinearMap.sum_apply, Finset.sum_eq_single w']
  · rw [casselmanProjector_casselmanBasis_self, LinearMap.id_apply]
  · intro w _ hne
    exact casselmanProjector_casselmanBasis_of_ne hne
  · intro hnotmem
    exact absurd (mem_univ w') hnotmem

/-- Every vector $f \in V^I$ expands as $\sum_{w \in S_n} (T_w f)(1) \cdot f_w$. -/
theorem eq_sum_intertwiningEvalLinear_smul (f : IwahoriSpace n K) :
    f = ∑ w : Equiv.Perm (Fin n), intertwiningEvalLinear n K w f • casselmanBasis n K w := by
  have hid := LinearMap.congr_fun (sum_casselmanProjector_eq_id n K) f
  simpa [LinearMap.sum_apply, casselmanProjector_apply] using hid.symm

variable (n K) in
/-- The dimension of the Iwahori-fixed space `IwahoriSpace n K` is $n!$. -/
theorem finrank_iwahoriSpace :
    Module.finrank K (IwahoriSpace n K) = Nat.factorial n := by
  rw [Module.finrank_eq_card_basis (casselmanBasis n K), Fintype.card_perm, Fintype.card_fin]

/-- Casselman's spherical vector $\phi_0 = \sum_{w \in S_n} c_w(\alpha) \, f_w \in V^I$, normalized
so that its identity-cell coordinate $(T_1 \phi_0)(1) = c_1(\alpha) = 1$. -/
noncomputable def sphericalVector (qInv : K) (α : Fin n → Kˣ) :
    IwahoriSpace n K :=
  ∑ w : Equiv.Perm (Fin n), gkCFunction qInv α w • casselmanBasis n K w

theorem sphericalVector_def (qInv : K) (α : Fin n → Kˣ) :
    sphericalVector qInv α =
      ∑ w : Equiv.Perm (Fin n), gkCFunction qInv α w • casselmanBasis n K w :=
  rfl

/-- Evaluating the $w$-th intertwining functional on `sphericalVector qInv α` extracts the
Gindikin–Karpelevich eigenvalue `gkCFunction qInv α w`. -/
@[scoped simp]
theorem intertwiningEvalLinear_sphericalVector (qInv : K)
    (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    intertwiningEvalLinear n K w (sphericalVector qInv α) = gkCFunction qInv α w := by
  rw [sphericalVector_def, map_sum, Finset.sum_eq_single w]
  · simp
  · intro w' _ hne
    have hne' : w ≠ w' := hne.symm
    simp [hne']
  · intro hnotmem
    exact absurd (mem_univ w) hnotmem

/-- Applying the rank-one projector $P_w$ to `sphericalVector qInv α` isolates its $w$-th
Casselman component $c_w(\alpha) \cdot f_w$. -/
@[scoped simp]
theorem casselmanProjector_sphericalVector (qInv : K)
    (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    casselmanProjector n K w (sphericalVector qInv α) =
      gkCFunction qInv α w • casselmanBasis n K w := by
  rw [casselmanProjector_apply, intertwiningEvalLinear_sphericalVector]

/-- The spherical vector is nonzero in `IwahoriSpace n K` because its $1$-coordinate is $1$. -/
theorem sphericalVector_ne_zero (qInv : K) (α : Fin n → Kˣ) :
    sphericalVector qInv α ≠ 0 := by
  intro hzero
  have h1 := intertwiningEvalLinear_sphericalVector qInv α 1
  rw [hzero, map_zero, gkCFunction_one] at h1
  exact zero_ne_one h1

end Field

end CasselmanBasis

/-! ## Section 4: Borel Half-Modulus, Root Cancellation, and Weyl-Denominator Alternant Sum -/

section WhittakerAndAlternant

section BorelModulus

variable {K : Type*} [CommRing K]

/-- Half-modulus character $\delta_B^{1/2}(a_\lambda) = \prod_{i=0}^{n-1}
(q^{1/2})^{-(n - 1 - 2i)\lambda_i}$ at a torus coweight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$
with fixed choice $q^{1/2} = \mathrm{qSqrt} \in K^\times$. -/
def torusHalfModulus {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ) : K :=
  ∏ i : Fin n, ((qSqrt ^ (-((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i) : Kˣ) : K)

theorem torusHalfModulus_def {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ) :
    torusHalfModulus qSqrt lam =
      ∏ i : Fin n, ((qSqrt ^ (-((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i) : Kˣ) : K) :=
  rfl

/-- At the zero coweight $\lambda = 0$, the Borel half-modulus equals $1$. -/
@[scoped simp]
theorem torusHalfModulus_zero {n : ℕ} (qSqrt : Kˣ) :
    torusHalfModulus qSqrt (0 : Fin n → ℤ) = 1 := by
  simp [torusHalfModulus]

/-- Multiplicativity $\delta_B^{1/2}(a_{\lambda + \mu}) = \delta_B^{1/2}(a_\lambda)\,
\delta_B^{1/2}(a_\mu)$ in the coweight lattice. -/
theorem torusHalfModulus_add {n : ℕ} (qSqrt : Kˣ) (lam mu : Fin n → ℤ) :
    torusHalfModulus qSqrt (lam + mu) =
      torusHalfModulus qSqrt lam * torusHalfModulus qSqrt mu := by
  rw [torusHalfModulus_def, torusHalfModulus_def, torusHalfModulus_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, mul_add, zpow_add, Units.val_mul]

/-- Over any nontrivial commutative ring, `torusHalfModulus qSqrt lam` is nonzero. -/
theorem torusHalfModulus_ne_zero [Nontrivial K] {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ) :
    torusHalfModulus qSqrt lam ≠ 0 := by
  rw [torusHalfModulus_def, ← Units.coe_prod]
  exact Units.ne_zero _

private theorem sum_borelWeight_eq_zero (n : ℕ) :
    (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))) = 0 := by
  let S : ℤ := ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))
  have hrev : S = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.revPerm i : ℕ) : ℤ)) :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin n => (n : ℤ) - 1 - 2 * (i : ℤ))).symm
  have hneg : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.revPerm i : ℕ) : ℤ))) = -S := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < n := i.isLt
    have hval : ((Fin.revPerm i : Fin n) : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
    rw [hval]
    omega
  have hdouble : S = -S := hrev.trans hneg
  omega

private theorem prod_zpow_const {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (g : G) (e : ι → ℤ) : (∏ i ∈ s, g ^ e i) = g ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- **Central-shift invariance of $\delta_B^{1/2}$**: shifting every coweight coordinate by a
uniform integer $m \in \mathbb{Z}$ (multiplying $a_\lambda$ by a central scalar matrix) leaves
`torusHalfModulus` unchanged because $\sum_{i=0}^{n-1} (n - 1 - 2i) = 0$. -/
theorem torusHalfModulus_const_shift {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ) (m : ℤ) :
    torusHalfModulus qSqrt (fun i => lam i + m) = torusHalfModulus qSqrt lam := by
  change torusHalfModulus qSqrt (lam + fun _ => m) = torusHalfModulus qSqrt lam
  rw [torusHalfModulus_add]
  have hconst : torusHalfModulus qSqrt (fun _ : Fin n => m) = 1 := by
    rw [torusHalfModulus_def, ← Units.coe_prod, prod_zpow_const]
    have hsum : (∑ i : Fin n, -((n : ℤ) - 1 - 2 * (i : ℤ)) * m) = 0 := by
      have hfactor : (∑ i : Fin n, -((n : ℤ) - 1 - 2 * (i : ℤ)) * m) =
          -(∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))) * m := by
        rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [hfactor, sum_borelWeight_eq_zero, neg_zero, zero_mul]
    rw [hsum, zpow_zero, Units.val_one]
  rw [hconst, mul_one]

end BorelModulus

section Field

variable {K : Type*} [Field K]

/-- Unnormalized identity-value product
$\prod_{0 \le i < j < n} (1 - q^{-1} \alpha_i \alpha_j^{-1})$
in Casselman–Shalika's spherical Whittaker formula. -/
def sphericalGKNumerProd {n : ℕ} (qInv : K) (α : Fin n → Kˣ) : K :=
  ∏ p ∈ posRootSet n, gkNumerFactor qInv (α p.1) (α p.2)

theorem sphericalGKNumerProd_def {n : ℕ} (qInv : K) (α : Fin n → Kˣ) :
    sphericalGKNumerProd qInv α = ∏ p ∈ posRootSet n, gkNumerFactor qInv (α p.1) (α p.2) :=
  rfl

/-- Whittaker functional intertwining cocycle ratio over inverted positive roots of $v \in S_n$,
$\prod_{(i, j) \in \mathrm{Inv}(v)} (1 - q^{-1} \alpha_j \alpha_i^{-1}) /
(1 - q^{-1} \alpha_i \alpha_j^{-1})$. -/
def whittakerIntertwiningRatio {n : ℕ} (qInv : K) (α : Fin n → Kˣ) (v : Equiv.Perm (Fin n)) : K :=
  ∏ p ∈ weylInversionSet v,
    (gkNumerFactor qInv (α p.2) (α p.1) / gkNumerFactor qInv (α p.1) (α p.2))

theorem whittakerIntertwiningRatio_def {n : ℕ} (qInv : K) (α : Fin n → Kˣ)
    (v : Equiv.Perm (Fin n)) :
    whittakerIntertwiningRatio qInv α v =
      ∏ p ∈ weylInversionSet v,
        (gkNumerFactor qInv (α p.2) (α p.1) / gkNumerFactor qInv (α p.1) (α p.2)) :=
  rfl

@[scoped simp]
theorem whittakerIntertwiningRatio_one {n : ℕ} (qInv : K) (α : Fin n → Kˣ) :
    whittakerIntertwiningRatio qInv α (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [whittakerIntertwiningRatio]

/-- Partition decomposition of `sphericalGKNumerProd qInv (weylAct v α)` into preserved roots and
reversed inverted roots of $v \in S_n$. -/
theorem sphericalGKNumerProd_weylAct {n : ℕ} (qInv : K) (α : Fin n → Kˣ)
    (v : Equiv.Perm (Fin n)) :
    sphericalGKNumerProd qInv (weylAct v α) =
      (∏ p ∈ weylPreservedSet v, gkNumerFactor qInv (α p.1) (α p.2)) *
        (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.2) (α p.1)) := by
  rw [sphericalGKNumerProd_def]
  exact prod_posRootSet_comp_symm v (fun x y => gkNumerFactor qInv (α x) (α y))

/-- **Division-free All-Rank Root-Partition Cancellation**: for every $v \in S_n$ and every Satake
tuple $\alpha : \mathrm{Fin}\,n \to K^\times$ (zero nonvanishing hypotheses), the preserved-root
factors cancel identically between `sphericalGKNumerProd qInv (weylAct v α)` and
`sphericalGKNumerProd qInv α`. -/
theorem sphericalGKNumerProd_weylAct_mul_eq {n : ℕ} (qInv : K) (α : Fin n → Kˣ)
    (v : Equiv.Perm (Fin n)) :
    sphericalGKNumerProd qInv (weylAct v α) *
        (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) =
      sphericalGKNumerProd qInv α *
        (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.2) (α p.1)) := by
  have hunion := weylPreservedSet_union_weylInversionSet v
  have hdisj := disjoint_weylPreservedSet_weylInversionSet v
  have hbase : sphericalGKNumerProd qInv α =
      (∏ p ∈ weylPreservedSet v, gkNumerFactor qInv (α p.1) (α p.2)) *
        (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) := by
    rw [sphericalGKNumerProd_def, ← hunion, Finset.prod_union hdisj]
  rw [sphericalGKNumerProd_weylAct, hbase]
  ring

/-- **Quotient form of All-Rank Root-Partition Cancellation**: whenever every inverted root factor
of $v \in S_n$ is nonzero, `sphericalGKNumerProd qInv (weylAct v α)` transforms by
`whittakerIntertwiningRatio qInv α v`. -/
theorem sphericalGKNumerProd_weylAct_eq_mul_ratio {n : ℕ} (qInv : K) (α : Fin n → Kˣ)
    (v : Equiv.Perm (Fin n))
    (hinv : ∀ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2) ≠ 0) :
    sphericalGKNumerProd qInv (weylAct v α) =
      whittakerIntertwiningRatio qInv α v * sphericalGKNumerProd qInv α := by
  have hprod_ne : (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hinv
  rw [whittakerIntertwiningRatio_def, Finset.prod_div_distrib, div_mul_eq_mul_div,
    eq_div_iff hprod_ne, mul_comm (∏ p ∈ weylInversionSet v, _)]
  exact sphericalGKNumerProd_weylAct_mul_eq qInv α v

/-- Single-$w$ rational summand $\frac{\prod_i \alpha_{w(i)}^{\lambda_i}}
{\prod_{i < j} (1 - \alpha_{w(j)} \alpha_{w(i)}^{-1})}$ in the Casselman–Shalika expansion. -/
def casselmanWeylTerm {n : ℕ} (α : Fin n → Kˣ) (lam : Fin n → ℤ) (w : Equiv.Perm (Fin n)) : K :=
  (∏ i : Fin n, ((α (w i) ^ lam i : Kˣ) : K)) /
    (∏ p ∈ posRootSet n, weylDenomFactor (α (w p.2)) (α (w p.1)))

theorem casselmanWeylTerm_def {n : ℕ} (α : Fin n → Kˣ) (lam : Fin n → ℤ)
    (w : Equiv.Perm (Fin n)) :
    casselmanWeylTerm α lam w =
      (∏ i : Fin n, ((α (w i) ^ lam i : Kˣ) : K)) /
        (∏ p ∈ posRootSet n, weylDenomFactor (α (w p.2)) (α (w p.1))) :=
  rfl

/-- Weyl-symmetrized Casselman–Shalika rational sum
$\sum_{w \in S_n} \mathrm{casselmanWeylTerm}\,\alpha\,\lambda\,w$. -/
def casselmanWeylSum {n : ℕ} (α : Fin n → Kˣ) (lam : Fin n → ℤ) : K :=
  ∑ w : Equiv.Perm (Fin n), casselmanWeylTerm α lam w

theorem casselmanWeylSum_def {n : ℕ} (α : Fin n → Kˣ) (lam : Fin n → ℤ) :
    casselmanWeylSum α lam = ∑ w : Equiv.Perm (Fin n), casselmanWeylTerm α lam w :=
  rfl

/-- `casselmanWeylSum` is unconditionally invariant under the Weyl action $u \in S_n$ by
reindexing the permutation sum along left multiplication by $u^{-1}$. -/
theorem casselmanWeylSum_weylAct {n : ℕ} (u : Equiv.Perm (Fin n)) (α : Fin n → Kˣ)
    (lam : Fin n → ℤ) : casselmanWeylSum (weylAct u α) lam = casselmanWeylSum α lam := by
  rw [casselmanWeylSum_def, casselmanWeylSum_def]
  have hterm : ∀ w : Equiv.Perm (Fin n),
      casselmanWeylTerm (weylAct u α) lam w = casselmanWeylTerm α lam (u.symm * w) := by
    intro w
    simp [casselmanWeylTerm_def, weylAct_apply, Equiv.Perm.mul_apply]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft u.symm) (fun w => casselmanWeylTerm α lam w)

/-- **Staircase-Vandermonde Factorization**: for every $w \in S_n$ and every Satake $n$-tuple
$\alpha : \mathrm{Fin}\,n \to K^\times$, multiplying the staircase monomial
$\prod_i \alpha_{w(i)}^{n - 1 - i}$ by the root-denominator product
$\prod_{i < j} (1 - \alpha_{w(j)} \alpha_{w(i)}^{-1})$ gives $\mathrm{sgn}(w)\,\Delta_n(\alpha)$. -/
theorem prod_glRho_mul_prod_weylDenomFactor {n : ℕ} (α : Fin n → Kˣ)
    (w : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ((α (w i) ^ TauCeti.glRho n i : Kˣ) : K)) *
        (∏ p ∈ posRootSet n, weylDenomFactor (α (w p.2)) (α (w p.1))) =
      Equiv.Perm.sign w • TauCeti.glWeylDenom n α := by
  rw [prod_posRootSet n (fun i j => weylDenomFactor (α (w j)) (α (w i))),
    ← Finset.prod_mul_distrib]
  have hrow : ∀ i : Fin n,
      ((α (w i) ^ TauCeti.glRho n i : Kˣ) : K) *
          (∏ j ∈ Ioi i, weylDenomFactor (α (w j)) (α (w i))) =
        ∏ j ∈ Ioi i, ((α (w i) : K) - (α (w j) : K)) := by
    intro i
    have hcard : (Ioi i).card = n - 1 - (i : ℕ) := by
      have hmap : (Ioi i).map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico ((i : ℕ) + 1) n := by
        ext m
        simp only [Finset.mem_map, Finset.mem_Ioi, Function.Embedding.coeFn_mk, Finset.mem_Ico]
        refine ⟨fun ⟨j, hj, hjm⟩ => ?_, fun hm => ⟨⟨m, hm.2⟩, Fin.lt_def.mpr hm.1, rfl⟩⟩
        have hj_lt : (i : ℕ) < (j : ℕ) := hj
        have hj_n : (j : ℕ) < n := j.isLt
        omega
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map, Nat.card_Ico] at hc
      have hi : (i : ℕ) < n := i.isLt
      omega
    rw [TauCeti.glRho_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, ← hcard,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact unit_mul_weylDenomFactor (α (w j)) (α (w i))
  simp_rw [hrow]
  rw [← TauCeti.glWeylDenom_eq_prod_sub n (fun i => α (w i))]
  rw [TauCeti.glWeylDenom_def, TauCeti.glWeylDenom_def]
  have hsub : TauCeti.glAlternantMatrix n (TauCeti.glRho n) (fun i => α (w i)) =
      (TauCeti.glAlternantMatrix n (TauCeti.glRho n) α).submatrix id w := by
    ext i j
    rfl
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix,
    Matrix.det_permute w (TauCeti.glAlternantMatrix n (TauCeti.glRho n) α).transpose,
    Matrix.det_transpose, Units.smul_def, zsmul_eq_mul]

/-- On a regular Satake $n$-tuple, every per-$w$ root-denominator product is nonzero. -/
theorem prod_weylDenomFactor_ne_zero_of_isRegularSatake {n : ℕ} {α : Fin n → Kˣ}
    (hreg : IsRegularSatake α) (w : Equiv.Perm (Fin n)) :
    (∏ p ∈ posRootSet n, weylDenomFactor (α (w p.2)) (α (w p.1))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  rw [mem_posRootSet] at hp
  exact (weylDenomFactor_ne_zero_iff (α (w p.2)) (α (w p.1))).mpr fun heq =>
    hp.ne (w.injective (hreg heq)).symm

/-- Multiplying a single regular summand `casselmanWeylTerm α lam w` by `glWeylDenom n α` clears
its root denominator into the signed Leibniz determinant term for `glWeylNum n lam α`. -/
theorem casselmanWeylTerm_mul_glWeylDenom {n : ℕ} {α : Fin n → Kˣ} (hreg : IsRegularSatake α)
    (lam : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    casselmanWeylTerm α lam w * TauCeti.glWeylDenom n α =
      Equiv.Perm.sign w •
        ∏ i : Fin n, ((α (w i) ^ (lam i + TauCeti.glRho n i) : Kˣ) : K) := by
  have hden_ne := prod_weylDenomFactor_ne_zero_of_isRegularSatake hreg w
  have hvand := prod_glRho_mul_prod_weylDenomFactor α w
  have hsign_inv : TauCeti.glWeylDenom n α =
      Equiv.Perm.sign w •
        ((∏ i : Fin n, ((α (w i) ^ TauCeti.glRho n i : Kˣ) : K)) *
          (∏ p ∈ posRootSet n, weylDenomFactor (α (w p.2)) (α (w p.1)))) := by
    rw [hvand, smul_smul, Int.units_mul_self, one_smul]
  rw [casselmanWeylTerm_def, hsign_inv, mul_smul_comm, div_mul_eq_mul_div,
    ← mul_assoc, mul_div_cancel_right₀ _ hden_ne, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_add, Units.val_mul]

/-- **All-Rank Weyl-Denominator Alternant Identity (cleared form)**: for every regular Satake
tuple $\alpha : \mathrm{Fin}\,n \to K^\times$ and tuple $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$,
multiplying `casselmanWeylSum α lam` by the Weyl denominator `TauCeti.glWeylDenom n α` yields the
Weyl alternant numerator `TauCeti.glWeylNum n lam α`. -/
theorem casselmanWeylSum_mul_glWeylDenom {n : ℕ} {α : Fin n → Kˣ} (hreg : IsRegularSatake α)
    (lam : Fin n → ℤ) :
    casselmanWeylSum α lam * TauCeti.glWeylDenom n α = TauCeti.glWeylNum n lam α := by
  rw [casselmanWeylSum_def, Finset.sum_mul, TauCeti.glWeylNum_def, ← Matrix.det_transpose,
    Matrix.det_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [casselmanWeylTerm_mul_glWeylDenom hreg lam w]
  rfl

/-- **All-Rank Weyl-Denominator Alternant Identity (quotient form)**: for every regular Satake
$n$-tuple $\alpha$ and every $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$, `casselmanWeylSum α lam`
equals the alternant ratio `TauCeti.glWeylNum n lam α / TauCeti.glWeylDenom n α`. -/
theorem casselmanWeylSum_eq_div {n : ℕ} {α : Fin n → Kˣ} (hreg : IsRegularSatake α)
    (lam : Fin n → ℤ) :
    casselmanWeylSum α lam = TauCeti.glWeylNum n lam α / TauCeti.glWeylDenom n α :=
  eq_div_of_mul_eq ((TauCeti.glWeylDenom_ne_zero_iff n α).mpr hreg)
    (casselmanWeylSum_mul_glWeylDenom hreg lam)

/-- Whittaker functional value on the $v$-th Casselman basis vector $R(a_\lambda) f_v$ for dominant
coweight $\lambda$, combining $\delta_B^{1/2}(a_\lambda)$, the preserved-root intertwining factors,
and the shifted torus character $(v \cdot \alpha)(a_\lambda)$. -/
def casselmanBasisWhittakerVal {n : ℕ} (qSqrt : Kˣ) (α : Fin n → Kˣ) (lam : Fin n → ℤ)
    (v : Equiv.Perm (Fin n)) : K :=
  torusHalfModulus qSqrt lam *
    (∏ p ∈ weylPreservedSet v,
      (gkNumerFactor ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) (α p.1) (α p.2) /
        weylDenomFactor (α p.2) (α p.1))) *
    (∏ i : Fin n, ((weylAct v α i ^ lam i : Kˣ) : K))

/-- Linear Whittaker functional $f \mapsto \mathcal{W}_\alpha(R(a_\lambda) f)$ on Casselman's
Iwahori-fixed space `IwahoriSpace n K`, constructed via `(casselmanBasis n K).constr K`. -/
noncomputable def casselmanWhittakerLinear {n : ℕ} (qSqrt : Kˣ) (α : Fin n → Kˣ)
    (lam : Fin n → ℤ) : IwahoriSpace n K →ₗ[K] K :=
  (casselmanBasis n K).constr K (casselmanBasisWhittakerVal qSqrt α lam)

@[scoped simp]
theorem casselmanWhittakerLinear_casselmanBasis {n : ℕ} (qSqrt : Kˣ) (α : Fin n → Kˣ)
    (lam : Fin n → ℤ) (v : Equiv.Perm (Fin n)) :
    casselmanWhittakerLinear qSqrt α lam (casselmanBasis n K v) =
      casselmanBasisWhittakerVal qSqrt α lam v := by
  simp [casselmanWhittakerLinear]

/-- Open Bruhat cell evaluation: on the longest-element Casselman basis vector $f_{w_0}$, all
preserved-root factors disappear and `casselmanWhittakerLinear` reduces to
$\delta_B^{1/2}(a_\lambda) \prod_i (w_0 \cdot \alpha)_i^{\lambda_i}$. -/
theorem casselmanWhittakerLinear_longestPerm {n : ℕ} (qSqrt : Kˣ) (α : Fin n → Kˣ)
    (lam : Fin n → ℤ) :
    casselmanWhittakerLinear qSqrt α lam (casselmanBasis n K (longestPerm n)) =
      torusHalfModulus qSqrt lam *
        ∏ i : Fin n, ((weylAct (longestPerm n) α i ^ lam i : Kˣ) : K) := by
  rw [casselmanWhittakerLinear_casselmanBasis, casselmanBasisWhittakerVal,
    weylPreservedSet_longestPerm, Finset.prod_empty, mul_one]

/-- **Spherical Whittaker Expansion Assembly**: evaluating `casselmanWhittakerLinear` on
`sphericalVector qInv α` (with $q^{-1} = \mathrm{qSqrt}^{-2}$) recombines the inverted-root
Gindikin–Karpelevich eigenvalues $c_v(\alpha)$ with the preserved-root Whittaker factors across
all $v \in S_n$ into
`torusHalfModulus qSqrt lam * sphericalGKNumerProd qInv α * casselmanWeylSum α lam`. -/
theorem casselmanWhittakerLinear_sphericalVector {n : ℕ} (qSqrt : Kˣ) (α : Fin n → Kˣ)
    (lam : Fin n → ℤ) :
    casselmanWhittakerLinear qSqrt α lam
        (sphericalVector ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α) =
      torusHalfModulus qSqrt lam *
        sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
        casselmanWeylSum α lam := by
  set qInv : K := ((qSqrt ^ (-2 : ℤ) : Kˣ) : K)
  have hunion : ∀ v : Equiv.Perm (Fin n),
      weylPreservedSet v ∪ weylInversionSet v = posRootSet n :=
    weylPreservedSet_union_weylInversionSet
  have hdisj : ∀ v : Equiv.Perm (Fin n),
      Disjoint (weylPreservedSet v) (weylInversionSet v) :=
    disjoint_weylPreservedSet_weylInversionSet
  rw [sphericalVector_def, map_sum]
  have hterm : ∀ v : Equiv.Perm (Fin n),
      casselmanWhittakerLinear qSqrt α lam (gkCFunction qInv α v • casselmanBasis n K v) =
        torusHalfModulus qSqrt lam * sphericalGKNumerProd qInv α *
          casselmanWeylTerm α lam v.symm := by
    intro v
    rw [map_smul, casselmanWhittakerLinear_casselmanBasis, smul_eq_mul,
      casselmanBasisWhittakerVal, gkCFunction_def]
    have hgk : (∏ p ∈ weylInversionSet v, gkRootFactor qInv (α p.1) (α p.2)) =
        (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
          (∏ p ∈ weylInversionSet v, weylDenomFactor (α p.1) (α p.2)) := by
      simp_rw [gkRootFactor_def]
      rw [Finset.prod_div_distrib]
    have hpres : (∏ p ∈ weylPreservedSet v,
          (gkNumerFactor qInv (α p.1) (α p.2) / weylDenomFactor (α p.2) (α p.1))) =
        (∏ p ∈ weylPreservedSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
          (∏ p ∈ weylPreservedSet v, weylDenomFactor (α p.2) (α p.1)) := by
      rw [Finset.prod_div_distrib]
    have hnum_comb :
        (∏ p ∈ weylPreservedSet v, gkNumerFactor qInv (α p.1) (α p.2)) *
          (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) =
        sphericalGKNumerProd qInv α := by
      rw [sphericalGKNumerProd_def, ← hunion v, Finset.prod_union (hdisj v)]
    have hden_comb :
        (∏ p ∈ weylPreservedSet v, weylDenomFactor (α p.2) (α p.1)) *
          (∏ p ∈ weylInversionSet v, weylDenomFactor (α p.1) (α p.2)) =
        ∏ p ∈ posRootSet n, weylDenomFactor (α (v.symm p.2)) (α (v.symm p.1)) := by
      exact (prod_posRootSet_comp_symm v
        (fun x y => weylDenomFactor (α y) (α x))).symm
    rw [hgk, hpres]
    have hdiv_comb :
        ((∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
          (∏ p ∈ weylInversionSet v, weylDenomFactor (α p.1) (α p.2))) *
        ((∏ p ∈ weylPreservedSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
          (∏ p ∈ weylPreservedSet v, weylDenomFactor (α p.2) (α p.1))) =
        sphericalGKNumerProd qInv α /
          (∏ p ∈ posRootSet n, weylDenomFactor (α (v.symm p.2)) (α (v.symm p.1))) := by
      rw [mul_comm, div_mul_div_comm, hnum_comb, hden_comb]
    calc
      ((∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
          (∏ p ∈ weylInversionSet v, weylDenomFactor (α p.1) (α p.2))) *
        (torusHalfModulus qSqrt lam *
          ((∏ p ∈ weylPreservedSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
            (∏ p ∈ weylPreservedSet v, weylDenomFactor (α p.2) (α p.1))) *
          (∏ i : Fin n, ((weylAct v α i ^ lam i : Kˣ) : K)))
        = torusHalfModulus qSqrt lam *
            (((∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
                (∏ p ∈ weylInversionSet v, weylDenomFactor (α p.1) (α p.2))) *
              ((∏ p ∈ weylPreservedSet v, gkNumerFactor qInv (α p.1) (α p.2)) /
                (∏ p ∈ weylPreservedSet v, weylDenomFactor (α p.2) (α p.1)))) *
            (∏ i : Fin n, ((weylAct v α i ^ lam i : Kˣ) : K)) := by ring
      _ = torusHalfModulus qSqrt lam *
            (sphericalGKNumerProd qInv α /
              (∏ p ∈ posRootSet n, weylDenomFactor (α (v.symm p.2)) (α (v.symm p.1)))) *
            (∏ i : Fin n, ((α (v.symm i) ^ lam i : Kˣ) : K)) := by
            rw [hdiv_comb]
            rfl
      _ = torusHalfModulus qSqrt lam * sphericalGKNumerProd qInv α *
            casselmanWeylTerm α lam v.symm := by
            rw [casselmanWeylTerm_def]
            ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, casselmanWeylSum_def]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun w => casselmanWeylTerm α lam w)

/-- On regular Satake $n$-tuples, `casselmanWhittakerLinear` on `sphericalVector` evaluates
directly to $\delta_B^{1/2}(a_\lambda) \, \prod_{i<j}(1 - q^{-1}\alpha_i\alpha_j^{-1}) \,
(\mathrm{glWeylNum}\,n\,\lambda\,\alpha / \mathrm{glWeylDenom}\,n\,\alpha)$. -/
theorem casselmanWhittakerLinear_sphericalVector_eq_div {n : ℕ} (qSqrt : Kˣ) {α : Fin n → Kˣ}
    (hreg : IsRegularSatake α) (lam : Fin n → ℤ) :
    casselmanWhittakerLinear qSqrt α lam
        (sphericalVector ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α) =
      torusHalfModulus qSqrt lam *
        sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
        (TauCeti.glWeylNum n lam α / TauCeti.glWeylDenom n α) := by
  rw [casselmanWhittakerLinear_sphericalVector, casselmanWeylSum_eq_div hreg]

end Field

end WhittakerAndAlternant

end RepresentationTheory.PadicGroups
