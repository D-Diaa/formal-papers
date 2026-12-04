module

public import PaperLib.AlgebraicGeometry.Singularity.SchemeStratification.Frontier
public import PaperLib.AlgebraicGeometry.Singularity.SchemeStratification.Graded
public import PaperLib.AlgebraicGeometry.Singularity.SchemeStratification.NodalCurve

/-!
# Kashiwara's Local Euler Obstruction and Microlocal Index Operators

This module develops Kashiwara's codimension-inductive and poset-relative local Euler obstructions
on stratified spaces and schemes, upper-unitriangular linear invertibility of the local Euler
obstruction incidence operator over every commutative ring, Kashiwara's solution-complex and
perverse-sheaf index operators, constructible multiplicity uniqueness, normal-slice reciprocity on
pointed graded stratum posets (both additive and vanishing-cycle Brasselet--Lê--Seade formulations),
explicit evaluations on the singular nodal plane curve scheme
$\mathrm{Spec}(K[X_0, X_1] \mathbin{/} \langle X_0 X_1 \rangle)$, and `[Nontrivial R]` witnesses.

## Main declarations

* `AlgebraicGeometry.codimEulerObstruction`, `AlgebraicGeometry.stratumEulerObstruction`,
  `AlgebraicGeometry.eulerObstructionFun`, `AlgebraicGeometry.reducibleEulerObstruction`:
  codimension-inductive, poset-relative, constructible, and reducible local Euler obstructions.
* `AlgebraicGeometry.eulerObstructionLinearMap`, `AlgebraicGeometry.eulerObstructionInvFun`,
  `AlgebraicGeometry.eulerObstructionLinearEquiv`: upper-unitriangular local Euler obstruction
  incidence operator, explicit codimension-recursive inverse, and bundled $R$-linear automorphism
  over `CommRing R`.
* `AlgebraicGeometry.kashiwaraSolutionIndex`, `AlgebraicGeometry.kashiwaraPerverseIndex`,
  `AlgebraicGeometry.kashiwaraPerverseIndexLinearEquiv`,
  `AlgebraicGeometry.existsUnique_kashiwaraPerverseIndex_eq`: Kashiwara index operators, bundled
  $R$-linear automorphism, and constructible multiplicity existence and uniqueness.
* `AlgebraicGeometry.normalSlice_reciprocity_of_le_min`,
  `AlgebraicGeometry.normalSliceCharMult`,
  `AlgebraicGeometry.kashiwaraSolutionIndex_eq_iff_stratumEulerObstruction_eq`: additive and
  vanishing-cycle Brasselet--Lê--Seade normal-slice reciprocity formulas.
* `AlgebraicGeometry.eulerObstructionFun_nodalPlaneCurveOrigin`,
  `AlgebraicGeometry.eulerObstructionFun_of_mem_regularLocus_nodalPlaneCurveScheme`,
  `AlgebraicGeometry.reducibleEulerObstruction_nodalBranch_origin`,
  `AlgebraicGeometry.reducibleEulerObstruction_nodalBranch_regular`,
  `AlgebraicGeometry.exists_nontrivial_eulerObstruction_witnesses`: nodal curve evaluations
  ($2$ at the node and $1$ along each smooth branch) and `[Nontrivial R]` positive and negative
  witnesses.
-/

@[expose] public section

section EulerObstruction

open TopologicalSpace PaperLib.TopologicalSpace Order Function Set

universe u

namespace AlgebraicGeometry

/-- Kashiwara's codimension-inductive local Euler obstruction $\mathrm{Eu}_Y(a) \in R$ on a finite
stratum set $A$ with dimensions $d : A \to \mathbb{N}$, ambient dimension $D \in \mathbb{N}$, and
link Euler matrix $c : A \to A \to R$. -/
noncomputable def codimEulerObstruction {A R : Type*} [Fintype A] [Semiring R]
    (d : A → ℕ) (D : ℕ) (c : A → A → R) (a : A) : R :=
  if D < d a then 0
  else if d a = D then 1
  else ∑ b : A, if hb : d a < d b ∧ d b ≤ D then
      have : D - d b < D - d a := by omega
      codimEulerObstruction d D c b * c a b
    else 0
termination_by D - d a

/-- Definitional unfolding of `codimEulerObstruction d D c a`. -/
theorem codimEulerObstruction_def {A R : Type*} [Fintype A] [Semiring R]
    (d : A → ℕ) (D : ℕ) (c : A → A → R) (a : A) :
    codimEulerObstruction d D c a = if D < d a then 0 else if d a = D then 1 else
      ∑ b : A, if d a < d b ∧ d b ≤ D then codimEulerObstruction d D c b * c a b else 0 := by
  rw [codimEulerObstruction]; split_ifs
  · rfl
  · rfl
  · refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> rfl

/-- Above the ambient dimension ($D < d(a)$), `codimEulerObstruction d D c a` vanishes. -/
@[simp, grind =]
theorem codimEulerObstruction_of_lt_dim {A R : Type*} [Fintype A] [Semiring R]
    (d : A → ℕ) (D : ℕ) (c : A → A → R) {a : A} (ha : D < d a) :
    codimEulerObstruction d D c a = 0 := by rw [codimEulerObstruction_def]; simp [ha]

/-- On a top-dimensional stratum ($d(a) = D$), `codimEulerObstruction d D c a` equals $1$. -/
@[simp, grind =]
theorem codimEulerObstruction_of_dim_eq {A R : Type*} [Fintype A] [Semiring R]
    (d : A → ℕ) (D : ℕ) (c : A → A → R) {a : A} (ha : d a = D) :
    codimEulerObstruction d D c a = 1 := by rw [codimEulerObstruction_def]; simp [ha]

/-- When $d(a) < D$, `codimEulerObstruction d D c a` expands as the sum over $b \in A$ with
$d(a) < d(b) \le D$. -/
theorem codimEulerObstruction_of_dim_lt {A R : Type*} [Fintype A] [Semiring R]
    (d : A → ℕ) (D : ℕ) (c : A → A → R) {a : A} (ha : d a < D) :
    codimEulerObstruction d D c a =
      ∑ b : A, if d a < d b ∧ d b ≤ D then codimEulerObstruction d D c b * c a b else 0 := by
  rw [codimEulerObstruction_def]; simp [show ¬ D < d a by omega, show d a ≠ D by omega]

/-- Poset-relative local Euler obstruction $\mathrm{Eu}_{\overline{S_b}}(a) \in R$: $0$ if
$a \not\le b$, $1$ if $a = b$, and $\sum_{a < g \le b,\; d(a) < d(g) \le d(b)}
\mathrm{Eu}_{\overline{S_b}}(g) \cdot c(a, g)$ for $a < b$. -/
noncomputable def stratumEulerObstruction {A R : Type*} [Fintype A] [PartialOrder A] [Semiring R]
    (d : A → ℕ) (c : A → A → R) (b a : A) : R :=
  @ite R (a ≤ b) (Classical.propDecidable _)
    (@ite R (a = b) (Classical.propDecidable _) 1
      (∑ g : A, @dite R (a < g ∧ g ≤ b ∧ d a < d g ∧ d g ≤ d b) (Classical.propDecidable _)
        (fun hg ↦ have : d b - d g < d b - d a :=
            Nat.sub_lt_sub_left (lt_of_lt_of_le hg.2.2.1 hg.2.2.2) hg.2.2.1
          stratumEulerObstruction d c b g * c a g)
        (Function.const _ 0))) 0
termination_by d b - d a

/-- Definitional unfolding of `stratumEulerObstruction d c b a`. -/
theorem stratumEulerObstruction_def {A R : Type*} [Fintype A] [PartialOrder A] [Semiring R]
    (d : A → ℕ) (c : A → A → R) (b a : A) :
    stratumEulerObstruction d c b a =
      @ite R (a ≤ b) (Classical.propDecidable _)
        (@ite R (a = b) (Classical.propDecidable _) 1
          (∑ g : A, @ite R (a < g ∧ g ≤ b ∧ d a < d g ∧ d g ≤ d b) (Classical.propDecidable _)
            (stratumEulerObstruction d c b g * c a g) 0)) 0 := by
  classical rw [stratumEulerObstruction]; split_ifs
  · rfl
  · refine Finset.sum_congr rfl fun g _ ↦ ?_; split_ifs <;> rfl
  · rfl

/-- Diagonal normalization: $\mathrm{Eu}_{\overline{S_b}}(b) = 1$. -/
@[simp, grind =]
theorem stratumEulerObstruction_self {A R : Type*} [Fintype A] [PartialOrder A] [Semiring R]
    (d : A → ℕ) (c : A → A → R) (b : A) : stratumEulerObstruction d c b b = 1 := by
  rw [stratumEulerObstruction_def]; simp

/-- Outside the closure order ($a \not\le b$), `stratumEulerObstruction d c b a` vanishes. -/
@[simp, grind =]
theorem stratumEulerObstruction_of_not_le {A R : Type*} [Fintype A] [PartialOrder A] [Semiring R]
    (d : A → ℕ) (c : A → A → R) {b a : A} (h : ¬ a ≤ b) :
    stratumEulerObstruction d c b a = 0 := by rw [stratumEulerObstruction_def]; simp [h]

/-- General recursion equation for `stratumEulerObstruction` when $a < b$, prior to imposing
strict dimension grading. -/
theorem stratumEulerObstruction_of_lt_raw {A R : Type*} [Fintype A] [PartialOrder A]
    [DecidableLT A] [DecidableLE A] [Semiring R] (d : A → ℕ) (c : A → A → R) {b a : A}
    (hab : a < b) :
    stratumEulerObstruction d c b a =
      ∑ g : A, if a < g ∧ g ≤ b ∧ d a < d g ∧ d g ≤ d b then
          stratumEulerObstruction d c b g * c a g else 0 := by
  rw [stratumEulerObstruction_def]; simp only [hab.le, ↓reduceIte, hab.ne]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : a < g ∧ g ≤ b ∧ d a < d g ∧ d g ≤ d b <;> simp [hg]

/-- On a strictly dimension-graded poset (`IsGradedStrata d`), for $a < b$ the relative local Euler
obstruction unfolds to $\sum_{a < g \le b} \mathrm{Eu}_{\overline{S_b}}(g) \cdot c(a, g)$. -/
theorem stratumEulerObstruction_of_lt {A R : Type*} [Fintype A] [PartialOrder A]
    [DecidableLT A] [DecidableLE A] [Semiring R] {d : A → ℕ} (hd : IsGradedStrata d)
    (c : A → A → R) {b a : A} (hab : a < b) :
    stratumEulerObstruction d c b a =
      ∑ g : A, if a < g ∧ g ≤ b then stratumEulerObstruction d c b g * c a g else 0 := by
  rw [stratumEulerObstruction_def]; simp only [hab.le, ↓reduceIte, hab.ne]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : a < g ∧ g ≤ b
  · simp [hg, hd hg.1, hd.le_of_le hg.2]
  · simp only [hg, ↓reduceIte, ite_eq_right_iff]; exact fun hfull ↦ (hg ⟨hfull.1, hfull.2.1⟩).elim

/-- Agreement on top-element posets: when $a_{\max}$ is top ($b \le a_{\max}$) and $c(x, g) = 0$ for
$x \not\le g$, `codimEulerObstruction` at $D = d(a_{\max})$ equals `stratumEulerObstruction` at
$a_{\max}$. -/
theorem codimEulerObstruction_eq_stratumEulerObstruction_top {A R : Type*} [Fintype A]
    [PartialOrder A] [Semiring R] {d : A → ℕ} (hd : IsGradedStrata d) (c : A → A → R)
    (hlink : ∀ x g : A, ¬ x ≤ g → c x g = 0) {a_max : A} (htop : ∀ b : A, b ≤ a_max) (a : A) :
    codimEulerObstruction d (d a_max) c a = stratumEulerObstruction d c a_max a := by
  classical
  have hrec : ∀ k : ℕ, ∀ x : A, d a_max - d x = k →
      codimEulerObstruction d (d a_max) c x = stratumEulerObstruction d c a_max x := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx; rcases eq_or_lt_of_le (htop x) with rfl | hxlt
      · rw [codimEulerObstruction_of_dim_eq d (d x) c rfl, stratumEulerObstruction_self]
      · rw [codimEulerObstruction_of_dim_lt d (d a_max) c (hd hxlt),
          stratumEulerObstruction_of_lt hd c hxlt]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hgle := htop g; have hdgle := hd.le_of_le hgle
        by_cases hxg : x < g
        · have hdxg := hd hxg; simp [hxg, hgle, hdxg, hdgle, ih (d a_max - d g) (by omega) g rfl]
        · by_cases hdxg : d x < d g
          · simp [hxg, hdxg, hdgle, hlink x g fun hle ↦
              (eq_or_lt_of_le hle).elim (fun heq ↦ lt_irrefl _ (heq ▸ hdxg)) hxg]
          · simp [hxg, hdxg]
  exact hrec (d a_max - d a) a rfl

/-- Pointwise constructible function $\mathrm{Eu}_Y : X \to R$ extending `codimEulerObstruction`. -/
noncomputable def eulerObstructionFun {X A R : Type*} [Fintype A] [Semiring R]
    (S : A → Set X) (d : A → ℕ) (D : ℕ) (c : A → A → R) : X → R :=
  stratumLinearComb S (codimEulerObstruction d D c)

/-- Definitional unfolding of `eulerObstructionFun S d D c`. -/
theorem eulerObstructionFun_def {X A R : Type*} [Fintype A] [Semiring R]
    (S : A → Set X) (d : A → ℕ) (D : ℕ) (c : A → A → R) :
    eulerObstructionFun S d D c = stratumLinearComb S (codimEulerObstruction d D c) := rfl

/-- Along pairwise disjoint finite strata, `eulerObstructionFun S d D c` evaluates to
`codimEulerObstruction d D c a` on $S_a$. -/
theorem eulerObstructionFun_of_mem {X A R : Type*} [Fintype A] [Semiring R]
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S)) (d : A → ℕ) (D : ℕ) (c : A → A → R)
    {a : A} {x : X} (hx : x ∈ S a) :
    eulerObstructionFun S d D c x = codimEulerObstruction d D c a :=
  stratumLinearComb_of_mem hdisj _ hx

/-- On any top-dimensional regular stratum $S_a$ ($d(a) = D$) of pairwise disjoint finite strata,
`eulerObstructionFun S d D c` evaluates to $1$. -/
theorem eulerObstructionFun_of_regular {X A R : Type*} [Fintype A] [Semiring R]
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S)) (d : A → ℕ) (D : ℕ) (c : A → A → R)
    {a : A} (ha : d a = D) {x : X} (hx : x ∈ S a) :
    eulerObstructionFun S d D c x = 1 := by
  rw [eulerObstructionFun_of_mem hdisj d D c hx, codimEulerObstruction_of_dim_eq d D c ha]

/-- Reducible component-sum local Euler obstruction $\sum_{i \in I} \mathrm{Eu}_{\overline{S_{b_i}}}
(a)$ over top component strata $b : I \to A$. -/
noncomputable def reducibleEulerObstruction {I A R : Type*} [Fintype I] [Fintype A]
    [PartialOrder A] [Semiring R] (d : A → ℕ) (c : A → A → R) (b : I → A) (a : A) : R :=
  ∑ i : I, stratumEulerObstruction d c (b i) a

/-- Definitional unfolding of `reducibleEulerObstruction d c b a`. -/
theorem reducibleEulerObstruction_def {I A R : Type*} [Fintype I] [Fintype A]
    [PartialOrder A] [Semiring R] (d : A → ℕ) (c : A → A → R) (b : I → A) (a : A) :
    reducibleEulerObstruction d c b a = ∑ i : I, stratumEulerObstruction d c (b i) a := rfl

/-- At a smooth component stratum $b_{i_0}$ not specializing into any other component ($b_{i_0}
\not\le b_j$ for $j \ne i_0$), `reducibleEulerObstruction` equals $1$. -/
theorem reducibleEulerObstruction_of_unique_regular {I A R : Type*} [Fintype I] [Fintype A]
    [PartialOrder A] [Semiring R] (d : A → ℕ) (c : A → A → R) (b : I → A) (i₀ : I)
    (hunq : ∀ j : I, j ≠ i₀ → ¬ b i₀ ≤ b j) : reducibleEulerObstruction d c b (b i₀) = 1 := by
  rw [reducibleEulerObstruction_def, Finset.sum_eq_single i₀]
  · exact stratumEulerObstruction_self d c (b i₀)
  · intro j _ hj; exact stratumEulerObstruction_of_not_le d c (hunq j hj)
  · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim

/-- Upper-unitriangular $R$-linear incidence operator $(T m)(a) = \sum_{b \in A} m(b) \cdot
\mathrm{Eu}_{\overline{S_b}}(a)$ on $(A \to R)$. -/
noncomputable def eulerObstructionLinearMap {A R : Type*} [Fintype A] [PartialOrder A]
    [CommSemiring R] (d : A → ℕ) (c : A → A → R) : (A → R) →ₗ[R] (A → R) where
  toFun m a := ∑ b : A, m b * stratumEulerObstruction d c b a
  map_add' m₁ m₂ := by ext a; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r m := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Underlying function of `eulerObstructionLinearMap d c`. -/
theorem eulerObstructionLinearMap_def {A R : Type*} [Fintype A] [PartialOrder A] [CommSemiring R]
    (d : A → ℕ) (c : A → A → R) :
    (eulerObstructionLinearMap d c : (A → R) → (A → R)) =
      fun m a ↦ ∑ b : A, m b * stratumEulerObstruction d c b a := rfl

/-- Pointwise evaluation of `eulerObstructionLinearMap d c m` at $a \in A$. -/
@[simp, grind =]
theorem eulerObstructionLinearMap_apply {A R : Type*} [Fintype A] [PartialOrder A] [CommSemiring R]
    (d : A → ℕ) (c : A → A → R) (m : A → R) (a : A) :
    eulerObstructionLinearMap d c m a = ∑ b : A, m b * stratumEulerObstruction d c b a := rfl

/-- Explicit codimension-recursive inverse of `eulerObstructionLinearMap` bounded by
$N \ge \max_b d(b)$. -/
noncomputable def eulerObstructionInvFun {A R : Type*} [Fintype A] [PartialOrder A] [Ring R]
    (d : A → ℕ) (N : ℕ) (c : A → A → R) (φ : A → R) (a : A) : R :=
  φ a - ∑ b : A, @dite R (a < b ∧ d a < d b ∧ d b ≤ N) (Classical.propDecidable _)
    (fun hb ↦ have : N + 1 - d b < N + 1 - d a :=
        Nat.sub_lt_sub_left (Nat.lt_succ_of_le (le_trans hb.2.1.le hb.2.2)) hb.2.1
      eulerObstructionInvFun d N c φ b * stratumEulerObstruction d c b a)
    (Function.const _ 0)
termination_by N + 1 - d a

/-- Definitional unfolding of `eulerObstructionInvFun d N c φ a`. -/
theorem eulerObstructionInvFun_def {A R : Type*} [Fintype A] [PartialOrder A] [Ring R]
    (d : A → ℕ) (N : ℕ) (c : A → A → R) (φ : A → R) (a : A) :
    eulerObstructionInvFun d N c φ a = φ a - ∑ b : A,
      @ite R (a < b ∧ d a < d b ∧ d b ≤ N) (Classical.propDecidable _)
        (eulerObstructionInvFun d N c φ b * stratumEulerObstruction d c b a) 0 := by
  rw [eulerObstructionInvFun]; rfl

/-- On a strictly dimension-graded poset (`IsGradedStrata d`) bounded by $d(g) \le N$, the inverse
formula simplifies directly to $\varphi(b) - \sum_{b < g} (T^{-1}\varphi)(g) \,
\mathrm{Eu}_{\overline{S_g}}(b)$. -/
theorem eulerObstructionInvFun_eq_of_isGradedStrata {A R : Type*} [Fintype A] [PartialOrder A]
    [DecidableLT A] [Ring R] {d : A → ℕ} (hd : IsGradedStrata d) {N : ℕ} (hN : ∀ g : A, d g ≤ N)
    (c : A → A → R) (φ : A → R) (b : A) :
    eulerObstructionInvFun d N c φ b =
      φ b - ∑ g : A, if b < g then
        eulerObstructionInvFun d N c φ g * stratumEulerObstruction d c g b else 0 := by
  rw [eulerObstructionInvFun_def]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hbg : b < g
  · simp [hbg, hd hbg, hN g]
  · simp [hbg]

/-- Evaluating `eulerObstructionInvFun` on the zero function yields $0$. -/
@[simp, grind =]
theorem eulerObstructionInvFun_zero {A R : Type*} [Fintype A] [PartialOrder A] [Ring R]
    (d : A → ℕ) (N : ℕ) (c : A → A → R) : eulerObstructionInvFun d N c 0 = 0 := by
  classical
  have hrec : ∀ k : ℕ, ∀ a : A, N + 1 - d a = k → eulerObstructionInvFun d N c 0 a = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a hk; rw [eulerObstructionInvFun_def]
      suffices (∑ b : A, @ite R (a < b ∧ d a < d b ∧ d b ≤ N) (Classical.propDecidable _)
          (eulerObstructionInvFun d N c 0 b * stratumEulerObstruction d c b a) 0) = 0 by simp [this]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hcond : a < b ∧ d a < d b ∧ d b ≤ N
      · simp [hcond, ih (N + 1 - d b) (by omega) b rfl]
      · simp [hcond]
  ext a; exact hrec (N + 1 - d a) a rfl

private lemma sum_eulerObstruction_split {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    {d : A → ℕ} (hd : IsGradedStrata d) {N : ℕ} (hN : ∀ b : A, d b ≤ N)
    (c : A → A → R) (u v : A → R) (a : A) (huv : ∀ b, a < b → u b = v b) :
    (∑ b : A, v b * stratumEulerObstruction d c b a) =
      v a + ∑ b : A, @ite R (a < b ∧ d a < d b ∧ d b ≤ N) (Classical.propDecidable _)
        (u b * stratumEulerObstruction d c b a) 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  · simp [stratumEulerObstruction_self]
  · symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have ha0 : @ite R (a < a ∧ d a < d a ∧ d a ≤ N) (Classical.propDecidable _)
        (u a * stratumEulerObstruction d c a a) 0 = 0 := by simp
    rw [ha0, zero_add]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    by_cases hlt : a < b
    · have hcond : a < b ∧ d a < d b ∧ d b ≤ N := ⟨hlt, hd hlt, hN b⟩
      simp [hcond, huv b hlt]
    · have hnotle : ¬ a ≤ b := fun hle ↦ hlt (lt_of_le_of_ne hle hba.symm)
      have hcond : ¬ (a < b ∧ d a < d b ∧ d b ≤ N) := fun h ↦ hlt h.1
      simp [hcond, stratumEulerObstruction_of_not_le d c hnotle]

/-- Left-inverse theorem: on a finite poset strictly graded by $d$ with $d(b) \le N$,
`eulerObstructionInvFun` left-inverts `eulerObstructionLinearMap` over any `CommRing R`. -/
theorem eulerObstructionInvFun_eulerObstructionLinearMap {A R : Type*} [Fintype A]
    [PartialOrder A] [CommRing R] {d : A → ℕ} (hd : IsGradedStrata d) {N : ℕ}
    (hN : ∀ b : A, d b ≤ N) (c : A → A → R) (m : A → R) :
    eulerObstructionInvFun d N c (eulerObstructionLinearMap d c m) = m := by
  have hrec : ∀ k : ℕ, ∀ a : A, N - d a = k →
      eulerObstructionInvFun d N c (eulerObstructionLinearMap d c m) a = m a := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a hk; rw [eulerObstructionInvFun_def, eulerObstructionLinearMap_apply,
        sum_eulerObstruction_split hd hN c
          (eulerObstructionInvFun d N c (eulerObstructionLinearMap d c m)) m a
          fun b hlt ↦ ih (N - d b) (by have := hd hlt; have := hN b; omega) b rfl,
        add_sub_cancel_right]
  ext a; exact hrec (N - d a) a rfl

/-- Right-inverse theorem: on a finite poset strictly graded by $d$ with $d(b) \le N$,
`eulerObstructionInvFun` right-inverts `eulerObstructionLinearMap` over any `CommRing R`. -/
theorem eulerObstructionLinearMap_eulerObstructionInvFun {A R : Type*} [Fintype A]
    [PartialOrder A] [CommRing R] {d : A → ℕ} (hd : IsGradedStrata d) {N : ℕ}
    (hN : ∀ b : A, d b ≤ N) (c : A → A → R) (φ : A → R) :
    eulerObstructionLinearMap d c (eulerObstructionInvFun d N c φ) = φ := by
  ext a; rw [eulerObstructionLinearMap_apply,
    sum_eulerObstruction_split hd hN c (eulerObstructionInvFun d N c φ)
      (eulerObstructionInvFun d N c φ) a fun _ _ ↦ rfl]
  rw [eulerObstructionInvFun_def d N c φ a]; exact sub_add_cancel _ _

/-- Bundled upper-unitriangular $R$-linear equivalence $(A \to R) \simeq_R (A \to R)$ induced by
`eulerObstructionLinearMap` over any commutative ring $R$. -/
noncomputable def eulerObstructionLinearEquiv {A R : Type*} [Fintype A] [PartialOrder A]
    [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) :
    (A → R) ≃ₗ[R] (A → R) :=
  have hN : ∀ b : A, d b ≤ Finset.univ.sup d := fun b ↦ Finset.le_sup (f := d) (Finset.mem_univ b)
  { eulerObstructionLinearMap d c with
    invFun := eulerObstructionInvFun d (Finset.univ.sup d) c
    left_inv := eulerObstructionInvFun_eulerObstructionLinearMap hd hN c
    right_inv := eulerObstructionLinearMap_eulerObstructionInvFun hd hN c }

/-- Underlying forward function of `eulerObstructionLinearEquiv d hd c`. -/
theorem eulerObstructionLinearEquiv_def {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) :
    (eulerObstructionLinearEquiv d hd c : (A → R) → (A → R)) = eulerObstructionLinearMap d c := rfl

/-- Pointwise forward evaluation of `eulerObstructionLinearEquiv d hd c`. -/
@[simp, grind =]
theorem eulerObstructionLinearEquiv_apply {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) (m : A → R) (a : A) :
    eulerObstructionLinearEquiv d hd c m a = ∑ b : A, m b * stratumEulerObstruction d c b a := rfl

/-- Pointwise inverse evaluation of `eulerObstructionLinearEquiv d hd c` via
`eulerObstructionInvFun`. -/
@[simp, grind =]
theorem eulerObstructionLinearEquiv_symm_apply {A R : Type*} [Fintype A] [PartialOrder A]
    [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) (φ : A → R) (a : A) :
    (eulerObstructionLinearEquiv d hd c).symm φ a =
      eulerObstructionInvFun d (Finset.univ.sup d) c φ a := rfl

/-- Explicit upper-unitriangular recursion for `(eulerObstructionLinearEquiv d hd c).symm`:
$(T_{d, c}^{-1}\varphi)(b) = \varphi(b) - \sum_{b < g} (T_{d, c}^{-1}\varphi)(g) \,
\mathrm{Eu}_{\overline{S_g}}(b)$. -/
theorem eulerObstructionLinearEquiv_symm_apply_eq_sub_sum {A R : Type*} [Fintype A]
    [PartialOrder A] [DecidableLT A] [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d)
    (c : A → A → R) (φ : A → R) (b : A) :
    (eulerObstructionLinearEquiv d hd c).symm φ b =
      φ b - ∑ g : A, if b < g then
        (eulerObstructionLinearEquiv d hd c).symm φ g * stratumEulerObstruction d c g b else 0 := by
  rw [eulerObstructionLinearEquiv_symm_apply,
    eulerObstructionInvFun_eq_of_isGradedStrata hd
      (fun g ↦ Finset.le_sup (f := d) (Finset.mem_univ g)) c φ b]
  rfl

/-- Additive normal-slice reciprocity at a unique minimum stratum $a_0 \in A$: if $m \in R^A$ is
the unique multiplicity tuple solving $T_{d, c}(m) = \chi_{\mathrm{ns}}$, then
$\chi_{\mathrm{ns}}(a_0) = m(a_0) + \sum_{b > a_0} m(b) \, \mathrm{Eu}_{\overline{S_b}}(a_0)$. -/
theorem normalSlice_reciprocity_of_le_min {A R : Type*} [Fintype A] [PartialOrder A]
    [DecidableLT A] [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R)
    {a₀ : A} (hmin : ∀ b : A, a₀ ≤ b) (chiNs : A → R) :
    let m := (eulerObstructionLinearEquiv d hd c).symm chiNs
    eulerObstructionLinearMap d c m = chiNs ∧
      chiNs a₀ = m a₀ + ∑ b : A,
        if a₀ < b then m b * stratumEulerObstruction d c b a₀ else 0 := by
  classical
  intro m
  have hm : eulerObstructionLinearMap d c m = chiNs :=
    (eulerObstructionLinearEquiv d hd c).apply_symm_apply chiNs
  refine ⟨hm, ?_⟩
  rw [← hm, eulerObstructionLinearMap_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  congr 1
  · simp [stratumEulerObstruction_self]
  · symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hlt : a₀ < b := lt_of_le_of_ne (hmin b) (Finset.mem_erase.mp hb).1.symm
    simp [hlt]

/-- Kashiwara's solution-complex index operator $(A \to R) \to_R (A \to R)$ in ambient dimension
$n \in \mathbb{N}$: $(I^{\mathrm{Sol}}_n m)(a) = \sum_{b \in A} (-1)^{n - d(b)} m(b) \cdot
\mathrm{Eu}_{\overline{S_b}}(a)$. -/
noncomputable def kashiwaraSolutionIndex {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (n : ℕ) (d : A → ℕ) (c : A → A → R) : (A → R) →ₗ[R] (A → R) where
  toFun m a := ∑ b : A, (((n : ℤ) - (d b : ℤ)).negOnePow • m b) * stratumEulerObstruction d c b a
  map_add' m₁ m₂ := by ext a; simp only [Pi.add_apply, smul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r m := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Units.smul_def, Units.smul_def]; simp only [zsmul_eq_mul]; ring

/-- Underlying function of `kashiwaraSolutionIndex n d c`. -/
theorem kashiwaraSolutionIndex_def {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (n : ℕ) (d : A → ℕ) (c : A → A → R) :
    (kashiwaraSolutionIndex n d c : (A → R) → (A → R)) =
      fun m a ↦ ∑ b : A, (((n : ℤ) - (d b : ℤ)).negOnePow • m b) *
        stratumEulerObstruction d c b a := rfl

/-- Pointwise evaluation of `kashiwaraSolutionIndex n d c m` at $a \in A$. -/
@[simp, grind =]
theorem kashiwaraSolutionIndex_apply {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (n : ℕ) (d : A → ℕ) (c : A → A → R) (m : A → R) (a : A) :
    kashiwaraSolutionIndex n d c m a =
      ∑ b : A, (((n : ℤ) - (d b : ℤ)).negOnePow • m b) * stratumEulerObstruction d c b a := rfl

/-- Kashiwara's perverse-sheaf index operator $(A \to R) \to_R (A \to R)$ with $(-1)^{d(b)} \bullet
m(b)$ twist: $(I^{\mathrm{Perv}} m)(a) = \sum_{b \in A} ((-1)^{d(b)} \bullet m(b)) \cdot
\mathrm{Eu}_{\overline{S_b}}(a)$. -/
noncomputable def kashiwaraPerverseIndex {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (d : A → ℕ) (c : A → A → R) : (A → R) →ₗ[R] (A → R) where
  toFun m a := ∑ b : A, (((-1 : ℤ) ^ d b) • m b) * stratumEulerObstruction d c b a
  map_add' m₁ m₂ := by ext a; simp only [Pi.add_apply, smul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r m := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; simp only [zsmul_eq_mul]; ring

/-- Underlying function of `kashiwaraPerverseIndex d c`. -/
theorem kashiwaraPerverseIndex_def {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (d : A → ℕ) (c : A → A → R) :
    (kashiwaraPerverseIndex d c : (A → R) → (A → R)) =
      fun m a ↦ ∑ b : A, (((-1 : ℤ) ^ d b) • m b) * stratumEulerObstruction d c b a := rfl

/-- Pointwise evaluation of `kashiwaraPerverseIndex d c m` at $a \in A$. -/
@[simp, grind =]
theorem kashiwaraPerverseIndex_apply {A R : Type*} [Fintype A] [PartialOrder A] [CommRing R]
    (d : A → ℕ) (c : A → A → R) (m : A → R) (a : A) :
    kashiwaraPerverseIndex d c m a =
      ∑ b : A, (((-1 : ℤ) ^ d b) • m b) * stratumEulerObstruction d c b a := rfl

/-- Perversity-shift law: $I^{\mathrm{Sol}}_n(m)(a) = (-1)^n \bullet I^{\mathrm{Perv}}(m)(a)$. -/
theorem kashiwaraSolutionIndex_eq_negOnePow_smul_perverse {A R : Type*} [Fintype A]
    [PartialOrder A] [CommRing R] (n : ℕ) (d : A → ℕ) (c : A → A → R) (m : A → R) (a : A) :
    kashiwaraSolutionIndex n d c m a = ((-1 : ℤ) ^ n) • kashiwaraPerverseIndex d c m a := by
  rw [kashiwaraSolutionIndex_apply, kashiwaraPerverseIndex_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hpow : (((n : ℤ) - (d b : ℤ)).negOnePow : ℤ) = ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ d b) := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast]
  rw [Units.smul_def, hpow]; simp only [zsmul_eq_mul, Int.cast_mul]; ring

/-- Bundled $R$-linear equivalence $(A \to R) \simeq_R (A \to R)$ induced by
`kashiwaraPerverseIndex` on a strictly dimension-graded finite stratum poset. -/
noncomputable def kashiwaraPerverseIndexLinearEquiv {A R : Type*} [Fintype A] [PartialOrder A]
    [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) : (A → R) ≃ₗ[R] (A → R) :=
  { kashiwaraPerverseIndex d c with
    invFun := fun φ b ↦ ((-1 : ℤ) ^ d b) • (eulerObstructionLinearEquiv d hd c).symm φ b
    left_inv := fun m ↦ by
      have hsymm : (eulerObstructionLinearEquiv d hd c).symm (kashiwaraPerverseIndex d c m) =
          fun b ↦ ((-1 : ℤ) ^ d b) • m b :=
        (eulerObstructionLinearEquiv d hd c).symm_apply_eq.mpr rfl
      ext b; change ((-1 : ℤ) ^ d b) • (eulerObstructionLinearEquiv d hd c).symm
        (kashiwaraPerverseIndex d c m) b = m b
      rw [congrFun hsymm b, smul_smul, ← pow_add, ← two_mul,
        Even.neg_one_pow ⟨d b, two_mul (d b)⟩, one_smul]
    right_inv := fun φ ↦ by
      change eulerObstructionLinearEquiv d hd c
        (fun b ↦ ((-1 : ℤ) ^ d b) • (((-1 : ℤ) ^ d b) •
          (eulerObstructionLinearEquiv d hd c).symm φ b)) = φ
      have hinv : (fun b ↦ ((-1 : ℤ) ^ d b) • (((-1 : ℤ) ^ d b) •
          (eulerObstructionLinearEquiv d hd c).symm φ b)) =
          (eulerObstructionLinearEquiv d hd c).symm φ := by
        ext b; rw [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow ⟨d b, two_mul (d b)⟩, one_smul]
      rw [hinv, LinearEquiv.apply_symm_apply] }

/-- Underlying forward function of `kashiwaraPerverseIndexLinearEquiv d hd c`. -/
theorem kashiwaraPerverseIndexLinearEquiv_def {A R : Type*} [Fintype A] [PartialOrder A]
    [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) :
    (kashiwaraPerverseIndexLinearEquiv d hd c : (A → R) → (A → R)) =
      kashiwaraPerverseIndex d c := rfl

/-- Pointwise forward evaluation of `kashiwaraPerverseIndexLinearEquiv d hd c`. -/
@[simp, grind =]
theorem kashiwaraPerverseIndexLinearEquiv_apply {A R : Type*} [Fintype A] [PartialOrder A]
    [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) (m : A → R) (a : A) :
    kashiwaraPerverseIndexLinearEquiv d hd c m a = kashiwaraPerverseIndex d c m a := rfl

/-- Pointwise inverse evaluation of `kashiwaraPerverseIndexLinearEquiv d hd c`. -/
@[simp, grind =]
theorem kashiwaraPerverseIndexLinearEquiv_symm_apply {A R : Type*} [Fintype A] [PartialOrder A]
    [CommRing R] (d : A → ℕ) (hd : IsGradedStrata d) (c : A → A → R) (φ : A → R) (b : A) :
    (kashiwaraPerverseIndexLinearEquiv d hd c).symm φ b =
      ((-1 : ℤ) ^ d b) • eulerObstructionInvFun d (Finset.univ.sup d) c φ b := rfl

/-- Existence and uniqueness of characteristic multiplicities: on a strictly dimension-graded
finite poset, every constructible profile $\varphi \in R^A$ admits a unique tuple $m \in R^A$
satisfying $I^{\mathrm{Perv}}_{d, c}(m) = \varphi$. -/
theorem existsUnique_kashiwaraPerverseIndex_eq {A R : Type*} [Fintype A] [PartialOrder A]
    [CommRing R] {d : A → ℕ} (hd : IsGradedStrata d) (c : A → A → R) (φ : A → R) :
    ∃! m : A → R, kashiwaraPerverseIndex d c m = φ :=
  (kashiwaraPerverseIndexLinearEquiv d hd c).bijective.existsUnique φ

/-- Constructible multiplicity uniqueness on stratified schemes: along any finite Zariski
dimension-graded stratification `X.IsGradedStratification S d`, the constructible extension
`m ↦ stratumLinearComb S (kashiwaraPerverseIndex d c m)` is injective over any `CommRing R`. -/
theorem injective_stratumLinearComb_kashiwaraPerverseIndex {X : Scheme.{u}} {A R : Type*}
    [Fintype A] [PartialOrder A] [CommRing R] {S : A → Set X} {d : A → ℕ}
    (hS : X.IsGradedStratification S d) (c : A → A → R) :
    Function.Injective (fun m : A → R ↦ stratumLinearComb S (kashiwaraPerverseIndex d c m)) := by
  intro m₁ m₂ hfun; apply (kashiwaraPerverseIndexLinearEquiv d hS.isGradedStrata c).injective
  ext a; obtain ⟨x, hxa⟩ := hS.nonempty_stratum a
  exact (stratumLinearComb_of_mem hS.pairwise_disjoint (kashiwaraPerverseIndex d c m₁) hxa).symm
    |>.trans ((congrFun hfun x).trans
      (stratumLinearComb_of_mem hS.pairwise_disjoint (kashiwaraPerverseIndex d c m₂) hxa))

/-- Constructible solution-index multiplicity uniqueness on stratified schemes. -/
theorem injective_stratumLinearComb_kashiwaraSolutionIndex {X : Scheme.{u}} {A R : Type*}
    [Fintype A] [PartialOrder A] [CommRing R] {S : A → Set X} {d : A → ℕ}
    (hS : X.IsGradedStratification S d) (n : ℕ) (c : A → A → R) :
    Function.Injective (fun m : A → R ↦ stratumLinearComb S (kashiwaraSolutionIndex n d c m)) := by
  intro m₁ m₂ hfun; apply (kashiwaraPerverseIndexLinearEquiv d hS.isGradedStrata c).injective
  ext a; obtain ⟨x, hxa⟩ := hS.nonempty_stratum a
  have hsol : kashiwaraSolutionIndex n d c m₁ a = kashiwaraSolutionIndex n d c m₂ a :=
    (stratumLinearComb_of_mem hS.pairwise_disjoint (kashiwaraSolutionIndex n d c m₁) hxa).symm
      |>.trans ((congrFun hfun x).trans
        (stratumLinearComb_of_mem hS.pairwise_disjoint (kashiwaraSolutionIndex n d c m₂) hxa))
  calc kashiwaraPerverseIndex d c m₁ a
      = ((-1 : ℤ) ^ n) • kashiwaraSolutionIndex n d c m₁ a := by
          rw [kashiwaraSolutionIndex_eq_negOnePow_smul_perverse, smul_smul, ← pow_add, ← two_mul,
            Even.neg_one_pow ⟨n, two_mul n⟩, one_smul]
    _ = ((-1 : ℤ) ^ n) • kashiwaraSolutionIndex n d c m₂ a := by rw [hsol]
    _ = kashiwaraPerverseIndex d c m₂ a := by
          rw [kashiwaraSolutionIndex_eq_negOnePow_smul_perverse, smul_smul, ← pow_add, ← two_mul,
            Even.neg_one_pow ⟨n, two_mul n⟩, one_smul]

/-- Normal-slice vanishing-cycle multiplicity profile $m : A \to \mathbb{Z}$ on a pointed graded
poset $(A, d, a_0, a_{\max})$. -/
noncomputable def normalSliceCharMult {A : Type*} (d : A → ℕ) (a₀ a_max : A)
    (chi₀ chiH : ℤ) (chiSlice chiSliceH : A → ℤ) (a : A) : ℤ :=
  by classical exact
    if a = a_max then 1 else if a = a₀ then ((-1 : ℤ) ^ d a_max) * (chi₀ - chiH)
    else ((-1 : ℤ) ^ (d a_max - d a)) * (chiSlice a - chiSliceH a)

/-- Definitional unfolding of `normalSliceCharMult`. -/
theorem normalSliceCharMult_def {A : Type*} (d : A → ℕ) (a₀ a_max : A)
    (chi₀ chiH : ℤ) (chiSlice chiSliceH : A → ℤ) (a : A) :
    normalSliceCharMult d a₀ a_max chi₀ chiH chiSlice chiSliceH a =
      (by classical exact
        if a = a_max then 1 else if a = a₀ then ((-1 : ℤ) ^ d a_max) * (chi₀ - chiH)
        else ((-1 : ℤ) ^ (d a_max - d a)) * (chiSlice a - chiSliceH a)) := rfl

/-- At the top stratum $a_{\max}$, `normalSliceCharMult` equals $1$. -/
@[simp, grind =]
theorem normalSliceCharMult_top {A : Type*} (d : A → ℕ) (a₀ a_max : A)
    (chi₀ chiH : ℤ) (chiSlice chiSliceH : A → ℤ) :
    normalSliceCharMult d a₀ a_max chi₀ chiH chiSlice chiSliceH a_max = 1 := by
  classical change (if a_max = a_max then (1 : ℤ) else _) = 1; simp

/-- At the origin stratum $a_0 \ne a_{\max}$, `normalSliceCharMult` equals
$(-1)^{d(a_{\max})} (\chi_0 - \chi_H)$. -/
@[simp, grind =]
theorem normalSliceCharMult_origin {A : Type*} (d : A → ℕ) {a₀ a_max : A} (hne : a₀ ≠ a_max)
    (chi₀ chiH : ℤ) (chiSlice chiSliceH : A → ℤ) :
    normalSliceCharMult d a₀ a_max chi₀ chiH chiSlice chiSliceH a₀ =
      ((-1 : ℤ) ^ d a_max) * (chi₀ - chiH) := by
  classical change (if a₀ = a_max then 1 else if a₀ = a₀ then _ else _) = _; simp [hne]

/-- At any stratum $a \notin \{a_0, a_{\max}\}$, `normalSliceCharMult` equals
$(-1)^{d(a_{\max}) - d(a)} (\chi_{\mathrm{slice}}(a) - \chi_{\mathrm{slice}, H}(a))$. -/
@[simp, grind =]
theorem normalSliceCharMult_of_ne {A : Type*} (d : A → ℕ) {a₀ a_max a : A}
    (hmax : a ≠ a_max) (horig : a ≠ a₀) (chi₀ chiH : ℤ) (chiSlice chiSliceH : A → ℤ) :
    normalSliceCharMult d a₀ a_max chi₀ chiH chiSlice chiSliceH a =
      ((-1 : ℤ) ^ (d a_max - d a)) * (chiSlice a - chiSliceH a) := by
  classical change (if a = a_max then 1 else if a = a₀ then _ else _) = _; simp [hmax, horig]

/-- Expansion of `kashiwaraPerverseIndex` at the origin $a_0$ of a pointed graded stratum poset
under the vanishing-cycle normal-slice multiplicity laws. -/
theorem kashiwaraPerverseIndex_of_charMult {A : Type*} [Fintype A] [PartialOrder A] [DecidableLT A]
    {d : A → ℕ} {a₀ a_max : A} [hP : IsPointedGradedStrata d a₀ a_max]
    (c : A → A → ℤ) {m : A → ℤ} {chi₀ chiH : ℤ} {chiSlice chiSliceH : A → ℤ}
    (hm_top : m a_max = 1) (hm_orig : m a₀ = ((-1 : ℤ) ^ d a_max) * (chi₀ - chiH))
    (hm_inter : ∀ a : A, a₀ < a → a < a_max →
      m a = ((-1 : ℤ) ^ (d a_max - d a)) * (chiSlice a - chiSliceH a)) :
    kashiwaraPerverseIndex d c m a₀ =
      ((-1 : ℤ) ^ d a_max) * (stratumEulerObstruction d c a_max a₀ + (chi₀ - chiH) +
        ∑ a : A, if a₀ < a ∧ a < a_max then
            (chiSlice a - chiSliceH a) * stratumEulerObstruction d c a a₀ else 0) := by
  classical
  have hne_top_orig : a_max ≠ a₀ := hP.origin_ne_top.symm
  set sY : ℤ := (-1 : ℤ) ^ d a_max
  rw [kashiwaraPerverseIndex_apply]
  let term : A → ℤ := fun b ↦ (((-1 : ℤ) ^ d b) • m b) * stratumEulerObstruction d c b a₀
  change (∑ b : A, term b) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_max)]
  have horig_mem : a₀ ∈ Finset.univ.erase a_max :=
    Finset.mem_erase.mpr ⟨hne_top_orig.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ horig_mem]
  have hterm_top : term a_max = sY * stratumEulerObstruction d c a_max a₀ := by
    simp [term, sY, hm_top]
  have hterm_orig : term a₀ = sY * (chi₀ - chiH) := by
    simp [term, sY, hP.dim_origin, hm_orig, stratumEulerObstruction_self]
  have hrest : (∑ a ∈ (Finset.univ.erase a_max).erase a₀, term a) = sY * ∑ a : A,
      if a₀ < a ∧ a < a_max then
        (chiSlice a - chiSliceH a) * stratumEulerObstruction d c a a₀ else 0 := by
    rw [Finset.mul_sum]; symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_max)]
    have htop_zero : sY * (if a₀ < a_max ∧ a_max < a_max then
        (chiSlice a_max - chiSliceH a_max) * stratumEulerObstruction d c a_max a₀ else 0) = 0 := by
      simp
    rw [htop_zero, zero_add, ← Finset.add_sum_erase _ _ horig_mem]
    have horig_zero : sY * (if a₀ < a₀ ∧ a₀ < a_max then
        (chiSlice a₀ - chiSliceH a₀) * stratumEulerObstruction d c a₀ a₀ else 0) = 0 := by simp
    rw [horig_zero, zero_add]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_ne_orig : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have ha_ne_top : a ≠ a_max := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have ha_lt_top : a < a_max := lt_of_le_of_ne (hP.le_top a) ha_ne_top
    by_cases horig_le : a₀ ≤ a
    · have ha_gt_orig := lt_of_le_of_ne horig_le ha_ne_orig.symm
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨ha_gt_orig, ha_lt_top⟩).elim]
      dsimp [term, sY]; rw [hm_inter a ha_gt_orig ha_lt_top]
      have hpow : ((-1 : ℤ) ^ d a) * ((-1 : ℤ) ^ (d a_max - d a)) = (-1 : ℤ) ^ d a_max := by
        rw [← pow_add, Nat.add_sub_of_le (hP.isGradedStrata.le_of_le ha_lt_top.le)]
      rw [← hpow]; ring
    · simp [show ¬ (a₀ < a ∧ a < a_max) from fun h ↦ horig_le h.1.le, term,
        stratumEulerObstruction_of_not_le _ _ horig_le]
  rw [hterm_top, hterm_orig, hrest]; ring

/-- Brasselet--Lê--Seade normal-slice reciprocity formula on pointed graded stratum posets: under
the normal-slice vanishing-cycle multiplicity formulas in ambient dimension $n$, Kashiwara's
solution-complex index identity $I^{\mathrm{Sol}}_n(m)(a_0) = (-1)^{n - d(a_{\max})} \chi_0$ holds
if and only if $\mathrm{Eu}_{\overline{S_{a_{\max}}}}(a_0) = \chi_H - \sum_{a_0 < a < a_{\max}}
(\chi_{\mathrm{slice}}(a) - \chi_{\mathrm{slice}, H}(a)) \mathrm{Eu}_{\overline{S_a}}(a_0)$. -/
theorem kashiwaraSolutionIndex_eq_iff_stratumEulerObstruction_eq {A : Type*} [Fintype A]
    [PartialOrder A] [DecidableLT A] {d : A → ℕ} {a₀ a_max : A}
    [IsPointedGradedStrata d a₀ a_max] (n : ℕ) (c : A → A → ℤ) {m : A → ℤ} {chi₀ chiH : ℤ}
    {chiSlice chiSliceH : A → ℤ} (hm_top : m a_max = 1)
    (hm_orig : m a₀ = ((-1 : ℤ) ^ d a_max) * (chi₀ - chiH))
    (hm_inter : ∀ a : A, a₀ < a → a < a_max →
      m a = ((-1 : ℤ) ^ (d a_max - d a)) * (chiSlice a - chiSliceH a)) :
    kashiwaraSolutionIndex n d c m a₀ = (((n : ℤ) - (d a_max : ℤ)).negOnePow : ℤ) * chi₀ ↔
      stratumEulerObstruction d c a_max a₀ = chiH - ∑ a : A,
        if a₀ < a ∧ a < a_max then
          (chiSlice a - chiSliceH a) * stratumEulerObstruction d c a a₀ else 0 := by
  rw [kashiwaraSolutionIndex_eq_negOnePow_smul_perverse,
    kashiwaraPerverseIndex_of_charMult c hm_top hm_orig hm_inter, smul_eq_mul, ← mul_assoc]
  have hpow : (((n : ℤ) - (d a_max : ℤ)).negOnePow : ℤ) = ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ d a_max) :=
    by rw [Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast]
  rw [← hpow, mul_right_inj' (Units.ne_zero _)]; omega

/-- Specialization of Brasselet--Lê--Seade reciprocity directly to `normalSliceCharMult`. -/
theorem kashiwaraSolutionIndex_normalSliceCharMult_eq_iff {A : Type*} [Fintype A] [PartialOrder A]
    [DecidableLT A] {d : A → ℕ} {a₀ a_max : A} [hP : IsPointedGradedStrata d a₀ a_max]
    (n : ℕ) (c : A → A → ℤ) (chi₀ chiH : ℤ) (chiSlice chiSliceH : A → ℤ) :
    kashiwaraSolutionIndex n d c
        (normalSliceCharMult d a₀ a_max chi₀ chiH chiSlice chiSliceH) a₀ =
      (((n : ℤ) - (d a_max : ℤ)).negOnePow : ℤ) * chi₀ ↔
      stratumEulerObstruction d c a_max a₀ = chiH - ∑ a : A,
        if a₀ < a ∧ a < a_max then
          (chiSlice a - chiSliceH a) * stratumEulerObstruction d c a a₀ else 0 :=
  kashiwaraSolutionIndex_eq_iff_stratumEulerObstruction_eq n c
    (normalSliceCharMult_top d a₀ a_max chi₀ chiH chiSlice chiSliceH)
    (normalSliceCharMult_origin d hP.origin_ne_top chi₀ chiH chiSlice chiSliceH)
    (fun _ ha₀ hamax ↦ normalSliceCharMult_of_ne d hamax.ne ha₀.ne' chi₀ chiH chiSlice chiSliceH)

/-- Complex link Milnor Euler characteristic matrix on the two-stratum nodal plane curve
($c(\mathrm{false}, \mathrm{true}) = 2$, $0$ elsewhere). -/
def nodalCurveLinkEuler (b₁ b₂ : Bool) : ℤ := if !b₁ && b₂ then 2 else 0

/-- Definitional unfolding of `nodalCurveLinkEuler`. -/
theorem nodalCurveLinkEuler_def (b₁ b₂ : Bool) :
    nodalCurveLinkEuler b₁ b₂ = if !b₁ && b₂ then 2 else 0 := rfl

/-- The off-diagonal link Euler characteristic `nodalCurveLinkEuler false true` equals $2$. -/
@[simp, grind =] theorem nodalCurveLinkEuler_false_true : nodalCurveLinkEuler false true = 2 := rfl

/-- The local Euler obstruction $\mathrm{Eu}_{C_{\mathrm{node}}}(0)$ on the two-stratum poset of
the nodal plane curve equals $2$. -/
theorem stratumEulerObstruction_nodalCurve_origin :
    stratumEulerObstruction (fun b : Bool ↦ if b then 1 else 0) nodalCurveLinkEuler true false =
      2 := by
  rw [stratumEulerObstruction_of_lt instIsPointedGradedStrataBool.isGradedStrata _
    (by decide : false < true), Fintype.sum_bool]
  simp [stratumEulerObstruction_self, nodalCurveLinkEuler_def]

/-- Pointwise evaluation of `eulerObstructionFun` on `nodalPlaneCurveScheme K`: equals $2$ at the
singular node `nodalPlaneCurveOrigin K`. -/
theorem eulerObstructionFun_nodalPlaneCurveOrigin (K : Type u) [Field K] :
    eulerObstructionFun (nodalPlaneCurveStrata K) (fun b : Bool ↦ if b then 1 else 0) 1
      nodalCurveLinkEuler (nodalPlaneCurveOrigin K) = 2 := by
  rw [eulerObstructionFun_of_mem (isGradedStratification_nodalPlaneCurveStrata K).pairwise_disjoint
    _ 1 nodalCurveLinkEuler (a := false) (by simp)]
  exact (codimEulerObstruction_eq_stratumEulerObstruction_top
    (d := fun b : Bool ↦ if b then 1 else 0) (a_max := true)
    instIsPointedGradedStrataBool.isGradedStrata nodalCurveLinkEuler
    (fun x g hnotle ↦ by cases x <;> cases g <;> simp_all [nodalCurveLinkEuler_def])
    Bool.le_true false).trans stratumEulerObstruction_nodalCurve_origin

/-- Pointwise evaluation of `eulerObstructionFun` on `nodalPlaneCurveScheme K`: equals $1$ at every
point $x$ in `(nodalPlaneCurveScheme K).regularLocus`. -/
theorem eulerObstructionFun_of_mem_regularLocus_nodalPlaneCurveScheme (K : Type u) [Field K]
    {x : nodalPlaneCurveScheme K} (hx : x ∈ (nodalPlaneCurveScheme K).regularLocus) :
    eulerObstructionFun (nodalPlaneCurveStrata K) (fun b : Bool ↦ if b then 1 else 0) 1
      nodalCurveLinkEuler x = 1 :=
  eulerObstructionFun_of_regular (isGradedStratification_nodalPlaneCurveStrata K).pairwise_disjoint
    _ 1 nodalCurveLinkEuler (a := true) rfl (by simpa using hx)

/-- Kashiwara solution-complex index balance at the node of the nodal plane curve in ambient
dimension $n = 2$ ($\chi_0 = 0, \chi_H = 2$). -/
theorem kashiwaraSolutionIndex_nodalCurve_origin :
    kashiwaraSolutionIndex 2 (fun b : Bool ↦ if b then 1 else 0) nodalCurveLinkEuler
      (normalSliceCharMult (fun b : Bool ↦ if b then 1 else 0) false true 0 2 0 0) false = 0 := by
  have heq := (kashiwaraSolutionIndex_normalSliceCharMult_eq_iff
    (a₀ := false) (a_max := true) 2 nodalCurveLinkEuler 0 2 0 0).mpr (by
      rw [stratumEulerObstruction_nodalCurve_origin, Fintype.sum_bool]; simp)
  simpa using heq

/-- Link Euler characteristic matrix on the three-stratum irreducible-branch poset `NodalBranch`
over any semiring $R$. -/
def nodalBranchLinkEuler {R : Type*} [Semiring R] : NodalBranch → NodalBranch → R
  | .origin, .branchZero | .origin, .branchOne => 1
  | _, _ => 0

/-- Definitional unfolding of `nodalBranchLinkEuler`. -/
theorem nodalBranchLinkEuler_def {R : Type*} [Semiring R] (a b : NodalBranch) :
    nodalBranchLinkEuler (R := R) a b =
      match a, b with | .origin, .branchZero | .origin, .branchOne => 1 | _, _ => 0 := rfl

/-- The link Euler characteristic from `.origin` to `.branchZero` equals $1$. -/
@[simp, grind =] theorem nodalBranchLinkEuler_origin_branchZero {R : Type*} [Semiring R] :
    nodalBranchLinkEuler (R := R) .origin .branchZero = 1 := rfl

/-- The link Euler characteristic from `.origin` to `.branchOne` equals $1$. -/
@[simp, grind =] theorem nodalBranchLinkEuler_origin_branchOne {R : Type*} [Semiring R] :
    nodalBranchLinkEuler (R := R) .origin .branchOne = 1 := rfl

/-- The diagonal link Euler characteristic from `.origin` to `.origin` equals $0$. -/
@[simp, grind =] theorem nodalBranchLinkEuler_origin_origin {R : Type*} [Semiring R] :
    nodalBranchLinkEuler (R := R) .origin .origin = 0 := rfl

/-- Indexing of the two $1$-dimensional smooth branches in `NodalBranch`. -/
def nodalTopBranch : Fin 2 → NodalBranch
  | 0 => .branchZero
  | 1 => .branchOne

/-- Definitional unfolding of `nodalTopBranch`. -/
theorem nodalTopBranch_def (j : Fin 2) :
    nodalTopBranch j = if j = 0 then .branchZero else .branchOne := by fin_cases j <;> rfl

/-- The $0$-th smooth branch of `nodalTopBranch` is `.branchZero`. -/
@[simp, grind =] theorem nodalTopBranch_zero : nodalTopBranch 0 = .branchZero := rfl

/-- The $1$-st smooth branch of `nodalTopBranch` is `.branchOne`. -/
@[simp, grind =] theorem nodalTopBranch_one : nodalTopBranch 1 = .branchOne := rfl

/-- Component-sum evaluation of `reducibleEulerObstruction` at the node `.origin` of the
three-stratum branch stratification over any semiring $R$: $\mathrm{Eu} = 1 + 1 = 2$. -/
theorem reducibleEulerObstruction_nodalBranch_origin {R : Type*} [Semiring R] :
    reducibleEulerObstruction NodalBranch.dim (nodalBranchLinkEuler (R := R))
      nodalTopBranch .origin = 2 := by
  have hd := (isGradedStratification_nodalBranchStrata ℚ).isGradedStrata
  rw [reducibleEulerObstruction_def, Fin.sum_univ_two, nodalTopBranch_zero, nodalTopBranch_one,
    stratumEulerObstruction_of_lt hd _ (by decide : NodalBranch.origin < .branchZero),
    stratumEulerObstruction_of_lt hd _ (by decide : NodalBranch.origin < .branchOne),
    NodalBranch.sum_univ, NodalBranch.sum_univ]
  have h0Z : NodalBranch.origin < .branchZero ∧ NodalBranch.branchZero ≤ .branchZero := by decide
  have h1O : NodalBranch.origin < .branchOne ∧ NodalBranch.branchOne ≤ .branchOne := by decide
  have hnotOZ : ¬ NodalBranch.branchOne ≤ .branchZero := by decide
  have hnotZO : ¬ NodalBranch.branchZero ≤ .branchOne := by decide
  simp only [lt_irrefl, false_and, ↓reduceIte, h0Z, and_self, stratumEulerObstruction_self,
    nodalBranchLinkEuler_origin_branchZero, mul_one, zero_add, hnotOZ, and_false, add_zero, hnotZO,
    h1O, nodalBranchLinkEuler_origin_branchOne, one_add_one_eq_two]

/-- On each smooth coordinate-axis branch ($j \in \{0, 1\}$), `reducibleEulerObstruction` over any
semiring $R$ equals $1$. -/
theorem reducibleEulerObstruction_nodalBranch_regular {R : Type*} [Semiring R] (j : Fin 2) :
    reducibleEulerObstruction NodalBranch.dim (nodalBranchLinkEuler (R := R)) nodalTopBranch
      (nodalTopBranch j) = 1 :=
  reducibleEulerObstruction_of_unique_regular _ _ nodalTopBranch j fun i hij ↦ by
    fin_cases j <;> fin_cases i <;> first | exact (hij rfl).elim | decide

section Witnesses

/-- Positive and negative witnesses on `Bool` over any nontrivial commutative ring `R`:
there exist a strictly graded dimension map `d` and link matrix `c` making both
`eulerObstructionLinearMap d c` and `kashiwaraPerverseIndex d c` bijective with a nonzero
off-diagonal image at `false`, and an ungraded dimension map `d` (`¬ IsGradedStrata d`) with link
matrix `c` for which `eulerObstructionLinearMap d c (fun b ↦ if b then 1 else 0) false = 0`. -/
theorem exists_nontrivial_eulerObstruction_witnesses (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ (d : Bool → ℕ) (c : Bool → Bool → R),
      IsGradedStrata d ∧
        Function.Bijective (eulerObstructionLinearMap d c) ∧
        Function.Bijective (kashiwaraPerverseIndex d c) ∧
        eulerObstructionLinearMap d c (fun b ↦ if b then 1 else 0) false ≠ 0) ∧
    ∃ (d : Bool → ℕ) (c : Bool → Bool → R),
      ¬ IsGradedStrata d ∧
        eulerObstructionLinearMap d c (fun b ↦ if b then 1 else 0) false = 0 := by
  refine ⟨⟨fun b ↦ if b then 1 else 0, fun b₁ b₂ ↦ if !b₁ && b₂ then 1 else 0,
    instIsPointedGradedStrataBool.isGradedStrata,
    (eulerObstructionLinearEquiv _ instIsPointedGradedStrataBool.isGradedStrata _).bijective,
    (kashiwaraPerverseIndexLinearEquiv _ instIsPointedGradedStrataBool.isGradedStrata _).bijective,
    ?_⟩,
    ⟨fun _ ↦ 0, fun _ _ ↦ 1,
      fun h ↦ Nat.lt_irrefl 0 (h (show false < true by decide)), ?_⟩⟩
  · rw [eulerObstructionLinearMap_apply, Fintype.sum_bool]
    rw [stratumEulerObstruction_of_lt instIsPointedGradedStrataBool.isGradedStrata _
      (by decide : false < true), Fintype.sum_bool]
    simp [stratumEulerObstruction_self]
  · rw [eulerObstructionLinearMap_apply, Fintype.sum_bool,
      stratumEulerObstruction_of_lt_raw _ _ (by decide : false < true), Fintype.sum_bool]
    simp

end Witnesses

end AlgebraicGeometry

end EulerObstruction
