module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Log
import Mathlib.Order.OrderIsoNat

/-!
# Symmetric Sequence Spaces, Fundamental Functions, and Classical Models

This module develops the theory of symmetric ($1$-unconditional, permutation-invariant,
normalized) complete quasi-normed and Banach scalar sequence spaces over `𝕜` (`[RCLike 𝕜]`),
their fundamental functions, Erdős's monotone completely multiplicative dichotomy, subsequence
contraction under injective reindexing, and the canonical classical sequence space models
$\ell^p(\mathbb{N}, \mathbb{K})$ ($0 < p < \infty$), $\ell^\infty(\mathbb{N}, \mathbb{K})$, and
$c_0(\mathbb{N}, \mathbb{K})$.

## Main definitions

* `PaperLib.SequenceSpace.SymmetricSequenceSpace`: bundled symmetric complete quasi-normed
  sequence space modeled as a `Submodule 𝕜 (ℕ → 𝕜)` with a $1$-unconditional,
  `Equiv.Perm ℕ`-invariant, normalized quasi-norm `qnorm`.
* `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsBanach`: genuine triangle-inequality predicate
  `∀ x y, X.qnorm (x + y) ≤ X.qnorm x + X.qnorm y`.
* `PaperLib.SequenceSpace.SymmetricSequenceSpace.fundamentalFn`: the fundamental function
  $\varphi_X(m) = \|\mathbf{1}_{\{0, \dots, m - 1\}}\|_X$.
* `PaperLib.SequenceSpace.lpSymmetricSpace`, `PaperLib.SequenceSpace.lInftySymmetricSpace`,
  `PaperLib.SequenceSpace.c0SymmetricSpace`: the canonical symmetric sequence spaces $\ell^p$
  ($0 < p < \infty$, including the quasi-Banach range $0 < p < 1$), $\ell^\infty$, and $c_0$.

## Main results

* `PaperLib.SequenceSpace.SymmetricSequenceSpace.qnorm_single`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.indicator_finset_mem`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.finsupp_mem`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.norm_apply_le_qnorm`: unit-vector normalization,
  finite support membership, and coordinate domination.
* `PaperLib.SequenceSpace.SymmetricSequenceSpace.comp_injective_mem`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsBanach.qnorm_comp_injective_le`: closure under
  pulling back along arbitrary injective maps `ι : ℕ → ℕ`, with norm bound `1` in the Banach
  regime.
* `PaperLib.SequenceSpace.SymmetricSequenceSpace.qnorm_indicator_finset_eq_fundamentalFn`:
  invariance of the fundamental function across all finite subsets of cardinality $m$.
* `PaperLib.SequenceSpace.erdos_monotone_multiplicative`: a nondecreasing completely
  multiplicative function $\varphi : \mathbb{N} \to \mathbb{R}$ with $\varphi(1) = 1$ is either
  identically $1$ on $\mathbb{N}_{\ge 1}$ or a pure power $m^{1/p}$ for some $p > 0$.

## References

* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977.
  DOI: 10.1007/978-3-642-66557-8.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge University Press,
  1984. DOI: 10.1017/cbo9780511662447.
* D. J. H. Garling, *On Symmetric Sequence Spaces*, Proc. London Math. Soc. (3) 16 (1966),
  85–106. DOI: 10.1112/plms/s3-16.1.85.
* M. Zippin, *On perfectly homogeneous bases in Banach spaces*, Israel J. Math. 4 (1966),
  265–272. DOI: 10.1007/bf02771642.
* P. Erdős, *On the Distribution Function of Additive Functions*, Ann. of Math. (2) 47 (1946),
  1–20. DOI: 10.2307/1969031.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace PaperLib.SequenceSpace

universe u

/-! ### Section 1: Symmetric quasi-Banach and Banach sequence spaces -/

/-- A symmetric ($1$-unconditional, permutation-invariant, normalized) complete quasi-normed
sequence space over a scalar field `𝕜` (`[RCLike 𝕜]`), modeled on a `𝕜`-linear subspace
`submodule : Submodule 𝕜 (ℕ → 𝕜)` of scalar sequences. -/
structure SymmetricSequenceSpace (𝕜 : Type u) [RCLike 𝕜] where
  /-- The underlying `𝕜`-linear subspace of scalar sequences `ℕ → 𝕜`. -/
  submodule : Submodule 𝕜 (ℕ → 𝕜)
  /-- The quasi-norm functional on `submodule`. -/
  qnorm : submodule → ℝ
  /-- The quasi-triangle constant of `qnorm`. -/
  quasiConst : ℝ
  /-- The quasi-triangle constant is at least `1`. -/
  one_le_quasiConst : 1 ≤ quasiConst
  /-- Nonnegativity of `qnorm`. -/
  qnorm_nonneg (x : submodule) : 0 ≤ qnorm x
  /-- Definite separation: `qnorm x = 0` if and only if `x = 0`. -/
  qnorm_eq_zero_iff (x : submodule) : qnorm x = 0 ↔ x = 0
  /-- Absolute homogeneity under scalar multiplication. -/
  qnorm_smul (c : 𝕜) (x : submodule) : qnorm (c • x) = ‖c‖ * qnorm x
  /-- Quasi-subadditivity with constant `quasiConst`. -/
  qnorm_add_le (x y : submodule) : qnorm (x + y) ≤ quasiConst * (qnorm x + qnorm y)
  /-- Lattice solidity (ideal property) of `submodule` in `ℕ → 𝕜`. -/
  solid_mem {x : submodule} {y : ℕ → 𝕜} (hy : ∀ k, ‖y k‖ ≤ ‖(x : ℕ → 𝕜) k‖) :
    y ∈ submodule
  /-- $1$-unconditional lattice monotonicity of `qnorm`. -/
  qnorm_mono {x y : submodule} (hxy : ∀ k, ‖(x : ℕ → 𝕜) k‖ ≤ ‖(y : ℕ → 𝕜) k‖) :
    qnorm x ≤ qnorm y
  /-- Invariance of `submodule` under coordinate permutations `σ : Equiv.Perm ℕ`. -/
  perm_mem (x : submodule) (σ : Equiv.Perm ℕ) :
    (fun k ↦ (x : ℕ → 𝕜) (σ k)) ∈ submodule
  /-- Isometric invariance of `qnorm` under coordinate permutations. -/
  qnorm_perm (x : submodule) (σ : Equiv.Perm ℕ) :
    qnorm ⟨fun k ↦ (x : ℕ → 𝕜) (σ k), perm_mem x σ⟩ = qnorm x
  /-- Membership of every standard unit coordinate vector `Pi.single k 1`. -/
  single_mem (k : ℕ) : Pi.single k (1 : 𝕜) ∈ submodule
  /-- Normalization `qnorm e_0 = 1` of the zeroth unit coordinate vector. -/
  qnorm_single_zero : qnorm ⟨Pi.single 0 1, single_mem 0⟩ = 1
  /-- Sequential completeness of `(submodule, qnorm)` with respect to `qnorm`-Cauchy sequences. -/
  complete :
    ∀ u : ℕ → submodule,
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, qnorm (u m - u n) < ε) →
      ∃ x : submodule, Tendsto (fun n ↦ qnorm (u n - x)) atTop (𝓝 0)

namespace SymmetricSequenceSpace

section BasicAPI

variable {𝕜 : Type u} [RCLike 𝕜] (X : SymmetricSequenceSpace 𝕜)

/-- Predicate asserting that `X.qnorm` satisfies the genuine triangle inequality (with constant
`1`), making `(X.submodule, X.qnorm)` a symmetric Banach sequence space. -/
def IsBanach : Prop :=
  ∀ x y : X.submodule, X.qnorm (x + y) ≤ X.qnorm x + X.qnorm y

theorem isBanach_def :
    X.IsBanach ↔ ∀ x y : X.submodule, X.qnorm (x + y) ≤ X.qnorm x + X.qnorm y :=
  (Iff.rfl)

@[grind =]
theorem isBanach_iff :
    X.IsBanach ↔ ∀ x y : X.submodule, X.qnorm (x + y) ≤ X.qnorm x + X.qnorm y :=
  (Iff.rfl)

/-- The quasi-triangle constant of a symmetric sequence space is strictly positive. -/
theorem quasiConst_pos : 0 < X.quasiConst :=
  zero_lt_one.trans_le X.one_le_quasiConst

@[simp, grind =]
theorem qnorm_zero : X.qnorm 0 = 0 :=
  (X.qnorm_eq_zero_iff 0).2 rfl

@[simp, grind =]
theorem qnorm_neg (x : X.submodule) : X.qnorm (-x) = X.qnorm x := by
  rw [← neg_one_smul 𝕜 x, X.qnorm_smul, norm_neg, norm_one, one_mul]

/-- Symmetry of distance `qnorm (x - y) = qnorm (y - x)`. -/
theorem qnorm_sub_comm (x y : X.submodule) : X.qnorm (x - y) = X.qnorm (y - x) := by
  rw [← X.qnorm_neg (x - y), neg_sub]

/-- Strict positivity of `qnorm` on nonzero vectors. -/
theorem qnorm_pos_iff {x : X.submodule} : 0 < X.qnorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (X.qnorm_nonneg x), ne_comm, Ne, X.qnorm_eq_zero_iff]

/-- Two elements with pointwise equal coordinate norms have equal `qnorm`. -/
theorem qnorm_eq_of_norm_eq {x y : X.submodule}
    (hxy : ∀ k, ‖(x : ℕ → 𝕜) k‖ = ‖(y : ℕ → 𝕜) k‖) :
    X.qnorm x = X.qnorm y :=
  le_antisymm (X.qnorm_mono fun k ↦ (hxy k).le) (X.qnorm_mono fun k ↦ (hxy k).ge)

/-- If `quasiConst = 1`, then `X` satisfies `IsBanach`. -/
theorem isBanach_of_quasiConst_eq_one (h : X.quasiConst = 1) : X.IsBanach := by
  intro x y
  simpa [h] using X.qnorm_add_le x y

/-- Finite-sum triangle inequality for a Banach symmetric sequence space. -/
theorem IsBanach.qnorm_sum_le {X : SymmetricSequenceSpace 𝕜} (hB : X.IsBanach)
    {ι : Type*} (s : Finset ι) (f : ι → X.submodule) :
    X.qnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, X.qnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hB _ _).trans (add_le_add le_rfl ih)

/-- Every scalar multiple `Pi.single k c` of a unit coordinate vector belongs to `X.submodule`. -/
theorem single_smul_mem (k : ℕ) (c : 𝕜) : Pi.single k c ∈ X.submodule := by
  have h : Pi.single k c = c • Pi.single k (1 : 𝕜) := by ext j; simp [Pi.single_apply]
  exact h ▸ X.submodule.smul_mem c (X.single_mem k)

/-- Every standard unit coordinate vector has `qnorm` equal to `1`. -/
@[simp, grind =]
theorem qnorm_single (k : ℕ) : X.qnorm ⟨Pi.single k 1, X.single_mem k⟩ = 1 := by
  have hperm := X.qnorm_perm ⟨Pi.single 0 1, X.single_mem 0⟩ (Equiv.swap 0 k)
  rw [X.qnorm_single_zero] at hperm
  refine Eq.trans ?_ hperm
  congr 1; ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · have hswap : Equiv.swap 0 k j ≠ 0 := fun h0 ↦ hjk (by simpa using congrArg (Equiv.swap 0 k) h0)
    simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hswap]

/-- Exact `qnorm` of a single-coordinate sequence `Pi.single k c`. -/
@[grind =]
theorem qnorm_single_smul (k : ℕ) (c : 𝕜) :
    X.qnorm ⟨Pi.single k c, X.single_smul_mem k c⟩ = ‖c‖ := by
  have h : (⟨Pi.single k c, X.single_smul_mem k c⟩ : X.submodule) =
      c • ⟨Pi.single k 1, X.single_mem k⟩ := by ext j; simp [Pi.single_apply]
  rw [h, X.qnorm_smul, X.qnorm_single, mul_one]

/-- The indicator sequence `(s : Set ℕ).indicator f` of any finite subset `s : Finset ℕ` belongs to
`X.submodule`. -/
theorem indicator_finset_mem (s : Finset ℕ) (f : ℕ → 𝕜) :
    (s : Set ℕ).indicator f ∈ X.submodule := by
  have h_eq : (s : Set ℕ).indicator f = ∑ k ∈ s, Pi.single k (f k) := by
    ext j; simp [Set.indicator_apply, Finset.sum_pi_single]
  exact h_eq ▸ X.submodule.sum_mem fun k _ ↦ X.single_smul_mem k (f k)

/-- Every finitely supported sequence belongs to `X.submodule`. -/
theorem finsupp_mem {x : ℕ → 𝕜} (hx : (Function.support x).Finite) : x ∈ X.submodule := by
  have h_eq : x = (hx.toFinset : Set ℕ).indicator x := by
    ext k
    by_cases hk : x k = 0
    · simp [hk]
    · rw [Set.indicator_of_mem (by simpa using hk)]
  exact h_eq ▸ X.indicator_finset_mem hx.toFinset x

/-- Pointwise coordinate domination: every coordinate of `x ∈ X.submodule` is bounded in norm by
`X.qnorm x`. -/
theorem norm_apply_le_qnorm (x : X.submodule) (k : ℕ) :
    ‖(x : ℕ → 𝕜) k‖ ≤ X.qnorm x := by
  have hle : ∀ j, ‖(Pi.single k ((x : ℕ → 𝕜) k) : ℕ → 𝕜) j‖ ≤ ‖(x : ℕ → 𝕜) j‖ := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Pi.single_eq_of_ne hjk]
  simpa [qnorm_single_smul] using
    X.qnorm_mono (x := ⟨Pi.single k ((x : ℕ → 𝕜) k), X.single_smul_mem k _⟩) (y := x) hle

/-- Convergence in `X.qnorm` implies pointwise convergence at every coordinate `k : ℕ`. -/
theorem tendsto_apply_of_tendsto_qnorm {u : ℕ → X.submodule} {x : X.submodule}
    (hu : Tendsto (fun n ↦ X.qnorm (u n - x)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ (u n : ℕ → 𝕜) k) atTop (𝓝 ((x : ℕ → 𝕜) k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ X.norm_apply_le_qnorm (u n - x) k) hu

end BasicAPI

/-! ### Section 2: Subsequence contraction along injective maps -/

section InjectiveContraction

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Given an injective map `ι : ℕ → ℕ` and a subset `A : Set ℕ` such that both `Aᶜ` and `(ι '' A)ᶜ`
are infinite, `ι` restricted to `A` extends to a global permutation of `ℕ` mapping `A` onto `ι '' A`
and `Aᶜ` onto `(ι '' A)ᶜ`. -/
private theorem exists_perm_extending_on_set {ι : ℕ → ℕ} (hι : Function.Injective ι)
    (A : Set ℕ) (hAc : Infinite ↥Aᶜ) (hBc : Infinite ↥(ι '' A)ᶜ) :
    ∃ π : Equiv.Perm ℕ, (∀ k ∈ A, π k = ι k) ∧ (∀ k ∉ A, π k ∉ ι '' A) := by
  classical
  let B : Set ℕ := ι '' A
  let e₁ : ↥A ≃ ↥B := Equiv.Set.image ι A hι
  let e₂ : ↥Aᶜ ≃ ↥Bᶜ :=
    (Nat.Subtype.orderIsoOfNat Aᶜ).toEquiv.symm.trans (Nat.Subtype.orderIsoOfNat Bᶜ).toEquiv
  let π : Equiv.Perm ℕ :=
    (Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl B))
  refine ⟨π, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · change Equiv.Set.sumCompl B ((Equiv.sumCongr e₁ e₂) ((Equiv.Set.sumCompl A).symm k)) = ι k
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hk]
    rfl
  · change Equiv.Set.sumCompl B ((Equiv.sumCongr e₁ e₂) ((Equiv.Set.sumCompl A).symm k)) ∉ B
    rw [Equiv.Set.sumCompl_symm_apply_of_notMem hk]
    exact (e₂ ⟨k, hk⟩).2

/-- If `A : Set ℕ` has infinite complement `Aᶜ` and `ι : ℕ → ℕ` is injective, then restricting
`k ↦ z (ι k)` to `A` belongs to `X.submodule` with `qnorm ≤ X.qnorm z`. -/
private theorem indicator_comp_injective_mem_and_le (X : SymmetricSequenceSpace 𝕜)
    (z : X.submodule) {ι : ℕ → ℕ} (hι : Function.Injective ι)
    (A : Set ℕ) (hAc : Infinite ↥Aᶜ) :
    ∃ hmem : A.indicator (fun k ↦ (z : ℕ → 𝕜) (ι k)) ∈ X.submodule,
      X.qnorm ⟨_, hmem⟩ ≤ X.qnorm z := by
  have hBc : Infinite ↥(ι '' A)ᶜ := by
    let f : ↥Aᶜ → ↥(ι '' A)ᶜ := fun x ↦
      ⟨ι x.1, by
        rintro ⟨a, ha, hia⟩
        exact x.2 (hι hia ▸ ha)⟩
    have hf : Function.Injective f := fun x y hxy ↦
      Subtype.ext (hι (congrArg Subtype.val hxy))
    exact Infinite.of_injective f hf
  obtain ⟨π, hπ_in, hπ_out⟩ := exists_perm_extending_on_set hι A hAc hBc
  let zB_seq : ℕ → 𝕜 := (ι '' A).indicator (z : ℕ → 𝕜)
  have hzB_le : ∀ m, ‖zB_seq m‖ ≤ ‖(z : ℕ → 𝕜) m‖ := by
    intro m
    by_cases hm : m ∈ ι '' A <;> simp [zB_seq, hm]
  let zB : X.submodule := ⟨zB_seq, X.solid_mem hzB_le⟩
  have h_eq : A.indicator (fun k ↦ (z : ℕ → 𝕜) (ι k)) = fun k ↦ (zB : ℕ → 𝕜) (π k) := by
    ext k
    by_cases hk : k ∈ A
    · have hmem : ι k ∈ ι '' A := ⟨k, hk, rfl⟩
      simp [zB, zB_seq, Set.indicator_of_mem hk, hπ_in k hk, Set.indicator_of_mem hmem]
    · simp [zB, zB_seq, Set.indicator_of_notMem hk, Set.indicator_of_notMem (hπ_out k hk)]
  have hmem : A.indicator (fun k ↦ (z : ℕ → 𝕜) (ι k)) ∈ X.submodule := by
    rw [h_eq]
    exact X.perm_mem zB π
  refine ⟨hmem, ?_⟩
  have hq : X.qnorm ⟨_, hmem⟩ = X.qnorm ⟨fun k ↦ (zB : ℕ → 𝕜) (π k), X.perm_mem zB π⟩ := by
    congr 1
    exact Subtype.ext h_eq
  rw [hq, X.qnorm_perm zB π]
  exact X.qnorm_mono (x := zB) (y := z) hzB_le

/-- Pulling back any sequence `z ∈ X.submodule` along an injective map `ι : ℕ → ℕ` remains in
`X.submodule`. -/
theorem comp_injective_mem (X : SymmetricSequenceSpace 𝕜) (z : X.submodule)
    {ι : ℕ → ℕ} (hι : Function.Injective ι) :
    (fun k ↦ (z : ℕ → 𝕜) (ι k)) ∈ X.submodule := by
  let E : Set ℕ := { k : ℕ | k % 2 = 0 }
  have hEc : Infinite ↥Eᶜ := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨2 * n + 1, ?_⟩ : ↥Eᶜ)) fun a b hab ↦ ?_
    · change ¬ ((2 * n + 1) % 2 = 0); omega
    · have := congrArg Subtype.val hab; dsimp at this; omega
  have hOc : Infinite ↥(Eᶜ)ᶜ := by
    rw [compl_compl]
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨2 * n, ?_⟩ : ↥E)) fun a b hab ↦ ?_
    · change (2 * n) % 2 = 0; omega
    · have := congrArg Subtype.val hab; dsimp at this; omega
  obtain ⟨hm₁, -⟩ := indicator_comp_injective_mem_and_le X z hι E hEc
  obtain ⟨hm₂, -⟩ := indicator_comp_injective_mem_and_le X z hι Eᶜ hOc
  have hsum : (fun k ↦ (z : ℕ → 𝕜) (ι k)) =
      E.indicator (fun k ↦ (z : ℕ → 𝕜) (ι k)) + Eᶜ.indicator (fun k ↦ (z : ℕ → 𝕜) (ι k)) := by
    ext k
    by_cases hk : k ∈ E <;> simp [hk]
  rw [hsum]
  exact X.submodule.add_mem hm₁ hm₂

/-- In a symmetric Banach sequence space, pulling back along any injective map `ι : ℕ → ℕ` is a
contraction of norm at most `1`: `X.qnorm (z ∘ ι) ≤ X.qnorm z`. -/
theorem IsBanach.qnorm_comp_injective_le {X : SymmetricSequenceSpace 𝕜} (hB : X.IsBanach)
    (z : X.submodule) {ι : ℕ → ℕ} (hι : Function.Injective ι) :
    X.qnorm ⟨fun k ↦ (z : ℕ → 𝕜) (ι k), X.comp_injective_mem z hι⟩ ≤ X.qnorm z := by
  set w : X.submodule := ⟨fun k ↦ (z : ℕ → 𝕜) (ι k), X.comp_injective_mem z hι⟩
  suffices h_all : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * X.qnorm w ≤ ((m + 1 : ℕ) : ℝ) * X.qnorm z by
    by_contra hlt; push Not at hlt
    have hdiff : 0 < X.qnorm w - X.qnorm z := sub_pos.2 hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (X.qnorm z / (X.qnorm w - X.qnorm z))
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hne
      · linarith [div_nonneg (X.qnorm_nonneg z) hdiff.le]
      · omega
    have hbound := h_all m hm1; push_cast at hbound
    linarith [(div_lt_iff₀ hdiff).1 hm]
  intro m hm
  let A : Fin (m + 1) → Set ℕ := fun j ↦ { k : ℕ | k % (m + 1) ≠ j.1 }
  have hAc : ∀ j : Fin (m + 1), Infinite ↥(A j)ᶜ := fun j ↦ by
    refine Infinite.of_injective
      (fun r : ℕ ↦ (⟨r * (m + 1) + j.1, ?_⟩ : ↥(A j)ᶜ)) fun a b hab ↦ ?_
    · simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
      have hj : j.1 < m + 1 := j.2
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
    · have hval := congrArg Subtype.val hab
      dsimp at hval
      have h1 : a * (m + 1) = b * (m + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  choose hmem hle using fun j : Fin (m + 1) ↦
    indicator_comp_injective_mem_and_le X z hι (A j) (hAc j)
  let wPart : Fin (m + 1) → X.submodule := fun j ↦ ⟨_, hmem j⟩
  have hsum_eq : (m : 𝕜) • w = ∑ j : Fin (m + 1), wPart j := by
    ext k
    simp only [SetLike.val_smul, Pi.smul_apply, Submodule.coe_sum, Finset.sum_apply, w, wPart]
    let j₀ : Fin (m + 1) := ⟨k % (m + 1), Nat.mod_lt k (by omega)⟩
    have hcard : (Finset.univ.filter fun j : Fin (m + 1) ↦ k ∈ A j) = Finset.univ.erase j₀ := by
      ext j
      simp [A, j₀, Fin.ext_iff, eq_comm]
    have hind : ∑ j : Fin (m + 1), (A j).indicator (fun n ↦ (z : ℕ → 𝕜) (ι n)) k =
        ∑ _ ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ k ∈ A j), (z : ℕ → 𝕜) (ι k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : k ∈ A j <;> simp [hj]
    rw [hind, hcard, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  calc
    (m : ℝ) * X.qnorm w = ‖(m : 𝕜)‖ * X.qnorm w := by rw [RCLike.norm_natCast]
    _ = X.qnorm ((m : 𝕜) • w) := (X.qnorm_smul (m : 𝕜) w).symm
    _ = X.qnorm (∑ j : Fin (m + 1), wPart j) := by rw [hsum_eq]
    _ ≤ ∑ j : Fin (m + 1), X.qnorm (wPart j) := hB.qnorm_sum_le Finset.univ wPart
    _ ≤ ∑ _j : Fin (m + 1), X.qnorm z := Finset.sum_le_sum fun j _ ↦ hle j
    _ = ((m + 1 : ℕ) : ℝ) * X.qnorm z := by simp [nsmul_eq_mul]

end InjectiveContraction

/-! ### Section 3: The fundamental function of a symmetric sequence space -/

section FundamentalFunction

variable {𝕜 : Type u} [RCLike 𝕜] (X : SymmetricSequenceSpace 𝕜)

/-- Any finite subset `s : Finset ℕ` can be carried onto `Finset.range s.card` by a permutation
`σ : Equiv.Perm ℕ`. -/
private theorem exists_perm_mem_range_iff (s : Finset ℕ) :
    ∃ σ : Equiv.Perm ℕ, ∀ k : ℕ, σ k ∈ Finset.range s.card ↔ k ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, fun k ↦ by simp⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih
    have ha_not : σ a ∉ Finset.range s.card := by
      rw [hσ]; exact ha
    have ha_ge : s.card ≤ σ a := by
      simpa [Finset.mem_range] using ha_not
    refine ⟨Equiv.swap s.card (σ a) * σ, fun k ↦ ?_⟩
    rw [Finset.card_insert_of_notMem ha, Finset.mem_range_succ_iff, Finset.mem_insert]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hka : k = a
    · subst hka
      simp
    · have hne_a : σ k ≠ σ a := σ.injective.ne hka
      by_cases hks : k ∈ s
      · have hlt : σ k < s.card := Finset.mem_range.1 ((hσ k).2 hks)
        have hne_c : σ k ≠ s.card := ne_of_lt hlt
        rw [Equiv.swap_apply_of_ne_of_ne hne_c hne_a]
        exact ⟨fun _ ↦ Or.inr hks, fun _ ↦ hlt.le⟩
      · have hge : s.card ≤ σ k := by
          have := (hσ k).not.2 hks
          simpa [Finset.mem_range] using this
        by_cases hkc : σ k = s.card
        · rw [hkc, Equiv.swap_apply_left]
          refine ⟨fun hle ↦ ?_, fun h ↦ absurd h (not_or.2 ⟨hka, hks⟩)⟩
          have heq : σ a = s.card := le_antisymm hle ha_ge
          exact absurd (hkc.trans heq.symm) hne_a
        · rw [Equiv.swap_apply_of_ne_of_ne hkc hne_a]
          have hgt : s.card < σ k := lt_of_le_of_ne hge (Ne.symm hkc)
          exact ⟨fun hle ↦ absurd (lt_of_lt_of_le hgt hle) (lt_irrefl _),
            fun h ↦ absurd h (not_or.2 ⟨hka, hks⟩)⟩

/-- The **fundamental function** $\varphi_X(m) = \|\mathbf{1}_{\{0, \dots, m - 1\}}\|_X$ of a
symmetric sequence space `X`. -/
noncomputable def fundamentalFn (m : ℕ) : ℝ :=
  X.qnorm ⟨(Finset.range m : Set ℕ).indicator 1, X.indicator_finset_mem (Finset.range m) 1⟩

theorem fundamentalFn_def (m : ℕ) :
    X.fundamentalFn m =
      X.qnorm ⟨(Finset.range m : Set ℕ).indicator 1,
        X.indicator_finset_mem (Finset.range m) 1⟩ :=
  (rfl)

@[simp, grind =]
theorem fundamentalFn_zero : X.fundamentalFn 0 = 0 := by
  rw [fundamentalFn_def]
  convert X.qnorm_zero
  ext k
  simp

@[simp, grind =]
theorem fundamentalFn_one : X.fundamentalFn 1 = 1 := by
  rw [fundamentalFn_def]
  convert X.qnorm_single_zero
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · simp [Pi.single_eq_of_ne hk]

/-- The fundamental function of `X` is nonnegative everywhere on `ℕ`. -/
theorem fundamentalFn_nonneg (m : ℕ) : 0 ≤ X.fundamentalFn m :=
  X.qnorm_nonneg _

/-- The fundamental function of `X` is monotone nondecreasing on `ℕ`. -/
theorem fundamentalFn_mono {m n : ℕ} (hmn : m ≤ n) :
    X.fundamentalFn m ≤ X.fundamentalFn n := by
  refine X.qnorm_mono fun k ↦ ?_
  by_cases hk : k < m
  · have hkn : k < n := lt_of_lt_of_le hk hmn
    simp [hk, hkn]
  · simp [hk]

/-- Monotonicity of `X.fundamentalFn` packaged as `Monotone X.fundamentalFn`. -/
theorem monotone_fundamentalFn : Monotone X.fundamentalFn :=
  fun _ _ hmn ↦ X.fundamentalFn_mono hmn

/-- For every `1 ≤ m`, `1 ≤ X.fundamentalFn m`. -/
theorem one_le_fundamentalFn {m : ℕ} (hm : 1 ≤ m) : 1 ≤ X.fundamentalFn m := by
  simpa [X.fundamentalFn_one] using X.fundamentalFn_mono hm

/-- The `X.qnorm` of the indicator `(s : Set ℕ).indicator 1` of any finite set `s : Finset ℕ`
depends only on its cardinality and equals `X.fundamentalFn s.card`. -/
@[simp, grind =]
theorem qnorm_indicator_finset_eq_fundamentalFn (s : Finset ℕ) :
    X.qnorm ⟨(s : Set ℕ).indicator 1, X.indicator_finset_mem s 1⟩ = X.fundamentalFn s.card := by
  obtain ⟨σ, hσ⟩ := exists_perm_mem_range_iff s
  let r : X.submodule :=
    ⟨(Finset.range s.card : Set ℕ).indicator 1, X.indicator_finset_mem (Finset.range s.card) 1⟩
  have h_eq : (⟨(s : Set ℕ).indicator 1, X.indicator_finset_mem s 1⟩ : X.submodule) =
      ⟨fun k ↦ (r : ℕ → 𝕜) (σ k), X.perm_mem r σ⟩ := by
    ext k
    by_cases hk : k ∈ s
    · have hσk : σ k < s.card := Finset.mem_range.1 ((hσ k).2 hk)
      simp [r, hk, hσk]
    · have hσk : ¬ σ k < s.card := by
        simpa [Finset.mem_range] using (hσ k).not.2 hk
      simp [r, hk, hσk]
  rw [h_eq, X.qnorm_perm]
  rfl

end FundamentalFunction

end SymmetricSequenceSpace

/-! ### Section 4: Erdős's monotone completely multiplicative theorem -/

/-- **Monotone completely multiplicative theorem** (Ostrowski–Erdős): if `φ : ℕ → ℝ` satisfies
`φ 1 = 1`, is monotone nondecreasing on `ℕ_{\ge 1}`, and is completely multiplicative on
`ℕ_{\ge 1}` (`φ (m * n) = φ m * φ n`), then either `φ m = 1` for all `m ≥ 1` or there exists
`p > 0` such that `φ m = m ^ (1 / p)` for all `m ≥ 1`. -/
theorem erdos_monotone_multiplicative {φ : ℕ → ℝ}
    (h1 : φ 1 = 1)
    (hmono : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → φ m ≤ φ n)
    (hmult : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → φ (m * n) = φ m * φ n) :
    (∀ m : ℕ, 1 ≤ m → φ m = 1) ∨
      ∃ p : ℝ, 0 < p ∧ ∀ m : ℕ, 1 ≤ m → φ m = (m : ℝ) ^ (1 / p) := by
  have hge1 : ∀ m : ℕ, 1 ≤ m → 1 ≤ φ m := fun m hm ↦ h1 ▸ hmono le_rfl hm
  have hpos : ∀ m : ℕ, 1 ≤ m → 0 < φ m := fun m hm ↦ zero_lt_one.trans_le (hge1 m hm)
  have hpow : ∀ (m : ℕ), 1 ≤ m → ∀ k : ℕ, φ (m ^ k) = φ m ^ k := by
    intro m hm k
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, hmult (m ^ k) m (Nat.one_le_pow k m hm) hm, ih, pow_succ]
  rcases eq_or_lt_of_le (hge1 2 (by omega)) with hφ2_eq | hφ2_gt
  · refine Or.inl fun m hm ↦ le_antisymm ?_ (hge1 m hm)
    calc
      φ m ≤ φ (2 ^ m) := hmono hm m.lt_two_pow_self.le
      _ = φ 2 ^ m := hpow 2 (by omega) m
      _ = 1 := by rw [← hφ2_eq, one_pow]
  · refine Or.inr ⟨Real.log 2 / Real.log (φ 2), ?_, ?_⟩
    · exact div_pos (Real.log_pos one_lt_two) (Real.log_pos hφ2_gt)
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlogφ2_pos : 0 < Real.log (φ 2) := Real.log_pos hφ2_gt
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp [h1]
      · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans hm2)
        have hdiff_zero :
            Real.log (φ m) * Real.log 2 - Real.log m * Real.log (φ 2) = 0 := by
          set D := Real.log (φ m) * Real.log 2 - Real.log m * Real.log (φ 2)
          suffices hbound : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * |D| ≤ Real.log 2 * Real.log (φ 2) by
            by_contra hD
            have hD_pos : 0 < |D| := abs_pos.2 hD
            obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log 2 * Real.log (φ 2)) / |D|)
            have hk1 : 1 ≤ k := by
              rcases eq_or_ne k 0 with rfl | _
              · linarith [div_pos (mul_pos hlog2_pos hlogφ2_pos) hD_pos]
              · omega
            linarith [(div_lt_iff₀ hD_pos).1 hk, hbound k hk1]
          intro k _
          have hmk_ne : m ^ k ≠ 0 := pow_ne_zero k (by omega)
          have hmk_ge1 : 1 ≤ m ^ k := Nat.one_le_pow k m hm
          set r : ℕ := Nat.log 2 (m ^ k)
          have hr_low : 2 ^ r ≤ m ^ k := Nat.pow_log_le_self 2 hmk_ne
          have hr_high : m ^ k ≤ 2 ^ (r + 1) := (Nat.lt_pow_succ_log_self (by decide) (m ^ k)).le
          have h2r_ge1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have hlog_m_low : (r : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log m := by
            have hcast : ((2 : ℝ) ^ r) ≤ (m : ℝ) ^ k := by exact_mod_cast hr_low
            have := Real.log_le_log (by positivity) hcast
            simpa [Real.log_pow] using this
          have hlog_m_high : (k : ℝ) * Real.log m ≤ ((r : ℝ) + 1) * Real.log 2 := by
            have hcast : (m : ℝ) ^ k ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast hr_high
            have := Real.log_le_log (by positivity) hcast
            simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using this
          have hφ_low : (r : ℝ) * Real.log (φ 2) ≤ (k : ℝ) * Real.log (φ m) := by
            have hle := hmono h2r_ge1 hr_low
            rw [hpow 2 (by omega) r, hpow m hm k] at hle
            have := Real.log_le_log (pow_pos (hpos 2 (by omega)) r) hle
            simpa [Real.log_pow] using this
          have hφ_high : (k : ℝ) * Real.log (φ m) ≤ ((r : ℝ) + 1) * Real.log (φ 2) := by
            have hle := hmono hmk_ge1 hr_high
            rw [hpow 2 (by omega) (r + 1), hpow m hm k] at hle
            have := Real.log_le_log (pow_pos (hpos m hm) k) hle
            simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using this
          have h1_ineq := mul_le_mul_of_nonneg_right hφ_high hlog2_pos.le
          have h2_ineq := mul_le_mul_of_nonneg_right hlog_m_low hlogφ2_pos.le
          have h3_ineq := mul_le_mul_of_nonneg_right hlog_m_high hlogφ2_pos.le
          have h4_ineq := mul_le_mul_of_nonneg_right hφ_low hlog2_pos.le
          have habs : |(k : ℝ) * D| ≤ Real.log 2 * Real.log (φ 2) := by
            rw [abs_le]
            constructor <;> dsimp [D] <;> nlinarith
          rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at habs
        have hlog_eq :
            Real.log (φ m) = Real.log m * (1 / (Real.log 2 / Real.log (φ 2))) := by
          have h2ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
          rw [one_div_div]
          apply mul_right_cancel₀ h2ne
          calc
            Real.log (φ m) * Real.log 2 = Real.log m * Real.log (φ 2) := sub_eq_zero.1 hdiff_zero
            _ = Real.log m * (Real.log (φ 2) / Real.log 2) * Real.log 2 := by
              rw [mul_assoc, div_mul_cancel₀ _ h2ne]
        rw [← Real.exp_log (hpos m hm), hlog_eq, Real.rpow_def_of_pos hm_pos]

/-! ### Section 5: Canonical classical symmetric sequence spaces (`ℓ^p`, `ℓ^∞`, `c_0`) -/

section CanonicalModels

/-- Submodule of `ℕ → 𝕜` consisting of sequences in `Memℓp · q`. -/
private def memℓpSubmodule (𝕜 : Type u) [RCLike 𝕜] (q : ℝ≥0∞) : Submodule 𝕜 (ℕ → 𝕜) where
  carrier := { x : ℕ → 𝕜 | Memℓp x q }
  zero_mem' := zero_memℓp
  add_mem' hx hy := hx.add hy
  smul_mem' c _ hx := hx.const_smul c

/-- Every unit sequence `Pi.single k 1` satisfies `Memℓp (Pi.single k 1) q`. -/
private theorem single_memℓp {𝕜 : Type u} [RCLike 𝕜] (q : ℝ≥0∞) (k : ℕ) :
    Memℓp (Pi.single k (1 : 𝕜) : ℕ → 𝕜) q :=
  (lp.single (E := fun _ : ℕ ↦ 𝕜) q k (1 : 𝕜)).2

/-- Finite-sum limit helper on `ℝ`. -/
private theorem tendsto_sum_finset_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Quasi-triangle inequality helper for `(∑' k, ‖x k‖ ^ p) ^ (1 / p)` across all `0 < p < ∞`:
constant `1` for `1 ≤ p` and `2 ^ (1 / p - 1)` for `0 < p < 1`. -/
private theorem lp_qnorm_add_le {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (x y : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) :
    ‖x + y‖ ≤ (if 1 ≤ p then 1 else (2 : ℝ) ^ (1 / p - 1)) * (‖x‖ + ‖y‖) := by
  have hpto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  by_cases hp1 : 1 ≤ p
  · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
    simpa [hp1] using norm_add_le x y
  · rw [ite_eq_right hp1]
    have hplt1 : p < 1 := not_le.1 hp1
    have hp_pos' : 0 < (ENNReal.ofReal p).toReal := by simpa [hpto] using hp
    have hsum_rpow : ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := by
      have hxy := lp.hasSum_norm hp_pos' (x + y)
      have hx := lp.hasSum_norm hp_pos' x
      have hy := lp.hasSum_norm hp_pos' y
      rw [hpto] at hxy hx hy
      refine hasSum_le (fun k ↦ ?_) hxy (hx.add hy)
      calc
        ‖(x + y) k‖ ^ p ≤ (‖x k‖ + ‖y k‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp.le
        _ ≤ ‖x k‖ ^ p + ‖y k‖ ^ p :=
          Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp.le hplt1.le
    have hq1 : 1 ≤ 1 / p := by
      rw [le_div_iff₀ hp]
      linarith
    let F : Fin 2 → ℝ := ![‖x‖ ^ p, ‖y‖ ^ p]
    have hF_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ F i := by
      intro i _
      fin_cases i
      · exact Real.rpow_nonneg (lp.norm_nonneg' x) _
      · exact Real.rpow_nonneg (lp.norm_nonneg' y) _
    have hconv := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hq1 hF_nonneg
    simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, F,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hconv
    have hrx : (‖x‖ ^ p) ^ p⁻¹ = ‖x‖ := by
      rw [← one_div, ← Real.rpow_mul (lp.norm_nonneg' x), mul_one_div_cancel hp.ne', Real.rpow_one]
    have hry : (‖y‖ ^ p) ^ p⁻¹ = ‖y‖ := by
      rw [← one_div, ← Real.rpow_mul (lp.norm_nonneg' y), mul_one_div_cancel hp.ne', Real.rpow_one]
    have hxy_nonneg : 0 ≤ ‖x + y‖ ^ p := Real.rpow_nonneg (lp.norm_nonneg' (x + y)) _
    have hinv_nonneg : 0 ≤ 1 / p := one_div_nonneg.2 hp.le
    calc
      ‖x + y‖ = (‖x + y‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (lp.norm_nonneg' (x + y)), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hxy_nonneg hsum_rpow hinv_nonneg
      _ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖x‖ + ‖y‖) := by
        simp only [one_div] at hconv ⊢
        rw [hrx, hry] at hconv
        exact hconv

/-- Completeness of `memℓpSubmodule 𝕜 (ENNReal.ofReal p)` for all `0 < p < ∞`. -/
private theorem lp_complete_aux {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (u : ℕ → memℓpSubmodule 𝕜 (ENNReal.ofReal p))
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∑' k : ℕ, ‖((u m - u n : memℓpSubmodule 𝕜 (ENNReal.ofReal p)) : ℕ → 𝕜) k‖ ^ p) ^ (1 / p) <
        ε) :
    ∃ x : memℓpSubmodule 𝕜 (ENNReal.ofReal p),
      Tendsto (fun n ↦ (∑' k : ℕ, ‖((u n - x : _) : ℕ → 𝕜) k‖ ^ p) ^ (1 / p)) atTop (𝓝 0) := by
  have hpto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos' : 0 < (ENNReal.ofReal p).toReal := by simpa [hpto] using hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  let v : ℕ → lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p) := fun n ↦ ⟨(u n).1, (u n).2⟩
  have hv_norm : ∀ m n,
      ‖v m - v n‖ =
        (∑' k : ℕ, ‖((u m - u n : memℓpSubmodule 𝕜 (ENNReal.ofReal p)) : ℕ → 𝕜) k‖ ^ p) ^
          (1 / p) := fun m n ↦ by
    rw [lp.norm_eq_tsum_rpow hp_pos' (v m - v n), hpto]
    rfl
  have hcauchy_coord : ∀ k : ℕ, CauchySeq fun n ↦ (u n : ℕ → 𝕜) k := by
    intro k
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (lp.norm_apply_le_norm hp_ne (v m - v n) k).trans_lt
      ((hv_norm m n).trans_lt (hN m hm n hn))
  choose x hx_lim using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy_coord k)
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  set K : ℝ := if 1 ≤ p then 1 else (2 : ℝ) ^ (1 / p - 1)
  set M : ℝ := K * (1 + ‖v N₀‖)
  have hK_pos : 0 < K := by
    dsimp [K]
    split_ifs with hp1
    · exact zero_lt_one
    · positivity
  have hv_bdd : ∀ m ≥ N₀, ‖v m‖ ≤ M := by
    intro m hm
    have hsub : ‖v m - v N₀‖ ≤ 1 := ((hv_norm m N₀).trans_lt (hN₀ m hm N₀ le_rfl)).le
    have heq : v m = (v m - v N₀) + v N₀ := by abel
    calc
      ‖v m‖ = ‖(v m - v N₀) + v N₀‖ := by rw [← heq]
      _ ≤ K * (‖v m - v N₀‖ + ‖v N₀‖) := lp_qnorm_add_le hp (v m - v N₀) (v N₀)
      _ ≤ K * (1 + ‖v N₀‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hsub le_rfl) hK_pos.le
  have hx_mem : Memℓp x (ENNReal.ofReal p) := by
    refine memℓp_gen' (C := M ^ p) fun s ↦ ?_
    rw [hpto]
    have htend : Tendsto (fun m ↦ ∑ k ∈ s, ‖(u m : ℕ → 𝕜) k‖ ^ p) atTop
        (𝓝 (∑ k ∈ s, ‖x k‖ ^ p)) :=
      tendsto_sum_finset_real s fun k _ ↦ ((hx_lim k).norm.rpow_const (Or.inr hp.le))
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N₀] with m hm
    calc
      ∑ k ∈ s, ‖(u m : ℕ → 𝕜) k‖ ^ p ≤ ‖v m‖ ^ p := by
        simpa [hpto] using lp.sum_rpow_le_norm_rpow hp_pos' (v m) s
      _ ≤ M ^ p := Real.rpow_le_rpow (lp.norm_nonneg' (v m)) (hv_bdd m hm) hp.le
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  let w : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p) := v n - ⟨x, hx_mem⟩
  have hw_norm : ‖w‖ =
      (∑' k : ℕ, ‖((u n - ⟨x, hx_mem⟩ : memℓpSubmodule 𝕜 (ENNReal.ofReal p)) : ℕ → 𝕜) k‖ ^ p) ^
        (1 / p) := by
    rw [lp.norm_eq_tsum_rpow hp_pos' w, hpto]
    rfl
  have hw_le : ‖w‖ ≤ ε / 2 := by
    refine lp.norm_le_of_forall_sum_le hp_pos' (half_pos hε).le fun s ↦ ?_
    rw [hpto]
    have htend : Tendsto (fun m ↦ ∑ k ∈ s, ‖(u n : ℕ → 𝕜) k - (u m : ℕ → 𝕜) k‖ ^ p) atTop
        (𝓝 (∑ k ∈ s, ‖(u n : ℕ → 𝕜) k - x k‖ ^ p)) :=
      tendsto_sum_finset_real s fun k _ ↦
        ((tendsto_const_nhds.sub (hx_lim k)).norm.rpow_const (Or.inr hp.le))
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    calc
      ∑ k ∈ s, ‖(u n : ℕ → 𝕜) k - (u m : ℕ → 𝕜) k‖ ^ p ≤ ‖v n - v m‖ ^ p := by
        simpa [hpto] using lp.sum_rpow_le_norm_rpow hp_pos' (v n - v m) s
      _ ≤ (ε / 2) ^ p :=
        Real.rpow_le_rpow (lp.norm_nonneg' _) ((hv_norm n m).trans_lt (hN n hn m hm)).le hp.le
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)]
  exact hw_norm.symm.trans_lt (hw_le.trans_lt (half_lt_self hε))

/-- Norm formula bridge between `lp` and `memℓpSubmodule`. -/
private theorem lp_norm_eq_tsum_sub {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (x : memℓpSubmodule 𝕜 (ENNReal.ofReal p)) :
    ‖(⟨x.1, x.2⟩ : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p))‖ =
      (∑' k : ℕ, ‖(x : ℕ → 𝕜) k‖ ^ p) ^ (1 / p) := by
  have hpto : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [lp.norm_eq_tsum_rpow hpto, ENNReal.toReal_ofReal hp.le]

/-- The canonical symmetric sequence space $\ell^p(\mathbb{N}, \mathbb{K})$ for any
$0 < p < \infty$, equipped with the quasi-norm `(∑' k, ‖x k‖ ^ p) ^ (1 / p)` and quasi-triangle
constant `1` for $1 \le p$ and $2^{1/p - 1}$ for $0 < p < 1$. -/
noncomputable def lpSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 0 < p) :
    SymmetricSequenceSpace 𝕜 where
  submodule := memℓpSubmodule 𝕜 (ENNReal.ofReal p)
  qnorm x := (∑' k : ℕ, ‖(x : ℕ → 𝕜) k‖ ^ p) ^ (1 / p)
  quasiConst := if 1 ≤ p then 1 else (2 : ℝ) ^ (1 / p - 1)
  one_le_quasiConst := by
    split_ifs with hp1
    · exact le_rfl
    · exact Real.one_le_rpow one_le_two (by rw [sub_nonneg, le_div_iff₀ hp]; linarith)
  qnorm_nonneg _ := Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _
  qnorm_eq_zero_iff x := by
    rw [← lp_norm_eq_tsum_sub hp x, lp.norm_eq_zero_iff]
    exact ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h),
      fun h ↦ Subtype.ext (congrArg Subtype.val h)⟩
  qnorm_smul c x := by
    rw [← lp_norm_eq_tsum_sub hp (c • x), ← lp_norm_eq_tsum_sub hp x]
    exact lp.norm_const_smul (ENNReal.ofReal_pos.2 hp).ne' ⟨x.1, x.2⟩
  qnorm_add_le x y := by
    rw [← lp_norm_eq_tsum_sub hp (x + y), ← lp_norm_eq_tsum_sub hp x, ← lp_norm_eq_tsum_sub hp y]
    exact lp_qnorm_add_le hp ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  solid_mem {x y} hy := Memℓp.mono' (show Memℓp (x : ℕ → 𝕜) (ENNReal.ofReal p) from x.2) hy
  qnorm_mono {x y} hxy := by
    rw [← lp_norm_eq_tsum_sub hp x, ← lp_norm_eq_tsum_sub hp y]
    exact lp.norm_mono (ENNReal.ofReal_pos.2 hp).ne' hxy
  perm_mem x σ := by
    have hpto : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
    change Memℓp (fun k ↦ (x : ℕ → 𝕜) (σ k)) (ENNReal.ofReal p)
    rw [memℓp_gen_iff hpto]
    exact σ.summable_iff.2 (Memℓp.summable hpto x.2)
  qnorm_perm x σ := by dsimp only; rw [σ.tsum_eq (fun k ↦ ‖(x : ℕ → 𝕜) k‖ ^ p)]
  single_mem k := single_memℓp (ENNReal.ofReal p) k
  qnorm_single_zero := by
    have hpto : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
    have h := lp.norm_single (E := fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal_pos.2 hp) 0 (1 : 𝕜)
    rwa [lp.norm_eq_tsum_rpow hpto, norm_one, ENNReal.toReal_ofReal hp.le] at h
  complete := lp_complete_aux hp

@[simp, grind =]
theorem mem_lpSymmetricSpace_iff {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p) {x : ℕ → 𝕜} :
    x ∈ (lpSymmetricSpace 𝕜 p hp).submodule ↔ Memℓp x (ENNReal.ofReal p) :=
  (Iff.rfl)

@[simp, grind =]
theorem lpSymmetricSpace_qnorm_apply {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (x : (lpSymmetricSpace 𝕜 p hp).submodule) :
    (lpSymmetricSpace 𝕜 p hp).qnorm x = (∑' k : ℕ, ‖(x : ℕ → 𝕜) k‖ ^ p) ^ (1 / p) :=
  (rfl)

/-- For $1 \le p < \infty$, `lpSymmetricSpace 𝕜 p hp` satisfies the genuine triangle inequality. -/
theorem isBanach_lpSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] {p : ℝ} (hp : 0 < p) (hp1 : 1 ≤ p) :
    (lpSymmetricSpace 𝕜 p hp).IsBanach := by
  refine SymmetricSequenceSpace.isBanach_of_quasiConst_eq_one _ ?_
  change (if 1 ≤ p then (1 : ℝ) else (2 : ℝ) ^ (1 / p - 1)) = 1
  exact ite_eq_left hp1

/-- Fundamental function of `lpSymmetricSpace 𝕜 p hp`: `0` at `0` and `m ^ (1 / p)` for `m ≥ 1`. -/
@[simp, grind =]
theorem fundamentalFn_lpSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (m : ℕ) :
    (lpSymmetricSpace 𝕜 p hp).fundamentalFn m =
      if m = 0 then 0 else (m : ℝ) ^ (1 / p) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm, SymmetricSequenceSpace.fundamentalFn_def, lpSymmetricSpace_qnorm_apply]
    have h_out : ∀ k ∉ Finset.range m,
        ‖((Finset.range m : Set ℕ).indicator (1 : ℕ → 𝕜)) k‖ ^ p = 0 := by
      intro k hk
      have hklt : ¬ k < m := by simpa [Finset.mem_range] using hk
      simp [hklt, Real.zero_rpow hp.ne']
    rw [tsum_eq_sum h_out]
    have h_in : ∀ k ∈ Finset.range m,
        ‖((Finset.range m : Set ℕ).indicator (1 : ℕ → 𝕜)) k‖ ^ p = 1 := by
      intro k hk
      have hklt : k < m := Finset.mem_range.1 hk
      simp [hklt]
    rw [Finset.sum_congr rfl h_in, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The canonical symmetric Banach sequence space $\ell^\infty(\mathbb{N}, \mathbb{K})$ of bounded
sequences equipped with the supremum norm `⨆ k, ‖x k‖`. -/
noncomputable def lInftySymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    SymmetricSequenceSpace 𝕜 where
  submodule := memℓpSubmodule 𝕜 ∞
  qnorm x := ⨆ k : ℕ, ‖(x : ℕ → 𝕜) k‖
  quasiConst := 1
  one_le_quasiConst := le_rfl
  qnorm_nonneg x := norm_nonneg (⟨x.1, x.2⟩ : lp (fun _ : ℕ ↦ 𝕜) ∞)
  qnorm_eq_zero_iff x := by
    let xlp : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨x.1, x.2⟩
    have h := @lp.norm_eq_zero_iff _ (fun _ : ℕ ↦ 𝕜) ∞ _ xlp
    rw [lp.norm_eq_ciSup] at h
    exact h.trans ⟨fun h0 ↦ Subtype.ext (congrArg Subtype.val h0),
      fun h0 ↦ Subtype.ext (congrArg Subtype.val h0)⟩
  qnorm_smul c x :=
    lp.norm_const_smul ENNReal.top_ne_zero (⟨x.1, x.2⟩ : lp (fun _ : ℕ ↦ 𝕜) ∞)
  qnorm_add_le x y := by
    have h := norm_add_le (⟨x.1, x.2⟩ : lp (fun _ : ℕ ↦ 𝕜) ∞) ⟨y.1, y.2⟩
    rw [one_mul]
    exact h
  solid_mem {x y} hy := Memℓp.mono' (show Memℓp (x : ℕ → 𝕜) ∞ from x.2) hy
  qnorm_mono {x y} hxy :=
    lp.norm_mono (p := ∞) ENNReal.top_ne_zero (x := ⟨x.1, x.2⟩) (y := ⟨y.1, y.2⟩) hxy
  perm_mem x σ := by
    change Memℓp (fun k ↦ (x : ℕ → 𝕜) (σ k)) ∞
    rw [memℓp_infty_iff]
    have hrange : (Set.range fun k ↦ ‖(x : ℕ → 𝕜) (σ k)‖) = Set.range fun k ↦ ‖(x : ℕ → 𝕜) k‖ :=
      σ.surjective.range_comp (fun k ↦ ‖(x : ℕ → 𝕜) k‖)
    rw [hrange]
    exact Memℓp.bddAbove x.2
  qnorm_perm x σ := σ.iSup_comp (g := fun k ↦ ‖(x : ℕ → 𝕜) k‖)
  single_mem k := single_memℓp ∞ k
  qnorm_single_zero := by
    have h := lp.norm_single (E := fun _ : ℕ ↦ 𝕜) ENNReal.zero_lt_top 0 (1 : 𝕜)
    rwa [lp.norm_eq_ciSup, norm_one] at h
  complete u hu := by
    let v : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun n ↦ ⟨(u n).1, (u n).2⟩
    have hcauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, lp.norm_eq_ciSup]
      exact hN m hm n hn
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨⟨f.1, f.2⟩, tendsto_iff_norm_sub_tendsto_zero.1 hf⟩

@[simp, grind =]
theorem mem_lInftySymmetricSpace_iff {𝕜 : Type u} [RCLike 𝕜] {x : ℕ → 𝕜} :
    x ∈ (lInftySymmetricSpace 𝕜).submodule ↔ Memℓp x ∞ :=
  (Iff.rfl)

@[simp, grind =]
theorem lInftySymmetricSpace_qnorm_apply {𝕜 : Type u} [RCLike 𝕜]
    (x : (lInftySymmetricSpace 𝕜).submodule) :
    (lInftySymmetricSpace 𝕜).qnorm x = ⨆ k : ℕ, ‖(x : ℕ → 𝕜) k‖ :=
  (rfl)

/-- `lInftySymmetricSpace 𝕜` is a symmetric Banach sequence space. -/
theorem isBanach_lInftySymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    (lInftySymmetricSpace 𝕜).IsBanach :=
  SymmetricSequenceSpace.isBanach_of_quasiConst_eq_one _ (rfl)

/-- Fundamental function of `lInftySymmetricSpace 𝕜`: `0` at `0` and `1` for all `m ≥ 1`. -/
@[simp, grind =]
theorem fundamentalFn_lInftySymmetricSpace (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) :
    (lInftySymmetricSpace 𝕜).fundamentalFn m = if m = 0 then 0 else 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm]
    refine le_antisymm ?_
      ((lInftySymmetricSpace 𝕜).one_le_fundamentalFn (Nat.one_le_iff_ne_zero.2 hm))
    rw [SymmetricSequenceSpace.fundamentalFn_def]
    exact lp.norm_le_of_forall_le (E := fun _ : ℕ ↦ 𝕜)
      (f := ⟨(Finset.range m : Set ℕ).indicator 1,
        (lInftySymmetricSpace 𝕜).indicator_finset_mem (Finset.range m) 1⟩)
      zero_le_one fun k ↦ by
        by_cases hk : k < m <;> simp [hk]

/-- Every sequence tending to `0` along `cofinite` is bounded (`Memℓp x ∞`). -/
private theorem memℓp_infty_of_tendsto_cofinite_zero {𝕜 : Type u} [RCLike 𝕜]
    {x : ℕ → 𝕜} (hx : Tendsto x cofinite (𝓝 0)) : Memℓp x ∞ :=
  memℓp_infty hx.norm.bddAbove_range_of_cofinite

/-- Submodule of `ℕ → 𝕜` consisting of null sequences (`Tendsto x cofinite (𝓝 0)`). -/
private def c0SubmoduleNat (𝕜 : Type u) [RCLike 𝕜] : Submodule 𝕜 (ℕ → 𝕜) where
  carrier := { x : ℕ → 𝕜 | Tendsto x cofinite (𝓝 0) }
  zero_mem' := tendsto_const_nhds
  add_mem' {a b} ha hb := by
    change Tendsto (fun k ↦ a k + b k) cofinite (𝓝 0); rw [← add_zero (0 : 𝕜)]; exact ha.add hb
  smul_mem' c {a} ha := by
    change Tendsto (fun k ↦ c • a k) cofinite (𝓝 0); rw [← smul_zero c]; exact ha.const_smul c

/-- The canonical symmetric Banach sequence space $c_0(\mathbb{N}, \mathbb{K})$ of sequences
vanishing at infinity (`Tendsto x cofinite (𝓝 0)`, equivalently `Tendsto x atTop (𝓝 0)`), equipped
with the supremum norm `⨆ k, ‖x k‖`. -/
noncomputable def c0SymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    SymmetricSequenceSpace 𝕜 where
  submodule := c0SubmoduleNat 𝕜
  qnorm x := ⨆ k : ℕ, ‖(x : ℕ → 𝕜) k‖
  quasiConst := 1
  one_le_quasiConst := le_rfl
  qnorm_nonneg x := (lInftySymmetricSpace 𝕜).qnorm_nonneg
    ⟨x.1, memℓp_infty_of_tendsto_cofinite_zero x.2⟩
  qnorm_eq_zero_iff x := by
    refine ((lInftySymmetricSpace 𝕜).qnorm_eq_zero_iff
      ⟨x.1, memℓp_infty_of_tendsto_cofinite_zero x.2⟩).trans ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · exact Subtype.ext (congrArg (fun z : (lInftySymmetricSpace 𝕜).submodule ↦ (z : ℕ → 𝕜)) h0)
    · exact Subtype.ext (congrArg (fun z : c0SubmoduleNat 𝕜 ↦ (z : ℕ → 𝕜)) h0)
  qnorm_smul c x := (lInftySymmetricSpace 𝕜).qnorm_smul c
    ⟨x.1, memℓp_infty_of_tendsto_cofinite_zero x.2⟩
  qnorm_add_le x y := (lInftySymmetricSpace 𝕜).qnorm_add_le
    ⟨x.1, memℓp_infty_of_tendsto_cofinite_zero x.2⟩ ⟨y.1, memℓp_infty_of_tendsto_cofinite_zero y.2⟩
  solid_mem {x y} hy := tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hy (tendsto_zero_iff_norm_tendsto_zero.1 x.2)
  qnorm_mono {x y} hxy := (lInftySymmetricSpace 𝕜).qnorm_mono
    (x := ⟨x.1, memℓp_infty_of_tendsto_cofinite_zero x.2⟩)
    (y := ⟨y.1, memℓp_infty_of_tendsto_cofinite_zero y.2⟩) hxy
  perm_mem x σ := x.2.comp σ.injective.tendsto_cofinite
  qnorm_perm x σ := σ.iSup_comp (g := fun k ↦ ‖(x : ℕ → 𝕜) k‖)
  single_mem k := by
    change Tendsto (Pi.single k (1 : 𝕜)) cofinite (𝓝 0)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(Set.finite_singleton k).compl_mem_cofinite] with j hj
    exact Pi.single_eq_of_ne hj 1
  qnorm_single_zero := (lInftySymmetricSpace 𝕜).qnorm_single_zero
  complete u hu := by
    obtain ⟨f, hf_norm⟩ := (lInftySymmetricSpace 𝕜).complete
      (fun n ↦ ⟨(u n).1, memℓp_infty_of_tendsto_cofinite_zero (u n).2⟩) hu
    refine ⟨⟨f.1, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩, hf_norm⟩
    obtain ⟨n, hn⟩ := (hf_norm.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ((Metric.tendsto_nhds.1 (u n).2) (ε / 2) (half_pos hε)).mono fun k hk ↦ ?_
    rw [dist_zero_right] at hk ⊢
    let d : (lInftySymmetricSpace 𝕜).submodule :=
      ⟨(u n).1, memℓp_infty_of_tendsto_cofinite_zero (u n).2⟩ - f
    have hdiff : ‖(f : ℕ → 𝕜) k - (u n : ℕ → 𝕜) k‖ ≤ (lInftySymmetricSpace 𝕜).qnorm d := by
      rw [norm_sub_rev]
      exact (lInftySymmetricSpace 𝕜).norm_apply_le_qnorm d k
    have hn' : (lInftySymmetricSpace 𝕜).qnorm d < ε / 2 := hn
    calc
      ‖(f : ℕ → 𝕜) k‖ = ‖((f : ℕ → 𝕜) k - (u n : ℕ → 𝕜) k) + (u n : ℕ → 𝕜) k‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖(f : ℕ → 𝕜) k - (u n : ℕ → 𝕜) k‖ + ‖(u n : ℕ → 𝕜) k‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hdiff.trans hn'.le) hk
      _ = ε := add_halves ε

@[simp, grind =]
theorem mem_c0SymmetricSpace_iff {𝕜 : Type u} [RCLike 𝕜] {x : ℕ → 𝕜} :
    x ∈ (c0SymmetricSpace 𝕜).submodule ↔ Tendsto x cofinite (𝓝 0) :=
  (Iff.rfl)

theorem mem_c0SymmetricSpace_iff_atTop {𝕜 : Type u} [RCLike 𝕜] {x : ℕ → 𝕜} :
    x ∈ (c0SymmetricSpace 𝕜).submodule ↔ Tendsto x atTop (𝓝 0) := by
  rw [mem_c0SymmetricSpace_iff, Nat.cofinite_eq_atTop]

@[simp, grind =]
theorem c0SymmetricSpace_qnorm_apply {𝕜 : Type u} [RCLike 𝕜]
    (x : (c0SymmetricSpace 𝕜).submodule) :
    (c0SymmetricSpace 𝕜).qnorm x = ⨆ k : ℕ, ‖(x : ℕ → 𝕜) k‖ :=
  (rfl)

/-- `c0SymmetricSpace 𝕜` is a symmetric Banach sequence space. -/
theorem isBanach_c0SymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    (c0SymmetricSpace 𝕜).IsBanach :=
  SymmetricSequenceSpace.isBanach_of_quasiConst_eq_one _ (rfl)

/-- Fundamental function of `c0SymmetricSpace 𝕜`: `0` at `0` and `1` for all `m ≥ 1`. -/
@[simp, grind =]
theorem fundamentalFn_c0SymmetricSpace (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) :
    (c0SymmetricSpace 𝕜).fundamentalFn m = if m = 0 then 0 else 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm]
    refine le_antisymm ?_
      ((c0SymmetricSpace 𝕜).one_le_fundamentalFn (Nat.one_le_iff_ne_zero.2 hm))
    rw [SymmetricSequenceSpace.fundamentalFn_def]
    exact lp.norm_le_of_forall_le (E := fun _ : ℕ ↦ 𝕜)
      (f := ⟨(Finset.range m : Set ℕ).indicator 1,
        memℓp_infty_of_tendsto_cofinite_zero
          ((c0SymmetricSpace 𝕜).indicator_finset_mem (Finset.range m) 1)⟩)
      zero_le_one fun k ↦ by by_cases hk : k < m <;> simp [hk]

/-- The constant-one sequence belongs to `lInftySymmetricSpace 𝕜` and does not belong to
`c0SymmetricSpace 𝕜`. -/
theorem constOne_mem_lInfty_and_notMem_c0 (𝕜 : Type u) [RCLike 𝕜] :
    (fun _ : ℕ ↦ (1 : 𝕜)) ∈ (lInftySymmetricSpace 𝕜).submodule ∧
      (fun _ : ℕ ↦ (1 : 𝕜)) ∉ (c0SymmetricSpace 𝕜).submodule :=
  ⟨mem_lInftySymmetricSpace_iff.2 one_memℓp_infty, fun h ↦
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (mem_c0SymmetricSpace_iff_atTop.1 h))⟩

end CanonicalModels

end PaperLib.SequenceSpace
