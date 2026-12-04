/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Dual-Number Thickening, Bézout Free Resolutions, and Rank-One Bockstein Descent

Commutative- and linear-algebraic infrastructure over the ring of dual numbers
$R[\varepsilon] = R \oplus R\varepsilon$ ($\varepsilon^2 = 0$, `DualNumber R`) for infinitesimal
deformations in Iwasawa theory:

1. **Integral thickening subrings $\mathcal{O}^{(n)}$ and $\mathcal{O}^{(\infty)}$**:
   `thickDualSubring O ϖ n`, `thickDualAlgebra`, monotonicity (`thickDualSubring_mono`), colimit
   `thickDualColimit O ϖ`, $G$-stable thickened lattices
   (`exists_thickDualSubring_stable_lattice`), and commensurability
   (`exists_thickDualSubring_lattice_commensurable`).
2. **Condition `(M)` and length-one free resolutions over Bézout dual numbers**:
   `IsDualConditionM R M`, tautological short exact characterization
   (`isDualConditionM_iff_exact_quot`), lifting resolutions across
   $R[\varepsilon] \twoheadrightarrow R$ (`exists_short_free_resolution_of_quot_resolution`),
   length-one and square torsion resolutions over Bézout domains
   (`exists_short_free_resolution_of_isDualConditionM`,
   `exists_square_free_resolution_of_isDualConditionM_of_isTorsion`), and determinant unit
   characterization (`det_dualMatrix_fst`, `isUnit_det_dualMatrix_iff`).
3. **Rank-one Bockstein descent over dual numbers**:
   Under $\dim_k \ker(\Phi_0) = 1$, $\ker(\Phi_0) \subseteq \varepsilon k[\varepsilon]^t
   \subseteq \mathrm{im}(\Phi_0)$ (`ker_le_eps_range_of_finrank_one`,
   `eps_range_le_range_of_finrank_one`), the canonical $k$-linear Bockstein map
   `dualBocksteinMap : ker(Φ₀) →ₗ[k] coker(Φ₀)` (`dualBocksteinMap_apply`), the adapted-basis
   determinant leading-term formula (`det_dualMatrix_adapted_fst`, `det_dualMatrix_adapted_snd`,
   `dual_bockstein_leading_term_formula`), and module-level Bockstein comparison
   (`module_bockstein_wellDefined`, `exists_resolution_bockstein_lift`).
4. **Concrete examples**:
   Examples over $\mathbb{Z}[\varepsilon]$ and $\mathbb{Q}[T][\varepsilon]$ illustrating
   condition `(M)`, rank-one scalar Bockstein descent, and nilpotent degeneracy.

## Main declarations

* `TauCeti.Iwasawa.thickDualSubring`, `TauCeti.Iwasawa.thickDualInl`,
  `TauCeti.Iwasawa.thickDualAlgebra`, `TauCeti.Iwasawa.thickDualFst`,
  `TauCeti.Iwasawa.thickDualSubring_mono`, `TauCeti.Iwasawa.thickDualColimit`,
  `TauCeti.Iwasawa.mem_thickDualColimit_iff`, `TauCeti.Iwasawa.thickDualLattice`,
  `TauCeti.Iwasawa.exists_thickDualSubring_stable_lattice`,
  `TauCeti.Iwasawa.exists_thickDualSubring_lattice_commensurable`.
* `TauCeti.Iwasawa.IsDualConditionM`, `TauCeti.Iwasawa.isDualConditionM_iff`,
  `TauCeti.Iwasawa.dualQuotEps`, `TauCeti.Iwasawa.dualEpsFromQuot`,
  `TauCeti.Iwasawa.isDualConditionM_iff_exact_quot`, `TauCeti.Iwasawa.isDualConditionM_of_free`,
  `TauCeti.Iwasawa.exists_short_free_resolution_of_quot_resolution`,
  `TauCeti.Iwasawa.exists_fin_basis_submodule_pi_of_isBezout`,
  `TauCeti.Iwasawa.exists_short_free_resolution_of_isDualConditionM`,
  `TauCeti.Iwasawa.exists_square_free_resolution_of_isDualConditionM_of_isTorsion`,
  `TauCeti.Iwasawa.det_dualMatrix_fst`, `TauCeti.Iwasawa.isUnit_det_dualMatrix_iff`.
* `TauCeti.Iwasawa.dualMapRingHom`, `TauCeti.Iwasawa.dualMatrixMap`,
  `TauCeti.Iwasawa.ker_le_eps_range_of_finrank_one`,
  `TauCeti.Iwasawa.eps_range_le_range_of_finrank_one`,
  `TauCeti.Iwasawa.dualBockstein_wellDefined`, `TauCeti.Iwasawa.dualBocksteinMap`,
  `TauCeti.Iwasawa.dualBocksteinMap_apply`, `TauCeti.Iwasawa.det_dualMatrix_adapted_fst`,
  `TauCeti.Iwasawa.det_dualMatrix_adapted_snd`, `TauCeti.Iwasawa.bockstein_block_det_eq_mul`,
  `TauCeti.Iwasawa.dual_bockstein_leading_term_formula`,
  `TauCeti.Iwasawa.module_bockstein_wellDefined`,
  `TauCeti.Iwasawa.exists_resolution_bockstein_lift`.
* `TauCeti.Iwasawa.isDualConditionM_int_dualNumber`,
  `TauCeti.Iwasawa.not_isDualConditionM_int_quot_eps`,
  `TauCeti.Iwasawa.ratPoly_scalar_bockstein_witness`,
  `TauCeti.Iwasawa.ratPoly_nilpotent_bockstein_failure`.
-/

@[expose] public section

open DualNumber TrivSqZeroExt

namespace TauCeti.Iwasawa

universe u v w

/-! ### Part 1: Integral thickening subrings $\mathcal{O}^{(n)}$ and $\mathcal{O}^{(\infty)}$ -/

section ThickDualSubring

variable {K : Type u} [CommRing K]

/-- The $n$-th integral thickening subring $\mathcal{O}^{(n)} \subseteq K[\varepsilon]$ of dual
numbers $a + b\varepsilon$ with $a \in \mathcal{O}$ and $\varpi^n b \in \mathcal{O}$. -/
def thickDualSubring (O : Subring K) (ϖ : K) (n : ℕ) : Subring (DualNumber K) where
  carrier := {x : DualNumber K | x.fst ∈ O ∧ ϖ ^ n * x.snd ∈ O}
  mul_mem' := fun {x y} hx hy ↦ ⟨O.mul_mem hx.1 hy.1, by
    simp only [DualNumber.snd_mul, mul_add]
    exact O.add_mem (by rw [mul_left_comm]; exact O.mul_mem hx.1 hy.2)
      (by rw [← mul_assoc]; exact O.mul_mem hx.2 hy.1)⟩
  one_mem' := ⟨O.one_mem, by simp [O.zero_mem]⟩
  add_mem' := fun {x y} hx hy ↦ ⟨O.add_mem hx.1 hy.1, by simpa [mul_add] using O.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨O.zero_mem, by simp [O.zero_mem]⟩
  neg_mem' := fun {x} hx ↦ ⟨O.neg_mem hx.1, by simpa [mul_neg] using O.neg_mem hx.2⟩

/-- Definitional carrier characterization of `thickDualSubring`. -/
theorem thickDualSubring_def (O : Subring K) (ϖ : K) (n : ℕ) :
    (thickDualSubring O ϖ n : Set (DualNumber K)) =
      {x : DualNumber K | x.fst ∈ O ∧ ϖ ^ n * x.snd ∈ O} := rfl

@[simp, grind =]
theorem mem_thickDualSubring_iff {O : Subring K} {ϖ : K} {n : ℕ} {x : DualNumber K} :
    x ∈ thickDualSubring O ϖ n ↔ x.fst ∈ O ∧ ϖ ^ n * x.snd ∈ O := Iff.rfl

/-- The canonical embedding `O →+* thickDualSubring O ϖ n` sending `a` to `inl a`. -/
def thickDualInl (O : Subring K) (ϖ : K) (n : ℕ) : O →+* thickDualSubring O ϖ n where
  toFun a := ⟨TrivSqZeroExt.inl a.1, a.2, by simp [O.zero_mem]⟩
  map_one' := Subtype.ext (by ext <;> simp)
  map_mul' _ _ := Subtype.ext (by ext <;> simp)
  map_zero' := Subtype.ext (by ext <;> simp)
  map_add' _ _ := Subtype.ext (by ext <;> simp)

@[simp, grind =]
theorem thickDualInl_val (O : Subring K) (ϖ : K) (n : ℕ) (a : O) :
    (thickDualInl O ϖ n a : DualNumber K) = TrivSqZeroExt.inl (a : K) := rfl

/-- The canonical `O`-algebra structure on `thickDualSubring O ϖ n`. -/
instance thickDualAlgebra (O : Subring K) (ϖ : K) (n : ℕ) :
    Algebra O (thickDualSubring O ϖ n) :=
  (thickDualInl O ϖ n).toAlgebra

/-- The augmentation projection `thickDualSubring O ϖ n →+* O` taking the scalar part. -/
def thickDualFst (O : Subring K) (ϖ : K) (n : ℕ) : thickDualSubring O ϖ n →+* O where
  toFun x := ⟨x.1.fst, x.2.1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp, grind =]
theorem thickDualFst_val (O : Subring K) (ϖ : K) (n : ℕ) (x : thickDualSubring O ϖ n) :
    (thickDualFst O ϖ n x : K) = x.1.fst := rfl

@[simp, grind =]
theorem thickDualFst_comp_inl (O : Subring K) (ϖ : K) (n : ℕ) (a : O) :
    thickDualFst O ϖ n (thickDualInl O ϖ n a) = a := Subtype.ext rfl

/-- Monotonicity of `thickDualSubring O ϖ n` in `n` whenever `ϖ ∈ O`. -/
theorem thickDualSubring_mono {O : Subring K} {ϖ : K} (hϖ : ϖ ∈ O) {m n : ℕ} (hmn : m ≤ n) :
    thickDualSubring O ϖ m ≤ thickDualSubring O ϖ n := by
  intro x hx; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine ⟨hx.1, ?_⟩
  rw [pow_add, mul_comm (ϖ ^ m), mul_assoc]
  exact O.mul_mem (O.pow_mem hϖ k) hx.2

/-- The directed colimit subring
$\mathcal{O}^{(\infty)} = \bigsqcup_{n \ge 0} \mathcal{O}^{(n)}$. -/
def thickDualColimit (O : Subring K) (ϖ : K) : Subring (DualNumber K) :=
  ⨆ n : ℕ, thickDualSubring O ϖ n

/-- Definitional characterization of `thickDualColimit`. -/
theorem thickDualColimit_def (O : Subring K) (ϖ : K) :
    thickDualColimit O ϖ = ⨆ n : ℕ, thickDualSubring O ϖ n := rfl

/-- Each level `thickDualSubring O ϖ n` lies inside `thickDualColimit O ϖ`. -/
theorem thickDualSubring_le_colimit (O : Subring K) (ϖ : K) (n : ℕ) :
    thickDualSubring O ϖ n ≤ thickDualColimit O ϖ :=
  le_iSup (thickDualSubring O ϖ) n

/-- Membership in `thickDualColimit O ϖ` when `ϖ ∈ O`. -/
theorem mem_thickDualColimit_iff {O : Subring K} {ϖ : K} (hϖ : ϖ ∈ O) {x : DualNumber K} :
    x ∈ thickDualColimit O ϖ ↔ ∃ n : ℕ, x ∈ thickDualSubring O ϖ n := by
  have hdir : Directed (· ≤ ·) (thickDualSubring O ϖ) := fun m n ↦
    ⟨max m n, thickDualSubring_mono hϖ (le_max_left m n),
      thickDualSubring_mono hϖ (le_max_right m n)⟩
  rw [thickDualColimit, Subring.mem_iSup_of_directed hdir]

/-- The `thickDualSubring O ϖ n`-submodule of `V` generated by a finite family `v`. -/
def thickDualLattice {V : Type v} [AddCommGroup V] [Module (DualNumber K) V]
    (O : Subring K) (ϖ : K) (n : ℕ) {r : ℕ} (v : Fin r → V) :
    Submodule (thickDualSubring O ϖ n) V :=
  Submodule.span (thickDualSubring O ϖ n) (Set.range v)

/-- Definitional characterization of `thickDualLattice`. -/
theorem thickDualLattice_def {V : Type v} [AddCommGroup V] [Module (DualNumber K) V]
    (O : Subring K) (ϖ : K) (n : ℕ) {r : ℕ} (v : Fin r → V) :
    thickDualLattice O ϖ n v = Submodule.span (thickDualSubring O ϖ n) (Set.range v) := rfl

/-- Membership in `thickDualLattice O ϖ n v`. -/
theorem mem_thickDualLattice_iff {V : Type v} [AddCommGroup V] [Module (DualNumber K) V]
    {O : Subring K} {ϖ : K} {n r : ℕ} {v : Fin r → V} {x : V} :
    x ∈ thickDualLattice O ϖ n v ↔
      ∃ c : Fin r → DualNumber K, (∀ i, c i ∈ thickDualSubring O ϖ n) ∧ ∑ i, c i • v i = x := by
  rw [thickDualLattice, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ (c i : DualNumber K), fun i ↦ (c i).2, hc⟩,
    fun ⟨c, hc, hsum⟩ ↦ ⟨fun i ↦ ⟨c i, hc i⟩, hsum⟩⟩

/-- If `b` is a `K[ε]`-basis of `V`, then `b` is `thickDualSubring O ϖ n`-linearly independent. -/
theorem linearIndependent_thickDualLattice {V : Type v} [AddCommGroup V]
    [Module (DualNumber K) V] {O : Subring K} {ϖ : K} {n r : ℕ}
    (b : Module.Basis (Fin r) (DualNumber K) V) :
    LinearIndependent (thickDualSubring O ϖ n)
      (fun i : Fin r ↦ (⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ : thickDualLattice O ϖ n b)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hval : ∑ j ∈ s, (c j : DualNumber K) • b j = 0 := by
    have h0 := congrArg (thickDualLattice O ϖ n b).subtype hc
    rw [map_sum, map_zero] at h0
    simpa only [Submodule.coe_smul_of_tower, Submodule.subtype_apply, Subring.smul_def] using h0
  exact Subtype.ext (linearIndependent_iff'.mp b.linearIndependent s (fun j ↦ (c j : DualNumber K))
    hval i hi)

/-- **Existence of $G$-stable thickened lattices.** Given a monoid $G$ acting $K[\varepsilon]$-
linearly on a finite free $K[\varepsilon]$-module $V$ with basis $b$, if the matrix entries of $G$
have scalar parts in $\mathcal{O}$ and $\varpi$-denominators uniformly bounded by $n$, then
`thickDualLattice O ϖ m b` is $G$-stable for every $m \ge n$ (when $\varpi \in \mathcal{O}$). -/
theorem exists_thickDualSubring_stable_lattice {G : Type w} [Monoid G]
    {V : Type v} [AddCommGroup V] [Module (DualNumber K) V] [DistribMulAction G V]
    [SMulCommClass G (DualNumber K) V] {O : Subring K} {ϖ : K} (hϖ : ϖ ∈ O) {r : ℕ}
    (b : Module.Basis (Fin r) (DualNumber K) V)
    (hfst : ∀ (g : G) (i j : Fin r), (b.repr (g • b i) j).fst ∈ O)
    (hsnd : ∃ n : ℕ, ∀ (g : G) (i j : Fin r), ϖ ^ n * (b.repr (g • b i) j).snd ∈ O) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ (g : G), ∀ x ∈ thickDualLattice O ϖ m b,
      g • x ∈ thickDualLattice O ϖ m b := by
  obtain ⟨n, hn⟩ := hsnd
  refine ⟨n, fun m hm g x hx ↦ ?_⟩
  rw [mem_thickDualLattice_iff] at hx ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  have hcoeff : ∀ i j : Fin r, b.repr (g • b i) j ∈ thickDualSubring O ϖ m := fun i j ↦
    thickDualSubring_mono hϖ hm ⟨hfst g i j, hn g i j⟩
  refine ⟨fun j ↦ ∑ i : Fin r, c i * b.repr (g • b i) j, fun j ↦
    Subring.sum_mem _ fun i _ ↦ (thickDualSubring O ϖ m).mul_mem (hc i) (hcoeff i j), ?_⟩
  rw [Finset.smul_sum]
  have hgb (i : Fin r) : g • (c i • b i) = ∑ j : Fin r, (c i * b.repr (g • b i) j) • b j := by
    rw [smul_comm]; conv_lhs => rw [← b.sum_repr (g • b i)]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm
  simp_rw [hgb]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul

/-- **Commensurability of thickened lattices.** If two $K[\varepsilon]$-bases $b_1, b_2$ of $V$
have change-of-basis matrices with scalar parts in $\mathcal{O}$ and finite $\varpi$-denominators,
then `thickDualLattice O ϖ s b₁ = thickDualLattice O ϖ s b₂` for some $s \ge \max(m, n)$. -/
theorem exists_thickDualSubring_lattice_commensurable
    {V : Type v} [AddCommGroup V] [Module (DualNumber K) V]
    {O : Subring K} {ϖ : K} (hϖ : ϖ ∈ O) {r : ℕ}
    (b₁ b₂ : Module.Basis (Fin r) (DualNumber K) V)
    (h12_fst : ∀ i j : Fin r, (b₂.repr (b₁ i) j).fst ∈ O)
    (h21_fst : ∀ i j : Fin r, (b₁.repr (b₂ i) j).fst ∈ O)
    (h12_snd : ∀ i j : Fin r, ∃ k : ℕ, ϖ ^ k * (b₂.repr (b₁ i) j).snd ∈ O)
    (h21_snd : ∀ i j : Fin r, ∃ k : ℕ, ϖ ^ k * (b₁.repr (b₂ i) j).snd ∈ O)
    (m n : ℕ) :
    ∃ s ≥ max m n, thickDualLattice O ϖ s b₁ = thickDualLattice O ϖ s b₂ := by
  have hle_of : ∀ (e₁ e₂ : Module.Basis (Fin r) (DualNumber K) V),
      (∀ i j, (e₂.repr (e₁ i) j).fst ∈ O) →
      (∀ i j, ∃ k, ϖ ^ k * (e₂.repr (e₁ i) j).snd ∈ O) →
      ∃ S : ℕ, ∀ s ≥ S, thickDualLattice O ϖ s e₁ ≤ thickDualLattice O ϖ s e₂ := by
    intro e₁ e₂ hfst hsnd
    choose k hk using hsnd
    refine ⟨Finset.univ.sup fun p : Fin r × Fin r ↦ k p.1 p.2, fun s hs ↦ ?_⟩
    rw [thickDualLattice, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_thickDualLattice_iff]
    exact ⟨fun j ↦ e₂.repr (e₁ i) j, fun j ↦ thickDualSubring_mono hϖ
      ((Finset.le_sup (f := fun p : Fin r × Fin r ↦ k p.1 p.2) (Finset.mem_univ (i, j))).trans hs)
      ⟨hfst i j, hk i j⟩, e₂.sum_repr (e₁ i)⟩
  obtain ⟨S₁, hS₁⟩ := hle_of b₁ b₂ h12_fst h12_snd
  obtain ⟨S₂, hS₂⟩ := hle_of b₂ b₁ h21_fst h21_snd
  let s := max (max m n) (max S₁ S₂)
  exact ⟨s, le_max_left _ _, le_antisymm
    (hS₁ s ((le_max_left S₁ S₂).trans (le_max_right _ _)))
    (hS₂ s ((le_max_right S₁ S₂).trans (le_max_right _ _)))⟩

end ThickDualSubring

/-! ### Part 2: Condition `(M)` and length-one free resolutions over Bézout dual numbers -/

section ConditionM

variable (R : Type u) [CommRing R]

/-- **Condition `(M)` for dual-number modules:**
$\ker(\varepsilon \cdot : M \to M) = \varepsilon M$. -/
class IsDualConditionM (M : Type v) [AddCommGroup M] [Module (DualNumber R) M] : Prop where
  ker_eps_eq_range :
    LinearMap.ker (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)) =
      LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R))

variable {R}

/-- Elementwise characterization of `IsDualConditionM R M`. -/
theorem isDualConditionM_iff {M : Type v} [AddCommGroup M] [Module (DualNumber R) M] :
    IsDualConditionM R M ↔
      ∀ x : M, (eps : DualNumber R) • x = 0 → ∃ y : M, (eps : DualNumber R) • y = x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨?_⟩⟩
  · have hx' : x ∈ LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)) := by
      rw [← h.ker_eps_eq_range]; exact hx
    simpa [LinearMap.mem_range, LinearMap.lsmul_apply] using hx'
  · ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.lsmul_apply]
    exact ⟨h x, fun ⟨y, hy⟩ ↦ by rw [← hy, ← mul_smul, eps_mul_eps, zero_smul]⟩

/-- The reduction modulo $\varepsilon$ of an $R[\varepsilon]$-module $M$: $M / \varepsilon M$. -/
abbrev dualQuotEps (M : Type v) [AddCommGroup M] [Module (DualNumber R) M] : Type v :=
  M ⧸ LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R))

/-- The canonical $R[\varepsilon]$-linear map $M / \varepsilon M \to M$ induced by multiplication
by $\varepsilon$. -/
def dualEpsFromQuot (M : Type v) [AddCommGroup M] [Module (DualNumber R) M] :
    dualQuotEps (R := R) M →ₗ[DualNumber R] M :=
  Submodule.liftQ (LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)))
    (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)) <| by
      rintro _ ⟨y, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, ← mul_smul, eps_mul_eps, zero_smul]

@[simp, grind =]
theorem dualEpsFromQuot_mk {M : Type v} [AddCommGroup M] [Module (DualNumber R) M] (x : M) :
    dualEpsFromQuot (R := R) M
      (Submodule.Quotient.mk
        (p := LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R))) x) =
      (eps : DualNumber R) • x := rfl

/-- **Tautological exact-sequence characterization of condition `(M)`.** An $R[\varepsilon]$-module
$M$ satisfies `IsDualConditionM R M` iff $0 \to M/\varepsilon M \xrightarrow{\varepsilon} M \to
M/\varepsilon M \to 0$ is short exact. -/
theorem isDualConditionM_iff_exact_quot {M : Type v} [AddCommGroup M] [Module (DualNumber R) M] :
    IsDualConditionM R M ↔
      Function.Injective (dualEpsFromQuot (R := R) M) ∧
        Function.Exact (dualEpsFromQuot (R := R) M)
          (Submodule.mkQ
            (LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)))) ∧
        Function.Surjective
          (Submodule.mkQ
            (LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)))) := by
  let q := Submodule.mkQ (LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)))
  have hrange : LinearMap.range (dualEpsFromQuot (R := R) M) = LinearMap.ker q := by
    rw [Submodule.ker_mkQ]; ext x; simp only [LinearMap.mem_range, LinearMap.lsmul_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ (by obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z; exact ⟨y, hz⟩),
      fun ⟨y, hy⟩ ↦ ⟨q y, hy⟩⟩
  have hexact : Function.Exact (dualEpsFromQuot (R := R) M) q := LinearMap.exact_iff.mpr hrange.symm
  have hsurj : Function.Surjective q := Submodule.mkQ_surjective _
  rw [isDualConditionM_iff]
  refine ⟨fun hM ↦ ⟨?_, hexact, hsurj⟩, fun ⟨hinj, _, _⟩ x hx ↦
    (Submodule.Quotient.mk_eq_zero _).mp (hinj (by rw [map_zero]; exact hx))⟩
  rw [injective_iff_map_eq_zero]
  intro z hz; obtain ⟨x, rfl⟩ := hsurj z; obtain ⟨y, hy⟩ := hM x hz
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, hy⟩

/-- `IsDualConditionM` is invariant under $R[\varepsilon]$-linear equivalences. -/
theorem isDualConditionM_congr {M : Type v} {N : Type w} [AddCommGroup M] [Module (DualNumber R) M]
    [AddCommGroup N] [Module (DualNumber R) N] (e : M ≃ₗ[DualNumber R] N) :
    IsDualConditionM R M ↔ IsDualConditionM R N := by
  simp only [isDualConditionM_iff]
  refine ⟨fun hM y hy ↦ ?_, fun hN x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hM (e.symm y) (by rw [← map_smul, hy, map_zero])
    exact ⟨e x, by rw [← map_smul, hx, LinearEquiv.apply_symm_apply]⟩
  · obtain ⟨y, hy⟩ := hN (e x) (by rw [← map_smul, hx, map_zero])
    exact ⟨e.symm y, by rw [← map_smul, hy, LinearEquiv.symm_apply_apply]⟩

/-- Every free $R[\varepsilon]$-module satisfies condition `(M)`. -/
instance isDualConditionM_of_free {M : Type v} [AddCommGroup M] [Module (DualNumber R) M]
    [Module.Free (DualNumber R) M] : IsDualConditionM R M := by
  rw [isDualConditionM_iff]
  let b := Module.Free.chooseBasis (DualNumber R) M
  intro x hx
  have hfst (i : Module.Free.ChooseBasisIndex (DualNumber R) M) : (b.repr x i).fst = 0 := by
    have hi := DFunLike.congr_fun (congrArg b.repr hx) i
    simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at hi
    simpa using congrArg TrivSqZeroExt.snd hi
  let y_repr : Module.Free.ChooseBasisIndex (DualNumber R) M →₀ DualNumber R :=
    (b.repr x).mapRange (fun r ↦ TrivSqZeroExt.inl r.snd) (by simp)
  refine ⟨b.repr.symm y_repr, ?_⟩
  apply b.repr.injective; refine Finsupp.ext fun i ↦ ?_
  have hy_repr : y_repr i = TrivSqZeroExt.inl (b.repr x i).snd := rfl
  simp only [map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [hy_repr]
  apply TrivSqZeroExt.ext <;> simp [hfst i]

private theorem eps_smul_eq_zero_on_quot {M : Type v} [AddCommGroup M] [Module (DualNumber R) M]
    (z : dualQuotEps (R := R) M) : (eps : DualNumber R) • z = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [← map_smul]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

private lemma dualNumber_eq_inl_add_eps_mul_inl (r : DualNumber R) :
    r = TrivSqZeroExt.inl r.fst + (eps : DualNumber R) * TrivSqZeroExt.inl r.snd := by
  ext <;> simp

private lemma fin_fun_eq_sum_single {A : Type*} [Semiring A] {n : ℕ} (v : Fin n → A) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : A) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

/-- **Length-one free resolution lifting over dual numbers.** Over a commutative ring $R$, if
$M$ satisfies `IsDualConditionM R M` (with compatible $R$-scalar tower) and $M/\varepsilon M$
admits an exact sequence $0 \to R^s \xrightarrow{f_1} R^t \xrightarrow{f_0} M/\varepsilon M \to 0$,
then $M$ admits a lifted exact sequence $0 \to R[\varepsilon]^s \xrightarrow{\Phi}
R[\varepsilon]^t \xrightarrow{\pi} M \to 0$. -/
theorem exists_short_free_resolution_of_quot_resolution
    {M : Type v} [AddCommGroup M] [Module (DualNumber R) M] [Module R M]
    [IsScalarTower R (DualNumber R) M] [IsDualConditionM R M] {s t : ℕ}
    {f₁ : (Fin s → R) →ₗ[R] (Fin t → R)} {f₀ : (Fin t → R) →ₗ[R] dualQuotEps (R := R) M}
    (hf₁ : Function.Injective f₁) (hexact : Function.Exact f₁ f₀)
    (hf₀ : Function.Surjective f₀) :
    ∃ (Φ : (Fin s → DualNumber R) →ₗ[DualNumber R] (Fin t → DualNumber R))
      (π : (Fin t → DualNumber R) →ₗ[DualNumber R] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π ∧
      (∀ (i : Fin t),
        Submodule.mkQ (LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)))
          (π (Pi.single i 1)) = f₀ (Pi.single i 1)) ∧
      (∀ (j : Fin s) (i : Fin t), (Φ (Pi.single j 1) i).fst = f₁ (Pi.single j 1) i) := by
  classical
  let q : M →ₗ[DualNumber R] dualQuotEps (R := R) M :=
    Submodule.mkQ (LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)))
  choose m₀ hm₀ using fun i : Fin t ↦ Submodule.mkQ_surjective _ (f₀ (Pi.single i 1))
  let π : (Fin t → DualNumber R) →ₗ[DualNumber R] M := Fintype.linearCombination (DualNumber R) m₀
  have hπ_single (i : Fin t) : π (Pi.single i 1) = m₀ i := by
    simp [π, Fintype.linearCombination_apply, Pi.single_apply]
  let r₀ : (Fin t → DualNumber R) → (Fin t → R) := fun v i ↦ (v i).fst
  let r₁ : (Fin s → DualNumber R) → (Fin s → R) := fun u j ↦ (u j).fst
  have hcomm₀ (v : Fin t → DualNumber R) : q (π v) = f₀ (r₀ v) := by
    conv_lhs => rw [fin_fun_eq_sum_single v]
    conv_rhs => rw [fin_fun_eq_sum_single (r₀ v)]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, hπ_single, hm₀, map_smul]
    conv_lhs => rw [dualNumber_eq_inl_add_eps_mul_inl (v i)]
    rw [add_smul, mul_smul, eps_smul_eq_zero_on_quot, add_zero, ← algebraMap_eq_inl,
      algebraMap_smul]
  have hlift (z : M) :
      ∃ (w : Fin t → DualNumber R) (y : M), (eps : DualNumber R) • y = z - π w := by
    obtain ⟨v, hv⟩ := hf₀ (q z)
    have hq0 : q (z - π (fun i ↦ TrivSqZeroExt.inl (v i))) = 0 := by
      rw [map_sub, hcomm₀]; change q z - f₀ v = 0; rw [hv, sub_self]
    refine ⟨fun i ↦ TrivSqZeroExt.inl (v i), ?_⟩
    simpa [LinearMap.mem_range, LinearMap.lsmul_apply] using
      (Submodule.Quotient.mk_eq_zero _).mp hq0
  have hπ_surj : Function.Surjective π := fun x ↦ by
    obtain ⟨w₀, y, hy⟩ := hlift x
    obtain ⟨w₁, z, hz⟩ := hlift y
    refine ⟨w₀ + (eps : DualNumber R) • w₁, ?_⟩
    rw [map_add, map_smul]
    have h_eps_y : (eps : DualNumber R) • y = (eps : DualNumber R) • π w₁ :=
      sub_eq_zero.mp (by rw [← smul_sub, ← hz, ← mul_smul, eps_mul_eps, zero_smul])
    rw [← h_eps_y, hy]; abel
  let g_vec (j : Fin s) : Fin t → DualNumber R := fun i ↦ TrivSqZeroExt.inl (f₁ (Pi.single j 1) i)
  have hg_in_eps (j : Fin s) : ∃ xj : M, (eps : DualNumber R) • xj = π (g_vec j) := by
    have hq0 : q (π (g_vec j)) = 0 := by
      rw [hcomm₀]; exact (hexact _).mpr ⟨Pi.single j 1, rfl⟩
    simpa [LinearMap.mem_range, LinearMap.lsmul_apply] using
      (Submodule.Quotient.mk_eq_zero _).mp hq0
  choose x_corr hx_corr using hg_in_eps
  choose y_corr hy_corr using fun j : Fin s ↦ hπ_surj (x_corr j)
  let Φ_vec (j : Fin s) : Fin t → DualNumber R := g_vec j - (eps : DualNumber R) • y_corr j
  let Φ : (Fin s → DualNumber R) →ₗ[DualNumber R] (Fin t → DualNumber R) :=
    Fintype.linearCombination (DualNumber R) Φ_vec
  have hΦ_single (j : Fin s) : Φ (Pi.single j 1) = Φ_vec j := by
    simp [Φ, Fintype.linearCombination_apply, Pi.single_apply]
  have hΦ_fst (j : Fin s) (i : Fin t) : (Φ (Pi.single j 1) i).fst = f₁ (Pi.single j 1) i := by
    rw [hΦ_single]; simp [Φ_vec, g_vec]
  have hcomm₁ (u : Fin s → DualNumber R) : r₀ (Φ u) = f₁ (r₁ u) := by
    ext i; conv_lhs => rw [fin_fun_eq_sum_single u]
    conv_rhs => rw [fin_fun_eq_sum_single (r₁ u)]
    rw [map_sum, map_sum]
    simp only [r₀, r₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fst_sum, map_smul, fst_mul,
      hΦ_fst]
  have hπΦ (u : Fin s → DualNumber R) : π (Φ u) = 0 := by
    rw [fin_fun_eq_sum_single u, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, map_smul, hΦ_single,
      show π (Φ_vec j) = 0 by simp only [Φ_vec, map_sub, map_smul, hy_corr, hx_corr, sub_self],
      smul_zero]
  have h_eps_of_fst_zero {n : ℕ} (v : Fin n → DualNumber R) (hv : ∀ i, (v i).fst = 0) :
      ∃ w : Fin n → DualNumber R, (eps : DualNumber R) • w = v :=
    ⟨fun i ↦ TrivSqZeroExt.inl (v i).snd, funext fun i ↦ by ext <;> simp [hv i]⟩
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨w, rfl⟩ := h_eps_of_fst_zero u
      (fun j ↦ congrFun (hf₁ (a₂ := 0) (by rw [← hcomm₁ u, hu, map_zero]; rfl)) j)
    have hΦw_fst : ∀ i, (Φ w i).fst = 0 := fun i ↦ by
      simpa using congrArg TrivSqZeroExt.snd (congrFun (by rw [← map_smul, hu] :
        (eps : DualNumber R) • Φ w = 0) i)
    obtain ⟨z, rfl⟩ := h_eps_of_fst_zero w
      (fun j ↦ congrFun (hf₁ (a₂ := 0) (by rw [← hcomm₁ w, map_zero]; exact funext hΦw_fst)) j)
    rw [← mul_smul, eps_mul_eps, zero_smul]
  have hΦπ_exact : Function.Exact Φ π := fun v ↦
    ⟨fun hv ↦ by
      obtain ⟨u₁, hu₁⟩ := (hexact (r₀ v)).mp (by rw [← hcomm₀, hv, map_zero])
      let u₁L : Fin s → DualNumber R := fun j ↦ TrivSqZeroExt.inl (u₁ j)
      obtain ⟨v', hv'⟩ := h_eps_of_fst_zero (v - Φ u₁L) fun i ↦ by
        have hi := congrFun (show r₀ (Φ u₁L) = r₀ v by rw [hcomm₁]; exact hu₁) i
        simp only [Pi.sub_apply, fst_sub, r₀] at hi ⊢; rw [hi, sub_self]
      obtain ⟨m', hm'⟩ := (isDualConditionM_iff.mp ‹IsDualConditionM R M›) (π v')
        (by rw [← map_smul, hv', map_sub, hv, hπΦ, sub_zero])
      obtain ⟨u₂, hu₂⟩ := (hexact (r₀ v')).mp (by
        rw [← hcomm₀]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m', hm'⟩)
      let u₂L : Fin s → DualNumber R := fun j ↦ TrivSqZeroExt.inl (u₂ j)
      obtain ⟨v'', hv''⟩ := h_eps_of_fst_zero (v' - Φ u₂L) fun i ↦ by
        have hi := congrFun (show r₀ (Φ u₂L) = r₀ v' by rw [hcomm₁]; exact hu₂) i
        simp only [Pi.sub_apply, fst_sub, r₀] at hi ⊢; rw [hi, sub_self]
      have heps_eq : (eps : DualNumber R) • v' = (eps : DualNumber R) • Φ u₂L :=
        sub_eq_zero.mp (by rw [← smul_sub, ← hv'', ← mul_smul, eps_mul_eps, zero_smul])
      exact ⟨u₁L + (eps : DualNumber R) • u₂L, by rw [map_add, map_smul, ← heps_eq, hv']; abel⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ hπΦ u⟩
  exact ⟨Φ, π, hΦ_inj, hΦπ_exact, hπ_surj, fun i ↦ by rw [hπ_single, hm₀], hΦ_fst⟩

/-- Over a Bézout domain $R$, every finitely generated submodule of $R^m$ is free of rank
$r \le m$. -/
theorem exists_fin_basis_submodule_pi_of_isBezout [IsDomain R]
    [IsBezout R] {m : ℕ} {N : Submodule R (Fin m → R)} (hN : N.FG) :
    ∃ r ≤ m, Nonempty (Module.Basis (Fin r) R N) := by
  induction m with
  | zero =>
    have hbot : N = ⊥ := Subsingleton.elim N ⊥
    subst hbot; exact ⟨0, le_rfl, ⟨Module.Basis.empty _⟩⟩
  | succ m ih =>
    let π : (Fin (m + 1) → R) →ₗ[R] R := LinearMap.proj (Fin.last m)
    let I : Ideal R := N.map π
    have hI_prin : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (hN.map π)
    let g : R := Submodule.IsPrincipal.generator I
    let eKer : ↥(LinearMap.ker π) ≃ₗ[R] (Fin m → R) :=
      { toFun := fun z i ↦ z.1 i.castSucc
        invFun := fun f ↦ ⟨Fin.snoc f 0, by simp [π, LinearMap.mem_ker]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun z ↦ by
          ext i; refine Fin.lastCases ?_ (fun j ↦ by simp) i
          have hz : z.1 (Fin.last m) = 0 := z.2; simp [hz]
        right_inv := fun f ↦ by ext j; simp }
    have hN_fin : Module.Finite R N := Module.Finite.iff_fg.mpr hN
    by_cases hg0 : g = 0
    · have hI_bot : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr hg0
      have hN_le : N ≤ LinearMap.ker π := fun z hz ↦ by
        have hπz : π z ∈ I := Submodule.mem_map_of_mem hz; rwa [hI_bot, Submodule.mem_bot] at hπz
      let N' := (N.comap (LinearMap.ker π).subtype).map eKer.toLinearMap
      let eN : N ≃ₗ[R] N' := (Submodule.comapSubtypeEquivOfLe hN_le).symm.trans
        ((N.comap (LinearMap.ker π).subtype).equivMapOfInjective eKer.toLinearMap eKer.injective)
      obtain ⟨r, hrm, ⟨b'⟩⟩ := ih (Module.Finite.iff_fg.mp (Module.Finite.equiv eN))
      exact ⟨r, hrm.trans (Nat.le_succ m), ⟨b'.map eN.symm⟩⟩
    · obtain ⟨y, hyN, hπy⟩ := Submodule.mem_map.mp (Submodule.IsPrincipal.generator_mem I)
      choose divG hdivG using fun x (hx : x ∈ I) ↦
        (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
      have hdivG_unique {x : R} (hx : x ∈ I) {c : R} (hc : x = c * g) : divG x hx = c :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by
          rw [sub_mul, ← smul_eq_mul, ← hdivG x hx, ← hc, sub_self])).resolve_right hg0)
      let K : Submodule R (Fin (m + 1) → R) := N ⊓ LinearMap.ker π
      let ρ_fun : N → K := fun z ↦
        ⟨z.1 - divG (π z.1) (Submodule.mem_map_of_mem z.2) • y,
          ⟨N.sub_mem z.2 (N.smul_mem _ hyN), by
            change π (z.1 - divG (π z.1) (Submodule.mem_map_of_mem z.2) • y) = 0
            rw [map_sub, map_smul, hπy, ← hdivG (π z.1) (Submodule.mem_map_of_mem z.2), sub_self]⟩⟩
      let ρ : N →ₗ[R] K :=
        { toFun := ρ_fun
          map_add' := fun z₁ z₂ ↦ by
            ext1
            have hc : divG (π (z₁.1 + z₂.1)) (Submodule.mem_map_of_mem (N.add_mem z₁.2 z₂.2)) =
                divG (π z₁.1) (Submodule.mem_map_of_mem z₁.2) +
                  divG (π z₂.1) (Submodule.mem_map_of_mem z₂.2) :=
              hdivG_unique _ (by
                rw [map_add, add_mul, ← smul_eq_mul, ← smul_eq_mul,
                  ← hdivG (π z₁.1) (Submodule.mem_map_of_mem z₁.2),
                  ← hdivG (π z₂.1) (Submodule.mem_map_of_mem z₂.2)])
            simp only [ρ_fun, Submodule.coe_add, hc, add_smul]; abel
          map_smul' := fun r z ↦ by
            ext1
            have hc : divG (π (r • z.1)) (Submodule.mem_map_of_mem (N.smul_mem r z.2)) =
                r * divG (π z.1) (Submodule.mem_map_of_mem z.2) :=
              hdivG_unique _ (by
                rw [map_smul, smul_eq_mul, mul_assoc]
                congr 1
                simpa [smul_eq_mul] using hdivG (π z.1) (Submodule.mem_map_of_mem z.2))
            simp only [ρ_fun, RingHom.id_apply, Submodule.coe_smul, hc, mul_smul, smul_sub] }
      have hρ_surj : Function.Surjective ρ := fun w ↦
        ⟨⟨w.1, w.2.1⟩, Subtype.ext (by
          have hc0 : divG (π w.1) (Submodule.mem_map_of_mem w.2.1) = 0 :=
            hdivG_unique _ (by rw [show π w.1 = 0 from w.2.2, zero_mul])
          simp [ρ, ρ_fun, hc0])⟩
      have hK_fin : Module.Finite R K := Module.Finite.of_surjective ρ hρ_surj
      let K' := (K.comap (LinearMap.ker π).subtype).map eKer.toLinearMap
      let eK : K ≃ₗ[R] K' :=
        (Submodule.comapSubtypeEquivOfLe (inf_le_right : K ≤ LinearMap.ker π)).symm.trans
          ((K.comap (LinearMap.ker π).subtype).equivMapOfInjective eKer.toLinearMap eKer.injective)
      obtain ⟨r', hr'm, ⟨bK'⟩⟩ := ih (Module.Finite.iff_fg.mp (Module.Finite.equiv eK))
      let bN : Module.Basis (Fin (r' + 1)) R N :=
        Module.Basis.mkFinConsOfLE y hyN (bK'.map eK.symm) inf_le_left
          (fun c x hx hcx ↦ by
            have hπ0 : π (c • y + x) = 0 := by rw [hcx, map_zero]
            rw [map_add, map_smul, hπy, show π x = 0 from hx.2, add_zero, smul_eq_mul] at hπ0
            exact (mul_eq_zero.mp hπ0).resolve_right hg0)
          (fun z hz ↦ ⟨-(divG (π z) (Submodule.mem_map_of_mem hz)),
            N.add_mem hz (N.smul_mem _ hyN), by
              change π (z + -(divG (π z) (Submodule.mem_map_of_mem hz)) • y) = 0
              rw [map_add, map_smul, neg_smul, hπy, ← hdivG (π z) (Submodule.mem_map_of_mem hz),
                add_neg_cancel]⟩)
      exact ⟨r' + 1, Nat.succ_le_succ hr'm, ⟨bN⟩⟩

private lemma lift_quot_presentation {M : Type v} [AddCommGroup M] [Module (DualNumber R) M]
    [Module R M] [IsScalarTower R (DualNumber R) M] [IsDualConditionM R M] {s t : ℕ}
    {K : Submodule R (Fin t → R)} (e : dualQuotEps (R := R) M ≃ₗ[R] (Fin t → R) ⧸ K)
    (bK : Module.Basis (Fin s) R K) :
    ∃ (Φ : (Fin s → DualNumber R) →ₗ[DualNumber R] (Fin t → DualNumber R))
      (π : (Fin t → DualNumber R) →ₗ[DualNumber R] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  let f₁ : (Fin s → R) →ₗ[R] (Fin t → R) := K.subtype ∘ₗ bK.equivFun.symm.toLinearMap
  let f₀ : (Fin t → R) →ₗ[R] dualQuotEps (R := R) M := e.symm.toLinearMap ∘ₗ K.mkQ
  have hexact : Function.Exact f₁ f₀ := by
    rw [LinearMap.exact_iff, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
      Submodule.ker_mkQ, LinearMap.range_comp_of_range_eq_top _ bK.equivFun.symm.range,
      Submodule.range_subtype]
  obtain ⟨Φ, π, hΦ, hΦπ, hπ, -, -⟩ := exists_short_free_resolution_of_quot_resolution
    (K.subtype_injective.comp bK.equivFun.symm.injective) hexact
    (e.symm.surjective.comp K.mkQ_surjective)
  exact ⟨Φ, π, hΦ, hΦπ, hπ⟩

/-- **Bézout length-one free resolution over dual numbers.** Over a Bézout domain $R$, every
$R[\varepsilon]$-module $M$ satisfying `IsDualConditionM R M` whose reduction $M/\varepsilon M$
is finitely presented over $R$ admits a length-one finite free resolution
$0 \to R[\varepsilon]^s \to R[\varepsilon]^t \to M \to 0$ with $s \le t$. -/
theorem exists_short_free_resolution_of_isDualConditionM [IsDomain R] [IsBezout R]
    {M : Type v} [AddCommGroup M] [Module (DualNumber R) M] [Module R M]
    [IsScalarTower R (DualNumber R) M] [IsDualConditionM R M]
    [Module.FinitePresentation R (dualQuotEps (R := R) M)] :
    ∃ (s t : ℕ) (Φ : (Fin s → DualNumber R) →ₗ[DualNumber R] (Fin t → DualNumber R))
      (π : (Fin t → DualNumber R) →ₗ[DualNumber R] M),
      s ≤ t ∧ Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  obtain ⟨t, K, e, hKfg⟩ := Module.FinitePresentation.exists_fin R (dualQuotEps (R := R) M)
  obtain ⟨s, hst, ⟨bK⟩⟩ := exists_fin_basis_submodule_pi_of_isBezout hKfg
  obtain ⟨Φ, π, hΦ, hΦπ, hπ⟩ := lift_quot_presentation e bK
  exact ⟨s, t, Φ, π, hst, hΦ, hΦπ, hπ⟩

/-- **Square free resolution for $R$-torsion modules satisfying condition `(M)`.** Over a Bézout
domain $R$, if $M$ satisfies `IsDualConditionM R M` and $M/\varepsilon M$ is finitely presented
and $R$-torsion, then $M$ admits a square length-one finite free resolution
$0 \to R[\varepsilon]^t \xrightarrow{\Phi} R[\varepsilon]^t \xrightarrow{\pi} M \to 0$. -/
theorem exists_square_free_resolution_of_isDualConditionM_of_isTorsion [IsDomain R] [IsBezout R]
    {M : Type v} [AddCommGroup M] [Module (DualNumber R) M] [Module R M]
    [IsScalarTower R (DualNumber R) M] [IsDualConditionM R M]
    [Module.FinitePresentation R (dualQuotEps (R := R) M)]
    (hT : Module.IsTorsion R (dualQuotEps (R := R) M)) :
    ∃ (t : ℕ) (Φ : (Fin t → DualNumber R) →ₗ[DualNumber R] (Fin t → DualNumber R))
      (π : (Fin t → DualNumber R) →ₗ[DualNumber R] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  obtain ⟨t, K, e, hKfg⟩ := Module.FinitePresentation.exists_fin R (dualQuotEps (R := R) M)
  obtain ⟨s, hst, ⟨bK⟩⟩ := exists_fin_basis_submodule_pi_of_isBezout hKfg
  have hK_fin : Module.Finite R K := Module.Finite.iff_fg.mpr hKfg
  have hst_eq : s = t := by
    have hK_tors : ∀ v : Fin t → R, ∃ a : nonZeroDivisors R, (a : R) • v ∈ K := fun v ↦ by
      obtain ⟨a, ha⟩ := hT (x := e.symm (K.mkQ v))
      refine ⟨a, (Submodule.Quotient.mk_eq_zero K).mp (e.symm.injective ?_)⟩
      change e.symm (K.mkQ ((a : R) • v)) = e.symm 0
      rw [map_zero, map_smul, map_smul]; exact ha
    choose a ha using fun i : Fin t ↦ hK_tors (Pi.single i 1)
    let A : nonZeroDivisors R := ∏ i : Fin t, a i
    let ψ : (Fin t → R) →ₗ[R] K :=
      { toFun := fun v ↦ ⟨(A : R) • v, by
          rw [fin_fun_eq_sum_single v, Finset.smul_sum]
          refine Submodule.sum_mem K fun i _ ↦ ?_
          have hdvd : (a i : R) ∣ (A : R) := by
            have hprod : ((∏ j : Fin t, a j : nonZeroDivisors R) : R) =
                ∏ j : Fin t, (a j : R) := map_prod (Submonoid.subtype (nonZeroDivisors R)) _ _
            simpa only [A, hprod] using
              Finset.dvd_prod_of_mem (fun j : Fin t ↦ (a j : R)) (Finset.mem_univ i)
          obtain ⟨c, hc⟩ := hdvd
          rw [smul_comm, hc, mul_comm, mul_smul]; exact K.smul_mem _ (K.smul_mem _ (ha i))⟩
        map_add' := fun u v ↦ Subtype.ext (smul_add _ u v)
        map_smul' := fun r v ↦ Subtype.ext (smul_comm _ r v) }
    have hψ_inj : Function.Injective ψ := fun u v huv ↦
      smul_right_injective (Fin t → R) (nonZeroDivisors.ne_zero A.2) (congrArg Subtype.val huv)
    have hle : t ≤ s := by
      have hcard := LinearIndependent.fintype_card_le_finrank (R := R) (M := K)
        ((Pi.basisFun R (Fin t)).linearIndependent.map' ψ (LinearMap.ker_eq_bot.mpr hψ_inj))
      have hfr : Module.finrank R K = s := by rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]
      simpa [hfr] using hcard
    omega
  subst hst_eq
  obtain ⟨Φ, π, hΦ, hΦπ, hπ⟩ := lift_quot_presentation e bK
  exact ⟨s, Φ, π, hΦ, hΦπ, hπ⟩

/-- Scalar part of the determinant of a matrix over `DualNumber R`. -/
@[simp, grind =]
theorem det_dualMatrix_fst {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (DualNumber R)) :
    M.det.fst = (M.map TrivSqZeroExt.fst).det :=
  (TrivSqZeroExt.fstHom R R R).toRingHom.map_det M

/-- A square matrix over `DualNumber R` has unit determinant iff its scalar part does over `R`. -/
theorem isUnit_det_dualMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (DualNumber R)) :
    IsUnit M.det ↔ IsUnit (M.map TrivSqZeroExt.fst).det := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, det_dualMatrix_fst]

end ConditionM

/-! ### Part 3: Rank-one Bockstein descent over dual numbers -/

section BocksteinDescent

variable {R : Type u} [CommRing R]

/-- The functorial ring homomorphism `DualNumber R →+* DualNumber S` induced by `ev : R →+* S`. -/
def dualMapRingHom {S : Type v} [CommRing S] (ev : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun x := TrivSqZeroExt.inl (ev x.fst) + TrivSqZeroExt.inr (ev x.snd)
  map_one' := by ext <;> simp
  map_mul' _ _ := by apply TrivSqZeroExt.ext <;> simp [map_mul, map_add]
  map_zero' := by ext <;> simp
  map_add' _ _ := by apply TrivSqZeroExt.ext <;> simp [map_add]

@[simp, grind =]
theorem dualMapRingHom_fst {S : Type v} [CommRing S] (ev : R →+* S) (x : DualNumber R) :
    (dualMapRingHom ev x).fst = ev x.fst := by simp [dualMapRingHom]

@[simp, grind =]
theorem dualMapRingHom_snd {S : Type v} [CommRing S] (ev : R →+* S) (x : DualNumber R) :
    (dualMapRingHom ev x).snd = ev x.snd := by simp [dualMapRingHom]

@[simp, grind =]
theorem dualMapRingHom_eps {S : Type v} [CommRing S] (ev : R →+* S) :
    dualMapRingHom ev (eps : DualNumber R) = (eps : DualNumber S) := by ext <;> simp

/-- Entrywise reduction of a matrix over `DualNumber R` along `ev : R →+* S`. -/
def dualMatrixMap {S : Type v} [CommRing S] {n : Type*}
    (ev : R →+* S) (M : Matrix n n (DualNumber R)) : Matrix n n (DualNumber S) :=
  M.map (dualMapRingHom ev)

/-- Determinant commutes with `dualMatrixMap`. -/
theorem det_dualMatrixMap {S : Type v} [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]
    (ev : R →+* S) (M : Matrix n n (DualNumber R)) :
    (dualMatrixMap ev M).det = dualMapRingHom ev M.det :=
  ((dualMapRingHom ev).map_det M).symm

private lemma finite_dualNumber_fin (k : Type*) [Field k] (t : ℕ) :
    Module.Finite k (Fin t → DualNumber k) := by
  let eDual : DualNumber k ≃ₗ[k] k × k :=
    { toFun := fun z ↦ (z.fst, z.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  have : Module.Finite k (DualNumber k) := Module.Finite.equiv eDual.symm
  infer_instance

/-- **Rank-one kernel containment.** Over a field $k$, if $\Phi_0 : V \to W$ is
$k[\varepsilon]$-linear with `IsDualConditionM k V` and $\dim_k \ker(\Phi_0) = 1$, then
$\ker(\Phi_0) \subseteq \varepsilon V$. -/
theorem ker_le_eps_range_of_finrank_one {k : Type u} [Field k]
    {V : Type v} {W : Type w} [AddCommGroup V] [Module (DualNumber k) V] [Module k V]
    [IsScalarTower k (DualNumber k) V] [IsDualConditionM k V]
    [AddCommGroup W] [Module (DualNumber k) W]
    (Φ₀ : V →ₗ[DualNumber k] W) [Module.Finite k (LinearMap.ker Φ₀)]
    (hdim : Module.finrank k (LinearMap.ker Φ₀) = 1) :
    LinearMap.ker Φ₀ ≤ LinearMap.range (LinearMap.lsmul (DualNumber k) V (eps : DualNumber k)) := by
  intro x hx
  have hepsx_ker : (eps : DualNumber k) • x ∈ LinearMap.ker Φ₀ := by
    rw [LinearMap.mem_ker, map_smul, LinearMap.mem_ker.mp hx, smul_zero]
  by_contra hnot
  have hepsx_ne : (eps : DualNumber k) • x ≠ 0 := fun h0 ↦
    hnot ((isDualConditionM_iff.mp ‹IsDualConditionM k V›) x h0)
  have hli : LinearIndependent k ![((⟨x, hx⟩ : LinearMap.ker Φ₀)), ⟨(eps : DualNumber k) • x,
      hepsx_ker⟩] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval : c 0 • x + c 1 • ((eps : DualNumber k) • x) = 0 := by
      simpa [Fin.sum_univ_two] using congrArg Subtype.val hc
    have hc0 : c 0 = 0 := by
      have heps := congrArg ((eps : DualNumber k) • ·) hval
      rw [smul_add, smul_zero, smul_comm (eps : DualNumber k) (c 0),
        smul_comm (eps : DualNumber k) (c 1), ← mul_smul, eps_mul_eps, zero_smul, smul_zero,
        add_zero] at heps
      exact (smul_eq_zero.mp heps).resolve_right hepsx_ne
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hval
      exact (smul_eq_zero.mp hval).resolve_right hepsx_ne
    intro i; fin_cases i <;> assumption
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hdim] at hle; omega

/-- **Rank-one cokernel containment.** Over a field $k$, if
$\Phi_0 : k[\varepsilon]^t \to k[\varepsilon]^t$ satisfies $\dim_k \ker(\Phi_0) = 1$, then
$\varepsilon k[\varepsilon]^t \subseteq \mathrm{im}(\Phi_0)$. -/
theorem eps_range_le_range_of_finrank_one {k : Type u} [Field k] {t : ℕ}
    (Φ₀ : (Fin t → DualNumber k) →ₗ[DualNumber k] (Fin t → DualNumber k))
    (hdim : Module.finrank k (LinearMap.ker Φ₀) = 1) :
    LinearMap.range
        (LinearMap.lsmul (DualNumber k) (Fin t → DualNumber k) (eps : DualNumber k)) ≤
      LinearMap.range Φ₀ := by
  have : Module.Finite k (Fin t → DualNumber k) := finite_dualNumber_fin k t
  let Φ₀k := Φ₀.restrictScalars k
  have hquot_dim : Module.finrank k ((Fin t → DualNumber k) ⧸ LinearMap.range Φ₀) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ₀k
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range Φ₀k)
    have hker : Module.finrank k (LinearMap.ker Φ₀k) = 1 := hdim
    change Module.finrank k ((Fin t → DualNumber k) ⧸ LinearMap.range Φ₀k) = 1; omega
  rintro _ ⟨v, rfl⟩; by_contra hnot
  let q := Submodule.mkQ (LinearMap.range Φ₀)
  have hqv_ne : q ((eps : DualNumber k) • v) ≠ 0 := fun h0 ↦
    hnot ((Submodule.Quotient.mk_eq_zero _).mp h0)
  have hli : ¬ LinearIndependent k ![q v, q ((eps : DualNumber k) • v)] := fun h ↦ by
    have hle := h.fintype_card_le_finrank; rw [Fintype.card_fin, hquot_dim] at hle; omega
  rw [Fintype.linearIndependent_iff] at hli; push Not at hli
  obtain ⟨c, hc, i, hi⟩ := hli
  have hrel : c 0 • q v + c 1 • q ((eps : DualNumber k) • v) = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h_eps_qv : (eps : DualNumber k) • q v = q ((eps : DualNumber k) • v) := (map_smul q _ v).symm
  have h_eps_qev : (eps : DualNumber k) • q ((eps : DualNumber k) • v) = 0 := by
    rw [← map_smul, ← mul_smul, eps_mul_eps, zero_smul, map_zero]
  have hc0 : c 0 = 0 := by
    have heps := congrArg ((eps : DualNumber k) • ·) hrel
    rw [smul_add, smul_zero, smul_comm (eps : DualNumber k) (c 0),
      smul_comm (eps : DualNumber k) (c 1), h_eps_qv, h_eps_qev, smul_zero, add_zero] at heps
    exact (smul_eq_zero.mp heps).resolve_right hqv_ne
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hrel; exact (smul_eq_zero.mp hrel).resolve_right hqv_ne
  fin_cases i <;> exact hi ‹_›

/-- **Well-definedness of the rank-one Bockstein map.** Any two lifts `(m'₁, n₁)` and `(m'₂, n₂)`
of the same class in `ker(Φ₀) ⊆ ε k[ε]^t` satisfying `M (ε m'ᵢ) = ε T nᵢ` agree modulo
`range(Φ₀) ⊔ ε k[ε]^t`. -/
theorem dualBockstein_wellDefined {k : Type v} [Field k] {t : ℕ}
    (ev : R →+* k) (T : R) (hT : ∀ x : R, ev x = 0 ↔ T ∣ x)
    (hT_reg : ∀ x : R, T * x = 0 → x = 0)
    (M : Matrix (Fin t) (Fin t) (DualNumber R))
    (m'₁ m'₂ n₁ n₂ : Fin t → DualNumber R)
    (hm_eq : ∀ i, ev (m'₁ i).fst = ev (m'₂ i).fst)
    (hn₁ : M.mulVec ((eps : DualNumber R) • m'₁) =
      (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n₁))
    (hn₂ : M.mulVec ((eps : DualNumber R) • m'₂) =
      (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n₂)) :
    (fun i ↦ dualMapRingHom ev (n₁ i)) - (fun i ↦ dualMapRingHom ev (n₂ i)) ∈
      LinearMap.range (dualMatrixMap ev M).mulVecLin ⊔
        LinearMap.range
          (LinearMap.lsmul (DualNumber k) (Fin t → DualNumber k) (eps : DualNumber k)) := by
  choose d hd using fun i : Fin t ↦
    (hT ((m'₁ i).fst - (m'₂ i).fst)).mp (by rw [map_sub, hm_eq, sub_self])
  have hsub : M.mulVec ((eps : DualNumber R) • (m'₁ - m'₂)) =
      (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • (n₁ - n₂)) := by
    rw [smul_sub, Matrix.mulVec_sub, hn₁, hn₂, smul_sub, smul_sub]
  have hsnd_eq (i : Fin t) :
      T * (∑ j : Fin t, (M i j).fst * d j) = T * ((n₁ i).fst - (n₂ i).fst) := by
    have hi := congrArg TrivSqZeroExt.snd (congrFun hsub i)
    have hL : (M.mulVec ((eps : DualNumber R) • (m'₁ - m'₂)) i).snd =
        ∑ j : Fin t, (M i j).fst * ((m'₁ j).fst - (m'₂ j).fst) := by
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, snd_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hL, show (((eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) •
      (n₁ - n₂))) i).snd = T * ((n₁ i).fst - (n₂ i).fst) by simp] at hi
    rw [Finset.mul_sum, ← hi]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j]; ring
  have hcancel (i : Fin t) : ∑ j : Fin t, (M i j).fst * d j = (n₁ i).fst - (n₂ i).fst :=
    sub_eq_zero.mp (hT_reg _ (by rw [mul_sub, hsnd_eq i, sub_self]))
  let d₀ : Fin t → DualNumber k := fun j ↦ TrivSqZeroExt.inl (ev (d j))
  have h_in_eps :
      ((fun i ↦ dualMapRingHom ev (n₁ i)) - (fun i ↦ dualMapRingHom ev (n₂ i))) -
        (dualMatrixMap ev M).mulVecLin d₀ ∈
        LinearMap.range
          (LinearMap.lsmul (DualNumber k) (Fin t → DualNumber k) (eps : DualNumber k)) := by
    refine ⟨fun i ↦ TrivSqZeroExt.inl (((dualMapRingHom ev (n₁ i) - dualMapRingHom ev (n₂ i)) -
      (dualMatrixMap ev M).mulVec d₀ i).snd), funext fun i ↦ TrivSqZeroExt.ext ?_ (by simp)⟩
    simp only [LinearMap.lsmul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, fst_mul, fst_eps,
      zero_mul, fst_sub, dualMapRingHom_fst, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      dualMatrixMap, Matrix.map_apply, fst_sum, d₀, fst_inl]
    have hmap := congrArg ev (hcancel i)
    simp only [map_sum, map_mul, map_sub] at hmap; rw [hmap, sub_self]
  have hdecomp :
      (fun i ↦ dualMapRingHom ev (n₁ i)) - (fun i ↦ dualMapRingHom ev (n₂ i)) =
        (dualMatrixMap ev M).mulVecLin d₀ +
          (((fun i ↦ dualMapRingHom ev (n₁ i)) - (fun i ↦ dualMapRingHom ev (n₂ i))) -
            (dualMatrixMap ev M).mulVecLin d₀) := by abel
  rw [hdecomp]; exact Submodule.add_mem_sup ⟨d₀, rfl⟩ h_in_eps

/-- Existence of a Bockstein lift `(m', n)` for any element of a one-dimensional kernel. -/
theorem exists_dualBockstein_lift {k : Type v} [Field k] {t : ℕ}
    (ev : R →+* k) (hev : Function.Surjective ev) (T : R) (hT : ∀ x : R, ev x = 0 ↔ T ∣ x)
    (M : Matrix (Fin t) (Fin t) (DualNumber R))
    (hdim : Module.finrank k (LinearMap.ker (dualMatrixMap ev M).mulVecLin) = 1)
    (x : LinearMap.ker (dualMatrixMap ev M).mulVecLin) :
    ∃ (m' n : Fin t → DualNumber R),
      (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev (m' i)) = x.1 ∧
      M.mulVec ((eps : DualNumber R) • m') =
        (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n) := by
  have : Module.Finite k (Fin t → DualNumber k) := finite_dualNumber_fin k t
  have : Module.Finite k (LinearMap.ker (dualMatrixMap ev M).mulVecLin) :=
    Module.Finite.of_injective
      ((LinearMap.ker (dualMatrixMap ev M).mulVecLin).subtype.restrictScalars k)
      Subtype.val_injective
  obtain ⟨m₀', hm₀'⟩ := ker_le_eps_range_of_finrank_one (dualMatrixMap ev M).mulVecLin hdim x.2
  choose r' hr' using fun j : Fin t ↦ hev (m₀' j).fst
  let m' : Fin t → DualNumber R := fun j ↦ TrivSqZeroExt.inl (r' j)
  have hm'_eq : (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev (m' i)) = x.1 := by
    rw [← hm₀']; funext i; apply TrivSqZeroExt.ext <;> simp [m', hr' i]
  have hdvd (i : Fin t) : T ∣ ∑ j : Fin t, (M i j).fst * r' j := by
    rw [← hT, map_sum]
    have hx0 := congrArg TrivSqZeroExt.snd (congrFun (LinearMap.mem_ker.mp x.2) i)
    rw [← hm'_eq] at hx0
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, dualMatrixMap, m', fst_sum,
      snd_sum, DualNumber.snd_mul, fst_mul, fst_eps, snd_eps, dualMapRingHom_fst, fst_inl]
      using hx0
  choose n_fst hn_fst using hdvd
  let n : Fin t → DualNumber R := fun i ↦ TrivSqZeroExt.inl (n_fst i)
  refine ⟨m', n, hm'_eq, funext fun i ↦ TrivSqZeroExt.ext ?_ ?_⟩
  · simp [Matrix.mulVec, dotProduct, m', fst_sum]
  · simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, snd_sum, DualNumber.snd_mul,
      fst_mul, fst_eps, snd_eps, zero_mul, one_mul, zero_add, m', n, fst_inl, snd_inl, mul_zero,
      add_zero]
    exact hn_fst i

private lemma dualBockstein_q_eq {k : Type v} [Field k] {t : ℕ}
    (ev : R →+* k) (T : R) (hT : ∀ x : R, ev x = 0 ↔ T ∣ x)
    (hT_reg : ∀ x : R, T * x = 0 → x = 0)
    (M : Matrix (Fin t) (Fin t) (DualNumber R))
    (hdim : Module.finrank k (LinearMap.ker (dualMatrixMap ev M).mulVecLin) = 1)
    {x : LinearMap.ker (dualMatrixMap ev M).mulVecLin}
    {m'₁ m'₂ n₁ n₂ : Fin t → DualNumber R}
    (hm₁ : (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev (m'₁ i)) = x.1)
    (hm₂ : (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev (m'₂ i)) = x.1)
    (hn₁ : M.mulVec ((eps : DualNumber R) • m'₁) =
      (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n₁))
    (hn₂ : M.mulVec ((eps : DualNumber R) • m'₂) =
      (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n₂)) :
    Submodule.mkQ (LinearMap.range (dualMatrixMap ev M).mulVecLin)
        (fun i ↦ dualMapRingHom ev (n₁ i)) =
      Submodule.mkQ (LinearMap.range (dualMatrixMap ev M).mulVecLin)
        (fun i ↦ dualMapRingHom ev (n₂ i)) := by
  let Φ₀ := (dualMatrixMap ev M).mulVecLin
  have hsup : LinearMap.range Φ₀ ⊔ LinearMap.range
      (LinearMap.lsmul (DualNumber k) (Fin t → DualNumber k) (eps : DualNumber k)) ≤
      LinearMap.range Φ₀ := sup_le le_rfl (eps_range_le_range_of_finrank_one Φ₀ hdim)
  have hm_eq : ∀ i, ev (m'₁ i).fst = ev (m'₂ i).fst := fun i ↦ by
    simpa using congrArg TrivSqZeroExt.snd (congrFun (hm₁.trans hm₂.symm) i)
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (hsup (dualBockstein_wellDefined ev T hT hT_reg M m'₁ m'₂ n₁ n₂ hm_eq hn₁ hn₂)))

/-- **The rank-one Bockstein linear map `B(Φ) : ker(Φ₀) →ₗ[k] coker(Φ₀)`.** -/
noncomputable def dualBocksteinMap {k : Type v} [Field k] {t : ℕ}
    (ev : R →+* k) (hev : Function.Surjective ev) (T : R)
    (hT : ∀ x : R, ev x = 0 ↔ T ∣ x) (hT_reg : ∀ x : R, T * x = 0 → x = 0)
    (M : Matrix (Fin t) (Fin t) (DualNumber R))
    (hdim : Module.finrank k (LinearMap.ker (dualMatrixMap ev M).mulVecLin) = 1) :
    LinearMap.ker (dualMatrixMap ev M).mulVecLin →ₗ[k]
      ((Fin t → DualNumber k) ⧸ LinearMap.range (dualMatrixMap ev M).mulVecLin) :=
  let liftM (x : LinearMap.ker (dualMatrixMap ev M).mulVecLin) :=
    (exists_dualBockstein_lift ev hev T hT M hdim x).choose
  let liftN (x : LinearMap.ker (dualMatrixMap ev M).mulVecLin) :=
    (exists_dualBockstein_lift ev hev T hT M hdim x).choose_spec.choose
  { toFun := fun x ↦
      Submodule.mkQ (LinearMap.range (dualMatrixMap ev M).mulVecLin)
        (fun i ↦ dualMapRingHom ev (liftN x i))
    map_add' := fun x y ↦ by
      have hliftM (z : LinearMap.ker (dualMatrixMap ev M).mulVecLin) :
          (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev (liftM z i)) = z.1 :=
        (exists_dualBockstein_lift ev hev T hT M hdim z).choose_spec.choose_spec.1
      have hliftN (z : LinearMap.ker (dualMatrixMap ev M).mulVecLin) :
          M.mulVec ((eps : DualNumber R) • liftM z) =
            (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • liftN z) :=
        (exists_dualBockstein_lift ev hev T hT M hdim z).choose_spec.choose_spec.2
      have hsum_m : (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev ((liftM x + liftM y) i)) =
          (x + y).1 := by
        change _ = x.1 + y.1; rw [← hliftM x, ← hliftM y]
        funext i; simp [map_add, mul_add]
      have hsum_n : M.mulVec ((eps : DualNumber R) • (liftM x + liftM y)) =
          (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • (liftN x + liftN y)) := by
        rw [smul_add, Matrix.mulVec_add, hliftN x, hliftN y, smul_add, smul_add]
      rw [dualBockstein_q_eq ev T hT hT_reg M hdim (hliftM (x + y)) hsum_m (hliftN (x + y)) hsum_n]
      have hadd : (fun i ↦ dualMapRingHom ev ((liftN x + liftN y) i)) =
          (fun i ↦ dualMapRingHom ev (liftN x i)) +
            (fun i ↦ dualMapRingHom ev (liftN y i)) := by
        funext i; simp [map_add]
      rw [hadd]
      exact map_add (Submodule.mkQ (LinearMap.range (dualMatrixMap ev M).mulVecLin)) _ _
    map_smul' := fun c x ↦ by
      have hliftM (z : LinearMap.ker (dualMatrixMap ev M).mulVecLin) :
          (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev (liftM z i)) = z.1 :=
        (exists_dualBockstein_lift ev hev T hT M hdim z).choose_spec.choose_spec.1
      have hliftN (z : LinearMap.ker (dualMatrixMap ev M).mulVecLin) :
          M.mulVec ((eps : DualNumber R) • liftM z) =
            (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • liftN z) :=
        (exists_dualBockstein_lift ev hev T hT M hdim z).choose_spec.choose_spec.2
      obtain ⟨cR, hcR⟩ := hev c
      let cD : DualNumber R := TrivSqZeroExt.inl cR
      have hsmul_m : (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev ((cD • liftM x) i)) =
          (c • x).1 := by
        change _ = c • x.1; rw [← hliftM x]
        funext i; apply TrivSqZeroExt.ext
        · simp [cD]
        · simp only [Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul, fst_eps, snd_eps, zero_mul,
            one_mul, zero_add, dualMapRingHom_fst, fst_mul, cD, fst_inl, map_mul, hcR,
            TrivSqZeroExt.snd_smul]
      have hsmul_n : M.mulVec ((eps : DualNumber R) • (cD • liftM x)) =
          (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • (cD • liftN x)) := by
        rw [smul_comm (eps : DualNumber R) cD, Matrix.mulVec_smul, hliftN x,
          smul_comm cD (eps : DualNumber R), smul_comm cD (TrivSqZeroExt.inl T : DualNumber R)]
      rw [dualBockstein_q_eq ev T hT hT_reg M hdim (hliftM (c • x)) hsmul_m (hliftN (c • x))
        hsmul_n, RingHom.id_apply]
      have hfun : (fun i ↦ dualMapRingHom ev ((cD • liftN x) i)) =
          (TrivSqZeroExt.inl c : DualNumber k) • (fun i ↦ dualMapRingHom ev (liftN x i)) := by
        funext i; apply TrivSqZeroExt.ext <;> simp [cD, hcR]
      rw [hfun, map_smul, ← algebraMap_eq_inl, algebraMap_smul] }

/-- Evaluation characterization of `dualBocksteinMap` on any valid lift `(m', n)`. -/
theorem dualBocksteinMap_apply {k : Type v} [Field k] {t : ℕ}
    (ev : R →+* k) (hev : Function.Surjective ev) (T : R)
    (hT : ∀ x : R, ev x = 0 ↔ T ∣ x) (hT_reg : ∀ x : R, T * x = 0 → x = 0)
    (M : Matrix (Fin t) (Fin t) (DualNumber R))
    (hdim : Module.finrank k (LinearMap.ker (dualMatrixMap ev M).mulVecLin) = 1)
    (x : LinearMap.ker (dualMatrixMap ev M).mulVecLin)
    (m' n : Fin t → DualNumber R)
    (hm : (eps : DualNumber k) • (fun i ↦ dualMapRingHom ev (m' i)) = x.1)
    (hn : M.mulVec ((eps : DualNumber R) • m') =
      (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n)) :
    dualBocksteinMap ev hev T hT hT_reg M hdim x =
      Submodule.mkQ (LinearMap.range (dualMatrixMap ev M).mulVecLin)
        (fun i ↦ dualMapRingHom ev (n i)) := by
  let h := exists_dualBockstein_lift ev hev T hT M hdim x
  exact dualBockstein_q_eq ev T hT hT_reg M hdim h.choose_spec.choose_spec.1 hm
    h.choose_spec.choose_spec.2 hn

/-- **Adapted-basis scalar determinant formula.** If row `0` of `M.map fst` is divisible by `T`
with quotient `a_star`, then `M.det.fst = T * ((M.map fst).updateRow 0 a_star).det`. -/
theorem det_dualMatrix_adapted_fst {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber R))
    (T : R) (a_star : Fin (n + 1) → R)
    (hrow0 : ∀ j : Fin (n + 1), (M 0 j).fst = T * a_star j) :
    M.det.fst = T * ((M.map TrivSqZeroExt.fst).updateRow 0 a_star).det := by
  rw [det_dualMatrix_fst]
  have hM : M.map TrivSqZeroExt.fst =
      ((M.map TrivSqZeroExt.fst).updateRow 0 a_star).updateRow 0 (T • a_star) := by
    ext i j; by_cases hi : i = 0
    · subst hi; simp [hrow0 j]
    · simp [hi]
  conv_lhs => rw [hM]
  rw [Matrix.det_updateRow_smul]
  congr 1; congr 1; ext i j; by_cases hi : i = 0 <;> simp [hi]

private lemma intCast_dualNumber_fst {S : Type v} [CommRing S] (z : ℤ) :
    ((z : DualNumber S)).fst = (z : S) :=
  DFunLike.congr_fun
    (Subsingleton.elim
      ((TrivSqZeroExt.fstHom S S S).toRingHom.comp (Int.castRingHom (DualNumber S)))
      (Int.castRingHom S)) z

private lemma intCast_dualNumber_snd {S : Type v} [CommRing S] (z : ℤ) :
    ((z : DualNumber S)).snd = 0 := by
  have h := DFunLike.congr_fun
    (Subsingleton.elim (Int.castRingHom (DualNumber S))
      ((TrivSqZeroExt.inlHom S S).comp (Int.castRingHom S))) z
  rw [show (z : DualNumber S) = TrivSqZeroExt.inl (z : S) from h, TrivSqZeroExt.snd_inl]

private lemma snd_prod_of_fst_zero {S : Type v} [CommRing S] {n : ℕ}
    (f : Fin (n + 1) → DualNumber S) (h0 : (f 0).fst = 0) :
    (∏ i : Fin (n + 1), f i).snd = (f 0).snd * ∏ i : Fin n, (f i.succ).fst := by
  rw [Fin.prod_univ_succ, DualNumber.snd_mul, h0, zero_mul, zero_add]
  congr 1
  exact map_prod (TrivSqZeroExt.fstHom S S S).toRingHom (fun i : Fin n ↦ f i.succ) Finset.univ

/-- **Adapted-basis infinitesimal determinant formula.** If `ev : R →+* S` kills row `0` of
`M.map fst`, then `ev M.det.snd = (((M.map fst).updateRow 0 (fun j ↦ (M 0 j).snd)).map ev).det`. -/
theorem det_dualMatrix_adapted_snd {S : Type v} [CommRing S] {n : ℕ}
    (ev : R →+* S) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber R))
    (hrow0 : ∀ j : Fin (n + 1), ev (M 0 j).fst = 0) :
    ev M.det.snd =
      (((M.map TrivSqZeroExt.fst).updateRow 0 (fun j ↦ (M 0 j).snd)).map ev).det := by
  let M₀ := dualMatrixMap ev M
  let B₀ := ((M.map TrivSqZeroExt.fst).updateRow 0 (fun j ↦ (M 0 j).snd)).map ev
  have hdet_snd : ev M.det.snd = M₀.transpose.det.snd := by
    rw [Matrix.det_transpose, det_dualMatrixMap, dualMapRingHom_snd]
  rw [hdet_snd, ← Matrix.det_transpose B₀, Matrix.det_apply, Matrix.det_apply, snd_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, DualNumber.snd_mul,
    intCast_dualNumber_snd, zero_mul, add_zero, intCast_dualNumber_fst]
  congr 1
  have hf0 : (M₀.transpose (σ 0) 0).fst = 0 := by
    simp only [M₀, dualMatrixMap, Matrix.transpose_apply, Matrix.map_apply, dualMapRingHom_fst]
    exact hrow0 (σ 0)
  rw [snd_prod_of_fst_zero (fun i ↦ M₀.transpose (σ i) i) hf0, Fin.prod_univ_succ]
  congr 1
  · simp [M₀, B₀, dualMatrixMap]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [M₀, B₀, dualMatrixMap, Fin.succ_ne_zero]

/-- **Block Bockstein determinant identity:**
$\det \begin{pmatrix} A^* & C \\ 0 & B^* \end{pmatrix} = \det(A^*) \cdot \det(B^*)$. -/
theorem bockstein_block_det_eq_mul {S : Type v} [CommRing S] {n : ℕ}
    (A_star B_star C : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    (Matrix.fromBlocks A_star C (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) S) B_star).det =
      A_star.det * B_star.det :=
  Matrix.det_fromBlocks_zero₂₁ A_star C B_star

/-- **Rank-one Bockstein determinant leading-term formula.** For $\mathrm{ev} : R \to S$ killing
$T \in R$ and $M \in \mathrm{Mat}_{(n+1) \times (n+1)}(R[\varepsilon])$ with
$(M_{0, j}).\mathrm{fst} = T \cdot a^*_j$, setting $A^* = (M.\mathrm{fst})[0 \leftarrow a^*]$ and
$B^* = (M.\mathrm{fst})[0 \leftarrow (M_{0, \bullet}).\mathrm{snd}]$, we have
$\det(M).\mathrm{fst} = T \cdot \det(A^*)$ and
$\mathrm{ev}(\det(A^*)) \cdot \mathrm{ev}(\det(M).\mathrm{snd}) =
\det \begin{pmatrix} \mathrm{ev}(A^*) & C \\ 0 & \mathrm{ev}(B^*) \end{pmatrix}$. -/
theorem dual_bockstein_leading_term_formula {S : Type v} [CommRing S] {n : ℕ}
    (ev : R →+* S) (T : R) (hT : ev T = 0)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber R))
    (a_star : Fin (n + 1) → R)
    (hrow0 : ∀ j : Fin (n + 1), (M 0 j).fst = T * a_star j)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    let A_star := (M.map TrivSqZeroExt.fst).updateRow 0 a_star
    let B_star := (M.map TrivSqZeroExt.fst).updateRow 0 (fun j ↦ (M 0 j).snd)
    M.det.fst = T * A_star.det ∧
      ev A_star.det * ev M.det.snd =
        (Matrix.fromBlocks (A_star.map ev) C 0 (B_star.map ev)).det := by
  dsimp only
  have hrow0_ev : ∀ j : Fin (n + 1), ev (M 0 j).fst = 0 := fun j ↦ by
    rw [hrow0 j, map_mul, hT, zero_mul]
  refine ⟨det_dualMatrix_adapted_fst M T a_star hrow0, ?_⟩
  rw [bockstein_block_det_eq_mul, det_dualMatrix_adapted_snd ev M hrow0_ev, RingHom.map_det]
  rfl

/-- **Module-level Bockstein well-definedness.** Under `IsDualConditionM R M`, if
$\varepsilon y_1 = m = \varepsilon y_2$, then $y_1 - y_2 \in \varepsilon M$. -/
theorem module_bockstein_wellDefined
    {M : Type v} [AddCommGroup M] [Module (DualNumber R) M] [IsDualConditionM R M]
    {m y₁ y₂ : M} (hy₁ : (eps : DualNumber R) • y₁ = m) (hy₂ : (eps : DualNumber R) • y₂ = m) :
    y₁ - y₂ ∈ LinearMap.range (LinearMap.lsmul (DualNumber R) M (eps : DualNumber R)) :=
  (isDualConditionM_iff.mp ‹IsDualConditionM R M›) (y₁ - y₂)
    (by rw [smul_sub, hy₁, hy₂, sub_self])

/-- **Resolution-to-module Bockstein lift compatibility.** Given a short exact sequence
$0 \to P_1 \xrightarrow{\Phi} P_0 \xrightarrow{\pi} M \to 0$ over $R[\varepsilon]$ with
`IsDualConditionM R P₁`, any $T$-torsion element $m = \varepsilon y \in M[T]$ admits lifts
$n \in P_0$ and $m' \in P_1$ with $\pi(n) = y$ and $\Phi(\varepsilon m') = \varepsilon T n$,
identifying the resolution Bockstein $B(\Phi)$ with the module Bockstein $m \mapsto y \bmod T M$. -/
theorem exists_resolution_bockstein_lift
    {P₁ P₀ M : Type*} [AddCommGroup P₁] [Module (DualNumber R) P₁] [IsDualConditionM R P₁]
    [AddCommGroup P₀] [Module (DualNumber R) P₀]
    [AddCommGroup M] [Module (DualNumber R) M]
    {Φ : P₁ →ₗ[DualNumber R] P₀} {π : P₀ →ₗ[DualNumber R] M}
    (hΦ : Function.Injective Φ) (hexact : Function.Exact Φ π) (hπ : Function.Surjective π)
    (T : R) {m y : M} (hy : (eps : DualNumber R) • y = m)
    (hTm : (TrivSqZeroExt.inl T : DualNumber R) • m = 0) :
    ∃ (n : P₀) (m' : P₁), π n = y ∧
      Φ ((eps : DualNumber R) • m') =
        (eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n) := by
  obtain ⟨n, hn⟩ := hπ y
  have hπ0 : π ((eps : DualNumber R) • ((TrivSqZeroExt.inl T : DualNumber R) • n)) = 0 := by
    rw [map_smul, map_smul, hn, smul_comm, hy, hTm]
  obtain ⟨p₁, hp₁⟩ := (hexact _).mp hπ0
  have heps_p₁ : (eps : DualNumber R) • p₁ = 0 := hΦ (by
    rw [map_smul, map_zero, hp₁, ← mul_smul, eps_mul_eps, zero_smul])
  obtain ⟨m', hm'⟩ := (isDualConditionM_iff.mp ‹IsDualConditionM R P₁›) p₁ heps_p₁
  exact ⟨n, m', hn, by rw [hm', hp₁]⟩

end BocksteinDescent

/-! ### Part 4: Concrete `[Nontrivial]` witnesses over $\mathbb{Z}[\varepsilon]$ and
$\mathbb{Q}[T][\varepsilon]$ -/

section ConcreteWitnesses

/-- Positive witness: `DualNumber ℤ` is nontrivial and satisfies
`IsDualConditionM ℤ (DualNumber ℤ)`. -/
theorem isDualConditionM_int_dualNumber :
    Nontrivial (DualNumber ℤ) ∧ IsDualConditionM ℤ (DualNumber ℤ) :=
  ⟨⟨0, 1, zero_ne_one⟩, inferInstance⟩

/-- Negative witness: over `DualNumber ℤ`, the nontrivial quotient
`DualNumber ℤ ⧸ Ideal.span {ε}` fails `IsDualConditionM`. -/
theorem not_isDualConditionM_int_quot_eps :
    Nontrivial (DualNumber ℤ ⧸ Ideal.span ({(eps : DualNumber ℤ)} : Set (DualNumber ℤ))) ∧
      ¬ IsDualConditionM ℤ
          (DualNumber ℤ ⧸ Ideal.span ({(eps : DualNumber ℤ)} : Set (DualNumber ℤ))) := by
  let I : Ideal (DualNumber ℤ) := Ideal.span {(eps : DualNumber ℤ)}
  have h1_not_mem : (1 : DualNumber ℤ) ∉ I := by
    intro h1; rcases Ideal.mem_span_singleton.mp h1 with ⟨r, hr⟩
    simpa using congrArg TrivSqZeroExt.fst hr
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    h1_not_mem (by rw [show I = ⊤ from htop]; exact Submodule.mem_top), fun hM ↦ ?_⟩
  have heps1 : (eps : DualNumber ℤ) • (Ideal.Quotient.mk I (1 : DualNumber ℤ)) = 0 := by
    change Ideal.Quotient.mk I ((eps : DualNumber ℤ) * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  obtain ⟨y, hy⟩ := (isDualConditionM_iff.mp hM) (Ideal.Quotient.mk I 1) heps1
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hy0 : (eps : DualNumber ℤ) • Ideal.Quotient.mk I r = 0 := by
    change Ideal.Quotient.mk I ((eps : DualNumber ℤ) * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right r I (Ideal.subset_span rfl)
  rw [hy0] at hy; exact h1_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hy.symm)

/-- **Scalar rank-1 Bockstein witness over $\mathbb{Q}[T][\varepsilon]$.**
For $M = (3T + (5 + T)\varepsilon)$, evaluating at $T = 0$ gives $a^*(0) \cdot b(0) = 15 \neq 0$. -/
theorem ratPoly_scalar_bockstein_witness :
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
    let M : Matrix (Fin 1) (Fin 1) (DualNumber (Polynomial ℚ)) :=
      Matrix.of fun _ _ ↦
        TrivSqZeroExt.inl (Polynomial.X * Polynomial.C 3) +
          TrivSqZeroExt.inr (Polynomial.C 5 + Polynomial.X)
    M.det.fst = Polynomial.X * Polynomial.C 3 ∧
      ev (Polynomial.C 3) * ev M.det.snd = 15 ∧
      ev (Polynomial.C 3) * ev M.det.snd ≠ 0 := by
  intro ev M
  have hdet : M.det =
      TrivSqZeroExt.inl (Polynomial.X * Polynomial.C 3) +
        TrivSqZeroExt.inr (Polynomial.C 5 + Polynomial.X) := by simp [M]
  refine ⟨by rw [hdet]; simp, by rw [hdet]; simp [ev]; norm_num, by rw [hdet]; simp [ev]⟩

/-- **Nilpotent non-semisimple $2 \times 2$ failure witness over $\mathbb{Q}[T][\varepsilon]$.**
For $N = \begin{pmatrix} T & \varepsilon \\ 0 & T \end{pmatrix}$, $\det(N) = T^2$ has zero
$\varepsilon$-part and the modulo-$T$ reduction kills the non-$\varepsilon$-multiple $(1, 0)$. -/
theorem ratPoly_nilpotent_bockstein_failure :
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
    let N : Matrix (Fin 2) (Fin 2) (DualNumber (Polynomial ℚ)) :=
      Matrix.of fun i j ↦
        if i = j then TrivSqZeroExt.inl Polynomial.X
        else if i = 0 ∧ j = 1 then (eps : DualNumber (Polynomial ℚ))
        else 0
    N.det = TrivSqZeroExt.inl (Polynomial.X ^ 2) ∧
      ev N.det.snd = 0 ∧
      (dualMatrixMap ev N).mulVec (fun i ↦ if i = 0 then 1 else 0) = 0 := by
  intro ev N
  have hdet : N.det = TrivSqZeroExt.inl (Polynomial.X ^ 2) := by
    rw [Matrix.det_fin_two]; ext <;> simp [N, sq]
  refine ⟨hdet, by rw [hdet]; simp [ev], funext fun i ↦ ?_⟩
  fin_cases i <;>
    (apply TrivSqZeroExt.ext <;> simp [dualMatrixMap, N, Matrix.mulVec, dotProduct, ev])

end ConcreteWitnesses

end TauCeti.Iwasawa

end
