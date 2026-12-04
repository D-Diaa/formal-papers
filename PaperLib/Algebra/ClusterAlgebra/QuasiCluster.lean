module

public import PaperLib.Algebra.ClusterAlgebra.Seed
public import PaperLib.Algebra.ClusterScattering.TropicalSeed
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Dual.Basis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quasi-Cluster Lattices, Seed Tori, Dual Mutations, and Quasi-Equivalence

Develops the algebraic and lattice-theoretic foundations of Fock–Goncharov and Fraser quasi-cluster
structures over a finite-rank skew-symmetric lattice pair `(N, N^uf, ω)`:

1. **Saturated submodules and skew-symmetric lattice triples (`QuasiClusterLattice`)**:
   `ClusterAlgebra.IsSaturatedSubmodule`, `ClusterAlgebra.QuasiClusterLattice`, the ensemble
   homomorphism `ClusterAlgebra.QuasiClusterLattice.pStar` (`n ↦ ω(n, ·)`), and the saturated
   frozen character sublattice `ClusterAlgebra.QuasiClusterLattice.frozenDual` (`M^fr = (N^uf)^⊥`).
2. **Lattice seed mutation and exchange-matrix equivariance**:
   `ClusterAlgebra.mutateSeedVec`, span and linear-independence preservation, bundled unfrozen
   and extended basis mutations `ClusterAlgebra.QuasiClusterLattice.mutateBasis` and
   `ClusterAlgebra.mutateExtendedBasis`, and exact Fomin–Zelevinsky matrix mutation compatibility
   `ClusterAlgebra.exchangeMatrixOfFamily_mutateSeedVec`.
3. **Dual basis mutation and algebraic seed tori**:
   `ClusterAlgebra.mutateDualVec`, exact duality `ClusterAlgebra.dualBasis_mutateExtendedBasis`,
   seed torus character evaluation `ClusterAlgebra.torusCharEval`, ensemble pullback monomials
   `ClusterAlgebra.torusCharEval_pStar_eq_prod`, and recovery of the classical Fomin–Zelevinsky
   cluster `𝒜`-exchange binomial relation
   `ClusterAlgebra.aMutationPullback_mul_eq_exchangeBinomial`.
4. **Basis-completion quasi-equivalence, cluster monomial monoid, and quasi-cluster maps**:
   `ClusterAlgebra.dualBasis_sub_mem_frozenDual_of_agree_on_unfrozen` proving that any two
   completions of an unfrozen basis to bases of `N` have dual mutable functionals differing by
   frozen characters in `M^fr` while preserving exchange ratios `p^*(e_k)`, the cluster monomial
   submonoid `ClusterAlgebra.clusterMonomialSubmonoid`, and equivariance of seed mutation under
   form-preserving lattice automorphisms (`ClusterAlgebra.map_mutateSeedVec_of_preservesForm`).
5. **Nontrivial witnesses**: explicit rank-three skew-symmetric lattice with a rank-two mutable
   sublattice and one frozen direction witnessing basis-completion quasi-equivalence with distinct
   dual mutable functionals, plus non-involutivity of raw forward vector mutation when `ω ≠ 0`.

## Main declarations

- `ClusterAlgebra.IsSaturatedSubmodule`, `ClusterAlgebra.isSaturatedSubmodule_iff`
- `ClusterAlgebra.QuasiClusterLattice`, `ClusterAlgebra.QuasiClusterLattice.pStar`,
  `ClusterAlgebra.QuasiClusterLattice.frozenDual`,
  `ClusterAlgebra.QuasiClusterLattice.isSaturated_frozenDual`
- `ClusterAlgebra.mutateSeedVec`, `ClusterAlgebra.exchangeMatrixOfFamily`,
  `ClusterAlgebra.span_mutateSeedVec`, `ClusterAlgebra.linearIndependent_mutateSeedVec_iff`,
  `ClusterAlgebra.exchangeMatrixOfFamily_mutateSeedVec`,
  `ClusterAlgebra.QuasiClusterLattice.mutateBasis`, `ClusterAlgebra.mutateExtendedBasis`,
  `ClusterAlgebra.SeedMutationEquiv`
- `ClusterAlgebra.mutateDualVec`, `ClusterAlgebra.dualBasis_mutateExtendedBasis`
- `ClusterAlgebra.TorusPoint`, `ClusterAlgebra.torusCharEval`,
  `ClusterAlgebra.torusCharEval_pStar_eq_prod`, `ClusterAlgebra.aMutationCharPullback`,
  `ClusterAlgebra.aMutationPullback_mul_eq_exchangeBinomial`,
  `ClusterAlgebra.clusterMonomialSubmonoid`
- `ClusterAlgebra.dualBasis_sub_mem_frozenDual_of_agree_on_unfrozen`,
  `ClusterAlgebra.map_mutateSeedVec_of_preservesForm`
- `ClusterAlgebra.rankThreeQuasiLattice`,
  `ClusterAlgebra.exists_completions_dual_diff_nonzero_mem_frozenDual`,
  `ClusterAlgebra.exists_mutateSeedVec_twice_ne`
-/

public section

open Matrix TauCeti

namespace ClusterAlgebra

/-! ### 1. Saturated Submodules and Skew-Symmetric Lattice Triples -/

section SaturatedAndLattice

/-- A submodule `S ≤ M` over `R` is **saturated** if scalar multiples by nonzero `r : R` land in
`S` only when the vector already lies in `S`. -/
def IsSaturatedSubmodule (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) : Prop :=
  ∀ ⦃r : R⦄, r ≠ 0 → ∀ ⦃x : M⦄, r • x ∈ S → x ∈ S

theorem isSaturatedSubmodule_def (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (S : Submodule R M) :
    IsSaturatedSubmodule R S = (∀ ⦃r : R⦄, r ≠ 0 → ∀ ⦃x : M⦄, r • x ∈ S → x ∈ S) := by
  rfl

@[simp]
theorem isSaturatedSubmodule_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} :
    IsSaturatedSubmodule R S ↔ ∀ ⦃r : R⦄, r ≠ 0 → ∀ ⦃x : M⦄, r • x ∈ S → x ∈ S := by
  rfl

/-- The full ambient module `⊤` is always saturated. -/
theorem isSaturatedSubmodule_top (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    IsSaturatedSubmodule R (⊤ : Submodule R M) := by
  intro _ _ _ _
  exact Submodule.mem_top

/-- In a torsion-free `ℤ`-module, the zero submodule `⊥` is saturated. -/
theorem isSaturatedSubmodule_bot_int (M : Type*) [AddCommGroup M] [Module.IsTorsionFree ℤ M] :
    IsSaturatedSubmodule ℤ (⊥ : Submodule ℤ M) := by
  intro r hr x hx
  rw [Submodule.mem_bot] at hx ⊢
  exact (smul_eq_zero.mp hx).resolve_left hr

/-- The kernel of any `ℤ`-linear map into a torsion-free `ℤ`-module is saturated. -/
theorem isSaturatedSubmodule_ker_int {M P : Type*} [AddCommGroup M] [AddCommGroup P]
    [Module.IsTorsionFree ℤ P] (f : M →ₗ[ℤ] P) :
    IsSaturatedSubmodule ℤ (LinearMap.ker f) := by
  intro r hr x hx
  rw [LinearMap.mem_ker, map_smul] at hx
  exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hx).resolve_left hr)

/-- Fixed lattice input `(N, N^uf, ω)` for a quasi-cluster structure: a `ℤ`-module `N` equipped
with a saturated unfrozen sublattice `unfrozen ≤ N` and an alternating `ℤ`-bilinear form `form`. -/
structure QuasiClusterLattice (N : Type*) [AddCommGroup N] where
  /-- The saturated unfrozen sublattice `N^uf ≤ N`. -/
  unfrozen : Submodule ℤ N
  /-- Saturation of `unfrozen` inside `N`. -/
  isSaturated_unfrozen : IsSaturatedSubmodule ℤ unfrozen
  /-- The `ℤ`-valued skew-symmetric pairing `{·, ·}` on `N`. -/
  form : LinearMap.BilinForm ℤ N
  /-- Alternating property `{x, x} = 0` for every `x : N`. -/
  form_self : ∀ x : N, form x x = 0

namespace QuasiClusterLattice

variable {N : Type*} [AddCommGroup N] (L : QuasiClusterLattice N)

@[simp]
theorem form_apply_self (x : N) : L.form x x = 0 := by
  exact L.form_self x

/-- Skew-symmetry `{x, y} = -{y, x}` of the lattice pairing. -/
theorem form_skew (x y : N) : L.form x y = -L.form y x := by
  have h := L.form_self (x + y)
  simp only [map_add, LinearMap.add_apply, L.form_self, add_zero, zero_add] at h
  linarith

/-- The ensemble homomorphism `p^* : N^uf →ₗ[ℤ] Dual ℤ N` sending `n ↦ {n, ·}`. -/
def pStar : L.unfrozen →ₗ[ℤ] Module.Dual ℤ N where
  toFun n := L.form n.1
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp

theorem pStar_def (n : L.unfrozen) : L.pStar n = L.form n.1 := by
  rfl

@[simp]
theorem pStar_apply (n : L.unfrozen) (x : N) : L.pStar n x = L.form n.1 x := by
  rfl

/-- The frozen character sublattice `M^fr := (N^uf)^⊥ ≤ Dual ℤ N` consisting of linear forms on
`N` that vanish identically on `N^uf`. -/
def frozenDual : Submodule ℤ (Module.Dual ℤ N) where
  carrier := {m | ∀ n : L.unfrozen, m n.1 = 0}
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' _ := rfl
  smul_mem' c _ ha n := by simp [ha n]

@[simp]
theorem mem_frozenDual_iff {m : Module.Dual ℤ N} :
    m ∈ L.frozenDual ↔ ∀ n : L.unfrozen, m n.1 = 0 := by
  rfl

/-- The frozen character sublattice `M^fr = (N^uf)^⊥` is always saturated in `Dual ℤ N`. -/
theorem isSaturated_frozenDual : IsSaturatedSubmodule ℤ L.frozenDual := by
  intro r hr m hm n
  have h := hm n
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left hr

end QuasiClusterLattice

end SaturatedAndLattice

/-! ### 2. Lattice Seed Mutation and Exchange Matrix Equivariance -/

section LatticeSeedMutation

variable {N : Type*} [AddCommGroup N]

/-- Mutates an indexed family `e : κ → N` in direction `k : κ` with respect to a bilinear form
`ω`, sending `e_k ↦ -e_k` and `e_i ↦ e_i + [ω(e_i, e_k)]_+ e_k` for `i ≠ k`. -/
def mutateSeedVec {κ : Type*} [DecidableEq κ] (ω : LinearMap.BilinForm ℤ N) (e : κ → N)
    (k : κ) : κ → N :=
  fun i ↦ if i = k then -e k else e i + (ω (e i) (e k))⁺ • e k

theorem mutateSeedVec_def {κ : Type*} [DecidableEq κ] (ω : LinearMap.BilinForm ℤ N) (e : κ → N)
    (k : κ) :
    mutateSeedVec ω e k = fun i ↦ if i = k then -e k else e i + (ω (e i) (e k))⁺ • e k := by
  rfl

@[simp]
theorem mutateSeedVec_same {κ : Type*} [DecidableEq κ] (ω : LinearMap.BilinForm ℤ N) (e : κ → N)
    (k : κ) : mutateSeedVec ω e k k = -e k := by
  simp [mutateSeedVec]

@[simp]
theorem mutateSeedVec_of_ne {κ : Type*} [DecidableEq κ] (ω : LinearMap.BilinForm ℤ N) (e : κ → N)
    {k i : κ} (hi : i ≠ k) :
    mutateSeedVec ω e k i = e i + (ω (e i) (e k))⁺ • e k := by
  simp [mutateSeedVec, hi]

/-- Recovers the original vector `e i` as an explicit `ℤ`-linear combination of the mutated family
`mutateSeedVec ω e k`. -/
theorem eq_combo_mutateSeedVec {κ : Type*} [DecidableEq κ] (ω : LinearMap.BilinForm ℤ N)
    (e : κ → N) (k i : κ) :
    e i = if i = k then -mutateSeedVec ω e k k
      else mutateSeedVec ω e k i + (ω (e i) (e k))⁺ • mutateSeedVec ω e k k := by
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi, add_assoc]

/-- Lattice seed mutation preserves the `ℤ`-span of the indexed vector family. -/
theorem span_mutateSeedVec {κ : Type*} [DecidableEq κ] (ω : LinearMap.BilinForm ℤ N)
    (e : κ → N) (k : κ) :
    Submodule.span ℤ (Set.range (mutateSeedVec ω e k)) = Submodule.span ℤ (Set.range e) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = k
    · subst hi
      rw [mutateSeedVec_same]
      exact neg_mem (Submodule.subset_span ⟨i, rfl⟩)
    · rw [mutateSeedVec_of_ne ω e hi]
      exact add_mem (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [eq_combo_mutateSeedVec ω e k i]
    split_ifs with hi
    · exact neg_mem (Submodule.subset_span ⟨k, rfl⟩)
    · exact add_mem (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- Lattice seed mutation preserves `ℤ`-linear independence. -/
theorem linearIndependent_mutateSeedVec_iff {κ : Type*} [DecidableEq κ]
    (ω : LinearMap.BilinForm ℤ N) (e : κ → N) (k : κ) :
    LinearIndependent ℤ (mutateSeedVec ω e k) ↔ LinearIndependent ℤ e := by
  let g : κ → (κ →₀ ℤ) := fun i ↦
    if i = k then -Finsupp.single k 1
    else Finsupp.single i 1 + (ω (e i) (e k))⁺ • Finsupp.single k 1
  let T : (κ →₀ ℤ) →ₗ[ℤ] (κ →₀ ℤ) := Finsupp.linearCombination ℤ g
  have hT_single : ∀ i : κ, T (Finsupp.single i 1) = g i := by
    intro i
    simp [T]
  have hT_comp : Finsupp.linearCombination ℤ e ∘ₗ T =
      Finsupp.linearCombination ℤ (mutateSeedVec ω e k) := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    by_cases hi : i = k
    · subst hi
      simp [T, g, mutateSeedVec]
    · simp [T, g, mutateSeedVec, hi]
  have hT_idem : T ∘ₗ T = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, hT_single]
    by_cases hi : i = k
    · subst hi
      simp [g, map_neg, hT_single]
    · rw [show g i = Finsupp.single i 1 + (ω (e i) (e k))⁺ • Finsupp.single k 1 from
        ite_eq_right hi, map_add, map_smul, hT_single i, hT_single k]
      simp [g, hi]
  rw [linearIndependent_iff, linearIndependent_iff]
  constructor
  · intro h l hl
    have hl' : Finsupp.linearCombination ℤ (mutateSeedVec ω e k) (T l) = 0 := by
      rw [← hT_comp, LinearMap.comp_apply]
      have hTT : T (T l) = l := LinearMap.congr_fun hT_idem l
      rw [hTT, hl]
    have hTl : T l = 0 := h (T l) hl'
    have hTT : T (T l) = l := LinearMap.congr_fun hT_idem l
    rw [← hTT, hTl, map_zero]
  · intro h l hl
    have hl' : Finsupp.linearCombination ℤ e (T l) = 0 := by
      simpa [← hT_comp] using hl
    have hTl : T l = 0 := h (T l) hl'
    have hTT : T (T l) = l := LinearMap.congr_fun hT_idem l
    rw [← hTT, hTl, map_zero]

/-- The skew-symmetric exchange matrix `ε_{i, j} = ω(e_i, e_j)` of an indexed family `e`. -/
def exchangeMatrixOfFamily {κ : Type*} (ω : LinearMap.BilinForm ℤ N) (e : κ → N) :
    Matrix κ κ ℤ :=
  Matrix.of fun i j ↦ ω (e i) (e j)

theorem exchangeMatrixOfFamily_def {κ : Type*} (ω : LinearMap.BilinForm ℤ N) (e : κ → N) :
    exchangeMatrixOfFamily ω e = Matrix.of fun i j ↦ ω (e i) (e j) := by
  rfl

@[simp]
theorem exchangeMatrixOfFamily_apply {κ : Type*} (ω : LinearMap.BilinForm ℤ N) (e : κ → N)
    (i j : κ) : exchangeMatrixOfFamily ω e i j = ω (e i) (e j) := by
  rfl

/-- Mutating an indexed family `e` at `k` under an alternating form `ω` mutates its exchange
matrix `ω(e_i, e_j)` by the exact Fomin–Zelevinsky matrix mutation `squareMatrixMutation`. -/
theorem exchangeMatrixOfFamily_mutateSeedVec {κ : Type*} [DecidableEq κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ∀ x : N, ω x x = 0) (e : κ → N) (k : κ) :
    exchangeMatrixOfFamily ω (mutateSeedVec ω e k) =
      squareMatrixMutation (exchangeMatrixOfFamily ω e) k := by
  have hskew : ∀ x y : N, ω x y = -ω y x := fun x y ↦ by
    have h := hω (x + y)
    simp only [map_add, LinearMap.add_apply, hω, add_zero, zero_add] at h
    linarith
  ext i j
  by_cases hi : i = k
  · subst hi
    rw [squareMatrixMutation_apply_row, exchangeMatrixOfFamily_apply,
      exchangeMatrixOfFamily_apply, mutateSeedVec_same]
    by_cases hj : j = i
    · subst hj; simp [hω]
    · rw [mutateSeedVec_of_ne ω e hj]
      simp [hω]
  · by_cases hj : j = k
    · subst hj
      rw [squareMatrixMutation_apply_col, exchangeMatrixOfFamily_apply,
        exchangeMatrixOfFamily_apply, mutateSeedVec_same, mutateSeedVec_of_ne ω e hi]
      simp [hω]
    · rw [squareMatrixMutation_apply_of_ne hi hj]
      simp only [exchangeMatrixOfFamily_apply, mutateSeedVec_of_ne ω e hi,
        mutateSeedVec_of_ne ω e hj, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hω, mul_zero, add_zero]
      set a : ℤ := ω (e i) (e k)
      set b : ℤ := ω (e k) (e j)
      have hjk : ω (e j) (e k) = -b := hskew (e j) (e k)
      rw [hjk]
      rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
      · have hap : a⁺ = a := posPart_eq_self.mpr ha
        have han : a⁻ = 0 := negPart_eq_zero.mpr ha
        have hbp : b⁺ = b := posPart_eq_self.mpr hb
        have hbn : b⁻ = 0 := negPart_eq_zero.mpr hb
        have hnbp : (-b)⁺ = 0 := posPart_eq_zero.mpr (by linarith)
        rw [hap, han, hbp, hbn, hnbp]; ring
      · have hap : a⁺ = a := posPart_eq_self.mpr ha
        have han : a⁻ = 0 := negPart_eq_zero.mpr ha
        have hbp : b⁺ = 0 := posPart_eq_zero.mpr hb.le
        have hnbp : (-b)⁺ = -b := posPart_eq_self.mpr (by linarith)
        rw [hap, han, hbp, hnbp]; ring
      · have hap : a⁺ = 0 := posPart_eq_zero.mpr ha.le
        have hbp : b⁺ = b := posPart_eq_self.mpr hb
        have hbn : b⁻ = 0 := negPart_eq_zero.mpr hb
        have hnbp : (-b)⁺ = 0 := posPart_eq_zero.mpr (by linarith)
        rw [hap, hbp, hbn, hnbp]; ring
      · have hap : a⁺ = 0 := posPart_eq_zero.mpr ha.le
        have han : a⁻ = -a := negPart_eq_neg.mpr ha.le
        have hbp : b⁺ = 0 := posPart_eq_zero.mpr hb.le
        have hbn : b⁻ = -b := negPart_eq_neg.mpr hb.le
        have hnbp : (-b)⁺ = -b := posPart_eq_self.mpr (by linarith)
        rw [hap, han, hbp, hbn, hnbp]; ring

/-- Mutates a `ℤ`-basis `b` of `N` in direction `k` with respect to `ω`, returning the mutated
`ℤ`-basis of `N`. -/
noncomputable def mutateExtendedBasis {ι : Type*} [DecidableEq ι]
    (ω : LinearMap.BilinForm ℤ N) (b : Module.Basis ι ℤ N) (k : ι) : Module.Basis ι ℤ N :=
  Module.Basis.mk
    ((linearIndependent_mutateSeedVec_iff ω (⇑b) k).mpr b.linearIndependent)
    (by rw [span_mutateSeedVec ω (⇑b) k, b.span_eq])

@[simp]
theorem mutateExtendedBasis_apply {ι : Type*} [DecidableEq ι]
    (ω : LinearMap.BilinForm ℤ N) (b : Module.Basis ι ℤ N) (k i : ι) :
    mutateExtendedBasis ω b k i = mutateSeedVec ω (⇑b) k i := by
  simp [mutateExtendedBasis]

namespace QuasiClusterLattice

/-- Restricted skew-symmetric `ℤ`-bilinear form on the unfrozen sublattice `L.unfrozen`. -/
def unfrozenForm (L : QuasiClusterLattice N) : LinearMap.BilinForm ℤ L.unfrozen :=
  L.form.restrict L.unfrozen

@[simp]
theorem unfrozenForm_apply (L : QuasiClusterLattice N) (x y : L.unfrozen) :
    L.unfrozenForm x y = L.form x.1 y.1 := by
  rfl

theorem unfrozenForm_self (L : QuasiClusterLattice N) (x : L.unfrozen) :
    L.unfrozenForm x x = 0 := by
  exact L.form_self x.1

/-- Mutates a quasi-cluster seed (a `ℤ`-basis of `L.unfrozen`) at direction `k`. -/
noncomputable def mutateBasis {κ : Type*} [DecidableEq κ] (L : QuasiClusterLattice N)
    (s : Module.Basis κ ℤ L.unfrozen) (k : κ) : Module.Basis κ ℤ L.unfrozen :=
  mutateExtendedBasis L.unfrozenForm s k

@[simp]
theorem coe_mutateBasis_apply {κ : Type*} [DecidableEq κ] (L : QuasiClusterLattice N)
    (s : Module.Basis κ ℤ L.unfrozen) (k i : κ) :
    ((L.mutateBasis s k i : L.unfrozen) : N) =
      if i = k then -(s k : N)
      else (s i : N) + (L.form (s i).1 (s k).1)⁺ • (s k : N) := by
  rw [mutateBasis, mutateExtendedBasis_apply]
  by_cases hi : i = k
  · subst hi; simp [mutateSeedVec]
  · simp [mutateSeedVec, hi]

end QuasiClusterLattice

/-- Mutation equivalence `|s₀|` of quasi-cluster seeds of `L`: the equivalence relation generated
by single-step seed mutations `s ↦ L.mutateBasis s k`. -/
def SeedMutationEquiv {κ : Type*} [DecidableEq κ] (L : QuasiClusterLattice N) :
    Module.Basis κ ℤ L.unfrozen → Module.Basis κ ℤ L.unfrozen → Prop :=
  Relation.EqvGen fun s s' ↦ ∃ k : κ, s' = L.mutateBasis s k

theorem seedMutationEquiv_def {κ : Type*} [DecidableEq κ] (L : QuasiClusterLattice N) :
    SeedMutationEquiv (κ := κ) L =
      Relation.EqvGen fun s s' ↦ ∃ k : κ, s' = L.mutateBasis s k := by
  rfl

theorem SeedMutationEquiv.refl {κ : Type*} [DecidableEq κ] {L : QuasiClusterLattice N}
    (s : Module.Basis κ ℤ L.unfrozen) : SeedMutationEquiv L s s := by
  exact Relation.EqvGen.refl s

theorem SeedMutationEquiv.symm {κ : Type*} [DecidableEq κ] {L : QuasiClusterLattice N}
    {s s' : Module.Basis κ ℤ L.unfrozen} (h : SeedMutationEquiv L s s') :
    SeedMutationEquiv L s' s := by
  exact Relation.EqvGen.symm _ _ h

theorem SeedMutationEquiv.trans {κ : Type*} [DecidableEq κ] {L : QuasiClusterLattice N}
    {s₁ s₂ s₃ : Module.Basis κ ℤ L.unfrozen}
    (h₁ : SeedMutationEquiv L s₁ s₂) (h₂ : SeedMutationEquiv L s₂ s₃) :
    SeedMutationEquiv L s₁ s₃ := by
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

theorem seedMutationEquiv_mutateBasis {κ : Type*} [DecidableEq κ] (L : QuasiClusterLattice N)
    (s : Module.Basis κ ℤ L.unfrozen) (k : κ) :
    SeedMutationEquiv L s (L.mutateBasis s k) := by
  exact Relation.EqvGen.rel _ _ ⟨k, rfl⟩

end LatticeSeedMutation

/-! ### 3. Dual Basis Mutation and Algebraic Seed Tori -/

section DualMutationAndTori

variable {N : Type*} [AddCommGroup N]

/-- Dual basis mutation formula on `Dual ℤ N` associated to mutating a basis `b` of `N` in
direction `k`: `f'_k = -f_k + ∑_j [ω(b_k, -b_j)]_+ f_j` and `f'_i = f_i` for `i ≠ k`. -/
def mutateDualVec {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : LinearMap.BilinForm ℤ N)
    (b : ι → N) (f : ι → Module.Dual ℤ N) (k : ι) : ι → Module.Dual ℤ N :=
  fun i ↦ if i = k then -f k + ∑ j : ι, (ω (b k) (-b j))⁺ • f j else f i

theorem mutateDualVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : LinearMap.BilinForm ℤ N)
    (b : ι → N) (f : ι → Module.Dual ℤ N) (k : ι) :
    mutateDualVec ω b f k =
      fun i ↦ if i = k then -f k + ∑ j : ι, (ω (b k) (-b j))⁺ • f j else f i := by
  rfl

@[simp]
theorem mutateDualVec_same {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : LinearMap.BilinForm ℤ N)
    (b : ι → N) (f : ι → Module.Dual ℤ N) (k : ι) :
    mutateDualVec ω b f k k = -f k + ∑ j : ι, (ω (b k) (-b j))⁺ • f j := by
  simp [mutateDualVec]

@[simp]
theorem mutateDualVec_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : LinearMap.BilinForm ℤ N)
    (b : ι → N) (f : ι → Module.Dual ℤ N) {k i : ι} (hi : i ≠ k) :
    mutateDualVec ω b f k i = f i := by
  simp [mutateDualVec, hi]

private theorem dualBasis_eval {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ N) (i j : ι) :
    b.dualBasis i (b j) = if i = j then 1 else 0 := by
  rw [b.dualBasis_apply_self]
  by_cases h : i = j
  · subst h; simp
  · simp [Ne.symm h, h]

/-- The dual basis of `mutateExtendedBasis ω b k` equals `mutateDualVec ω b b.dualBasis k`. -/
theorem dualBasis_mutateExtendedBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : LinearMap.BilinForm ℤ N) (hω : ∀ x : N, ω x x = 0) (b : Module.Basis ι ℤ N) (k i : ι) :
    (mutateExtendedBasis ω b k).dualBasis i = mutateDualVec ω (⇑b) b.dualBasis k i := by
  have hskew : ∀ x y : N, ω x y = -ω y x := fun x y ↦ by
    have h := hω (x + y)
    simp only [map_add, LinearMap.add_apply, hω, add_zero, zero_add] at h
    linarith
  apply (mutateExtendedBasis ω b k).ext
  intro s
  rw [dualBasis_eval (mutateExtendedBasis ω b k) i s, mutateExtendedBasis_apply]
  by_cases hi : i = k
  · subst hi
    rw [mutateDualVec_same]
    by_cases hs : s = i
    · subst hs
      rw [ite_eq_left rfl, mutateSeedVec_same, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.sum_apply, dualBasis_eval]
      simp only [↓reduceIte, LinearMap.smul_apply, dualBasis_eval, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, map_neg, hω, neg_zero, posPart_zero]
      omega
    · have his : i ≠ s := Ne.symm hs
      rw [ite_eq_right his, mutateSeedVec_of_ne ω (⇑b) hs, map_add, map_smul, smul_eq_mul,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply,
        dualBasis_eval b i s, dualBasis_eval b i i, ite_eq_right his, ite_eq_left rfl]
      simp only [LinearMap.smul_apply, dualBasis_eval, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_neg]
      rw [hω (b i), neg_zero, posPart_zero, hskew (b i) (b s), neg_neg]
      ring
  · rw [mutateDualVec_of_ne ω (⇑b) b.dualBasis hi]
    by_cases hs : s = k
    · subst hs
      rw [ite_eq_right hi, mutateSeedVec_same, map_neg, dualBasis_eval b i s, ite_eq_right hi,
        neg_zero]
    · rw [mutateSeedVec_of_ne ω (⇑b) hs, map_add, map_smul, dualBasis_eval b i s,
        dualBasis_eval b i k, ite_eq_right hi, smul_zero, add_zero]

/-- A `K`-valued point of the algebraic torus `Hom(Λ, Kˣ)` with character lattice `Λ`. -/
abbrev TorusPoint (Λ K : Type*) [AddCommGroup Λ] [CommGroupWithZero K] :=
  Λ →+ Additive Kˣ

/-- Evaluates the Laurent character `A^m` (or `X^n`) corresponding to `m : Λ` at a torus point
`φ : Hom(Λ, Kˣ)`. -/
def torusCharEval {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (m : Λ) : K :=
  ((Additive.toMul (φ m) : Kˣ) : K)

theorem torusCharEval_def {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (m : Λ) :
    torusCharEval φ m = ((Additive.toMul (φ m) : Kˣ) : K) := by
  rfl

@[simp]
theorem torusCharEval_ne_zero {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (m : Λ) : torusCharEval φ m ≠ 0 :=
  Units.ne_zero (Additive.toMul (φ m))

@[simp]
theorem torusCharEval_zero {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) : torusCharEval φ 0 = 1 := by
  simp [torusCharEval]

@[simp]
theorem torusCharEval_add {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (m₁ m₂ : Λ) :
    torusCharEval φ (m₁ + m₂) = torusCharEval φ m₁ * torusCharEval φ m₂ := by
  simp [torusCharEval, Units.val_mul]

@[simp]
theorem torusCharEval_neg {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (m : Λ) :
    torusCharEval φ (-m) = (torusCharEval φ m)⁻¹ := by
  simp [torusCharEval]

@[simp]
theorem torusCharEval_sub {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (m₁ m₂ : Λ) :
    torusCharEval φ (m₁ - m₂) = torusCharEval φ m₁ / torusCharEval φ m₂ := by
  rw [sub_eq_add_neg, torusCharEval_add, torusCharEval_neg, div_eq_mul_inv]

@[simp]
theorem torusCharEval_zsmul {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (c : ℤ) (m : Λ) :
    torusCharEval φ (c • m) = torusCharEval φ m ^ c := by
  simp [torusCharEval, Units.val_zpow_eq_zpow_val]

@[simp]
theorem torusCharEval_nsmul {Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (c : ℕ) (m : Λ) :
    torusCharEval φ (c • m) = torusCharEval φ m ^ c := by
  simpa using torusCharEval_zsmul φ (c : ℤ) m

theorem torusCharEval_sum {ι Λ K : Type*} [AddCommGroup Λ] [CommGroupWithZero K]
    (φ : TorusPoint Λ K) (s : Finset ι) (g : ι → Λ) :
    torusCharEval φ (∑ i ∈ s, g i) = ∏ i ∈ s, torusCharEval φ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, ih]

/-- **Ensemble pullback formula (`p^*(X_n) = ∏_j A_j^{ω(n, b_j)}`)**: for any `ℤ`-basis `b` of `N`
with dual basis `f = b.dualBasis`, the Laurent character of `L.pStar n` at `φ : Hom(Dual ℤ N, Kˣ)`
factors as `∏_j A_j^{ω(n, b_j)}`. -/
theorem torusCharEval_pStar_eq_prod {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommGroupWithZero K] (L : QuasiClusterLattice N) (b : Module.Basis ι ℤ N)
    (φ : TorusPoint (Module.Dual ℤ N) K) (n : L.unfrozen) :
    torusCharEval φ (L.pStar n) =
      ∏ j : ι, torusCharEval φ (b.dualBasis j) ^ L.form n.1 (b j) := by
  have h_decomp : L.pStar n = ∑ j : ι, L.form n.1 (b j) • b.dualBasis j := by
    apply b.ext
    intro m
    simp only [QuasiClusterLattice.pStar_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      dualBasis_eval, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [h_decomp, torusCharEval_sum]
  exact Finset.prod_congr rfl fun j _ ↦ torusCharEval_zsmul φ _ _

/-- Birational `𝒜`-mutation pullback `μ_{e_k}^*(A^m) = A^m (1 + A^{p^*(e_k)})^{-⟨m, e_k⟩}` at a
torus point `φ` of `𝒜_s` over a field `K`. -/
def aMutationCharPullback {K : Type*} [Field K] (L : QuasiClusterLattice N)
    (φ : TorusPoint (Module.Dual ℤ N) K) (ek : L.unfrozen) (m : Module.Dual ℤ N) : K :=
  torusCharEval φ m * (1 + torusCharEval φ (L.pStar ek)) ^ (-m ek.1)

theorem aMutationCharPullback_def {K : Type*} [Field K] (L : QuasiClusterLattice N)
    (φ : TorusPoint (Module.Dual ℤ N) K) (ek : L.unfrozen) (m : Module.Dual ℤ N) :
    aMutationCharPullback L φ ek m =
      torusCharEval φ m * (1 + torusCharEval φ (L.pStar ek)) ^ (-m ek.1) := by
  rfl

/-- Along unmutated coordinates `i ≠ k`, the birational `𝒜`-mutation pullback leaves `A_{f'_i}`
equal to `A_{f_i}`. -/
theorem aMutationCharPullback_dualBasis_of_ne {ι K : Type*} [Finite ι] [DecidableEq ι] [Field K]
    (L : QuasiClusterLattice N) (b : Module.Basis ι ℤ N) (k : ι) (hk : b k ∈ L.unfrozen)
    (φ : TorusPoint (Module.Dual ℤ N) K) {i : ι} (hi : i ≠ k) :
    aMutationCharPullback L φ ⟨b k, hk⟩ ((mutateExtendedBasis L.form b k).dualBasis i) =
      torusCharEval φ (b.dualBasis i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [dualBasis_mutateExtendedBasis L.form L.form_self b k i,
    mutateDualVec_of_ne L.form (⇑b) b.dualBasis hi, aMutationCharPullback,
    dualBasis_eval b i k, ite_eq_right hi, neg_zero, zpow_zero, mul_one]

/-- **Recovery of the Fomin–Zelevinsky cluster `𝒜`-exchange relation**: for the mutated dual basis
element `f'_k`, `A_k · μ_{e_k}^*(A'_k)` equals the exchange binomial
`∏_j A_j^{[ω(b_k, b_j)]_+} + ∏_j A_j^{[-ω(b_k, b_j)]_+}` whenever `1 + A^{p^*(b_k)} ≠ 0`. -/
theorem aMutationPullback_mul_eq_exchangeBinomial {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (L : QuasiClusterLattice N) (b : Module.Basis ι ℤ N) (k : ι)
    (hk : b k ∈ L.unfrozen) (φ : TorusPoint (Module.Dual ℤ N) K)
    (_hreg : 1 + torusCharEval φ (L.pStar ⟨b k, hk⟩) ≠ 0) :
    torusCharEval φ (b.dualBasis k) *
      aMutationCharPullback L φ ⟨b k, hk⟩ ((mutateExtendedBasis L.form b k).dualBasis k) =
      (∏ j : ι, torusCharEval φ (b.dualBasis j) ^ (L.form (b k) (b j))⁻.toNat) +
        (∏ j : ι, torusCharEval φ (b.dualBasis j) ^ (L.form (b k) (b j))⁺.toNat) := by
  let A : ι → K := fun j ↦ torusCharEval φ (b.dualBasis j)
  have hA_ne : ∀ j, A j ≠ 0 := fun j ↦ torusCharEval_ne_zero φ (b.dualBasis j)
  rw [dualBasis_mutateExtendedBasis L.form L.form_self b k k, mutateDualVec_same,
    aMutationCharPullback]
  have heval_fk : (-b.dualBasis k + ∑ j : ι, (L.form (b k) (-b j))⁺ • b.dualBasis j) (b k) =
      -1 := by
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, dualBasis_eval, ↓reduceIte, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, map_neg, L.form_self, neg_zero, posPart_zero]
    omega
  rw [heval_fk, neg_neg, zpow_one]
  have hchar_f' : torusCharEval φ
      (-b.dualBasis k + ∑ j : ι, (L.form (b k) (-b j))⁺ • b.dualBasis j) =
      (A k)⁻¹ * ∏ j : ι, A j ^ (L.form (b k) (b j))⁻.toNat := by
    rw [torusCharEval_add, torusCharEval_neg, torusCharEval_sum]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hneg : (L.form (b k) (-b j))⁺ = (L.form (b k) (b j))⁻ := by
      simp [map_neg, posPart_neg]
    have hnn : 0 ≤ (L.form (b k) (b j))⁻ := negPart_nonneg _
    have hcast : ((L.form (b k) (b j))⁻.toNat : ℤ) = (L.form (b k) (b j))⁻ :=
      Int.toNat_of_nonneg hnn
    rw [hneg, torusCharEval_zsmul]
    change A j ^ (L.form (b k) (b j))⁻ = A j ^ (L.form (b k) (b j))⁻.toNat
    rw [← zpow_natCast, hcast]
  rw [hchar_f', torusCharEval_pStar_eq_prod L b φ ⟨b k, hk⟩]
  change A k * (((A k)⁻¹ * ∏ j : ι, A j ^ (L.form (b k) (b j))⁻.toNat) *
      (1 + ∏ j : ι, A j ^ L.form (b k) (b j))) =
      (∏ j : ι, A j ^ (L.form (b k) (b j))⁻.toNat) +
      (∏ j : ι, A j ^ (L.form (b k) (b j))⁺.toNat)
  have hmul_cancel : A k * (((A k)⁻¹ * ∏ j : ι, A j ^ (L.form (b k) (b j))⁻.toNat) *
      (1 + ∏ j : ι, A j ^ L.form (b k) (b j))) =
      (∏ j : ι, A j ^ (L.form (b k) (b j))⁻.toNat) +
      (∏ j : ι, A j ^ (L.form (b k) (b j))⁻.toNat * A j ^ L.form (b k) (b j)) := by
    rw [← mul_assoc (A k), ← mul_assoc (A k), mul_inv_cancel₀ (hA_ne k), one_mul, mul_add,
      mul_one, ← Finset.prod_mul_distrib]
  rw [hmul_cancel]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set c : ℤ := L.form (b k) (b j)
  have hc_id : (c⁻.toNat : ℤ) + c = (c⁺.toNat : ℤ) := by
    have h1 : (c⁻.toNat : ℤ) = c⁻ := Int.toNat_of_nonneg (negPart_nonneg c)
    have h2 : (c⁺.toNat : ℤ) = c⁺ := Int.toNat_of_nonneg (posPart_nonneg c)
    have h3 : c⁺ - c⁻ = c := posPart_sub_negPart c
    linarith
  rw [← zpow_natCast (A j) c⁻.toNat, ← zpow_add₀ (hA_ne j), hc_id, zpow_natCast]

/-- The additive monoid of **cluster monomial characters** `M_+ := M^fr + ∑_i ℕ · f_i ≤ Dual ℤ N`
associated to a lift `f : κ → Dual ℤ N` of the mutable dual basis. -/
def clusterMonomialSubmonoid {κ : Type*} (L : QuasiClusterLattice N)
    (f : κ → Module.Dual ℤ N) : AddSubmonoid (Module.Dual ℤ N) :=
  L.frozenDual.toAddSubmonoid ⊔ AddSubmonoid.closure (Set.range f)

theorem clusterMonomialSubmonoid_def {κ : Type*} (L : QuasiClusterLattice N)
    (f : κ → Module.Dual ℤ N) :
    clusterMonomialSubmonoid L f =
      L.frozenDual.toAddSubmonoid ⊔ AddSubmonoid.closure (Set.range f) := by
  rfl

theorem frozenDual_le_clusterMonomialSubmonoid {κ : Type*} (L : QuasiClusterLattice N)
    (f : κ → Module.Dual ℤ N) {m : Module.Dual ℤ N} (hm : m ∈ L.frozenDual) :
    m ∈ clusterMonomialSubmonoid L f := by
  exact AddSubmonoid.mem_sup_left hm

theorem mem_clusterMonomialSubmonoid_lift {κ : Type*} (L : QuasiClusterLattice N)
    (f : κ → Module.Dual ℤ N) (k : κ) :
    f k ∈ clusterMonomialSubmonoid L f := by
  exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨k, rfl⟩)

end DualMutationAndTori

/-! ### 4. Basis-Completion Quasi-Equivalence and Quasi-Cluster Transformations -/

section QuasiEquivalence

variable {N : Type*} [AddCommGroup N]

/-- **Basis-completion quasi-equivalence**: if `b₁` and `b₂` are two `ℤ`-bases of `N` extending
the same `ℤ`-basis `k ↦ b₁ (ι_uf k) = b₂ (ι_uf k)` of `L.unfrozen`, then for every mutable index
`k`, the dual functionals `b₁.dualBasis (ι_uf k)` and `b₂.dualBasis (ι_uf k)` differ by a frozen
character in `L.frozenDual = (L.unfrozen)^⊥`. -/
theorem dualBasis_sub_mem_frozenDual_of_agree_on_unfrozen {κ ι : Type*} [Finite ι] [DecidableEq ι]
    (L : QuasiClusterLattice N) (ι_uf : κ ↪ ι) (b₁ b₂ : Module.Basis ι ℤ N)
    (hagree : ∀ k : κ, b₁ (ι_uf k) = b₂ (ι_uf k))
    (hspan : L.unfrozen ≤ Submodule.span ℤ (Set.range (b₁ ∘ ι_uf))) (k : κ) :
    b₁.dualBasis (ι_uf k) - b₂.dualBasis (ι_uf k) ∈ L.frozenDual := by
  rw [QuasiClusterLattice.mem_frozenDual_iff]
  rintro ⟨x, hx⟩
  have hker : Submodule.span ℤ (Set.range (b₁ ∘ ι_uf)) ≤
      LinearMap.ker (b₁.dualBasis (ι_uf k) - b₂.dualBasis (ι_uf k)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [Function.comp_apply, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply]
    have h1 := dualBasis_eval b₁ (ι_uf k) (ι_uf j)
    have h2 := dualBasis_eval b₂ (ι_uf k) (ι_uf j)
    rw [← hagree j] at h2
    rw [h1, h2, sub_self]
  exact LinearMap.mem_ker.mp (hker (hspan hx))

/-- Under two completions `b₁, b₂` of the same mutable basis, the ratio of mutable `𝒜`-coordinates
`A_k^{(1)} / A_k^{(2)}` at any torus point `φ` is a frozen Laurent character `A^m` with
`m ∈ M^fr`. -/
theorem torusCharEval_dualBasis_ratio_mem_frozen {κ ι K : Type*} [Finite ι] [DecidableEq ι]
    [Field K] (L : QuasiClusterLattice N) (ι_uf : κ ↪ ι) (b₁ b₂ : Module.Basis ι ℤ N)
    (hagree : ∀ k : κ, b₁ (ι_uf k) = b₂ (ι_uf k))
    (hspan : L.unfrozen ≤ Submodule.span ℤ (Set.range (b₁ ∘ ι_uf)))
    (φ : TorusPoint (Module.Dual ℤ N) K) (k : κ) :
    ∃ m ∈ L.frozenDual,
      torusCharEval φ (b₁.dualBasis (ι_uf k)) =
        torusCharEval φ m * torusCharEval φ (b₂.dualBasis (ι_uf k)) := by
  refine ⟨b₁.dualBasis (ι_uf k) - b₂.dualBasis (ι_uf k),
    dualBasis_sub_mem_frozenDual_of_agree_on_unfrozen L ι_uf b₁ b₂ hagree hspan k, ?_⟩
  rw [torusCharEval_sub, div_mul_cancel₀ _ (torusCharEval_ne_zero φ _)]

/-- **Equivariance of lattice seed mutation under form-preserving linear equivalences**
(`σ(μ_k(e)) = μ_k(σ(e))`): the algebraic core of quasi-cluster transformations. -/
theorem map_mutateSeedVec_of_preservesForm {N' κ : Type*} [AddCommGroup N'] [DecidableEq κ]
    (ω : LinearMap.BilinForm ℤ N) (ω' : LinearMap.BilinForm ℤ N')
    (σ : N ≃ₗ[ℤ] N') (hσ : ∀ x y : N, ω' (σ x) (σ y) = ω x y) (e : κ → N) (k i : κ) :
    σ (mutateSeedVec ω e k i) = mutateSeedVec ω' (σ ∘ e) k i := by
  by_cases hi : i = k
  · subst hi; simp [mutateSeedVec]
  · simp [mutateSeedVec, hi, hσ]

end QuasiEquivalence

/-! ### 5. Concrete Rank-Three Quasi-Cluster and Non-Involutivity Witnesses -/

section Witnesses

/-- Skew-symmetric pairing on `ℤ³` (`Fin 3 → ℤ`) with `ω(e₀, e₁) = 1`, `ω(e₀, e₂) = 1`, and
`ω(e₁, e₂) = 0`. -/
def rankThreeSkewForm : LinearMap.BilinForm ℤ (Fin 3 → ℤ) :=
  LinearMap.mk₂ ℤ (fun u v ↦ u 0 * v 1 - u 1 * v 0 + u 0 * v 2 - u 2 * v 0)
    (by intro u₁ u₂ v; simp only [Pi.add_apply]; ring)
    (by intro c u v; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro u v₁ v₂; simp only [Pi.add_apply]; ring)
    (by intro c u v; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem rankThreeSkewForm_apply (u v : Fin 3 → ℤ) :
    rankThreeSkewForm u v = u 0 * v 1 - u 1 * v 0 + u 0 * v 2 - u 2 * v 0 := by
  rfl

theorem rankThreeSkewForm_self (u : Fin 3 → ℤ) : rankThreeSkewForm u u = 0 := by
  rw [rankThreeSkewForm_apply]; ring

/-- Concrete rank-three `QuasiClusterLattice` on `Fin 3 → ℤ` whose mutable sublattice is the
coordinate plane `{u | u 2 = 0}` (`N^uf ≅ ℤ²`) with one frozen coordinate `u 2`. -/
def rankThreeQuasiLattice : QuasiClusterLattice (Fin 3 → ℤ) where
  unfrozen := LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 2)
  isSaturated_unfrozen := isSaturatedSubmodule_ker_int _
  form := rankThreeSkewForm
  form_self := rankThreeSkewForm_self

/-- **Nontrivial basis-completion witness**: on `rankThreeQuasiLattice`, completing the mutable
basis `{e₀, e₁}` by `e₂` versus `e₀ + e₂` produces genuinely distinct dual functionals at mutable
index `0` whose difference is nonzero and lies in `frozenDual`. -/
theorem exists_completions_dual_diff_nonzero_mem_frozenDual :
    ∃ (b₁ b₂ : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)),
      (∀ k : Fin 2, b₁ k.castSucc = b₂ k.castSucc) ∧
      b₁.dualBasis 0 ≠ b₂.dualBasis 0 ∧
      b₁.dualBasis 0 - b₂.dualBasis 0 ∈ rankThreeQuasiLattice.frozenDual := by
  let b₁ : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ) := Pi.basisFun ℤ (Fin 3)
  let v : Fin 3 → (Fin 3 → ℤ) :=
    ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 2 1]
  let b₂ : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ) :=
    Module.Basis.mk (v := v)
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0 : g 0 + g 2 = 0 := by
          have := congrFun hg 0
          simpa [v, Fin.sum_univ_three] using this
        have h1 : g 1 = 0 := by
          have := congrFun hg 1
          simpa [v, Fin.sum_univ_three] using this
        have h2 : g 2 = 0 := by
          have := congrFun hg 2
          simpa [v, Fin.sum_univ_three] using this
        fin_cases i
        · change g 0 = 0; omega
        · exact h1
        · exact h2)
      (by
        intro x _
        have hx : x = (x 0 - x 2) • v 0 + x 1 • v 1 + x 2 • v 2 := by
          ext j; fin_cases j <;> simp [v]
        rw [hx]
        exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
  have hagree : ∀ k : Fin 2, b₁ k.castSucc = b₂ k.castSucc := by
    intro k; fin_cases k <;> simp [b₁, b₂, v]
  have hspan : rankThreeQuasiLattice.unfrozen ≤
      Submodule.span ℤ (Set.range (b₁ ∘ Fin.castSuccEmb)) := by
    intro x hx
    have hx2 : x 2 = 0 := hx
    have hxeq : x = x 0 • b₁ 0 + x 1 • b₁ 1 := by
      ext j; fin_cases j <;> simp [b₁, hx2]
    rw [hxeq]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine ⟨b₁, b₂, hagree, ?_,
    dualBasis_sub_mem_frozenDual_of_agree_on_unfrozen rankThreeQuasiLattice Fin.castSuccEmb
      b₁ b₂ hagree hspan 0⟩
  intro heq
  have hval := LinearMap.congr_fun heq (b₂ 2)
  have hb1 : b₁.dualBasis 0 (b₂ 2) = 1 := by
    have hb2_eq : b₂ 2 = b₁ 0 + b₁ 2 := by simp [b₁, b₂, v]
    rw [hb2_eq, map_add, dualBasis_eval b₁ 0 0, dualBasis_eval b₁ 0 2]
    decide
  have hb2 : b₂.dualBasis 0 (b₂ 2) = 0 := by
    rw [dualBasis_eval b₂ 0 2]; decide
  omega

/-- **Non-involutivity of raw forward vector mutation**: when `ω(e₀, e₁) = 1`, applying
`mutateSeedVec` twice in direction `1` sends `e₀ ↦ e₀ + e₁ ↦ e₀ + e₁ ≠ e₀` (justifying the
two-sided closure `EqvGen` in `SeedMutationEquiv`). -/
theorem exists_mutateSeedVec_twice_ne :
    let e : Fin 2 → (Fin 3 → ℤ) := fun i ↦ Pi.single i.castSucc 1
    mutateSeedVec rankThreeSkewForm (mutateSeedVec rankThreeSkewForm e 1) 1 ≠ e := by
  intro e h
  have h0 := congrFun (congrFun h 0) 1
  simp [e, mutateSeedVec, rankThreeSkewForm_apply] at h0

end Witnesses

end ClusterAlgebra
