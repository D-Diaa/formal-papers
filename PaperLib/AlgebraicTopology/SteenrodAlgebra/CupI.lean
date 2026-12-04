module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel

/-!
# Explicit Mod-$2$ Steenrod Higher Diagonals ($\Delta_i$) on Simplicial Sets

This module constructs Steenrod's explicit combinatorial higher diagonals
$\Delta_i \colon C_*(K; \mathbb{Z}/2\mathbb{Z}) \to (C_*(K; \mathbb{Z}/2\mathbb{Z}))^{\otimes 2}$
on arbitrary simplicial sets $K \in \mathsf{SSet}$, proves their fundamental $\Sigma_2$-equivariant
homotopy boundary relation
\[
  d \circ \Delta_i + \Delta_i \circ d = (1 + T) \circ \Delta_{i - 1} \qquad (i \ge 1)
\]
and chain-map property $d \circ \Delta_0 + \Delta_0 \circ d = 0$ via a unified finite telescoping
identity on subsets of $\mathrm{Fin}(m + 1)$, and verifies naturality, degree vanishing for
$i > m$, top-degree diagonal normalization $\Delta_m(\sigma) = \sigma \otimes \sigma$, and exact
agreement of $\Delta_0$ with the Alexander–Whitney diagonal.

## Main declarations

- `SimplexPair`, `Chain₁`, `Chain₂`, `faceSum`, `dChain₁`, `dLeft`, `dRight`, `dPair`, `swap₂`,
  `map_delta_apply`, `mapChain₁`, `mapPair`: concrete mod-$2$ simplicial chains and two-fold tensor
  chains with face naturality, boundary, factor swap, and functorial pushforward.
- `dPair_dPair`, `dPair_swap₂`, `mapPair_dPair`, `mapPair_swap₂`: differential and symmetry laws.
- `evalOne`, `evalPair`, `dCochain`, `evalPair_dPair_of_cocycles`: evaluation of cochain functions
  on `Chain₂` and vanishing on boundaries of cocycle pairs.
- `rankIn`, `leftSubset`, `rightSubset`, `subsetHomCard`, `pairOfSubsets`, `pairOfSubsetsOpt`,
  `steenrodDiag`, `steenrodDiagChain`: Steenrod's explicit higher diagonals $\Delta_i$.
- `steenrodDiag_naturality`, `steenrodDiag_of_gt`, `steenrodDiag_self`, `steenrodDiag_zero`,
  `steenrodDiag_boundary_zero`, `steenrodDiag_boundary_succ`: all structural identities for
  $\Delta_i$.

## References

* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), no. 2, 290–320, DOI `10.2307/1969172`.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapters I and VII,
  DOI `10.1515/9781400881673`.

-:
  - `\label{def:steenrod_cup_i_chains}`: `SimplexPair`, `Chain₁`, `Chain₂`, `faceSum`, `dChain₁`,
    `dLeft`, `dRight`, `dPair`, `swap₂`, `mapChain₁`, `mapPair`, `evalOne`, `evalPair`, `dCochain`.
  - `\label{def:steenrod_higher_diagonal}`: `rankIn`, `leftSubset`, `rightSubset`,
    `subsetHomCard`, `pairOfSubsets`, `pairOfSubsetsOpt`, `steenrodDiag`, `steenrodDiagChain`.
  - `\label{thm:steenrod_higher_diagonal_boundary}`: `dPair_dPair`, `steenrodDiag_naturality`,
    `steenrodDiag_of_gt`, `steenrodDiag_self`, `steenrodDiag_zero`,
    `steenrodDiag_boundary_zero`, `steenrodDiag_boundary_succ`.
-/

public section

noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-! ### Part 1: Mod-$2$ Characteristic Identities and Simplicial Pair Chains -/

/-- Over `ZMod 2`, adding any element of a `ZMod 2`-module to itself yields zero. -/
theorem zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    change (0 : ZMod 2) • x = 0
    exact zero_smul (ZMod 2) x
  simpa [two_smul] using h

/-- Over `ZMod 2`, negation is the identity on any `ZMod 2`-module. -/
theorem zmod2_neg_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_add_self x)

/-- Over `ZMod 2`, a sum of adjacent differences `f t + f (t + 1)` over `t : Fin r` telescopes to
`f 0 + f r`. -/
theorem zmod2_sum_telescope {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (r : ℕ) (f : ℕ → M) :
    (∑ t : Fin r, (f t.1 + f (t.1 + 1))) = f 0 + f r := by
  induction r with
  | zero => simp [zmod2_add_self]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    calc
      (f 0 + f r) + (f r + f (r + 1)) = f 0 + (f r + f r) + f (r + 1) := by abel
      _ = f 0 + f (r + 1) := by rw [zmod2_add_self, add_zero]

/-- In any `ZMod 2`-module, the sum over all pairs `(i, j)` of double faces `K.δ i (K.δ j σ)`
vanishes because `(i, j.succ)` with `i ≤ j` cancels with `(j, i.castSucc)` via the simplicial
identity. -/
theorem sum_delta_delta_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {K : SSet.{0}} {n : ℕ} (σ : K _⦋n + 2⦌) (g : K _⦋n⦌ → M) :
    (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), g (K.δ i (K.δ j σ))) = 0 := by
  have h1 :
      (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), g (K.δ i (K.δ j σ))) =
        (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
            if i.castSucc < j then g (K.δ i (K.δ j σ)) else 0) +
          (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
            if ¬ i.castSucc < j then g (K.δ i (K.δ j σ)) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.castSucc < j <;> simp [h]
  rw [h1]
  have hA :
      (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
          if i.castSucc < j then g (K.δ i (K.δ j σ)) else 0) =
        ∑ j : Fin (n + 2), ∑ i : Fin (n + 2),
          if i ≤ j then g (K.δ i (K.δ j.succ σ)) else 0 := by
    rw [Fin.sum_univ_succ]
    have hzero : (∑ i : Fin (n + 2),
        if i.castSucc < (0 : Fin (n + 3)) then g (K.δ i (K.δ 0 σ)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : i.castSucc < j.succ ↔ i ≤ j := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
    simp [hiff]
  have hB :
      (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
          if ¬ i.castSucc < j then g (K.δ i (K.δ j σ)) else 0) =
        ∑ j : Fin (n + 2), ∑ i : Fin (n + 2),
          if j ≤ i then g (K.δ i (K.δ j.castSucc σ)) else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ i : Fin (n + 2),
        if ¬ i.castSucc < Fin.last (n + 2) then
          g (K.δ i (K.δ (Fin.last (n + 2)) σ)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Fin.castSucc_lt_last i]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : ¬ i.castSucc < j.castSucc ↔ j ≤ i := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc]; omega
    simp only [hiff]
  rw [hA, hB, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i : Fin (n + 2) ↦ if j ≤ i then g (K.δ i (K.δ j.castSucc σ)) else 0)]
  have heq :
      (∑ j : Fin (n + 2), ∑ i : Fin (n + 2),
          if i ≤ j then g (K.δ i (K.δ j.succ σ)) else 0) =
        ∑ j : Fin (n + 2), ∑ i : Fin (n + 2),
          if i ≤ j then g (K.δ j (K.δ i.castSucc σ)) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]; rw [K.δ_comp_δ_apply hij σ]
    · simp [hij]
  rw [heq, zmod2_add_self]

/-- A basis element of `C_*(K) ⊗ C_*(K)` given by a pair of simplices `(fst, snd)` in degrees
`(p, q)`. -/
structure SimplexPair (K : SSet.{0}) where
  /-- Degree of the first simplex. -/
  p : ℕ
  /-- Degree of the second simplex. -/
  q : ℕ
  /-- First simplex in `K _⦋p⦌`. -/
  fst : K _⦋p⦌
  /-- Second simplex in `K _⦋q⦌`. -/
  snd : K _⦋q⦌

/-- Concrete graded mod-$2$ simplicial chain module `C_*(K; ℤ/2ℤ)` modeled as finitely supported
`ZMod 2`-valued functions on `Σ n : ℕ, K _⦋n⦌`. -/
abbrev Chain₁ (K : SSet.{0}) : Type := (Σ n : ℕ, K _⦋n⦌) →₀ ZMod 2

/-- Concrete two-fold tensor power `C_*(K; ℤ/2ℤ) ⊗ C_*(K; ℤ/2ℤ)` modeled as finitely supported
`ZMod 2`-valued functions on `SimplexPair K`. -/
abbrev Chain₂ (K : SSet.{0}) : Type := SimplexPair K →₀ ZMod 2

/-- Mod-$2$ boundary of a single `n`-simplex `σ : K _⦋n⦌` in `Chain₁ K`. -/
def faceSum {K : SSet.{0}} : ∀ {n : ℕ}, K _⦋n⦌ → Chain₁ K
  | 0, _ => 0
  | n + 1, σ => ∑ i : Fin (n + 2), Finsupp.single ⟨n, K.δ i σ⟩ 1

/-- Mod-$2$ boundary operator on `Chain₁ K`. -/
def dChain₁ (K : SSet.{0}) : Chain₁ K →ₗ[ZMod 2] Chain₁ K :=
  Finsupp.lsum (ZMod 2) fun x ↦ LinearMap.id.smulRight (faceSum x.2)

/-- Evaluation of `dChain₁` on a basis simplex `⟨n, σ⟩`. -/
@[simp] theorem dChain₁_single {K : SSet.{0}} {n : ℕ} (σ : K _⦋n⦌) :
    dChain₁ K (Finsupp.single ⟨n, σ⟩ 1) = faceSum σ := by
  simp [dChain₁]

private theorem linearMap_eq_on_single {α : Type*} {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {f g : (α →₀ ZMod 2) →ₗ[ZMod 2] M}
    (h : ∀ x : α, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g := by
  ext x; exact h x

/-- `dChain₁ ∘ dChain₁ = 0`. -/
theorem dChain₁_dChain₁ (K : SSet.{0}) (c : Chain₁ K) :
    dChain₁ K (dChain₁ K c) = 0 := by
  have h : (dChain₁ K).comp (dChain₁ K) = 0 := by
    refine linearMap_eq_on_single fun ⟨n, σ⟩ ↦ ?_
    cases n with
    | zero => simp [faceSum]
    | succ n =>
      cases n with
      | zero => simp [faceSum]
      | succ n =>
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, dChain₁_single, faceSum, map_sum]
        exact sum_delta_delta_eq_zero (M := Chain₁ K) σ fun τ ↦ Finsupp.single ⟨n, τ⟩ 1
  exact LinearMap.congr_fun h c

/-- Left boundary operator `d ⊗ 1` on `Chain₂ K`. -/
def dLeft (K : SSet.{0}) : Chain₂ K →ₗ[ZMod 2] Chain₂ K :=
  Finsupp.lsum (ZMod 2) fun x ↦
    LinearMap.id.smulRight <|
      match x with
      | ⟨0, _, _, _⟩ => 0
      | ⟨p + 1, q, σ, τ⟩ => ∑ i : Fin (p + 2), Finsupp.single ⟨p, q, K.δ i σ, τ⟩ 1

/-- Right boundary operator `1 ⊗ d` on `Chain₂ K`. -/
def dRight (K : SSet.{0}) : Chain₂ K →ₗ[ZMod 2] Chain₂ K :=
  Finsupp.lsum (ZMod 2) fun x ↦
    LinearMap.id.smulRight <|
      match x with
      | ⟨_, 0, _, _⟩ => 0
      | ⟨p, q + 1, σ, τ⟩ => ∑ j : Fin (q + 2), Finsupp.single ⟨p, q, σ, K.δ j τ⟩ 1

/-- Total mod-$2$ boundary operator `d₂ = d ⊗ 1 + 1 ⊗ d` on `Chain₂ K`. -/
def dPair (K : SSet.{0}) : Chain₂ K →ₗ[ZMod 2] Chain₂ K :=
  dLeft K + dRight K

/-- Factor swap involution `T : (σ ⊗ τ) ↦ (τ ⊗ σ)` on `Chain₂ K`. -/
def swap₂ (K : SSet.{0}) : Chain₂ K →ₗ[ZMod 2] Chain₂ K :=
  Finsupp.lsum (ZMod 2) fun x ↦
    LinearMap.id.smulRight (Finsupp.single ⟨x.q, x.p, x.snd, x.fst⟩ 1)

/-- Functorial pushforward on `Chain₁` induced by a simplicial map `f : K ⟶ L`. -/
def mapChain₁ {K L : SSet.{0}} (f : K ⟶ L) : Chain₁ K →ₗ[ZMod 2] Chain₁ L :=
  Finsupp.lsum (ZMod 2) fun x ↦
    LinearMap.id.smulRight (Finsupp.single ⟨x.1, f.app _ x.2⟩ 1)

/-- Functorial pushforward on `Chain₂` induced by a simplicial map `f : K ⟶ L`. -/
def mapPair {K L : SSet.{0}} (f : K ⟶ L) : Chain₂ K →ₗ[ZMod 2] Chain₂ L :=
  Finsupp.lsum (ZMod 2) fun x ↦
    LinearMap.id.smulRight (Finsupp.single ⟨x.p, x.q, f.app _ x.fst, f.app _ x.snd⟩ 1)

/-- Evaluation of `dLeft` on a degree-`0` left simplex. -/
@[simp] theorem dLeft_single_zero {K : SSet.{0}} {q : ℕ} (σ : K _⦋0⦌) (τ : K _⦋q⦌) :
    dLeft K (Finsupp.single ⟨0, q, σ, τ⟩ 1) = 0 := by simp [dLeft]

/-- Evaluation of `dLeft` on a positive-degree left simplex. -/
@[simp] theorem dLeft_single_succ {K : SSet.{0}} {p q : ℕ} (σ : K _⦋p + 1⦌) (τ : K _⦋q⦌) :
    dLeft K (Finsupp.single ⟨p + 1, q, σ, τ⟩ 1) =
      ∑ i : Fin (p + 2), Finsupp.single ⟨p, q, K.δ i σ, τ⟩ 1 := by simp [dLeft]

/-- Evaluation of `dRight` on a degree-`0` right simplex. -/
@[simp] theorem dRight_single_zero {K : SSet.{0}} {p : ℕ} (σ : K _⦋p⦌) (τ : K _⦋0⦌) :
    dRight K (Finsupp.single ⟨p, 0, σ, τ⟩ 1) = 0 := by simp [dRight]

/-- Evaluation of `dRight` on a positive-degree right simplex. -/
@[simp] theorem dRight_single_succ {K : SSet.{0}} {p q : ℕ} (σ : K _⦋p⦌) (τ : K _⦋q + 1⦌) :
    dRight K (Finsupp.single ⟨p, q + 1, σ, τ⟩ 1) =
      ∑ j : Fin (q + 2), Finsupp.single ⟨p, q, σ, K.δ j τ⟩ 1 := by simp [dRight]

/-- Evaluation of `swap₂` on a basis pair. -/
@[simp] theorem swap₂_single {K : SSet.{0}} (x : SimplexPair K) :
    swap₂ K (Finsupp.single x 1) = Finsupp.single ⟨x.q, x.p, x.snd, x.fst⟩ 1 := by simp [swap₂]

/-- Evaluation of `mapChain₁` on a basis simplex. -/
@[simp] theorem mapChain₁_single {K L : SSet.{0}} (f : K ⟶ L) {n : ℕ} (σ : K _⦋n⦌) :
    mapChain₁ f (Finsupp.single ⟨n, σ⟩ 1) = Finsupp.single ⟨n, f.app _ σ⟩ 1 := by simp [mapChain₁]

/-- Evaluation of `mapPair` on a basis pair. -/
@[simp] theorem mapPair_single {K L : SSet.{0}} (f : K ⟶ L) (x : SimplexPair K) :
    mapPair f (Finsupp.single x 1) =
      Finsupp.single ⟨x.p, x.q, f.app _ x.fst, f.app _ x.snd⟩ 1 := by simp [mapPair]

/-- `swap₂` is an involution on `Chain₂ K`. -/
@[simp] theorem swap₂_swap₂ (K : SSet.{0}) (c : Chain₂ K) :
    swap₂ K (swap₂ K c) = c := by
  have h : (swap₂ K).comp (swap₂ K) = LinearMap.id := linearMap_eq_on_single fun _ ↦ by simp
  exact LinearMap.congr_fun h c

/-- `dLeft ∘ dLeft = 0`. -/
theorem dLeft_dLeft (K : SSet.{0}) (c : Chain₂ K) : dLeft K (dLeft K c) = 0 := by
  have h : (dLeft K).comp (dLeft K) = 0 := by
    refine linearMap_eq_on_single fun ⟨p, q, σ, τ⟩ ↦ ?_
    cases p with
    | zero => simp
    | succ p =>
      cases p with
      | zero => simp
      | succ p =>
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, dLeft_single_succ, map_sum]
        exact sum_delta_delta_eq_zero (M := Chain₂ K) σ fun σ' ↦ Finsupp.single ⟨p, q, σ', τ⟩ 1
  exact LinearMap.congr_fun h c

/-- `dRight ∘ dRight = 0`. -/
theorem dRight_dRight (K : SSet.{0}) (c : Chain₂ K) : dRight K (dRight K c) = 0 := by
  have h : (dRight K).comp (dRight K) = 0 := by
    refine linearMap_eq_on_single fun ⟨p, q, σ, τ⟩ ↦ ?_
    cases q with
    | zero => simp
    | succ q =>
      cases q with
      | zero => simp
      | succ q =>
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, dRight_single_succ, map_sum]
        exact sum_delta_delta_eq_zero (M := Chain₂ K) τ fun τ' ↦ Finsupp.single ⟨p, q, σ, τ'⟩ 1
  exact LinearMap.congr_fun h c

/-- `dLeft` and `dRight` commute on `Chain₂ K`. -/
theorem dLeft_dRight (K : SSet.{0}) (c : Chain₂ K) :
    dLeft K (dRight K c) = dRight K (dLeft K c) := by
  have h : (dLeft K).comp (dRight K) = (dRight K).comp (dLeft K) := by
    refine linearMap_eq_on_single fun ⟨p, q, σ, τ⟩ ↦ ?_
    cases p with
    | zero => cases q <;> simp
    | succ p =>
      cases q with
      | zero => simp
      | succ q =>
        simp only [LinearMap.comp_apply, dLeft_single_succ, dRight_single_succ, map_sum]
        exact Finset.sum_comm
  exact LinearMap.congr_fun h c

/-- `dPair ∘ dPair = 0` on `Chain₂ K`. -/
theorem dPair_dPair (K : SSet.{0}) (c : Chain₂ K) : dPair K (dPair K c) = 0 := by
  simp only [dPair, LinearMap.add_apply, map_add, dLeft_dLeft, dRight_dRight, dLeft_dRight,
    zero_add, add_zero]
  exact zmod2_add_self _

/-- `dPair` commutes with `swap₂`. -/
theorem dPair_swap₂ (K : SSet.{0}) (c : Chain₂ K) :
    dPair K (swap₂ K c) = swap₂ K (dPair K c) := by
  have hL : (dLeft K).comp (swap₂ K) = (swap₂ K).comp (dRight K) :=
    linearMap_eq_on_single fun ⟨_, q, _, _⟩ ↦ by cases q <;> simp
  have hR : (dRight K).comp (swap₂ K) = (swap₂ K).comp (dLeft K) :=
    linearMap_eq_on_single fun ⟨p, _, _, _⟩ ↦ by cases p <;> simp
  simp only [dPair, LinearMap.add_apply, map_add]
  rw [← LinearMap.comp_apply (dLeft K), hL, ← LinearMap.comp_apply (dRight K), hR]
  simp only [LinearMap.comp_apply]
  exact add_comm _ _

/-- Simplicial maps commute with face maps `δ i`. -/
theorem map_delta_apply {K L : SSet.{0}} (f : K ⟶ L) {n : ℕ} (i : Fin (n + 2)) (σ : K _⦋n + 1⦌) :
    f.app _ (K.δ i σ) = L.δ i (f.app _ σ) := by
  simp [SimplicialObject.δ_def]

/-- `mapChain₁` commutes with `faceSum`. -/
theorem mapChain₁_faceSum {K L : SSet.{0}} (f : K ⟶ L) {n : ℕ} (σ : K _⦋n⦌) :
    mapChain₁ f (faceSum σ) = faceSum (f.app _ σ) := by
  cases n with
  | zero => simp [faceSum]
  | succ n => simp [faceSum, map_delta_apply]

/-- `mapPair` is functorial on identity morphisms. -/
@[simp] theorem mapPair_id (K : SSet.{0}) (c : Chain₂ K) : mapPair (𝟙 K) c = c := by
  have h : mapPair (𝟙 K) = LinearMap.id := linearMap_eq_on_single fun _ ↦ by simp
  exact LinearMap.congr_fun h c

/-- `mapPair` is functorial on compositions. -/
theorem mapPair_comp {K L M : SSet.{0}} (f : K ⟶ L) (g : L ⟶ M) (c : Chain₂ K) :
    mapPair (f ≫ g) c = mapPair g (mapPair f c) := by
  have h : mapPair (f ≫ g) = (mapPair g).comp (mapPair f) :=
    linearMap_eq_on_single fun _ ↦ by simp
  exact LinearMap.congr_fun h c

/-- `mapPair` commutes with `swap₂`. -/
theorem mapPair_swap₂ {K L : SSet.{0}} (f : K ⟶ L) (c : Chain₂ K) :
    mapPair f (swap₂ K c) = swap₂ L (mapPair f c) := by
  have h : (mapPair f).comp (swap₂ K) = (swap₂ L).comp (mapPair f) :=
    linearMap_eq_on_single fun _ ↦ by simp
  exact LinearMap.congr_fun h c

/-- `mapPair` commutes with `dPair`. -/
theorem mapPair_dPair {K L : SSet.{0}} (f : K ⟶ L) (c : Chain₂ K) :
    mapPair f (dPair K c) = dPair L (mapPair f c) := by
  have hL : (mapPair f).comp (dLeft K) = (dLeft L).comp (mapPair f) :=
    linearMap_eq_on_single fun ⟨p, _, _, _⟩ ↦ by cases p <;> simp [map_delta_apply]
  have hR : (mapPair f).comp (dRight K) = (dRight L).comp (mapPair f) :=
    linearMap_eq_on_single fun ⟨_, q, _, _⟩ ↦ by cases q <;> simp [map_delta_apply]
  simp only [dPair, LinearMap.add_apply, map_add]
  rw [← LinearMap.comp_apply (mapPair f), hL, ← LinearMap.comp_apply (mapPair f), hR]
  rfl

/-! ### Part 2: Mod-$2$ Cochain Evaluation on `Chain₂` -/

/-- Mod-$2$ coboundary of a cochain value function `u : K _⦋n⦌ → ZMod 2`. -/
def dCochain {K : SSet.{0}} {n : ℕ} (u : K _⦋n⦌ → ZMod 2) : K _⦋n + 1⦌ → ZMod 2 :=
  fun σ ↦ ∑ i : Fin (n + 2), u (K.δ i σ)

/-- Degree-checked evaluation of an `n`-cochain `u` on an `m`-simplex `σ`. -/
def evalOne {K : SSet.{0}} {n : ℕ} (u : K _⦋n⦌ → ZMod 2) (m : ℕ) (σ : K _⦋m⦌) : ZMod 2 :=
  if h : m = n then u (h ▸ σ) else 0

/-- Evaluating `evalOne` at matching degree recovers `u`. -/
@[simp] theorem evalOne_same {K : SSet.{0}} {n : ℕ} (u : K _⦋n⦌ → ZMod 2) (σ : K _⦋n⦌) :
    evalOne u n σ = u σ := by simp [evalOne]

/-- Evaluation of a pair of cochains `(u, v)` on `Chain₂ K`. -/
def evalPair {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2) (v : K _⦋q⦌ → ZMod 2) :
    Chain₂ K →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun x ↦
    LinearMap.id.smulRight (evalOne u x.p x.fst * evalOne v x.q x.snd)

/-- Evaluation of `evalPair` on a basis pair. -/
@[simp] theorem evalPair_single {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2)
    (v : K _⦋q⦌ → ZMod 2) (x : SimplexPair K) :
    evalPair u v (Finsupp.single x 1) = evalOne u x.p x.fst * evalOne v x.q x.snd := by
  simp [evalPair]

/-- `evalPair u v (swap₂ c) = evalPair v u c`. -/
theorem evalPair_swap₂ {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2)
    (v : K _⦋q⦌ → ZMod 2) (c : Chain₂ K) :
    evalPair u v (swap₂ K c) = evalPair v u c := by
  have h : (evalPair u v).comp (swap₂ K) = evalPair v u :=
    linearMap_eq_on_single fun _ ↦ by simp [mul_comm]
  exact LinearMap.congr_fun h c

/-- Naturality of `evalPair` with respect to `mapPair f`. -/
theorem evalPair_mapPair {K L : SSet.{0}} (f : K ⟶ L) {p q : ℕ}
    (u : L _⦋p⦌ → ZMod 2) (v : L _⦋q⦌ → ZMod 2) (c : Chain₂ K) :
    evalPair u v (mapPair f c) =
      evalPair (fun σ ↦ u (f.app _ σ)) (fun τ ↦ v (f.app _ τ)) c := by
  have hev : ∀ {n m : ℕ} (w : L _⦋n⦌ → ZMod 2) (σ : K _⦋m⦌),
      evalOne w m (f.app _ σ) = evalOne (fun τ ↦ w (f.app _ τ)) m σ := by
    intro n m w σ; by_cases h : m = n
    · subst h; simp
    · simp [evalOne, h]
  have h : (evalPair u v).comp (mapPair f) =
      evalPair (fun σ ↦ u (f.app _ σ)) (fun τ ↦ v (f.app _ τ)) :=
    linearMap_eq_on_single fun _ ↦ by simp [hev]
  exact LinearMap.congr_fun h c

/-- `evalPair (u₁ + u₂) v = evalPair u₁ v + evalPair u₂ v`. -/
theorem evalPair_add_left {K : SSet.{0}} {p q : ℕ} (u₁ u₂ : K _⦋p⦌ → ZMod 2)
    (v : K _⦋q⦌ → ZMod 2) (c : Chain₂ K) :
    evalPair (u₁ + u₂) v c = evalPair u₁ v c + evalPair u₂ v c := by
  have h : evalPair (u₁ + u₂) v = evalPair u₁ v + evalPair u₂ v :=
    linearMap_eq_on_single fun ⟨p', _, _, _⟩ ↦ by
      by_cases hp : p' = p
      · subst hp; simp [add_mul]
      · simp [evalOne, hp]
  exact LinearMap.congr_fun h c

/-- `evalPair u (v₁ + v₂) = evalPair u v₁ + evalPair u v₂`. -/
theorem evalPair_add_right {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2)
    (v₁ v₂ : K _⦋q⦌ → ZMod 2) (c : Chain₂ K) :
    evalPair u (v₁ + v₂) c = evalPair u v₁ c + evalPair u v₂ c := by
  have h : evalPair u (v₁ + v₂) = evalPair u v₁ + evalPair u v₂ :=
    linearMap_eq_on_single fun ⟨_, q', _, _⟩ ↦ by
      by_cases hq : q' = q
      · subst hq; simp [mul_add]
      · simp [evalOne, hq]
  exact LinearMap.congr_fun h c

/-- Adjointness of `dCochain` and `dLeft`: `evalPair (dCochain u) v c = evalPair u v (dLeft c)`. -/
theorem evalPair_dCochain_left {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2)
    (v : K _⦋q⦌ → ZMod 2) (c : Chain₂ K) :
    evalPair (dCochain u) v c = evalPair u v (dLeft K c) := by
  have h : evalPair (dCochain u) v = (evalPair u v).comp (dLeft K) :=
    linearMap_eq_on_single fun ⟨p', _, _, _⟩ ↦ by
      cases p' with
      | zero => simp [evalOne]
      | succ p' =>
        by_cases hp : p' = p
        · subst hp; simp [dCochain, Finset.sum_mul]
        · simp [evalOne, hp]
  exact LinearMap.congr_fun h c

/-- Adjointness of `dCochain` and `dRight`:
`evalPair u (dCochain v) c = evalPair u v (dRight c)`. -/
theorem evalPair_dCochain_right {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2)
    (v : K _⦋q⦌ → ZMod 2) (c : Chain₂ K) :
    evalPair u (dCochain v) c = evalPair u v (dRight K c) := by
  have h : evalPair u (dCochain v) = (evalPair u v).comp (dRight K) :=
    linearMap_eq_on_single fun ⟨_, q', _, _⟩ ↦ by
      cases q' with
      | zero => simp [evalOne]
      | succ q' =>
        by_cases hq : q' = q
        · subst hq; simp [dCochain, Finset.mul_sum]
        · simp [evalOne, hq]
  exact LinearMap.congr_fun h c

/-- Total coboundary adjointness on `Chain₂ K`:
`evalPair u v (dPair c) = evalPair (dCochain u) v c + evalPair u (dCochain v) c`. -/
theorem evalPair_dPair {K : SSet.{0}} {p q : ℕ} (u : K _⦋p⦌ → ZMod 2)
    (v : K _⦋q⦌ → ZMod 2) (c : Chain₂ K) :
    evalPair u v (dPair K c) =
      evalPair (dCochain u) v c + evalPair u (dCochain v) c := by
  simp only [dPair, LinearMap.add_apply, map_add, evalPair_dCochain_left, evalPair_dCochain_right]

/-- If `u` and `v` are mod-$2$ cocycles (`dCochain u = 0` and `dCochain v = 0`), then
`evalPair u v` vanishes on `dPair c`. -/
theorem evalPair_dPair_of_cocycles {K : SSet.{0}} {p q : ℕ} {u : K _⦋p⦌ → ZMod 2}
    {v : K _⦋q⦌ → ZMod 2} (hu : dCochain u = 0) (hv : dCochain v = 0) (c : Chain₂ K) :
    evalPair u v (dPair K c) = 0 := by
  have hz₁ : evalPair (0 : K _⦋p + 1⦌ → ZMod 2) v c = 0 := by
    have h := evalPair_add_left (0 : K _⦋p + 1⦌ → ZMod 2) 0 v c
    rw [zero_add, zmod2_add_self] at h; exact h
  have hz₂ : evalPair u (0 : K _⦋q + 1⦌ → ZMod 2) c = 0 := by
    have h := evalPair_add_right u (0 : K _⦋q + 1⦌ → ZMod 2) 0 c
    rw [zero_add, zmod2_add_self] at h; exact h
  rw [evalPair_dPair, hu, hv, hz₁, hz₂, add_zero]

/-! ### Part 3: Combinatorial Subset Restrictions and Steenrod's Higher Diagonals -/

/-- The rank of `x : Fin (m + 1)` relative to a subset `A ⊆ Fin (m + 1)`: the number of elements
of `A` strictly smaller than `x`. -/
def rankIn {m : ℕ} (A : Finset (Fin (m + 1))) (x : Fin (m + 1)) : ℕ :=
  (A.filter (· < x)).card

/-- The left Steenrod subset `L(A) = A ∪ {x ∉ A | rank_A(x) is even}`. -/
def leftSubset {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin (m + 1)) :=
  A ∪ Finset.univ.filter fun x ↦ x ∉ A ∧ Even (rankIn A x)

/-- The right Steenrod subset `R(A) = A ∪ {x ∉ A | rank_A(x) is odd}`. -/
def rightSubset {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin (m + 1)) :=
  A ∪ Finset.univ.filter fun x ↦ x ∉ A ∧ Odd (rankIn A x)

/-- `A ⊆ leftSubset A`. -/
theorem subset_leftSubset {m : ℕ} (A : Finset (Fin (m + 1))) : A ⊆ leftSubset A :=
  Finset.subset_union_left

/-- `A ⊆ rightSubset A`. -/
theorem subset_rightSubset {m : ℕ} (A : Finset (Fin (m + 1))) : A ⊆ rightSubset A :=
  Finset.subset_union_left

/-- Membership characterization for `leftSubset A`. -/
theorem mem_leftSubset {m : ℕ} (A : Finset (Fin (m + 1))) (x : Fin (m + 1)) :
    x ∈ leftSubset A ↔ x ∈ A ∨ Even (rankIn A x) := by
  simp only [leftSubset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Membership characterization for `rightSubset A`. -/
theorem mem_rightSubset {m : ℕ} (A : Finset (Fin (m + 1))) (x : Fin (m + 1)) :
    x ∈ rightSubset A ↔ x ∈ A ∨ Odd (rankIn A x) := by
  simp only [rightSubset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x ∈ A <;> simp [hx]

/-- The unique strictly increasing simplicial morphism `⦋k⦌ ⟶ ⦋m⦌` with image `S`, given
`h : S.card = k + 1`. -/
def subsetHomCard {m k : ℕ} (S : Finset (Fin (m + 1))) (h : S.card = k + 1) :
    ⦋k⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk (S.orderEmbOfFin h).toOrderHom

/-- Basis element `σ|_S ⊗ σ|_T` in `Chain₂ K` associated to two nonempty subsets `S, T`. -/
def pairOfSubsets (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (S T : Finset (Fin (m + 1))) (hS : S.Nonempty) (hT : T.Nonempty) : Chain₂ K :=
  Finsupp.single
    ⟨S.card - 1, T.card - 1,
      K.map (subsetHomCard S (Nat.succ_pred_eq_of_pos hS.card_pos).symm).op σ,
      K.map (subsetHomCard T (Nat.succ_pred_eq_of_pos hT.card_pos).symm).op σ⟩ 1

/-- Totalized pair restriction `σ|_S ⊗ σ|_T` returning `0` if either `S` or `T` is empty. -/
def pairOfSubsetsOpt (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (S T : Finset (Fin (m + 1))) : Chain₂ K :=
  if h : S.Nonempty ∧ T.Nonempty then pairOfSubsets K σ S T h.1 h.2 else 0

/-- Rewriting `pairOfSubsets` using explicit cardinality witnesses `S.card = p + 1` and
`T.card = q + 1`, with zero degree casts. -/
theorem pairOfSubsets_eq (K : SSet.{0}) {m p q : ℕ} (σ : K _⦋m⦌)
    (S T : Finset (Fin (m + 1))) (hS : S.card = p + 1) (hT : T.card = q + 1) :
    pairOfSubsets K σ S T (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) =
      Finsupp.single ⟨p, q, K.map (subsetHomCard S hS).op σ,
        K.map (subsetHomCard T hT).op σ⟩ 1 := by
  have hp : p = S.card - 1 := by omega
  have hq : q = T.card - 1 := by omega
  subst hp; subst hq; rfl

/-- `pairOfSubsetsOpt` agrees with `pairOfSubsets` on nonempty subsets. -/
theorem pairOfSubsetsOpt_of_nonempty (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    {S T : Finset (Fin (m + 1))} (hS : S.Nonempty) (hT : T.Nonempty) :
    pairOfSubsetsOpt K σ S T = pairOfSubsets K σ S T hS hT := by
  simp [pairOfSubsetsOpt, hS, hT]

/-- `pairOfSubsetsOpt` vanishes when the first subset is empty. -/
@[simp] theorem pairOfSubsetsOpt_empty_left (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (T : Finset (Fin (m + 1))) : pairOfSubsetsOpt K σ ∅ T = 0 := by simp [pairOfSubsetsOpt]

/-- `pairOfSubsetsOpt` vanishes when the second subset is empty. -/
@[simp] theorem pairOfSubsetsOpt_empty_right (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (S : Finset (Fin (m + 1))) : pairOfSubsetsOpt K σ S ∅ = 0 := by simp [pairOfSubsetsOpt]

/-- `swap₂` swaps the two subsets in `pairOfSubsetsOpt`. -/
theorem swap₂_pairOfSubsetsOpt (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (S T : Finset (Fin (m + 1))) :
    swap₂ K (pairOfSubsetsOpt K σ S T) = pairOfSubsetsOpt K σ T S := by
  by_cases h : S.Nonempty ∧ T.Nonempty
  · simp [pairOfSubsetsOpt, pairOfSubsets, h.1, h.2]
  · have h' : ¬ (T.Nonempty ∧ S.Nonempty) := fun ⟨ht, hs⟩ ↦ h ⟨hs, ht⟩
    simp [pairOfSubsetsOpt, h, h']

/-- `mapPair f` commutes with `pairOfSubsetsOpt`. -/
theorem mapPair_pairOfSubsetsOpt {K L : SSet.{0}} (f : K ⟶ L) {m : ℕ} (σ : K _⦋m⦌)
    (S T : Finset (Fin (m + 1))) :
    mapPair f (pairOfSubsetsOpt K σ S T) = pairOfSubsetsOpt L (f.app _ σ) S T := by
  by_cases h : S.Nonempty ∧ T.Nonempty
  · rw [pairOfSubsetsOpt_of_nonempty K σ h.1 h.2,
      pairOfSubsetsOpt_of_nonempty L (f.app _ σ) h.1 h.2]
    simp only [pairOfSubsets, mapPair_single]
    have h1 := (ConcreteCategory.congr_hom
      (f.naturality (subsetHomCard S (Nat.sub_add_cancel h.1.card_pos).symm).op) σ).symm
    have h2 := (ConcreteCategory.congr_hom
      (f.naturality (subsetHomCard T (Nat.sub_add_cancel h.2.card_pos).symm).op) σ).symm
    have h1' : f.app _ (K.map (subsetHomCard S (Nat.sub_add_cancel h.1.card_pos).symm).op σ) =
        L.map (subsetHomCard S (Nat.sub_add_cancel h.1.card_pos).symm).op (f.app _ σ) := by
      simpa only [ConcreteCategory.comp_apply] using h1.symm
    have h2' : f.app _ (K.map (subsetHomCard T (Nat.sub_add_cancel h.2.card_pos).symm).op σ) =
        L.map (subsetHomCard T (Nat.sub_add_cancel h.2.card_pos).symm).op (f.app _ σ) := by
      simpa only [ConcreteCategory.comp_apply] using h2.symm
    rw [h1', h2']
  · simp [pairOfSubsetsOpt, h]

/-- Precomposing `subsetHomCard S` with `SimplexCategory.δ j` yields `subsetHomCard` of
`S.erase (S.orderEmbOfFin h j)`. -/
theorem delta_comp_subsetHomCard {m k : ℕ} (S : Finset (Fin (m + 1)))
    (h : S.card = k + 2) (j : Fin (k + 2))
    (h' : (S.erase (S.orderEmbOfFin h j)).card = k + 1) :
    SimplexCategory.δ j ≫ subsetHomCard S h =
      subsetHomCard (S.erase (S.orderEmbOfFin h j)) h' := by
  let y := S.orderEmbOfFin h j
  have hstrict : StrictMono (fun a : Fin (k + 1) ↦ S.orderEmbOfFin h (j.succAbove a)) :=
    (S.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j)
  have hmem : ∀ a : Fin (k + 1), S.orderEmbOfFin h (j.succAbove a) ∈ S.erase y := fun a ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ Fin.succAbove_ne j a ((S.orderEmbOfFin h).injective heq),
      Finset.orderEmbOfFin_mem S h _⟩
  have heq := Finset.orderEmbOfFin_unique (s := S.erase y) h' hmem hstrict
  ext x; exact congrArg Fin.val (congrFun heq x)

/-- Postcomposing `subsetHomCard S'` with `SimplexCategory.δ y` yields `subsetHomCard` of
`S'.map (Fin.succAboveEmb y)`. -/
theorem subsetHomCard_comp_delta {m k : ℕ} (y : Fin (m + 2)) (S' : Finset (Fin (m + 1)))
    (h' : S'.card = k + 1) (h : (S'.map (Fin.succAboveEmb y)).card = k + 1) :
    subsetHomCard S' h' ≫ SimplexCategory.δ y =
      subsetHomCard (S'.map (Fin.succAboveEmb y)) h := by
  have hstrict : StrictMono (fun a : Fin (k + 1) ↦ y.succAbove (S'.orderEmbOfFin h' a)) :=
    (Fin.strictMono_succAbove y).comp (S'.orderEmbOfFin h').strictMono
  have hmem : ∀ a : Fin (k + 1),
      y.succAbove (S'.orderEmbOfFin h' a) ∈ S'.map (Fin.succAboveEmb y) := fun a ↦
    Finset.mem_map.mpr ⟨S'.orderEmbOfFin h' a, Finset.orderEmbOfFin_mem S' h' a, rfl⟩
  have heq := Finset.orderEmbOfFin_unique (s := S'.map (Fin.succAboveEmb y)) h hmem hstrict
  ext x; exact congrArg Fin.val (congrFun heq x)

private theorem sset_map_comp_apply (K : SSet.{0}) {a b c : ℕ}
    (g : ⦋a⦌ ⟶ ⦋b⦌) (f : ⦋b⦌ ⟶ ⦋c⦌) (σ : K _⦋c⦌) :
    K.map g.op (K.map f.op σ) = K.map (g ≫ f).op σ := by
  simp [op_comp]

/-- Unconditional left boundary formula for `pairOfSubsetsOpt` valid for all `S, T`. -/
theorem dLeft_pairOfSubsetsOpt (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (S T : Finset (Fin (m + 1))) :
    dLeft K (pairOfSubsetsOpt K σ S T) =
      ∑ y ∈ S, pairOfSubsetsOpt K σ (S.erase y) T := by
  by_cases hT : T.Nonempty
  · rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS; simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
      · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1.symm
        obtain ⟨q, hq⟩ : ∃ q : ℕ, T.card = q + 1 :=
          ⟨T.card - 1, (Nat.succ_pred_eq_of_pos hT.card_pos).symm⟩
        rw [pairOfSubsetsOpt_of_nonempty K σ (Finset.singleton_nonempty y) hT,
          pairOfSubsets_eq K σ {y} T (Finset.card_singleton y) hq, dLeft_single_zero,
          Finset.sum_singleton, Finset.erase_singleton, pairOfSubsetsOpt_empty_left]
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, S.card = k + 2 := ⟨S.card - 2, by omega⟩
        obtain ⟨q, hq⟩ : ∃ q : ℕ, T.card = q + 1 :=
          ⟨T.card - 1, (Nat.succ_pred_eq_of_pos hT.card_pos).symm⟩
        rw [pairOfSubsetsOpt_of_nonempty K σ (Finset.card_pos.mp (by omega)) hT,
          pairOfSubsets_eq K σ S T hk hq, dLeft_single_succ]
        refine Finset.sum_nbij (fun i ↦ S.orderEmbOfFin hk i)
          (fun i _ ↦ Finset.orderEmbOfFin_mem S hk i)
          (fun _ _ _ _ h ↦ (S.orderEmbOfFin hk).injective h)
          (fun y hy ↦ by
            have hy' : y ∈ Set.range (S.orderEmbOfFin hk) := by
              rw [Finset.range_orderEmbOfFin S hk]; exact hy
            rcases hy' with ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, hi⟩) ?_
        intro i _
        have hcard' : (S.erase (S.orderEmbOfFin hk i)).card = k + 1 := by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hk i), hk]; rfl
        rw [pairOfSubsetsOpt_of_nonempty K σ (Finset.card_pos.mp (by omega)) hT,
          pairOfSubsets_eq K σ (S.erase (S.orderEmbOfFin hk i)) T hcard' hq]
        have hmap : K.δ i (K.map (subsetHomCard S hk).op σ) =
            K.map (subsetHomCard (S.erase (S.orderEmbOfFin hk i)) hcard').op σ := by
          rw [SimplicialObject.δ_def, sset_map_comp_apply, delta_comp_subsetHomCard S hk i hcard']
        rw [hmap]
  · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst hTe; simp

/-- Unconditional right boundary formula for `pairOfSubsetsOpt` valid for all `S, T`. -/
theorem dRight_pairOfSubsetsOpt (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (S T : Finset (Fin (m + 1))) :
    dRight K (pairOfSubsetsOpt K σ S T) =
      ∑ y ∈ T, pairOfSubsetsOpt K σ S (T.erase y) := by
  have hsw : (swap₂ K).comp (dLeft K) = (dRight K).comp (swap₂ K) :=
    linearMap_eq_on_single fun ⟨p, _, _, _⟩ ↦ by cases p <;> simp
  have h1 := LinearMap.congr_fun hsw (pairOfSubsetsOpt K σ T S)
  simp only [LinearMap.comp_apply, swap₂_pairOfSubsetsOpt] at h1
  rw [← h1, dLeft_pairOfSubsetsOpt, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ swap₂_pairOfSubsetsOpt K σ (T.erase y) S

/-- Pushing forward `pairOfSubsetsOpt` on a face `K.δ y σ` corresponds to mapping both subsets
along `Fin.succAboveEmb y`. -/
theorem pairOfSubsetsOpt_delta (K : SSet.{0}) {m : ℕ} (σ : K _⦋m + 1⦌) (y : Fin (m + 2))
    (S' T' : Finset (Fin (m + 1))) :
    pairOfSubsetsOpt K (K.δ y σ) S' T' =
      pairOfSubsetsOpt K σ (S'.map (Fin.succAboveEmb y)) (T'.map (Fin.succAboveEmb y)) := by
  by_cases h : S'.Nonempty ∧ T'.Nonempty
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, S'.card = p + 1 :=
      ⟨S'.card - 1, (Nat.succ_pred_eq_of_pos h.1.card_pos).symm⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, T'.card = q + 1 :=
      ⟨T'.card - 1, (Nat.succ_pred_eq_of_pos h.2.card_pos).symm⟩
    have hpM : (S'.map (Fin.succAboveEmb y)).card = p + 1 := by rw [Finset.card_map, hp]
    have hqM : (T'.map (Fin.succAboveEmb y)).card = q + 1 := by rw [Finset.card_map, hq]
    rw [pairOfSubsetsOpt_of_nonempty K (K.δ y σ) h.1 h.2,
      pairOfSubsetsOpt_of_nonempty K σ (Finset.map_nonempty.mpr h.1) (Finset.map_nonempty.mpr h.2),
      pairOfSubsets_eq K (K.δ y σ) S' T' hp hq,
      pairOfSubsets_eq K σ (S'.map (Fin.succAboveEmb y)) (T'.map (Fin.succAboveEmb y)) hpM hqM]
    have h1 : K.map (subsetHomCard S' hp).op (K.δ y σ) =
        K.map (subsetHomCard (S'.map (Fin.succAboveEmb y)) hpM).op σ := by
      rw [SimplicialObject.δ_def, sset_map_comp_apply, subsetHomCard_comp_delta y S' hp hpM]
    have h2 : K.map (subsetHomCard T' hq).op (K.δ y σ) =
        K.map (subsetHomCard (T'.map (Fin.succAboveEmb y)) hqM).op σ := by
      rw [SimplicialObject.δ_def, sset_map_comp_apply, subsetHomCard_comp_delta y T' hq hqM]
    rw [h1, h2]
  · simp [pairOfSubsetsOpt, h]

/-- Steenrod's explicit `i`-th higher diagonal `Δ_i(σ) ∈ Chain₂ K` on an `m`-simplex `σ : K _⦋m⦌`:
\[
  \Delta_i(\sigma) = \sum_{\substack{A \subseteq \mathrm{Fin}(m+1) \\ |A| = i + 1}}
    \sigma|_{L(A)} \otimes \sigma|_{R(A)}.
\] -/
def steenrodDiag (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₂ K :=
  ∑ A ∈ (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))),
    pairOfSubsetsOpt K σ (leftSubset A) (rightSubset A)

/-- Linear extension of `steenrodDiag K i` to `Chain₁ K →ₗ[ZMod 2] Chain₂ K`. -/
def steenrodDiagChain (K : SSet.{0}) (i : ℕ) : Chain₁ K →ₗ[ZMod 2] Chain₂ K :=
  Finsupp.lsum (ZMod 2) fun x ↦ LinearMap.id.smulRight (steenrodDiag K i x.2)

/-- Evaluation of `steenrodDiagChain` on a basis simplex. -/
@[simp] theorem steenrodDiagChain_single (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    steenrodDiagChain K i (Finsupp.single ⟨m, σ⟩ 1) = steenrodDiag K i σ := by
  simp [steenrodDiagChain]

/-- Naturality of Steenrod's higher diagonals `Δ_i` along simplicial maps `f : K ⟶ L`. -/
theorem steenrodDiag_naturality {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    mapPair f (steenrodDiag K i σ) = steenrodDiag L i (f.app _ σ) := by
  simp only [steenrodDiag, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mapPair_pairOfSubsetsOpt f σ _ _

/-- Naturality of `steenrodDiagChain` along simplicial maps `f : K ⟶ L`. -/
theorem steenrodDiagChain_naturality {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) (c : Chain₁ K) :
    mapPair f (steenrodDiagChain K i c) = steenrodDiagChain L i (mapChain₁ f c) := by
  have h : (mapPair f).comp (steenrodDiagChain K i) =
      (steenrodDiagChain L i).comp (mapChain₁ f) :=
    linearMap_eq_on_single fun ⟨_, _⟩ ↦ by simp [steenrodDiag_naturality]
  exact LinearMap.congr_fun h c

/-- Degree vanishing: `Δ_i(σ) = 0` whenever `m < i`. -/
theorem steenrodDiag_of_gt (K : SSet.{0}) {i m : ℕ} (h : m < i) (σ : K _⦋m⦌) :
    steenrodDiag K i σ = 0 := by
  unfold steenrodDiag
  have hemp : (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  simp [hemp]

/-- Top-degree normalization: `Δ_m(σ) = σ ⊗ σ`. -/
theorem steenrodDiag_self (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌) :
    steenrodDiag K m σ = Finsupp.single ⟨m, m, σ, σ⟩ 1 := by
  unfold steenrodDiag
  have hpc : (Finset.univ.powersetCard (m + 1) : Finset (Finset (Fin (m + 1)))) =
      {Finset.univ} := by
    ext A
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hcard ↦ Finset.eq_univ_of_card A (by simpa using hcard), fun h ↦ by simp [h]⟩
  have hL : leftSubset (Finset.univ : Finset (Fin (m + 1))) = Finset.univ := by
    ext x; simp [mem_leftSubset]
  have hR : rightSubset (Finset.univ : Finset (Fin (m + 1))) = Finset.univ := by
    ext x; simp [mem_rightSubset]
  have hcard : (Finset.univ : Finset (Fin (m + 1))).card = m + 1 := by simp
  have hid : subsetHomCard (Finset.univ : Finset (Fin (m + 1))) hcard = 𝟙 ⦋m⦌ := by
    have heq : id = ⇑((Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard (fun _ ↦ Finset.mem_univ _) strictMono_id
    ext x; exact (congrArg Fin.val (congrFun heq x)).symm
  rw [hpc, Finset.sum_singleton, hL, hR,
    pairOfSubsetsOpt_of_nonempty K σ Finset.univ_nonempty Finset.univ_nonempty,
    pairOfSubsets_eq K σ Finset.univ Finset.univ hcard hcard, hid, op_id]
  have hidσ : K.map (𝟙 (Opposite.op ⦋m⦌)) σ = σ := by simp
  rw [hidσ]

/-- Degree-`0` identification: `Δ_0(σ)` coincides on the nose with the Alexander–Whitney
diagonal `∑ k : Fin (m + 1), σ|_{[0..k]} ⊗ σ|_{[k..m]}`. -/
theorem steenrodDiag_zero (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌) :
    steenrodDiag K 0 σ =
      ∑ k : Fin (m + 1),
        Finsupp.single
          ⟨k.1, m - k.1,
            K.map (SimplexCategory.subinterval 0 k.1 (by omega)).op σ,
            K.map (SimplexCategory.subinterval k.1 (m - k.1) (by omega)).op σ⟩ 1 := by
  unfold steenrodDiag
  refine (Finset.sum_nbij (fun k : Fin (m + 1) ↦ ({k} : Finset (Fin (m + 1))))
    (fun k _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton k⟩)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun A hA ↦ by
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA).2
      exact ⟨k, Finset.mem_univ k, hk.symm⟩)
    (fun k _ ↦ ?_)).symm
  have hL : leftSubset ({k} : Finset (Fin (m + 1))) = Finset.univ.filter (· ≤ k) := by
    ext x
    simp only [mem_leftSubset, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
      rankIn]
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · have hfilt : ({k} : Finset (Fin (m + 1))).filter (· < x) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hz⟩; exact not_lt.mpr (le_of_lt hlt) hz
      simp [hfilt, le_of_lt hlt]
    · simp
    · have hfilt : ({k} : Finset (Fin (m + 1))).filter (· < x) = {k} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hgt⟩⟩
      simp [hfilt, ne_of_gt hgt, not_le.mpr hgt]
  have hR : rightSubset ({k} : Finset (Fin (m + 1))) = Finset.univ.filter (k ≤ ·) := by
    ext x
    simp only [mem_rightSubset, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
      rankIn]
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · have hfilt : ({k} : Finset (Fin (m + 1))).filter (· < x) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hz⟩; exact not_lt.mpr (le_of_lt hlt) hz
      simp [hfilt, ne_of_lt hlt, not_le.mpr hlt]
    · simp
    · have hfilt : ({k} : Finset (Fin (m + 1))).filter (· < x) = {k} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hgt⟩⟩
      simp [hfilt, le_of_lt hgt]
  have hLcard : (Finset.univ.filter (· ≤ k)).card = k.1 + 1 := by
    have hbij : (Finset.univ.filter (· ≤ k)).card = (Finset.univ : Finset (Fin (k.1 + 1))).card :=
      Finset.card_bij
        (fun x hx ↦ (⟨x.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2⟩ : Fin (k.1 + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (k.1 + 1) → ℕ) h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.le_of_lt_succ b.2⟩, rfl⟩)
    simpa using hbij
  have hRcard : (Finset.univ.filter (k ≤ ·)).card = (m - k.1) + 1 := by
    have hbij : (Finset.univ.filter (k ≤ ·)).card =
        (Finset.univ : Finset (Fin (m - k.1 + 1))).card :=
      Finset.card_bij
        (fun x hx ↦ (⟨x.1 - k.1, by have := (Finset.mem_filter.mp hx).2; omega⟩ :
          Fin (m - k.1 + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have ha' : k.1 ≤ a.1 := (Finset.mem_filter.mp ha).2
          have hb' : k.1 ≤ b.1 := (Finset.mem_filter.mp hb).2
          have hval : a.1 - k.1 = b.1 - k.1 :=
            congrArg (Fin.val : Fin (m - k.1 + 1) → ℕ) h
          exact Fin.ext (by omega))
        (fun b _ ↦ ⟨⟨k.1 + b.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k.1 ≤ k.1 + b.1; omega⟩,
          Fin.ext (by change (k.1 + b.1) - k.1 = b.1; omega)⟩)
    simpa using hbij
  have hLhom : subsetHomCard (Finset.univ.filter (· ≤ k)) hLcard =
      SimplexCategory.subinterval 0 k.1 (by omega) := by
    have heq := Finset.orderEmbOfFin_unique (s := Finset.univ.filter (· ≤ k)) hLcard
      (f := fun a : Fin (k.1 + 1) ↦ (SimplexCategory.subinterval 0 k.1 (by omega)).toOrderHom a)
      (fun a ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Fin.le_def]; change a.1 + 0 ≤ k.1; omega⟩)
      (fun a b hab ↦ by
        rw [Fin.lt_def]; change a.1 + 0 < b.1 + 0; omega)
    ext x; exact (congrArg Fin.val (congrFun heq x)).symm
  have hRhom : subsetHomCard (Finset.univ.filter (k ≤ ·)) hRcard =
      SimplexCategory.subinterval k.1 (m - k.1) (by omega) := by
    have heq := Finset.orderEmbOfFin_unique (s := Finset.univ.filter (k ≤ ·)) hRcard
      (f := fun a : Fin (m - k.1 + 1) ↦
        (SimplexCategory.subinterval k.1 (m - k.1) (by omega)).toOrderHom a)
      (fun a ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Fin.le_def]; change k.1 ≤ a.1 + k.1; omega⟩)
      (fun a b hab ↦ by
        rw [Fin.lt_def]; change a.1 + k.1 < b.1 + k.1; omega)
    ext x; exact (congrArg Fin.val (congrFun heq x)).symm
  rw [hL, hR,
    pairOfSubsetsOpt_of_nonempty K σ (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega)),
    pairOfSubsets_eq K σ _ _ hLcard hRcard, hLhom, hRhom]

/-! ### Part 4: Unified Boundary Formula for Steenrod's Higher Diagonals -/

private theorem rankIn_map_succAbove {m : ℕ} (y : Fin (m + 2))
    (A' : Finset (Fin (m + 1))) (z : Fin (m + 1)) :
    rankIn (A'.map (Fin.succAboveEmb y)) (y.succAbove z) = rankIn A' z := by
  unfold rankIn
  refine (Finset.card_bij (fun a _ ↦ y.succAbove a) ?_ ?_ ?_).symm
  · intro a ha
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
        Fin.strictMono_succAbove y (Finset.mem_filter.mp ha).2⟩
  · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
  · intro x hx
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hx).1 with ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha,
      (Fin.strictMono_succAbove y).lt_iff_lt.mp (Finset.mem_filter.mp hx).2⟩, rfl⟩

private theorem leftSubset_map_succAbove {m : ℕ} (y : Fin (m + 2))
    (A' : Finset (Fin (m + 1))) :
    (leftSubset A').map (Fin.succAboveEmb y) =
      (leftSubset (A'.map (Fin.succAboveEmb y))).erase y := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, mem_leftSubset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Fin.succAbove_ne y z, ?_⟩
    rcases hz with hzA | hzE
    · left; exact ⟨z, hzA, rfl⟩
    · right; change Even (rankIn (A'.map (Fin.succAboveEmb y)) (y.succAbove z))
      rwa [rankIn_map_succAbove]
  · rintro ⟨hne, hx⟩
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨z, ?_, rfl⟩
    rcases hx with ⟨w, hw, hwz⟩ | hE
    · left; rwa [← Fin.succAbove_right_injective hwz]
    · right; rwa [← rankIn_map_succAbove y A' z]

private theorem rightSubset_map_succAbove {m : ℕ} (y : Fin (m + 2))
    (A' : Finset (Fin (m + 1))) :
    (rightSubset A').map (Fin.succAboveEmb y) =
      (rightSubset (A'.map (Fin.succAboveEmb y))).erase y := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, mem_rightSubset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Fin.succAbove_ne y z, ?_⟩
    rcases hz with hzA | hzO
    · left; exact ⟨z, hzA, rfl⟩
    · right; change Odd (rankIn (A'.map (Fin.succAboveEmb y)) (y.succAbove z))
      rwa [rankIn_map_succAbove]
  · rintro ⟨hne, hx⟩
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨z, ?_, rfl⟩
    rcases hx with ⟨w, hw, hwz⟩ | hO
    · left; rwa [← Fin.succAbove_right_injective hwz]
    · right; rwa [← rankIn_map_succAbove y A' z]

private theorem steenrodDiag_faceSum_eq {K : SSet.{0}} (i : ℕ) {m : ℕ} (σ : K _⦋m + 1⦌) :
    steenrodDiagChain K i (faceSum σ) =
      ∑ A ∈ (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 2)))),
        ∑ y ∈ Finset.univ \ A,
          pairOfSubsetsOpt K σ ((leftSubset A).erase y) ((rightSubset A).erase y) := by
  rw [faceSum, map_sum]
  simp only [steenrodDiagChain_single, steenrodDiag]
  rw [Finset.sum_sigma' (s := Finset.univ)
      (t := fun _ : Fin (m + 2) ↦
        (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))))
      (f := fun y A' ↦ pairOfSubsetsOpt K (K.δ y σ) (leftSubset A') (rightSubset A')),
    Finset.sum_sigma'
      (s := (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 2)))))
      (t := fun A ↦ Finset.univ \ A)
      (f := fun A y ↦ pairOfSubsetsOpt K σ ((leftSubset A).erase y) ((rightSubset A).erase y))]
  refine Finset.sum_nbij'
    (fun p : Σ _ : Fin (m + 2), Finset (Fin (m + 1)) ↦ ⟨p.2.map (Fin.succAboveEmb p.1), p.1⟩)
    (fun q : Σ _ : Finset (Fin (m + 2)), Fin (m + 2) ↦
      ⟨q.2, q.1.preimage (Fin.succAboveEmb q.2)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, A'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_sdiff] at hp ⊢
    refine ⟨by rw [Finset.card_map]; exact hp, ?_⟩
    simp only [Finset.mem_map]; rintro ⟨a, -, ha⟩; exact Fin.succAbove_ne y a ha
  · rintro ⟨A, y⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hq ⊢
    have hmap : (A.preimage (Fin.succAboveEmb y)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)).map (Fin.succAboveEmb y) = A := by
      ext z; simp only [Finset.mem_map]
      refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ Finset.mem_preimage.mp ha, fun hz ↦ ?_⟩
      have hzy : z ≠ y := fun heq ↦ hq.2 (heq ▸ hz)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hzy
      exact ⟨a, Finset.mem_preimage.mpr hz, rfl⟩
    rw [← Finset.card_map (Fin.succAboveEmb y), hmap]; exact hq.1
  · rintro ⟨y, A'⟩ _; refine Sigma.ext rfl (heq_of_eq ?_); ext z; simp
  · rintro ⟨A, y⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hq
    refine Sigma.ext ?_ (heq_of_eq rfl)
    ext z; simp only [Finset.mem_map]
    refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ Finset.mem_preimage.mp ha, fun hz ↦ ?_⟩
    have hzy : z ≠ y := fun heq ↦ hq.2 (heq ▸ hz)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hzy
    exact ⟨a, Finset.mem_preimage.mpr hz, rfl⟩
  · rintro ⟨y, A'⟩ _
    rw [pairOfSubsetsOpt_delta, leftSubset_map_succAbove, rightSubset_map_succAbove]

private theorem dPair_steenrodDiag_add_faceSum_eq_inner (K : SSet.{0}) (i : ℕ) {m : ℕ}
    (σ : K _⦋m⦌) :
    dPair K (steenrodDiag K i σ) + steenrodDiagChain K i (faceSum σ) =
      ∑ A ∈ (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))),
        ∑ y ∈ A,
          (pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A) +
            pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)) := by
  have hDP :
      dPair K (steenrodDiag K i σ) =
        (∑ A ∈ (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))),
            ∑ y ∈ A,
              (pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A) +
                pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y))) +
          (∑ A ∈ (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))),
            ∑ y ∈ Finset.univ \ A,
              pairOfSubsetsOpt K σ ((leftSubset A).erase y) ((rightSubset A).erase y)) := by
    simp only [steenrodDiag, map_sum, dPair, LinearMap.add_apply, dLeft_pairOfSubsetsOpt,
      dRight_pairOfSubsetsOpt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hLsplit :
        (∑ y ∈ leftSubset A, pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A)) =
          (∑ y ∈ A, pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A)) +
            (∑ y ∈ leftSubset A \ A,
              pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (subset_leftSubset A)]
    have hRsplit :
        (∑ y ∈ rightSubset A, pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)) =
          (∑ y ∈ A, pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)) +
            (∑ y ∈ rightSubset A \ A,
              pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (subset_rightSubset A)]
    have hpart :
        (∑ y ∈ leftSubset A \ A,
            pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A)) +
          (∑ y ∈ rightSubset A \ A,
            pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)) =
          ∑ y ∈ Finset.univ \ A,
            pairOfSubsetsOpt K σ ((leftSubset A).erase y) ((rightSubset A).erase y) := by
      have hdisj : Disjoint (leftSubset A \ A) (rightSubset A \ A) := by
        rw [Finset.disjoint_left]
        intro y hyL hyR
        have hyA : y ∉ A := (Finset.mem_sdiff.mp hyL).2
        have hE : Even (rankIn A y) :=
          ((mem_leftSubset A y).mp (Finset.mem_sdiff.mp hyL).1).resolve_left hyA
        have hO : Odd (rankIn A y) :=
          ((mem_rightSubset A y).mp (Finset.mem_sdiff.mp hyR).1).resolve_left hyA
        exact (Nat.not_odd_iff_even.mpr hE) hO
      have hunion : (leftSubset A \ A) ∪ (rightSubset A \ A) = Finset.univ \ A := by
        ext y
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_leftSubset,
          mem_rightSubset]
        by_cases hy : y ∈ A
        · simp [hy]
        · simp only [hy, not_false_eq_true, and_true, false_or, iff_true]
          exact Nat.even_or_odd (rankIn A y)
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
        have hE : Even (rankIn A y) :=
          ((mem_leftSubset A y).mp (Finset.mem_sdiff.mp hy).1).resolve_left hyA
        have hyR : y ∉ rightSubset A := by
          rw [mem_rightSubset]; rintro (h | h)
          · exact hyA h
          · exact (Nat.not_odd_iff_even.mpr hE) h
        rw [Finset.erase_eq_of_notMem hyR]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
        have hO : Odd (rankIn A y) :=
          ((mem_rightSubset A y).mp (Finset.mem_sdiff.mp hy).1).resolve_left hyA
        have hyL : y ∉ leftSubset A := by
          rw [mem_leftSubset]; rintro (h | h)
          · exact hyA h
          · exact (Nat.not_even_iff_odd.mpr hO) h
        rw [Finset.erase_eq_of_notMem hyL]
    rw [hLsplit, hRsplit]
    calc
      ((∑ y ∈ A, pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A)) +
          (∑ y ∈ leftSubset A \ A,
            pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A))) +
        ((∑ y ∈ A, pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)) +
          (∑ y ∈ rightSubset A \ A,
            pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)))
        = ((∑ y ∈ A, pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A)) +
            (∑ y ∈ A, pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y))) +
          ((∑ y ∈ leftSubset A \ A,
            pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A)) +
            (∑ y ∈ rightSubset A \ A,
              pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y))) := by abel
      _ = _ := by rw [← Finset.sum_add_distrib, hpart]
  cases m with
  | zero =>
    rw [faceSum, map_zero, add_zero, hDP]
    have hzero :
        (∑ A ∈ (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin 1))),
            ∑ y ∈ Finset.univ \ A,
              pairOfSubsetsOpt K σ ((leftSubset A).erase y) ((rightSubset A).erase y)) = 0 := by
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hcard : A.card = i + 1 := (Finset.mem_powersetCard.mp hA).2
      have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by
        have hle : A.card ≤ 1 := by simpa using Finset.card_le_card (Finset.subset_univ A)
        simp; omega)
      simp [hAu]
    rw [hzero, add_zero]
  | succ m =>
    rw [hDP, steenrodDiag_faceSum_eq, add_assoc, zmod2_add_self, add_zero]

private def posInCompl {m : ℕ} (B : Finset (Fin (m + 1))) (z : Fin (m + 1)) : ℕ :=
  ((Finset.univ \ B).filter (· < z)).card

private def teleLeft {m : ℕ} (B : Finset (Fin (m + 1))) (t : ℕ) : Finset (Fin (m + 1)) :=
  B ∪ (Finset.univ \ B).filter fun z ↦
    (posInCompl B z < t ∧ Even (rankIn B z)) ∨ (t ≤ posInCompl B z ∧ Odd (rankIn B z))

private def teleRight {m : ℕ} (B : Finset (Fin (m + 1))) (t : ℕ) : Finset (Fin (m + 1)) :=
  B ∪ (Finset.univ \ B).filter fun z ↦
    (posInCompl B z < t ∧ Odd (rankIn B z)) ∨ (t ≤ posInCompl B z ∧ Even (rankIn B z))

private theorem teleLeft_zero {m : ℕ} (B : Finset (Fin (m + 1))) :
    teleLeft B 0 = rightSubset B := by
  ext z
  simp only [teleLeft, mem_rightSubset, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Nat.not_lt_zero, false_and, false_or, Nat.zero_le]
  by_cases hz : z ∈ B <;> simp [hz]

private theorem teleRight_zero {m : ℕ} (B : Finset (Fin (m + 1))) :
    teleRight B 0 = leftSubset B := by
  ext z
  simp only [teleRight, mem_leftSubset, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Nat.not_lt_zero, false_and, false_or, Nat.zero_le]
  by_cases hz : z ∈ B <;> simp [hz]

private theorem posInCompl_lt_card {m : ℕ} {B : Finset (Fin (m + 1))} {z : Fin (m + 1)}
    (hz : z ∉ B) : posInCompl B z < (Finset.univ \ B).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : z ∈ (Finset.univ \ B).filter (· < z) := by
    rw [heq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
  exact lt_irrefl z (Finset.mem_filter.mp hmem).2

private theorem teleLeft_card {m : ℕ} (B : Finset (Fin (m + 1))) :
    teleLeft B (Finset.univ \ B).card = leftSubset B := by
  ext z
  simp only [teleLeft, mem_leftSubset, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  by_cases hz : z ∈ B
  · simp [hz]
  · have hlt := posInCompl_lt_card hz
    simp [hz, hlt, not_le.mpr hlt]

private theorem teleRight_card {m : ℕ} (B : Finset (Fin (m + 1))) :
    teleRight B (Finset.univ \ B).card = rightSubset B := by
  ext z
  simp only [teleRight, mem_rightSubset, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  by_cases hz : z ∈ B
  · simp [hz]
  · have hlt := posInCompl_lt_card hz
    simp [hz, hlt, not_le.mpr hlt]

private theorem rankIn_insert_of_notMem {m : ℕ} {B : Finset (Fin (m + 1))} {y z : Fin (m + 1)}
    (hy : y ∉ B) :
    rankIn (insert y B) z = rankIn B z + if y < z then 1 else 0 := by
  unfold rankIn
  rw [Finset.filter_insert]
  split_ifs with hlt
  · rw [Finset.card_insert_of_notMem (fun h ↦ hy (Finset.mem_filter.mp h).1)]
  · rfl

private theorem posInCompl_orderEmbOfFin {m : ℕ} (B : Finset (Fin (m + 1)))
    (t : Fin (Finset.univ \ B).card) :
    posInCompl B ((Finset.univ \ B).orderEmbOfFin rfl t) = t.1 := by
  unfold posInCompl
  let e := (Finset.univ \ B).orderEmbOfFin rfl
  have hbij : ((Finset.univ \ B).filter (· < e t)).card =
      (Finset.univ.filter (fun s : Fin (Finset.univ \ B).card ↦ s < t)).card := by
    refine (Finset.card_bij (fun s _ ↦ e s) ?_ ?_ ?_).symm
    · intro s hs
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem _ rfl s, e.strictMono (Finset.mem_filter.mp hs).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro x hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
      rcases hmem with ⟨s, rfl⟩
      exact ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e.strictMono.lt_iff_lt.mp (Finset.mem_filter.mp hx).2⟩, rfl⟩
  rw [hbij]
  have hfin : (Finset.univ.filter (fun s : Fin (Finset.univ \ B).card ↦ s < t)).card =
      (Finset.univ : Finset (Fin t.1)).card := by
    refine Finset.card_bij (fun s hs ↦ (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin t.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin t.1 → ℕ) h)) ?_
    intro a _
    exact ⟨⟨a.1, lt_trans a.2 t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
  simpa using hfin

private theorem posInCompl_strictMono_on {m : ℕ} {B : Finset (Fin (m + 1))} {x y : Fin (m + 1)}
    (hx : x ∉ B) (hy : y ∉ B) :
    x < y ↔ posInCompl B x < posInCompl B y := by
  let e := (Finset.univ \ B).orderEmbOfFin rfl
  have hx' : x ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
  have hy' : y ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
  rcases hx' with ⟨sx, rfl⟩
  rcases hy' with ⟨sy, rfl⟩
  rw [posInCompl_orderEmbOfFin, posInCompl_orderEmbOfFin, e.strictMono.lt_iff_lt, Fin.lt_def]

private theorem tele_step_identity (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌)
    (B : Finset (Fin (m + 1))) (t : Fin (Finset.univ \ B).card) :
    let y := (Finset.univ \ B).orderEmbOfFin rfl t
    let A := insert y B
    pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A) +
        pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y) =
      pairOfSubsetsOpt K σ (teleLeft B t.1) (teleRight B t.1) +
        pairOfSubsetsOpt K σ (teleLeft B (t.1 + 1)) (teleRight B (t.1 + 1)) := by
  intro y A
  have hy_sdiff : y ∈ Finset.univ \ B := Finset.orderEmbOfFin_mem (Finset.univ \ B) rfl t
  have hyB : y ∉ B := (Finset.mem_sdiff.mp hy_sdiff).2
  have hposy : posInCompl B y = t.1 := posInCompl_orderEmbOfFin B t
  have hmatch_ne : ∀ z : Fin (m + 1), z ≠ y →
      (z ∈ leftSubset A ↔ z ∈ teleLeft B t.1) ∧
      (z ∈ leftSubset A ↔ z ∈ teleLeft B (t.1 + 1)) ∧
      (z ∈ rightSubset A ↔ z ∈ teleRight B t.1) ∧
      (z ∈ rightSubset A ↔ z ∈ teleRight B (t.1 + 1)) := by
    intro z hzy
    by_cases hzB : z ∈ B
    · simp [A, mem_leftSubset, mem_rightSubset, teleLeft, teleRight, hzB]
    · have hpos_ne : posInCompl B z ≠ t.1 := by
        intro heq
        rcases lt_trichotomy z y with hlt | rfl | hgt
        · have := (posInCompl_strictMono_on hzB hyB).mp hlt; omega
        · exact hzy rfl
        · have := (posInCompl_strictMono_on hyB hzB).mp hgt; omega
      have hyz_iff : y < z ↔ t.1 < posInCompl B z := by
        rw [posInCompl_strictMono_on hyB hzB, hposy]
      have hrank : rankIn A z = rankIn B z + if y < z then 1 else 0 :=
        rankIn_insert_of_notMem hyB
      have hlt_iff : posInCompl B z < t.1 ↔ posInCompl B z < t.1 + 1 := by omega
      have hle_iff : t.1 ≤ posInCompl B z ↔ t.1 + 1 ≤ posInCompl B z := by omega
      have hL_t : z ∈ leftSubset A ↔ z ∈ teleLeft B t.1 := by
        simp only [A, mem_leftSubset, Finset.mem_insert, hzy, hzB, or_self, false_or, hrank,
          teleLeft, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          not_false_eq_true, and_self, true_and]
        by_cases hlt : y < z
        · have ht : t.1 < posInCompl B z := hyz_iff.mp hlt
          simp [hlt, (by omega : t.1 ≤ posInCompl B z), Nat.even_add_one, Nat.not_even_iff_odd]
        · have ht : posInCompl B z < t.1 := by have := mt hyz_iff.mpr hlt; omega
          simp [hlt, ht]
      have hR_t : z ∈ rightSubset A ↔ z ∈ teleRight B t.1 := by
        simp only [A, mem_rightSubset, Finset.mem_insert, hzy, hzB, or_self, false_or, hrank,
          teleRight, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          not_false_eq_true, and_self, true_and]
        by_cases hlt : y < z
        · have ht : t.1 < posInCompl B z := hyz_iff.mp hlt
          simp [hlt, (by omega : t.1 ≤ posInCompl B z), Nat.odd_add_one, Nat.not_odd_iff_even]
        · have ht : posInCompl B z < t.1 := by have := mt hyz_iff.mpr hlt; omega
          simp [hlt, ht]
      refine ⟨hL_t, hL_t.trans ?_, hR_t, hR_t.trans ?_⟩
      · simp only [teleLeft, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, hzB, not_false_eq_true, and_self, true_and, false_or, hlt_iff, hle_iff]
      · simp only [teleRight, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, hzB, not_false_eq_true, and_self, true_and, false_or, hlt_iff, hle_iff]
  rcases Nat.even_or_odd (rankIn B y) with hE | hO
  · have h1 : (leftSubset A).erase y = teleLeft B t.1 := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [teleLeft, hyB, hposy, Nat.not_odd_iff_even.mpr hE]
      · simp [Finset.mem_erase, hzy, (hmatch_ne z hzy).1]
    have h2 : rightSubset A = teleRight B t.1 := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [A, mem_rightSubset, teleRight, hyB, hposy, hE]
      · exact (hmatch_ne z hzy).2.2.1
    have h3 : leftSubset A = teleLeft B (t.1 + 1) := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [A, mem_leftSubset, teleLeft, hyB, hposy, hE]
      · exact (hmatch_ne z hzy).2.1
    have h4 : (rightSubset A).erase y = teleRight B (t.1 + 1) := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [teleRight, hyB, hposy, Nat.not_odd_iff_even.mpr hE]
      · simp [Finset.mem_erase, hzy, (hmatch_ne z hzy).2.2.2]
    rw [h1, h4, h2, h3]
  · have h1 : (leftSubset A).erase y = teleLeft B (t.1 + 1) := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [teleLeft, hyB, hposy, Nat.not_even_iff_odd.mpr hO]
      · simp [Finset.mem_erase, hzy, (hmatch_ne z hzy).2.1]
    have h2 : rightSubset A = teleRight B (t.1 + 1) := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [A, mem_rightSubset, teleRight, hyB, hposy, hO]
      · exact (hmatch_ne z hzy).2.2.2
    have h3 : leftSubset A = teleLeft B t.1 := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [A, mem_leftSubset, teleLeft, hyB, hposy, hO]
      · exact (hmatch_ne z hzy).1
    have h4 : (rightSubset A).erase y = teleRight B t.1 := by
      ext z; by_cases hzy : z = y
      · subst hzy; simp [teleRight, hyB, hposy, Nat.not_even_iff_odd.mpr hO]
      · simp [Finset.mem_erase, hzy, (hmatch_ne z hzy).2.2.1]
    rw [h1, h4, h2, h3, add_comm]

private theorem steenrodDiag_boundary_unified (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    dPair K (steenrodDiag K i σ) + steenrodDiagChain K i (faceSum σ) =
      ∑ B ∈ (Finset.univ.powersetCard i : Finset (Finset (Fin (m + 1)))),
        (pairOfSubsetsOpt K σ (rightSubset B) (leftSubset B) +
          pairOfSubsetsOpt K σ (leftSubset B) (rightSubset B)) := by
  rw [dPair_steenrodDiag_add_faceSum_eq_inner]
  have hreindex :
      (∑ A ∈ (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))),
          ∑ y ∈ A,
            (pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A) +
              pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y))) =
        ∑ B ∈ (Finset.univ.powersetCard i : Finset (Finset (Fin (m + 1)))),
          ∑ y ∈ Finset.univ \ B,
            (pairOfSubsetsOpt K σ ((leftSubset (insert y B)).erase y) (rightSubset (insert y B)) +
              pairOfSubsetsOpt K σ (leftSubset (insert y B))
                ((rightSubset (insert y B)).erase y)) := by
    rw [Finset.sum_sigma'
        (s := (Finset.univ.powersetCard (i + 1) : Finset (Finset (Fin (m + 1)))))
        (t := fun A ↦ A)
        (f := fun A y ↦ pairOfSubsetsOpt K σ ((leftSubset A).erase y) (rightSubset A) +
          pairOfSubsetsOpt K σ (leftSubset A) ((rightSubset A).erase y)),
      Finset.sum_sigma'
        (s := (Finset.univ.powersetCard i : Finset (Finset (Fin (m + 1)))))
        (t := fun B ↦ Finset.univ \ B)
        (f := fun B y ↦
          pairOfSubsetsOpt K σ ((leftSubset (insert y B)).erase y) (rightSubset (insert y B)) +
            pairOfSubsetsOpt K σ (leftSubset (insert y B))
              ((rightSubset (insert y B)).erase y))]
    refine Finset.sum_nbij'
      (fun p : Σ _ : Finset (Fin (m + 1)), Fin (m + 1) ↦ ⟨p.1.erase p.2, p.2⟩)
      (fun q : Σ _ : Finset (Fin (m + 1)), Fin (m + 1) ↦ ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, y⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
      exact ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1]; rfl, Finset.notMem_erase y A⟩
    · rintro ⟨B, y⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ] at hq ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hq.2, hq.1], Finset.mem_insert_self y B⟩
    · rintro ⟨A, y⟩ hp
      simp only [Finset.mem_sigma] at hp
      exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
    · rintro ⟨B, y⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hq
      exact Sigma.ext (Finset.erase_insert hq.2) (heq_of_eq rfl)
    · rintro ⟨A, y⟩ hp
      simp only [Finset.mem_sigma] at hp
      rw [Finset.insert_erase hp.2]
  rw [hreindex]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hord :
      (∑ y ∈ Finset.univ \ B,
          (pairOfSubsetsOpt K σ ((leftSubset (insert y B)).erase y) (rightSubset (insert y B)) +
            pairOfSubsetsOpt K σ (leftSubset (insert y B))
              ((rightSubset (insert y B)).erase y))) =
        ∑ t : Fin (Finset.univ \ B).card,
          (pairOfSubsetsOpt K σ (teleLeft B t.1) (teleRight B t.1) +
            pairOfSubsetsOpt K σ (teleLeft B (t.1 + 1)) (teleRight B (t.1 + 1))) := by
    refine (Finset.sum_nbij (fun t ↦ (Finset.univ \ B).orderEmbOfFin rfl t)
      (fun t _ ↦ Finset.orderEmbOfFin_mem (Finset.univ \ B) rfl t)
      (fun _ _ _ _ h ↦ ((Finset.univ \ B).orderEmbOfFin rfl).injective h)
      (fun y hy ↦ by
        have hy' : y ∈ Set.range ((Finset.univ \ B).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hy
        rcases hy' with ⟨t, ht⟩; exact ⟨t, Finset.mem_univ t, ht⟩)
      (fun t _ ↦ (tele_step_identity K σ B t).symm)).symm
  rw [hord, zmod2_sum_telescope (Finset.univ \ B).card
    (fun t ↦ pairOfSubsetsOpt K σ (teleLeft B t) (teleRight B t)),
    teleLeft_zero, teleRight_zero, teleLeft_card, teleRight_card]

/-- Chain-map property of `Δ_0`: `dPair (Δ_0 σ) + Δ_0 (d σ) = 0`. -/
theorem steenrodDiag_boundary_zero (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌) :
    dPair K (steenrodDiag K 0 σ) + steenrodDiagChain K 0 (faceSum σ) = 0 := by
  rw [steenrodDiag_boundary_unified]
  have hpc : (Finset.univ.powersetCard 0 : Finset (Finset (Fin (m + 1)))) = {∅} := by
    ext B; simp
  have hRempty : rightSubset (∅ : Finset (Fin (m + 1))) = ∅ := by
    ext x; simp [mem_rightSubset, rankIn]
  rw [hpc, Finset.sum_singleton, hRempty, pairOfSubsetsOpt_empty_left,
    pairOfSubsetsOpt_empty_right, add_zero]

/-- Fundamental Steenrod homotopy boundary formula for `i ≥ 1`:
`dPair (Δ_{i+1} σ) + Δ_{i+1} (d σ) = (1 + T) Δ_i(σ)`. -/
theorem steenrodDiag_boundary_succ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    dPair K (steenrodDiag K (i + 1) σ) + steenrodDiagChain K (i + 1) (faceSum σ) =
      steenrodDiag K i σ + swap₂ K (steenrodDiag K i σ) := by
  rw [steenrodDiag_boundary_unified]
  simp only [steenrodDiag, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [swap₂_pairOfSubsetsOpt, add_comm]

/-- Chain-level form of `steenrodDiag_boundary_zero` on arbitrary `c : Chain₁ K`. -/
theorem steenrodDiagChain_boundary_zero (K : SSet.{0}) (c : Chain₁ K) :
    dPair K (steenrodDiagChain K 0 c) + steenrodDiagChain K 0 (dChain₁ K c) = 0 := by
  have h : (dPair K).comp (steenrodDiagChain K 0) + (steenrodDiagChain K 0).comp (dChain₁ K) = 0 :=
    linearMap_eq_on_single fun ⟨_, σ⟩ ↦ by simpa using steenrodDiag_boundary_zero K σ
  exact LinearMap.congr_fun h c

/-- Chain-level form of `steenrodDiag_boundary_succ` on arbitrary `c : Chain₁ K`. -/
theorem steenrodDiagChain_boundary_succ (K : SSet.{0}) (i : ℕ) (c : Chain₁ K) :
    dPair K (steenrodDiagChain K (i + 1) c) + steenrodDiagChain K (i + 1) (dChain₁ K c) =
      steenrodDiagChain K i c + swap₂ K (steenrodDiagChain K i c) := by
  have h : (dPair K).comp (steenrodDiagChain K (i + 1)) +
      (steenrodDiagChain K (i + 1)).comp (dChain₁ K) =
      steenrodDiagChain K i + (swap₂ K).comp (steenrodDiagChain K i) :=
    linearMap_eq_on_single fun ⟨_, σ⟩ ↦ by simpa using steenrodDiag_boundary_succ K i σ
  exact LinearMap.congr_fun h c

/-- `faceSum` vanishes on `0`-simplices. -/
@[simp] theorem faceSum_zero {K : SSet.{0}} (σ : K _⦋0⦌) : faceSum σ = 0 := by rfl

/-- `faceSum` on an `(n + 1)`-simplex is the sum of its faces. -/
@[simp] theorem faceSum_succ {K : SSet.{0}} {n : ℕ} (σ : K _⦋n + 1⦌) :
    faceSum σ = ∑ i : Fin (n + 2), Finsupp.single ⟨n, K.δ i σ⟩ 1 := by rfl

/-- `evalOne u m σ` vanishes whenever `m ≠ n`. -/
@[simp] theorem evalOne_ne {K : SSet.{0}} {n m : ℕ} (u : K _⦋n⦌ → ZMod 2) (h : m ≠ n)
    (σ : K _⦋m⦌) : evalOne u m σ = 0 := by
  simp [evalOne, h]

/-- Unfolding lemma for `dPair`. -/
theorem dPair_apply (K : SSet.{0}) (c : Chain₂ K) : dPair K c = dLeft K c + dRight K c := by rfl

/-- Unfolding lemma for `dCochain`. -/
theorem dCochain_apply {K : SSet.{0}} {n : ℕ} (u : K _⦋n⦌ → ZMod 2) (σ : K _⦋n + 1⦌) :
    dCochain u σ = ∑ i : Fin (n + 2), u (K.δ i σ) := by rfl

/-- Double face sum vanishes in any `ZMod 2`-module. -/
theorem simplicial_double_face_sum_zero {K : SSet.{0}} {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {n : ℕ} (σ : K _⦋n + 2⦌) (f : K _⦋n⦌ → M) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), f (K.δ j (K.δ i σ)) = 0 := by
  let φ : Chain₁ K →ₗ[ZMod 2] M :=
    Finsupp.lsum (ZMod 2) fun x ↦ LinearMap.id.smulRight <|
      if h : x.1 = n then f (h ▸ x.2) else 0
  have h0 : φ (dChain₁ K (dChain₁ K (Finsupp.single ⟨n + 2, σ⟩ 1))) = 0 := by
    rw [dChain₁_dChain₁, map_zero]
  simpa [φ, dChain₁_single, faceSum, map_sum] using h0

/-- Every pair in the support of `steenrodDiag K i σ` (`σ : K _⦋m⦌`) has total degree `m + i`. -/
theorem steenrodDiag_support_deg (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    ∀ x ∈ (steenrodDiag K i σ).support, x.p + x.q = m + i := by
  have hsum : ∀ (s : Finset (Finset (Fin (m + 1)))) (f : Finset (Fin (m + 1)) → Chain₂ K),
      (∀ A ∈ s, ∀ x ∈ (f A).support, x.p + x.q = m + i) →
      ∀ x ∈ (∑ A ∈ s, f A).support, x.p + x.q = m + i := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty => intro x hx; simp at hx
    | insert a s ha ih =>
      intro x hx
      rw [Finset.sum_insert ha] at hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
      · exact hf a (Finset.mem_insert_self a s) x h
      · exact ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) x h
  refine hsum _ _ fun A hA x hx ↦ ?_
  have hAcard : A.card = i + 1 := (Finset.mem_powersetCard.mp hA).2
  by_cases hne : (leftSubset A).Nonempty ∧ (rightSubset A).Nonempty
  · rw [pairOfSubsetsOpt_of_nonempty K σ hne.1 hne.2, pairOfSubsets] at hx
    have hmem := Finsupp.mem_support_iff.mp hx
    have hEq : x = ⟨(leftSubset A).card - 1, (rightSubset A).card - 1,
        K.map (subsetHomCard (leftSubset A) (Nat.sub_add_cancel hne.1.card_pos).symm).op σ,
        K.map (subsetHomCard (rightSubset A) (Nat.sub_add_cancel hne.2.card_pos).symm).op σ⟩ := by
      by_contra hne'
      exact hmem (Finsupp.single_eq_of_ne (fun h ↦ hne' h))
    subst hEq
    have hunion : leftSubset A ∪ rightSubset A = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_leftSubset, mem_rightSubset]
      rcases Nat.even_or_odd (rankIn A y) with hE | hO
      · exact Or.inl (Or.inr hE)
      · exact Or.inr (Or.inr hO)
    have hinter : leftSubset A ∩ rightSubset A = A := by
      ext y
      simp only [Finset.mem_inter, mem_leftSubset, mem_rightSubset]
      constructor
      · rintro ⟨h1 | hE, h2 | hO⟩
        · exact h1
        · exact h1
        · exact h2
        · exact absurd hO (Nat.not_odd_iff_even.mpr hE)
      · intro hy; exact ⟨Or.inl hy, Or.inl hy⟩
    have hcard := Finset.card_union_add_card_inter (leftSubset A) (rightSubset A)
    rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, hAcard] at hcard
    have h1 := hne.1.card_pos
    have h2 := hne.2.card_pos
    dsimp only; omega
  · rw [pairOfSubsetsOpt, dite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hx
    simp at hx

end PaperLib.AlgebraicTopology.SteenrodAlgebra
