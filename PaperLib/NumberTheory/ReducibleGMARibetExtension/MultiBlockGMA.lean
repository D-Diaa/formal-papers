module

public import PaperLib.NumberTheory.GaloisDeformation.BlockGMA
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Pi.Basic
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
public import TauCeti.RingTheory.Semisimple.Schur

import Mathlib.RingTheory.Nakayama

/-!
# Multi-Block Generalized Matrix Algebras, Composite Submodules, and Burnside–Nakayama Lifting

This module generalizes two-block generalized matrix algebras (`GaloisDeformation.blockGMA`) to
arbitrary finite block index types `d : ι → Type*` and develops the algebraic infrastructure used
to extract off-diagonal Galois extensions:

1. **Multi-block GMAs (`multiBlockGMA`)**: the `A`-subalgebra of `Matrix (Σ i, d i) (Σ i, d i) K`
   whose diagonal `(i, i)` blocks have entries in `Set.range (algebraMap A K)` and whose
   off-diagonal `(i, j)` blocks have entries in `Aij i j ≤ K`, together with constructors
   `multiBlockGMAMk` and `multiBlockSingle`, orthogonal block idempotents `multiBlockIdem`,
   block extractions `multiBlockGMADiag` and `multiBlockGMAOffDiag`, the trace form
   `multiBlockGMATrace`, and the two-block equivalence `multiBlockGMAEquivBlockGMA`.
2. **Reducibility ideals and composite submodules**: `blockReducibilityIdeal Aij i`,
   `totalReducibilityIdeal Aij`, and the Bellaïche–Chenevier composite submodule
   `compositeSubmodule Aij i j := (⨆ k ≠ i, k ≠ j, Aij i k * Aij k j).comap (Aij i j).subtype`,
   together with mod-`I` diagonal block algebra homomorphisms `multiBlockGMADiagMod` and Galois
   representations `multiBlockGMADiagRep`.
3. **Burnside surjectivity and Nakayama lifting**: multi-block Burnside surjectivity
   `monoidAlgebra_pi_end_surjective_of_pairwise_noniso` (and its `[IsAlgClosed k]` specialization)
   for finite families of pairwise non-isomorphic irreducible representations, and Nakayama lifting
   `surjective_of_mod_maximalIdeal` / `surjective_monoidAlgebraLift_of_mod_maximalIdeal` over
   local rings.

## Main declarations

* `GaloisDeformation.multiBlockGMA`, `GaloisDeformation.multiBlockGMAMk`,
  `GaloisDeformation.multiBlockSingle`, `GaloisDeformation.multiBlockIdem`,
  `GaloisDeformation.multiBlockGMADiag`, `GaloisDeformation.multiBlockGMAOffDiag`,
  `GaloisDeformation.multiBlockGMATrace`, `GaloisDeformation.multiBlockGMAEquivBlockGMA`.
* `GaloisDeformation.blockReducibilityIdeal`, `GaloisDeformation.totalReducibilityIdeal`,
  `GaloisDeformation.compositeSubmodule`, `GaloisDeformation.multiBlockGMADiagMod`,
  `GaloisDeformation.multiBlockGMADiagRep`.
* `GaloisDeformation.monoidAlgebra_pi_end_surjective_of_pairwise_noniso`,
  `GaloisDeformation.monoidAlgebra_pi_end_surjective_of_isAlgClosed`,
  `GaloisDeformation.surjective_of_mod_maximalIdeal`,
  `GaloisDeformation.surjective_monoidAlgebraLift_of_mod_maximalIdeal`.
-/

public section

open Matrix
open scoped MonoidAlgebra

namespace GaloisDeformation

universe u₁ u₂

/-! ### 1. Multi-block generalized matrix algebras, idempotents, and two-block bridge -/

section MultiBlockGMABasic

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  (Aij : ι → ι → Submodule A K)

/-- The canonical multi-block generalized matrix algebra inside
`Matrix (Σ i, d i) (Σ i, d i) K` whose diagonal `(i, i)` blocks have entries in
`Set.range (algebraMap A K)` and whose off-diagonal `(i, j)` blocks have entries in `Aij i j`,
given diagonal equality `hdiag` and multiplicative closure `hmul`. -/
def multiBlockGMA (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) :
    Subalgebra A (Matrix (Σ i, d i) (Σ i, d i) K) where
  carrier := {M | ∀ i j (p : d i) (q : d j), M ⟨i, p⟩ ⟨j, q⟩ ∈ Aij i j}
  mul_mem' {M N} hM hN i j p q := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun r _ ↦ ?_
    exact hmul i k j (Submodule.mul_mem_mul (hM i k p r) (hN k j r q))
  one_mem' i j p q := by
    by_cases hij : i = j
    · subst hij
      rw [hdiag i]
      by_cases hpq : p = q
      · subst hpq; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Matrix.one_apply_ne, hpq]⟩
    · simp [Matrix.one_apply_ne, hij]
  add_mem' {M N} hM hN i j p q := (Aij i j).add_mem (hM i j p q) (hN i j p q)
  zero_mem' i j _ _ := (Aij i j).zero_mem
  algebraMap_mem' a i j p q := by
    by_cases hij : i = j
    · subst hij
      rw [hdiag i]
      by_cases hpq : p = q
      · subst hpq; exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩
      · exact ⟨0, by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne, hpq]⟩
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne, hij]

variable {d Aij}

/-- Underlying carrier characterization of `multiBlockGMA d Aij hdiag hmul`. -/
theorem multiBlockGMA_def {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k} :
    (multiBlockGMA d Aij hdiag hmul : Set (Matrix (Σ i, d i) (Σ i, d i) K)) =
      {M | ∀ i j (p : d i) (q : d j), M ⟨i, p⟩ ⟨j, q⟩ ∈ Aij i j} := by
  rfl

/-- Membership characterization for `multiBlockGMA d Aij hdiag hmul`. -/
theorem mem_multiBlockGMA_iff {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    {M : Matrix (Σ i, d i) (Σ i, d i) K} :
    M ∈ multiBlockGMA d Aij hdiag hmul ↔
      ∀ i j (p : d i) (q : d j), M ⟨i, p⟩ ⟨j, q⟩ ∈ Aij i j := by
  rfl

/-- Constructor for elements of `multiBlockGMA` from diagonal blocks `D i : Matrix (d i) (d i) A`
and off-diagonal blocks `X i j : Matrix (d i) (d j) (Aij i j)`. -/
def multiBlockGMAMk {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (D : ∀ i, Matrix (d i) (d i) A) (X : ∀ i j, i ≠ j → Matrix (d i) (d j) (Aij i j)) :
    multiBlockGMA d Aij hdiag hmul :=
  ⟨Matrix.of fun a b ↦
    if h : a.1 = b.1 then algebraMap A K (D a.1 a.2 (h.symm ▸ b.2))
    else (X a.1 b.1 h a.2 b.2 : K), by
    intro i j p q
    dsimp
    split_ifs with h
    · subst h; rw [hdiag i]; exact ⟨D i p q, rfl⟩
    · exact (X i j h p q).2⟩

@[simp, grind =]
theorem coe_multiBlockGMAMk {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (D : ∀ i, Matrix (d i) (d i) A) (X : ∀ i j, i ≠ j → Matrix (d i) (d j) (Aij i j))
    (i j : ι) (p : d i) (q : d j) :
    (multiBlockGMAMk (hdiag := hdiag) (hmul := hmul) D X :
      Matrix (Σ k, d k) (Σ k, d k) K) ⟨i, p⟩ ⟨j, q⟩ =
      if h : i = j then algebraMap A K (D i p (h.symm ▸ q)) else (X i j h p q : K) := by
  rfl

/-- Elementary off-diagonal matrix inside `multiBlockGMA` with single entry `b : Aij i j` at
`(⟨i, p⟩, ⟨j, q⟩)` for `i ≠ j`. -/
def multiBlockSingle {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (i j : ι) (_hij : i ≠ j) (p : d i) (q : d j) (b : Aij i j) :
    multiBlockGMA d Aij hdiag hmul :=
  ⟨Matrix.of fun a b' ↦ if a = ⟨i, p⟩ ∧ b' = ⟨j, q⟩ then (b : K) else 0, by
    intro u v r s
    dsimp
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      cases h1; cases h2
      exact b.2
    · exact (Aij u v).zero_mem⟩

@[simp, grind =]
theorem coe_multiBlockSingle {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (i j : ι) (hij : i ≠ j) (p : d i) (q : d j) (b : Aij i j)
    (a b' : Σ k, d k) :
    (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b :
      Matrix (Σ k, d k) (Σ k, d k) K) a b' =
      if a = ⟨i, p⟩ ∧ b' = ⟨j, q⟩ then (b : K) else 0 := by
  rfl

/-- Diagonal block `i` idempotent `e_i` inside `multiBlockGMA d Aij hdiag hmul`. -/
def multiBlockIdem (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) (i : ι) :
    multiBlockGMA d Aij hdiag hmul :=
  multiBlockGMAMk (fun k ↦ if k = i then 1 else 0) (fun _ _ _ ↦ 0)

/-- Definitional equation for `multiBlockIdem`. -/
theorem multiBlockIdem_def (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) (i : ι) :
    multiBlockIdem d hdiag hmul i =
      multiBlockGMAMk (fun k ↦ if k = i then 1 else 0) (fun _ _ _ ↦ 0) := by
  rfl

@[simp, grind =]
theorem coe_multiBlockIdem (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) (i j k : ι) (p : d j) (q : d k) :
    (multiBlockIdem d hdiag hmul i : Matrix (Σ u, d u) (Σ u, d u) K) ⟨j, p⟩ ⟨k, q⟩ =
      if h : j = k ∧ j = i then (if p = h.1.symm ▸ q then 1 else 0) else 0 := by
  rw [multiBlockIdem, coe_multiBlockGMAMk]
  by_cases hjk : j = k
  · subst hjk
    by_cases hji : j = i
    · subst hji; by_cases hpq : p = q <;> simp [Matrix.one_apply, hpq]
    · simp [hji]
  · simp [hjk]

theorem coe_multiBlockIdem_of_ne (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) {i j k : ι} (p : d j) (q : d k)
    (hne : ¬ (j = k ∧ j = i)) :
    (multiBlockIdem d hdiag hmul i : Matrix (Σ u, d u) (Σ u, d u) K) ⟨j, p⟩ ⟨k, q⟩ = 0 := by
  rw [coe_multiBlockIdem]
  simp [hne]

/-- The orthogonal block idempotents sum to `1`. -/
@[simp]
theorem sum_multiBlockIdem (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) :
    ∑ i : ι, multiBlockIdem d hdiag hmul i = 1 := by
  apply Subtype.ext
  ext a b
  change ((multiBlockGMA d Aij hdiag hmul).val
    (∑ i : ι, multiBlockIdem d hdiag hmul i)) a b = _
  rw [map_sum, Matrix.sum_apply]
  simp only [Subalgebra.coe_val, OneMemClass.coe_one]
  rcases a with ⟨j, p⟩; rcases b with ⟨k, q⟩
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hpq : p = q <;> simp [hpq, Matrix.one_apply]
    · intro i _ hij
      exact coe_multiBlockIdem_of_ne hdiag hmul p q (fun ⟨_, h⟩ ↦ hij h.symm)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Matrix.one_apply_ne (by intro h; cases h; exact hjk rfl)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact coe_multiBlockIdem_of_ne hdiag hmul p q (fun ⟨h, _⟩ ↦ hjk h)

/-- Each `multiBlockIdem d hdiag hmul i` is idempotent. -/
@[simp]
theorem multiBlockIdem_sq (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) (i : ι) :
    multiBlockIdem d hdiag hmul i ^ 2 = multiBlockIdem d hdiag hmul i := by
  apply Subtype.ext
  ext a b
  rcases a with ⟨j, p⟩; rcases b with ⟨k, q⟩
  rw [sq, Subalgebra.coe_mul, Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hij : j = i ∧ k = i
  · rw [Finset.sum_eq_single i]
    · obtain ⟨rfl, rfl⟩ := hij
      rw [Finset.sum_eq_single p]
      · by_cases hpq : p = q <;> simp [hpq]
      · intro r _ hrp; simp [Ne.symm hrp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro u _ huj
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coe_multiBlockIdem_of_ne hdiag hmul p r (fun ⟨hju, hji⟩ ↦ huj (hju.symm.trans hji)),
        zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [coe_multiBlockIdem_of_ne hdiag hmul p q (fun ⟨h1, h2⟩ ↦ hij ⟨h2, h1 ▸ h2⟩)]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hju : j = u
    · subst hju
      by_cases hji : j = i
      · subst hji
        have hki : k ≠ j := fun hk ↦ hij ⟨rfl, hk⟩
        rw [coe_multiBlockIdem_of_ne hdiag hmul r q (fun ⟨h, _⟩ ↦ hki h.symm), mul_zero]
      · rw [coe_multiBlockIdem_of_ne hdiag hmul p r (fun ⟨_, h⟩ ↦ hji h), zero_mul]
    · rw [coe_multiBlockIdem_of_ne hdiag hmul p r (fun ⟨h, _⟩ ↦ hju h), zero_mul]

/-- Distinct `multiBlockIdem` idempotents are orthogonal. -/
@[simp]
theorem multiBlockIdem_mul_ne (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) {i j : ι} (hij : i ≠ j) :
    multiBlockIdem d hdiag hmul i * multiBlockIdem d hdiag hmul j = 0 := by
  apply Subtype.ext
  ext a b
  rcases a with ⟨u, p⟩; rcases b with ⟨v, q⟩
  rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.mul_apply,
    Fintype.sum_sigma]
  exact Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun r _ ↦ by
    by_cases hwi : w = i
    · subst hwi
      have hne : ¬ (w = v ∧ w = j) := fun ⟨_, hwj⟩ ↦ hij hwj
      simp [hne]
    · have hne : ¬ (u = w ∧ u = i) := fun ⟨huw, hui⟩ ↦ hwi (huw.symm.trans hui)
      simp [hne]

/-- Lift of the `(i, i)` diagonal block of an element of `multiBlockGMA` to
`Matrix (d i) (d i) A`. -/
noncomputable def multiBlockGMADiag {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (x : multiBlockGMA d Aij hdiag hmul) (i : ι) : Matrix (d i) (d i) A :=
  Matrix.of fun p q ↦ Classical.choose (by
    have hx := (mem_multiBlockGMA_iff.mp x.2) i i p q
    rwa [hdiag i] at hx)

/-- The `(i, j)` off-diagonal (or general) block of an element of `multiBlockGMA` valued in
`Aij i j`. -/
def multiBlockGMAOffDiag {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (x : multiBlockGMA d Aij hdiag hmul) (i j : ι) : Matrix (d i) (d j) (Aij i j) :=
  Matrix.of fun p q ↦ ⟨x.1 ⟨i, p⟩ ⟨j, q⟩, (mem_multiBlockGMA_iff.mp x.2) i j p q⟩

@[simp, grind =]
theorem algebraMap_multiBlockGMADiag
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (x : multiBlockGMA d Aij hdiag hmul) (i : ι) (p q : d i) :
    algebraMap A K (multiBlockGMADiag x i p q) = x.1 ⟨i, p⟩ ⟨i, q⟩ := by
  exact Classical.choose_spec (by
    have hx := (mem_multiBlockGMA_iff.mp x.2) i i p q
    rwa [hdiag i] at hx)

@[simp, grind =]
theorem coe_multiBlockGMAOffDiag
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (x : multiBlockGMA d Aij hdiag hmul) (i j : ι) (p : d i) (q : d j) :
    (multiBlockGMAOffDiag x i j p q : K) = x.1 ⟨i, p⟩ ⟨j, q⟩ := by
  rfl

theorem multiBlockGMADiag_multiBlockGMAMk
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K))
    (D : ∀ i, Matrix (d i) (d i) A) (X : ∀ i j, i ≠ j → Matrix (d i) (d j) (Aij i j)) (i : ι) :
    multiBlockGMADiag (multiBlockGMAMk (hdiag := hdiag) (hmul := hmul) D X) i = D i := by
  ext p q
  apply hinj
  simp

@[simp, grind =]
theorem multiBlockGMAOffDiag_multiBlockGMAMk
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (D : ∀ i, Matrix (d i) (d i) A) (X : ∀ i j, i ≠ j → Matrix (d i) (d j) (Aij i j))
    {i j : ι} (hij : i ≠ j) :
    multiBlockGMAOffDiag (multiBlockGMAMk (hdiag := hdiag) (hmul := hmul) D X) i j = X i j hij := by
  ext p q
  simp [hij]

theorem multiBlockGMADiag_multiBlockSingle
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K))
    (i j : ι) (hij : i ≠ j) (p : d i) (q : d j) (b : Aij i j) (k : ι) :
    multiBlockGMADiag (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b) k = 0 := by
  ext r s
  apply hinj
  rw [algebraMap_multiBlockGMADiag, coe_multiBlockSingle]
  split_ifs with h
  · exfalso; exact hij (congrArg Sigma.fst h.1 |>.symm.trans (congrArg Sigma.fst h.2))
  · simp

@[simp, grind =]
theorem multiBlockGMAOffDiag_multiBlockSingle
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (i j : ι) (hij : i ≠ j) (p : d i) (q : d j) (b : Aij i j) (r : d i) (s : d j) :
    multiBlockGMAOffDiag (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b) i j r s =
      if r = p ∧ s = q then b else 0 := by
  apply Subtype.ext
  rw [coe_multiBlockGMAOffDiag, coe_multiBlockSingle]
  by_cases hrp : r = p <;> by_cases hsq : s = q
  · subst hrp hsq; simp
  · simp [hrp, hsq]
  · simp [hrp, hsq]
  · simp [hrp, hsq]

theorem multiBlockGMADiag_zero
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K)) (i : ι) :
    multiBlockGMADiag (0 : multiBlockGMA d Aij hdiag hmul) i = 0 := by
  ext p q; apply hinj; simp

theorem multiBlockGMADiag_one
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K)) (i : ι) :
    multiBlockGMADiag (1 : multiBlockGMA d Aij hdiag hmul) i = 1 := by
  ext p q; apply hinj
  by_cases hpq : p = q <;> [subst hpq; skip] <;> simp [Matrix.one_apply_ne, *]

theorem multiBlockGMADiag_add
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K)) (x y : multiBlockGMA d Aij hdiag hmul)
    (i : ι) :
    multiBlockGMADiag (x + y) i = multiBlockGMADiag x i + multiBlockGMADiag y i := by
  ext p q; apply hinj; simp

theorem multiBlockGMADiag_smul
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K)) (a : A) (x : multiBlockGMA d Aij hdiag hmul)
    (i : ι) :
    multiBlockGMADiag (a • x) i = a • multiBlockGMADiag x i := by
  ext p q; apply hinj
  rw [algebraMap_multiBlockGMADiag, SetLike.val_smul, Matrix.smul_apply, Algebra.smul_def,
    Matrix.smul_apply, smul_eq_mul, map_mul, algebraMap_multiBlockGMADiag]

/-- The `A`-linear trace form `multiBlockGMATrace : multiBlockGMA d Aij hdiag hmul →ₗ[A] A`
restricting `Matrix.trace` when `algebraMap A K` is injective. -/
noncomputable def multiBlockGMATrace
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k)
    (hinj : Function.Injective (algebraMap A K)) :
    multiBlockGMA d Aij hdiag hmul →ₗ[A] A where
  toFun x := ∑ i : ι, (multiBlockGMADiag x i).trace
  map_add' x y := by
    simp only [multiBlockGMADiag_add hinj, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [multiBlockGMADiag_smul hinj, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]

/-- Explicit block-trace sum formula for `multiBlockGMATrace`. -/
theorem multiBlockGMATrace_def
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k)
    (hinj : Function.Injective (algebraMap A K)) (x : multiBlockGMA d Aij hdiag hmul) :
    multiBlockGMATrace hdiag hmul hinj x = ∑ i : ι, (multiBlockGMADiag x i).trace := by
  rfl

@[simp, grind =]
theorem algebraMap_multiBlockGMATrace
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K)) (x : multiBlockGMA d Aij hdiag hmul) :
    algebraMap A K (multiBlockGMATrace hdiag hmul hinj x) = x.1.trace := by
  simp only [multiBlockGMATrace_def, map_sum, Matrix.trace, Matrix.diag,
    algebraMap_multiBlockGMADiag, Fintype.sum_sigma]

/-- `multiBlockGMATrace` is symmetric on products: `T(x * y) = T(y * x)`. -/
theorem multiBlockGMATrace_mul_comm
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hinj : Function.Injective (algebraMap A K)) (x y : multiBlockGMA d Aij hdiag hmul) :
    multiBlockGMATrace hdiag hmul hinj (x * y) =
      multiBlockGMATrace hdiag hmul hinj (y * x) :=
  hinj <| by simp [Matrix.trace_mul_comm x.1 y.1]

end MultiBlockGMABasic

section TwoBlockBridge

/-- Auxiliary `2 × 2` submodule matrix for bridging `multiBlockGMA` (`ι = Bool`) to `blockGMA`. -/
@[expose] def twoBlockSubmodules (A K : Type*) [CommRing A] [CommRing K] [Algebra A K]
    (B C : Submodule A K) : Bool → Bool → Submodule A K
  | false, false => LinearMap.range (Algebra.linearMap A K)
  | false, true => B
  | true, false => C
  | true, true => LinearMap.range (Algebra.linearMap A K)

/-- Two-block index type family `Bool → Type (max u₁ u₂)` lifting `d₁` and `d₂` to a common
universe so `multiBlockGMA` can index unequal-universe two-block matrices. -/
@[expose] def twoBlockIndex (d₁ : Type u₁) (d₂ : Type u₂) : Bool → Type (max u₁ u₂)
  | false => ULift.{u₂} d₁
  | true => ULift.{u₁} d₂

/-- `Fintype` instance on each block index component of `twoBlockIndex d₁ d₂`. -/
scoped instance instFintypeTwoBlockIndex {d₁ : Type u₁} {d₂ : Type u₂}
    [Fintype d₁] [Fintype d₂] (b : Bool) : Fintype (twoBlockIndex d₁ d₂ b) :=
  match b with
  | false => inferInstanceAs (Fintype (ULift.{u₂} d₁))
  | true => inferInstanceAs (Fintype (ULift.{u₁} d₂))

/-- `DecidableEq` instance on each block index component of `twoBlockIndex d₁ d₂`. -/
scoped instance instDecidableEqTwoBlockIndex {d₁ : Type u₁} {d₂ : Type u₂}
    [DecidableEq d₁] [DecidableEq d₂] (b : Bool) : DecidableEq (twoBlockIndex d₁ d₂ b) :=
  match b with
  | false => inferInstanceAs (DecidableEq (ULift.{u₂} d₁))
  | true => inferInstanceAs (DecidableEq (ULift.{u₁} d₂))

private def sigmaBoolEquivSum (d₁ : Type u₁) (d₂ : Type u₂) :
    (Σ b : Bool, twoBlockIndex d₁ d₂ b) ≃ d₁ ⊕ d₂ where
  toFun
    | ⟨false, p⟩ => Sum.inl p.down
    | ⟨true, p⟩ => Sum.inr p.down
  invFun
    | Sum.inl p => ⟨false, ⟨p⟩⟩
    | Sum.inr p => ⟨true, ⟨p⟩⟩
  left_inv := fun ⟨b, p⟩ ↦ by cases b <;> rfl
  right_inv := fun x ↦ by cases x <;> rfl

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- Canonical `A`-algebra isomorphism identifying the `ι = Bool` multi-block GMA with
`GaloisDeformation.blockGMA d₁ d₂ B C hBC`. -/
def multiBlockGMAEquivBlockGMA
    {d₁ : Type u₁} {d₂ : Type u₂} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule A K} (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap A K))
    (hdiag : ∀ i : Bool,
      twoBlockSubmodules A K B C i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k : Bool,
      twoBlockSubmodules A K B C i j * twoBlockSubmodules A K B C j k ≤
        twoBlockSubmodules A K B C i k) :
    multiBlockGMA (twoBlockIndex d₁ d₂) (twoBlockSubmodules A K B C) hdiag hmul ≃ₐ[A]
      blockGMA d₁ d₂ B C hBC where
  toFun x :=
    ⟨Matrix.reindex (sigmaBoolEquivSum d₁ d₂) (sigmaBoolEquivSum d₁ d₂) x.1, by
      refine ⟨fun p q ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_⟩
      · simpa [twoBlockSubmodules, sigmaBoolEquivSum] using
          (mem_multiBlockGMA_iff.mp x.2) false false ⟨p⟩ ⟨q⟩
      · simpa [twoBlockSubmodules, sigmaBoolEquivSum] using
          (mem_multiBlockGMA_iff.mp x.2) false true ⟨p⟩ ⟨q⟩
      · simpa [twoBlockSubmodules, sigmaBoolEquivSum] using
          (mem_multiBlockGMA_iff.mp x.2) true false ⟨p⟩ ⟨q⟩
      · simpa [twoBlockSubmodules, sigmaBoolEquivSum] using
          (mem_multiBlockGMA_iff.mp x.2) true true ⟨p⟩ ⟨q⟩⟩
  invFun y :=
    ⟨Matrix.reindex (sigmaBoolEquivSum d₁ d₂).symm (sigmaBoolEquivSum d₁ d₂).symm y.1, by
      intro i j p q
      rcases i with _ | _ <;> rcases j with _ | _
      · exact LinearMap.mem_range.mpr ((mem_blockGMA_iff.mp y.2).1 p.down q.down)
      · exact (mem_blockGMA_iff.mp y.2).2.1 p.down q.down
      · exact (mem_blockGMA_iff.mp y.2).2.2.1 p.down q.down
      · exact LinearMap.mem_range.mpr ((mem_blockGMA_iff.mp y.2).2.2.2 p.down q.down)⟩
  left_inv x := Subtype.ext <| by
    ext ⟨i, p⟩ ⟨j, q⟩
    rcases i with _ | _ <;> rcases j with _ | _ <;> rfl
  right_inv y := Subtype.ext <| by ext (p | p) (q | q) <;> rfl
  map_mul' x y := Subtype.ext <| by
    simp only [Subalgebra.coe_mul, Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv x.1 y.1 _ (sigmaBoolEquivSum d₁ d₂).symm _).symm
  map_add' x y := Subtype.ext <| by ext (p | p) (q | q) <;> rfl
  commutes' a := Subtype.ext <| by
    ext x y
    rcases x with p | p <;> rcases y with q | q
    · by_cases hpq : p = q
      · subst hpq; simp [Algebra.algebraMap_eq_smul_one, sigmaBoolEquivSum]
      · have hne : (⟨false, ⟨p⟩⟩ : Σ b, twoBlockIndex d₁ d₂ b) ≠ ⟨false, ⟨q⟩⟩ :=
          fun h ↦ by cases h; exact hpq rfl
        simp [Algebra.algebraMap_eq_smul_one, hpq, hne, sigmaBoolEquivSum]
    · have hne : (⟨false, ⟨p⟩⟩ : Σ b, twoBlockIndex d₁ d₂ b) ≠ ⟨true, ⟨q⟩⟩ :=
        fun h ↦ by cases h
      simp [Algebra.algebraMap_eq_smul_one, hne, sigmaBoolEquivSum]
    · have hne : (⟨true, ⟨p⟩⟩ : Σ b, twoBlockIndex d₁ d₂ b) ≠ ⟨false, ⟨q⟩⟩ :=
        fun h ↦ by cases h
      simp [Algebra.algebraMap_eq_smul_one, hne, sigmaBoolEquivSum]
    · by_cases hpq : p = q
      · subst hpq; simp [Algebra.algebraMap_eq_smul_one, sigmaBoolEquivSum]
      · have hne : (⟨true, ⟨p⟩⟩ : Σ b, twoBlockIndex d₁ d₂ b) ≠ ⟨true, ⟨q⟩⟩ :=
          fun h ↦ by cases h; exact hpq rfl
        simp [Algebra.algebraMap_eq_smul_one, hpq, hne, sigmaBoolEquivSum]

end TwoBlockBridge

/-! ### 2. Reducibility ideals, composite submodules, and mod-`I` diagonal representations -/

section ReducibilityAndComposite

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
  {ι : Type*} (Aij : ι → ι → Submodule A K)

/-- The `i`-th block reducibility ideal of `Aij`: the ideal of elements `a : A` whose image in `K`
lies in `∑ j ≠ i, Aij i j * Aij j i`. -/
def blockReducibilityIdeal (i : ι) : Ideal A :=
  (⨆ (j : ι) (_ : j ≠ i), Aij i j * Aij j i).comap (Algebra.linearMap A K)

/-- Definitional characterization of `blockReducibilityIdeal`. -/
theorem blockReducibilityIdeal_def (i : ι) :
    blockReducibilityIdeal Aij i =
      (⨆ (j : ι) (_ : j ≠ i), Aij i j * Aij j i).comap (Algebra.linearMap A K) := by
  rfl

/-- Membership characterization for `blockReducibilityIdeal Aij i`. -/
@[simp, grind =]
theorem mem_blockReducibilityIdeal_iff {i : ι} {a : A} :
    a ∈ blockReducibilityIdeal Aij i ↔
      algebraMap A K a ∈ ⨆ (j : ι) (_ : j ≠ i), Aij i j * Aij j i := by
  rfl

/-- If `b ∈ Aij i j` and `c ∈ Aij j i` with `j ≠ i` and `algebraMap A K a = b * c`, then
`a ∈ blockReducibilityIdeal Aij i`. -/
theorem mem_blockReducibilityIdeal_of_eq_mul {i j : ι} (hij : j ≠ i) {b c : K} {a : A}
    (hb : b ∈ Aij i j) (hc : c ∈ Aij j i) (ha : algebraMap A K a = b * c) :
    a ∈ blockReducibilityIdeal Aij i := by
  rw [mem_blockReducibilityIdeal_iff, ha]
  exact Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem hij (Submodule.mul_mem_mul hb hc)

/-- When `algebraMap A K` is injective and `Aij i j * Aij j i ≤ range (algebraMap A K)` for
all `j ≠ i`, `blockReducibilityIdeal Aij i` coincides with the supremum of the preimages
`(Aij i j * Aij j i).comap (Algebra.linearMap A K)`. -/
theorem blockReducibilityIdeal_eq_iSup_comap (hinj : Function.Injective (algebraMap A K))
    (i : ι) (hmul : ∀ j, j ≠ i → Aij i j * Aij j i ≤ LinearMap.range (Algebra.linearMap A K)) :
    blockReducibilityIdeal Aij i =
      ⨆ (j : ι) (_ : j ≠ i), (Aij i j * Aij j i).comap (Algebra.linearMap A K) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    rw [mem_blockReducibilityIdeal_iff] at ha
    have hle : (⨆ (j : ι) (_ : j ≠ i), Aij i j * Aij j i) ≤
        Submodule.map (Algebra.linearMap A K)
          (⨆ (j : ι) (_ : j ≠ i), (Aij i j * Aij j i).comap (Algebra.linearMap A K)) := by
      refine iSup₂_le fun j hji x hx ↦ ?_
      obtain ⟨r, hr⟩ := hmul j hji hx
      refine ⟨r, Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem hji ?_, hr⟩
      change Algebra.linearMap A K r ∈ Aij i j * Aij j i
      rwa [hr]
    obtain ⟨b, hb, hba⟩ := hle ha
    exact hinj hba ▸ hb
  · exact iSup₂_le fun j hji ↦ Submodule.comap_mono (le_iSup_of_le j (le_iSup_of_le hji le_rfl))

/-- Total reducibility ideal of a multi-block GMA: supremum of `blockReducibilityIdeal Aij i` over
all blocks `i : ι`. -/
def totalReducibilityIdeal : Ideal A :=
  ⨆ i : ι, blockReducibilityIdeal Aij i

/-- Definitional characterization of `totalReducibilityIdeal`. -/
theorem totalReducibilityIdeal_def :
    totalReducibilityIdeal Aij = ⨆ i : ι, blockReducibilityIdeal Aij i := by
  rfl

/-- Every block reducibility ideal is contained in `totalReducibilityIdeal Aij`. -/
theorem blockReducibilityIdeal_le_totalReducibilityIdeal (i : ι) :
    blockReducibilityIdeal Aij i ≤ totalReducibilityIdeal Aij :=
  le_iSup (blockReducibilityIdeal Aij) i

/-- The Bellaïche–Chenevier composite submodule `J_{i,j} ≤ Aij i j`, pulled back from
`∑_{k ≠ i, j} Aij i k * Aij k j ≤ K`. -/
def compositeSubmodule (i j : ι) : Submodule A (Aij i j) :=
  (⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j), Aij i k * Aij k j).comap (Aij i j).subtype

/-- Definitional characterization of `compositeSubmodule Aij i j`. -/
theorem compositeSubmodule_def (i j : ι) :
    compositeSubmodule Aij i j =
      (⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j), Aij i k * Aij k j).comap (Aij i j).subtype := by
  rfl

/-- Membership characterization for `compositeSubmodule Aij i j`. -/
@[simp, grind =]
theorem mem_compositeSubmodule_iff {i j : ι} {x : Aij i j} :
    x ∈ compositeSubmodule Aij i j ↔
      (x : K) ∈ ⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j), Aij i k * Aij k j := by
  rfl

/-- Any product `u * v` with `u ∈ Aij i k`, `v ∈ Aij k j`, `k ≠ i`, `k ≠ j` mapped into
`Aij i j` lies in `compositeSubmodule Aij i j`. -/
theorem mul_mem_compositeSubmodule {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j)
    {u v : K} (hu : u ∈ Aij i k) (hv : v ∈ Aij k j) (hmem : u * v ∈ Aij i j) :
    (⟨u * v, hmem⟩ : Aij i j) ∈ compositeSubmodule Aij i j := by
  rw [mem_compositeSubmodule_iff]
  exact Submodule.mem_iSup_of_mem k <|
    Submodule.mem_iSup_of_mem hki <| Submodule.mem_iSup_of_mem hkj (Submodule.mul_mem_mul hu hv)

/-- For a two-block GMA (`Fintype.card ι ≤ 2`) and distinct blocks `i ≠ j`,
`compositeSubmodule Aij i j = ⊥`. -/
theorem compositeSubmodule_eq_bot_of_fintype_card_le_two [Fintype ι]
    (hcard : Fintype.card ι ≤ 2) {i j : ι} (hij : i ≠ j) :
    compositeSubmodule Aij i j = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  rw [mem_compositeSubmodule_iff] at hx
  have hzero : (⨆ (k : ι) (_ : k ≠ i) (_ : k ≠ j), Aij i k * Aij k j) = ⊥ := by
    rw [eq_bot_iff, iSup_le_iff]
    intro k
    rw [iSup_le_iff]; intro hki
    rw [iSup_le_iff]; intro hkj
    exfalso
    have h3 : 3 ≤ Fintype.card ι := by
      have : ({i, j, k} : Finset ι).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hkj.symm]
        · simp [hij, hki.symm]
      exact this ▸ Finset.card_le_univ _
    omega
  rw [hzero, Submodule.mem_bot] at hx
  exact Subtype.ext hx

end ReducibilityAndComposite

section MultiBlockModIRep

variable {A K S G : Type*} [CommRing A] [CommRing K] [Algebra A K]
  [CommRing S] [Algebra A S] [Group G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {Aij : ι → ι → Submodule A K}
  {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
  {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}

private lemma multiBlockGMADiag_mul_sub_mem_blockReducibilityIdeal
    (x y : multiBlockGMA d Aij hdiag hmul) (i : ι) (p q : d i) :
    multiBlockGMADiag (x * y) i p q - (multiBlockGMADiag x i * multiBlockGMADiag y i) p q ∈
      blockReducibilityIdeal Aij i := by
  rw [mem_blockReducibilityIdeal_iff, map_sub, algebraMap_multiBlockGMADiag]
  have hxy : (x * y).1 ⟨i, p⟩ ⟨i, q⟩ =
      (∑ r : d i, x.1 ⟨i, p⟩ ⟨i, r⟩ * y.1 ⟨i, r⟩ ⟨i, q⟩) +
      ∑ j ∈ Finset.univ.erase i, ∑ r : d j, x.1 ⟨i, p⟩ ⟨j, r⟩ * y.1 ⟨j, r⟩ ⟨i, q⟩ := by
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fintype.sum_sigma]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiagxy : algebraMap A K ((multiBlockGMADiag x i * multiBlockGMADiag y i) p q) =
      ∑ r : d i, x.1 ⟨i, p⟩ ⟨i, r⟩ * y.1 ⟨i, r⟩ ⟨i, q⟩ := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hxy, hdiagxy, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.sum_mem _ fun r _ ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  exact Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem hji <|
    Submodule.mul_mem_mul ((mem_multiBlockGMA_iff.mp x.2) i j p r)
      ((mem_multiBlockGMA_iff.mp y.2) j i r q)

/-- Mod-`I` `i`-th diagonal block `A`-algebra homomorphism
`multiBlockGMA d Aij hdiag hmul →ₐ[A] Matrix (d i) (d i) (A ⧸ I)` when
`blockReducibilityIdeal Aij i ≤ I` and `algebraMap A K` is injective. -/
noncomputable def multiBlockGMADiagMod (hinj : Function.Injective (algebraMap A K))
    (i : ι) {I : Ideal A} (hI : blockReducibilityIdeal Aij i ≤ I) :
    multiBlockGMA d Aij hdiag hmul →ₐ[A] Matrix (d i) (d i) (A ⧸ I) where
  toFun x := (multiBlockGMADiag x i).map (Ideal.Quotient.mk I)
  map_one' := by
    ext p q
    rw [Matrix.map_apply, multiBlockGMADiag_one hinj]
    by_cases hpq : p = q <;> [subst hpq; skip] <;> simp [Matrix.one_apply_ne, *]
  map_mul' x y := by
    ext p q
    simp only [Matrix.map_apply, Matrix.mul_apply]
    have hsub : Ideal.Quotient.mk I
        (multiBlockGMADiag (x * y) i p q -
          (multiBlockGMADiag x i * multiBlockGMADiag y i) p q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hI (multiBlockGMADiag_mul_sub_mem_blockReducibilityIdeal x y i p q))
    rw [map_sub, sub_eq_zero] at hsub
    simpa [Matrix.mul_apply, map_sum, map_mul] using hsub
  map_zero' := by ext p q; simp [multiBlockGMADiag_zero hinj]
  map_add' x y := by ext p q; simp [multiBlockGMADiag_add hinj]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one, multiBlockGMADiag_smul hinj, multiBlockGMADiag_one hinj,
      Algebra.algebraMap_eq_smul_one]
    ext p q
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hpq : p = q
    · subst hpq; simp [Algebra.smul_def]
    · simp [Matrix.one_apply_ne, hpq]

@[simp, grind =]
theorem multiBlockGMADiagMod_apply (hinj : Function.Injective (algebraMap A K))
    (i : ι) {I : Ideal A} (hI : blockReducibilityIdeal Aij i ≤ I)
    (x : multiBlockGMA d Aij hdiag hmul) (p q : d i) :
    multiBlockGMADiagMod hinj i hI x p q =
      Ideal.Quotient.mk I (multiBlockGMADiag x i p q) := by
  rfl

/-- The traces of `multiBlockGMADiagMod` sum to `Ideal.Quotient.mk I ∘ multiBlockGMATrace` when
`totalReducibilityIdeal Aij ≤ I`. -/
theorem trace_multiBlockGMADiagMod_sum (hinj : Function.Injective (algebraMap A K))
    {I : Ideal A} (hI : totalReducibilityIdeal Aij ≤ I) (x : multiBlockGMA d Aij hdiag hmul) :
    ∑ i : ι, (multiBlockGMADiagMod hinj i
      ((blockReducibilityIdeal_le_totalReducibilityIdeal Aij i).trans hI) x).trace =
      Ideal.Quotient.mk I (multiBlockGMATrace hdiag hmul hinj x) := by
  simp [multiBlockGMATrace_def, Matrix.trace, Matrix.diag, map_sum]

/-- Mod-`I` `i`-th diagonal representation `ρ_i : G →* GL (d i) S` induced by a multi-block GMA
representation `ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ` when `blockReducibilityIdeal Aij i ≤ I`
and `I` annihilates `S`. -/
noncomputable def multiBlockGMADiagRep (hinj : Function.Injective (algebraMap A K))
    (i : ι) {I : Ideal A} (hI : blockReducibilityIdeal Aij i ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ) :
    G →* Matrix.GeneralLinearGroup (d i) S :=
  (((quotToBase hIS).mapMatrix.toMonoidHom.comp
    (multiBlockGMADiagMod hinj i hI).toRingHom.toMonoidHom).comp
    ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)).toHomUnits

@[simp, grind =]
theorem coe_multiBlockGMADiagRep (hinj : Function.Injective (algebraMap A K))
    (i : ι) {I : Ideal A} (hI : blockReducibilityIdeal Aij i ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0) (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (g : G) (p q : d i) :
    (multiBlockGMADiagRep hinj i hI hIS ρ g : Matrix (d i) (d i) S) p q =
      algebraMap A S (multiBlockGMADiag (ρ g : multiBlockGMA d Aij hdiag hmul) i p q) := by
  rfl

end MultiBlockModIRep

/-! ### 3. Multi-block Burnside surjectivity and Nakayama lifting -/

section BurnsideNakayama

private lemma representation_pi_asModule_isSemisimple
    {k G : Type*} [Field k] [Monoid G] {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i : ι, Representation k G (V i)) (hirr : ∀ i, (ρ i).IsIrreducible) :
    IsSemisimpleModule k[G] (Representation.pi ρ).asModule := by
  have hsimple : ∀ i : ι, IsSimpleModule k[G] (ρ i).asModule := fun i ↦
    (Representation.irreducible_iff_isSimpleModule_asModule (ρ i)).mp (hirr i)
  have hpi : IsSemisimpleModule k[G] (∀ i, (ρ i).asModule) := inferInstance
  let e : (Representation.pi ρ).asModule ≃ₗ[k[G]] (∀ i, (ρ i).asModule) :=
    { toFun x i := (ρ i).asModuleEquiv.symm (((Representation.pi ρ).asModuleEquiv x) i)
      invFun y := (Representation.pi ρ).asModuleEquiv.symm fun i ↦ (ρ i).asModuleEquiv (y i)
      left_inv x := by
        apply (Representation.pi ρ).asModuleEquiv.injective
        ext i; simp
      right_inv y := by ext i; simp
      map_add' x y := by ext i; simp
      map_smul' r x := by
        induction r using MonoidAlgebra.induction_linear with
        | zero => ext i; simp
        | add r₁ r₂ h₁ h₂ =>
          ext i
          simp only [add_smul, RingHom.id_apply, Pi.add_apply, map_add]
          exact congrArg (fun z : ∀ j, (ρ j).asModule ↦ z i) (by
            simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) h₁ h₂)
        | single g c =>
          ext i
          simp only [RingHom.id_apply]
          apply (ρ i).asModuleEquiv.injective
          rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, LinearMap.smul_apply, Pi.smul_apply,
            Representation.pi_apply, Pi.smul_apply, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, LinearMap.smul_apply,
            LinearEquiv.apply_symm_apply] }
  exact IsSemisimpleModule.congr e

/-- **Multi-block Burnside Surjectivity**: for a finite family of pairwise non-isomorphic
finite-dimensional irreducible representations `ρ i : Representation k G (V i)` with scalar
endomorphisms (`∀ f : V i →ₗ[k[G]] V i, ∃ c : k, ∀ v, f v = c • v`), the `k`-algebra map
`k[G] →ₐ[k] ∀ i, Module.End k (V i)` is surjective. -/
theorem monoidAlgebra_pi_end_surjective_of_pairwise_noniso
    {k G : Type*} [Field k] [Monoid G] {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i : ι, Representation k G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hscalar : ∀ i (f : (ρ i).IntertwiningMap (ρ i)), ∃ c : k, ∀ v, f v = c • v)
    (hnoniso : ∀ i j, i ≠ j → IsEmpty ((ρ i).Equiv (ρ j))) :
    Function.Surjective
      (MonoidAlgebra.lift k (∀ i, Module.End k (V i)) G (MonoidHom.pi ρ)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let L : k[G] →ₐ[k] Module.End k (∀ i, V i) := (Representation.pi ρ).asAlgebraHom
  let A : Subalgebra k (Module.End k (∀ i, V i)) := L.range
  let Φ : (∀ i, Module.End k (V i)) →ₐ[k] Module.End k (∀ i, V i) :=
    { toFun T :=
        { toFun x i := T i (x i)
          map_add' x y := funext fun i ↦ (T i).map_add _ _
          map_smul' c x := funext fun i ↦ (T i).map_smul c _ }
      map_one' := by ext x i; rfl
      map_mul' T₁ T₂ := by ext x i; rfl
      map_zero' := by ext x i; rfl
      map_add' T₁ T₂ := by ext x i; rfl
      commutes' c := by ext x i; rfl }
  have hΦ_inj : Function.Injective Φ := fun T₁ T₂ h ↦ funext fun i ↦ LinearMap.ext fun v ↦ by
    have hv := congrArg (fun F : Module.End k (∀ j, V j) ↦ F (Pi.single i v) i) h
    simpa [Φ] using hv
  have hcomp :
      Φ.comp (MonoidAlgebra.lift k (∀ i, Module.End k (V i)) G (MonoidHom.pi ρ)) = L := by
    apply AlgHom.ext
    intro w
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single g c =>
      apply LinearMap.ext
      intro x
      funext i
      simp [Φ, L, MonoidAlgebra.lift_single, Representation.asAlgebraHom_single, MonoidHom.pi]
      rfl
  have hsemisimple_kG : IsSemisimpleModule k[G] (Representation.pi ρ).asModule :=
    representation_pi_asModule_isSemisimple ρ hirr
  have hsurj_A : Function.Surjective (L.rangeRestrict) := L.rangeRestrict_surjective
  let e_mod : (Representation.pi ρ).asModule →ₛₗ[L.rangeRestrict.toRingHom] (∀ i, V i) :=
    { toFun := (Representation.pi ρ).asModuleEquiv
      map_add' := (Representation.pi ρ).asModuleEquiv.map_add
      map_smul' r x := by
        change (Representation.pi ρ).asModuleEquiv (r • x) =
          (L.rangeRestrict r : Module.End k (∀ i, V i)) ((Representation.pi ρ).asModuleEquiv x)
        rw [Representation.asModuleEquiv_map_smul]
        rfl }
  have hsemisimple_A : IsSemisimpleModule A (∀ i, V i) := by
    have : RingHomSurjective L.rangeRestrict.toRingHom := ⟨hsurj_A⟩
    exact (e_mod.isSemisimpleModule_iff_of_bijective
      (Representation.pi ρ).asModuleEquiv.bijective).mp hsemisimple_kG
  have hfin_N : Module.Finite k (∀ i, V i) := inferInstance
  have hfin_End : Module.Finite (Module.End A (∀ i, V i)) (∀ i, V i) :=
    Module.Finite.of_restrictScalars_finite k (Module.End A (∀ i, V i)) (∀ i, V i)
  have hcc : Subalgebra.centralizer k
      (Subalgebra.centralizer k (A : Set (Module.End k (∀ i, V i))) :
        Set (Module.End k (∀ i, V i))) = A :=
    Subalgebra.centralizer_centralizer_of_isSemisimpleModule A
  intro T
  have hmem : Φ T ∈ A := by
    rw [← hcc, Subalgebra.mem_centralizer_iff]
    intro f hf
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] at hf
    have hf_comm : ∀ g : G,
        f ∘ₗ Representation.pi ρ g = Representation.pi ρ g ∘ₗ f := fun g ↦ by
      have hg : Representation.pi ρ g ∈ A := ⟨MonoidAlgebra.of k G g, by simp [L]⟩
      apply LinearMap.ext
      intro x
      have hfg := congrArg (fun m : Module.End k (∀ i, V i) ↦ m x) (hf (Representation.pi ρ g) hg)
      simpa [_root_.mul_apply_eq_comp] using hfg.symm
    have hcomp_diag : ∀ i : ι, ∃ c : k, ∀ v : V i, f (Pi.single i v) i = c • v := fun i ↦ by
      let fi : (ρ i).IntertwiningMap (ρ i) :=
        { toFun v := f (Pi.single i v) i
          map_add' u v := by simp [Pi.single_add]
          map_smul' c v := by simp [Pi.single_smul]
          isIntertwining' g := by
            ext v
            have h1 : Representation.pi ρ g (Pi.single i v) = Pi.single i (ρ i g v) := by
              ext j
              rw [Representation.pi_apply]
              by_cases hji : j = i
              · subst hji; simp
              · simp [Pi.single_eq_of_ne hji]
            have h2 := congrArg (fun m : Module.End k (∀ u, V u) ↦ m (Pi.single i v) i)
              (hf_comm g)
            simpa [h1, Representation.pi_apply] using h2 }
      exact hscalar i fi
    have hcomp_off : ∀ i j : ι, i ≠ j → ∀ v : V j, f (Pi.single j v) i = 0 := fun i j hij v ↦ by
      let fij : (ρ j).IntertwiningMap (ρ i) :=
        { toFun w := f (Pi.single j w) i
          map_add' u w := by simp [Pi.single_add]
          map_smul' c w := by simp [Pi.single_smul]
          isIntertwining' g := by
            ext w
            have h1 : Representation.pi ρ g (Pi.single j w) = Pi.single j (ρ j g w) := by
              ext u
              rw [Representation.pi_apply]
              by_cases huj : u = j
              · subst huj; simp
              · simp [Pi.single_eq_of_ne huj]
            have h2 := congrArg (fun m : Module.End k (∀ u, V u) ↦ m (Pi.single j w) i)
              (hf_comm g)
            simpa [h1, Representation.pi_apply] using h2 }
      have hsimple_j : IsSimpleModule k[G] (ρ j).asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule (ρ j)).mp (hirr j)
      have hsimple_i : IsSimpleModule k[G] (ρ i).asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule (ρ i)).mp (hirr i)
      have hiso_empty : IsEmpty ((ρ j).asModule ≃ₗ[k[G]] (ρ i).asModule) := by
        refine ⟨fun e ↦ (hnoniso i j hij).false ?_⟩
        let u : V i ≃ₗ[k] V j :=
          ((ρ i).asModuleEquiv.symm.trans (e.symm.restrictScalars k)).trans (ρ j).asModuleEquiv
        refine { toLinearEquiv := u, isIntertwining' := fun g ↦ ?_ }
        ext w
        change (ρ j).asModuleEquiv (e.symm ((ρ i).asModuleEquiv.symm (ρ i g w))) =
          ρ j g ((ρ j).asModuleEquiv (e.symm ((ρ i).asModuleEquiv.symm w)))
        rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
          Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
      let fij_mod : (ρ j).asModule →ₗ[k[G]] (ρ i).asModule :=
        { toFun x := (ρ i).asModuleEquiv.symm (fij ((ρ j).asModuleEquiv x))
          map_add' x y := by simp
          map_smul' r x := by
            induction r using MonoidAlgebra.induction_linear with
            | zero => simp
            | add r₁ r₂ h₁ h₂ =>
              simp only [RingHom.id_apply] at h₁ h₂ ⊢
              rw [add_smul, LinearEquiv.map_add, map_add, LinearEquiv.map_add, h₁, h₂, add_smul]
            | single g c =>
              simp only [RingHom.id_apply]
              apply (ρ i).asModuleEquiv.injective
              rw [LinearEquiv.apply_symm_apply,
                Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
                LinearMap.smul_apply, map_smul, Representation.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_single, LinearMap.smul_apply,
                LinearEquiv.apply_symm_apply]
              have hg := congrArg (fun m : V j →ₗ[k] V i ↦ m ((ρ j).asModuleEquiv x)) (fij.2 g)
              rw [LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply,
                Function.comp_apply] at hg
              change c • fij.toLinearMap ((ρ j g) ((ρ j).asModuleEquiv x)) =
                c • (ρ i g) (fij.toLinearMap ((ρ j).asModuleEquiv x))
              rw [hg] }
      have hfij0 : fij_mod = 0 := TauCeti.hom_eq_zero_of_isEmpty_linearEquiv hiso_empty fij_mod
      have hv0 := congrArg (fun m : (ρ j).asModule →ₗ[k[G]] (ρ i).asModule ↦
        (ρ i).asModuleEquiv (m ((ρ j).asModuleEquiv.symm v))) hfij0
      simpa [fij_mod, fij] using hv0
    choose c hc using hcomp_diag
    have hfx : ∀ (x : ∀ j, V j) (i : ι), f x i = c i • x i := fun x i ↦ by
      have hx : x = ∑ j : ι, Pi.single j (x j) := (Finset.univ_sum_single x).symm
      calc f x i = f (∑ j : ι, Pi.single j (x j)) i := by conv_lhs => rw [hx]
        _ = ∑ j : ι, f (Pi.single j (x j)) i := by rw [map_sum, Finset.sum_apply]
        _ = f (Pi.single i (x i)) i := Finset.sum_eq_single i
          (fun j _ hji ↦ hcomp_off i j hji.symm (x j))
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
        _ = c i • x i := hc i (x i)
    apply LinearMap.ext
    intro x
    funext i
    change f (Φ T x) i = (T i) (f x i)
    rw [hfx, hfx]
    exact ((T i).map_smul (c i) (x i)).symm
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, hΦ_inj (by simpa [← hcomp] using hw)⟩

/-- **Algebraically Closed Multi-block Burnside Surjectivity**: over an algebraically closed field
`k`, a finite family of pairwise non-isomorphic finite-dimensional irreducible representations
`ρ i : Representation k G (V i)` induces a surjective algebra homomorphism
`k[G] →ₐ[k] ∀ i, Module.End k (V i)`. -/
theorem monoidAlgebra_pi_end_surjective_of_isAlgClosed
    {k G : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i : ι, Representation k G (V i))
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hnoniso : ∀ i j, i ≠ j → IsEmpty ((ρ i).Equiv (ρ j))) :
    Function.Surjective
      (MonoidAlgebra.lift k (∀ i, Module.End k (V i)) G (MonoidHom.pi ρ)) :=
  monoidAlgebra_pi_end_surjective_of_pairwise_noniso ρ hirr
    (fun i f ↦ have := hirr i
      Representation.IsIrreducible.exists_forall_apply_eq_smul f.toLinearMap
        fun g v ↦ by simpa using congr($(f.2 g) v))
    hnoniso

/-- **Nakayama Lifting for Algebra Maps**: over a local ring `(A, 𝔪)`, an `A`-linear map
`L : B →ₗ[A] E` into a finitely generated `A`-module `E` that surjects modulo `𝔪 • ⊤` is
surjective onto `E`. -/
theorem surjective_of_mod_maximalIdeal {A B E : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup B] [Module A B] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (L : B →ₗ[A] E)
    (hmod : ∀ x : E, ∃ b : B, x - L b ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A E)) :
    Function.Surjective L := by
  have htop : LinearMap.range L = ⊤ := by
    let M' : Submodule A (E ⧸ LinearMap.range L) := ⊤
    have hM'fg : M'.FG := Module.Finite.fg_top
    have hM'le : M' ≤ IsLocalRing.maximalIdeal A • M' := by
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨b, hb⟩ := hmod x
      have hmk : (Submodule.Quotient.mk x : E ⧸ LinearMap.range L) =
          Submodule.Quotient.mk (x - L b) := by
        rw [Submodule.Quotient.eq, sub_sub_cancel]
        exact ⟨b, rfl⟩
      rw [hmk]
      have hmap := Submodule.map_smul'' (IsLocalRing.maximalIdeal A) (⊤ : Submodule A E)
        (LinearMap.range L).mkQ
      have hmem : (LinearMap.range L).mkQ (x - L b) ∈
          (IsLocalRing.maximalIdeal A • (⊤ : Submodule A E)).map (LinearMap.range L).mkQ :=
        Submodule.mem_map_of_mem hb
      rw [hmap, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)] at hmem
      exact hmem
    have hbot : M' = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson
      (IsLocalRing.maximalIdeal A) M' hM'fg hM'le (by
        rw [← Ideal.jacobson_bot]
        exact IsLocalRing.maximalIdeal_le_jacobson ⊥)
    rw [eq_top_iff]
    intro x _
    have hq : (Submodule.Quotient.mk x : E ⧸ LinearMap.range L) ∈ M' := trivial
    rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  exact LinearMap.range_eq_top.mp htop

/-- Specialized Nakayama surjectivity for `MonoidAlgebra.lift A E G ρ` over a local ring `A`
when `E` is finitely generated as an `A`-module. -/
theorem surjective_monoidAlgebraLift_of_mod_maximalIdeal
    {A G E : Type*} [CommRing A] [IsLocalRing A] [Group G] [Ring E] [Algebra A E]
    [Module.Finite A E] (ρ : G →* Eˣ)
    (hmod : ∀ x : E, ∃ w : MonoidAlgebra A G,
      x - MonoidAlgebra.lift A E G ((Units.coeHom E).comp ρ) w ∈
        IsLocalRing.maximalIdeal A • (⊤ : Submodule A E)) :
    Function.Surjective (MonoidAlgebra.lift A E G ((Units.coeHom E).comp ρ)) :=
  surjective_of_mod_maximalIdeal
    (MonoidAlgebra.lift A E G ((Units.coeHom E).comp ρ)).toLinearMap hmod

end BurnsideNakayama

end GaloisDeformation
