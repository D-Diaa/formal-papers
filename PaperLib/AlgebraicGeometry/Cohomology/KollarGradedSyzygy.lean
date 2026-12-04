module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Graded Hilbert Syzygy Theorem and Exactness of Dehomogenization

This module proves:
1. `AlgebraicGeometry.graded_hilbert_syzygy`: every homogeneous submodule
   `K ≤ (Fin p → MvPolynomial (Fin m) k)` over a field `k` admits a finite graded free resolution
   of length at most `m`.
2. Exactness of dehomogenization `dehomLinearMap` on homogeneous linear maps
   `k[X₀, …, Xₙ]^q → k[X₀, …, Xₙ]^p`.
-/

@[expose] public section

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

universe u

/-! ### 1. Graded Hilbert Syzygy Theorem -/

section GradedSyzygy

/-- The degree-`e` homogeneous component of a shifted vector `v : Fin p → MvPolynomial (Fin m) k`
with component shifts `d : Fin p → ℕ`. -/
def vecHomogComp {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ)
    (v : Fin p → MvPolynomial (Fin m) k) : Fin p → MvPolynomial (Fin m) k :=
  fun i ↦ if d i ≤ e then MvPolynomial.homogeneousComponent (e - d i) (v i) else 0

/-- A shifted vector `v : Fin p → MvPolynomial (Fin m) k` is homogeneous of degree `e` with respect
to shifts `d : Fin p → ℕ` if every coordinate `v i` vanishes when `e < d i` and is homogeneous of
degree `e - d i`. -/
def IsHomogVec {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ)
    (v : Fin p → MvPolynomial (Fin m) k) : Prop :=
  ∀ i, (e < d i → v i = 0) ∧ (v i).IsHomogeneous (e - d i)

/-- A submodule of `Fin p → MvPolynomial (Fin m) k` is homogeneous with respect to shifts
`d : Fin p → ℕ` if it is closed under taking shifted homogeneous components. -/
def IsHomogSubmodule {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ)
    (K : Submodule (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k)) : Prop :=
  ∀ v ∈ K, ∀ e, vecHomogComp d e v ∈ K

/-- An `S`-linear map `f : S^q → S^p` is homogeneous with respect to shifts `d₁, d₀` if the image
of each standard basis vector `eⱼ` is homogeneous of degree `d₁ j`. -/
def IsHomogMap {k : Type u} [Field k] {m p q : ℕ} (d₁ : Fin q → ℕ) (d₀ : Fin p → ℕ)
    (f : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k)) : Prop :=
  ∀ j, IsHomogVec d₀ (d₁ j) (f (Pi.single j 1))

@[simp] lemma vecHomogComp_zero {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ) :
    vecHomogComp (k := k) (m := m) d e 0 = 0 := by
  ext i
  simp [vecHomogComp]

private lemma vecHomogComp_add {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ)
    (v w : Fin p → MvPolynomial (Fin m) k) :
    vecHomogComp d e (v + w) = vecHomogComp d e v + vecHomogComp d e w := by
  ext i
  by_cases h : d i ≤ e <;> simp [vecHomogComp, h]

private lemma vecHomogComp_sub {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ)
    (v w : Fin p → MvPolynomial (Fin m) k) :
    vecHomogComp d e (v - w) = vecHomogComp d e v - vecHomogComp d e w := by
  ext i
  by_cases h : d i ≤ e <;> simp [vecHomogComp, h]

private lemma vecHomogComp_sum {k : Type u} [Field k] {m p : ℕ} {ι : Type*}
    (d : Fin p → ℕ) (e : ℕ) (s : Finset ι) (f : ι → Fin p → MvPolynomial (Fin m) k) :
    vecHomogComp d e (∑ a ∈ s, f a) = ∑ a ∈ s, vecHomogComp d e (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecHomogComp_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, vecHomogComp_add, ih]

private lemma isHomogVec_zero {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ) :
    IsHomogVec (k := k) (m := m) d e 0 :=
  fun _ ↦ ⟨fun _ ↦ rfl, MvPolynomial.isHomogeneous_zero _ _ _⟩

private lemma isHomogVec_add {k : Type u} [Field k] {m p : ℕ} {d : Fin p → ℕ} {e : ℕ}
    {v w : Fin p → MvPolynomial (Fin m) k} (hv : IsHomogVec d e v) (hw : IsHomogVec d e w) :
    IsHomogVec d e (v + w) := fun i ↦
  ⟨fun h ↦ by simp [(hv i).1 h, (hw i).1 h], (hv i).2.add (hw i).2⟩

private lemma isHomogVec_sub {k : Type u} [Field k] {m p : ℕ} {d : Fin p → ℕ} {e : ℕ}
    {v w : Fin p → MvPolynomial (Fin m) k} (hv : IsHomogVec d e v) (hw : IsHomogVec d e w) :
    IsHomogVec d e (v - w) := fun i ↦
  ⟨fun h ↦ by simp [(hv i).1 h, (hw i).1 h], (hv i).2.sub (hw i).2⟩

private lemma isHomogVec_sum {k : Type u} [Field k] {m p : ℕ} {ι : Type*} {d : Fin p → ℕ} {e : ℕ}
    (s : Finset ι) (f : ι → Fin p → MvPolynomial (Fin m) k)
    (hf : ∀ a ∈ s, IsHomogVec d e (f a)) :
    IsHomogVec d e (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogVec_zero d e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomogVec_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isHomogVec_smul {k : Type u} [Field k] {m p : ℕ} {d : Fin p → ℕ} {a e : ℕ}
    {f : MvPolynomial (Fin m) k} {v : Fin p → MvPolynomial (Fin m) k}
    (hf : f.IsHomogeneous a) (hv : IsHomogVec d e v) :
    IsHomogVec d (a + e) (f • v) := fun i ↦ by
  refine ⟨fun h ↦ by simp [(hv i).1 (by omega)], ?_⟩
  by_cases hdi : d i ≤ e
  · have hmul := hf.mul (hv i).2
    have heq : a + (e - d i) = a + e - d i := by omega
    rw [heq] at hmul
    exact hmul
  · have hv0 : v i = 0 := (hv i).1 (by omega)
    simp [hv0, MvPolynomial.isHomogeneous_zero]

private lemma isHomogVec_vecHomogComp {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ)
    (v : Fin p → MvPolynomial (Fin m) k) :
    IsHomogVec d e (vecHomogComp d e v) := fun i ↦ by
  by_cases h : d i ≤ e
  · refine ⟨fun hlt ↦ (Nat.not_lt_of_ge h hlt).elim, ?_⟩
    simpa [vecHomogComp, h] using MvPolynomial.homogeneousComponent_isHomogeneous (e - d i) (v i)
  · simp [vecHomogComp, h, MvPolynomial.isHomogeneous_zero]

private lemma homogeneousComponent_eq_of_isHomogeneous {k : Type u} [Field k] {m a b : ℕ}
    {f : MvPolynomial (Fin m) k} (hf : f.IsHomogeneous a) :
    MvPolynomial.homogeneousComponent b f = if b = a then f else 0 := by
  by_cases h : b = a
  · subst h
    simp [MvPolynomial.homogeneousComponent_eq_self hf]
  · simp only [h, ↓reduceIte]
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hs
    · exact hf.coeff_eq_zero (by omega)
    · rfl

private lemma vecHomogComp_of_isHomogVec {k : Type u} [Field k] {m p : ℕ} {d : Fin p → ℕ}
    {e₁ e₂ : ℕ} {v : Fin p → MvPolynomial (Fin m) k} (hv : IsHomogVec d e₁ v) :
    vecHomogComp d e₂ v = if e₂ = e₁ then v else 0 := by
  funext i
  by_cases he : e₂ = e₁
  · subst he
    by_cases h : d i ≤ e₂
    · simp [vecHomogComp, h, MvPolynomial.homogeneousComponent_eq_self (hv i).2]
    · simp [vecHomogComp, h, (hv i).1 (by omega)]
  · simp only [he, ↓reduceIte, Pi.zero_apply]
    by_cases h : d i ≤ e₂
    · simp only [vecHomogComp, h, ↓reduceIte]
      by_cases h₁ : d i ≤ e₁
      · rw [homogeneousComponent_eq_of_isHomogeneous (hv i).2]
        simp [show e₂ - d i ≠ e₁ - d i by omega]
      · simp [(hv i).1 (by omega)]
    · simp [vecHomogComp, h]

private lemma sum_vecHomogComp_eq {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ)
    (v : Fin p → MvPolynomial (Fin m) k) {N : ℕ}
    (hN : ∀ i, d i + (v i).totalDegree < N) :
    ∑ e ∈ Finset.range N, vecHomogComp d e v = v := by
  funext i
  rw [Finset.sum_apply]
  have hi : d i + (v i).totalDegree < N := hN i
  have hpart :
      ∑ e ∈ Finset.range N, vecHomogComp d e v i =
        ∑ r ∈ Finset.range (N - d i), MvPolynomial.homogeneousComponent r (v i) := by
    have hsplit : Finset.range N =
        Finset.range (d i) ∪ (Finset.range (N - d i)).image (fun r ↦ d i + r) := by
      ext e
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro he
        by_cases hle : e < d i
        · exact Or.inl hle
        · exact Or.inr ⟨e - d i, by omega, by omega⟩
      · rintro (he | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (d i))
        ((Finset.range (N - d i)).image (fun r ↦ d i + r)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_range, Finset.mem_image] at he1 he2
      obtain ⟨r, _, rfl⟩ := he2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ e ∈ Finset.range (d i), vecHomogComp d e v i = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        simp [vecHomogComp, show ¬ d i ≤ e by have := Finset.mem_range.mp he; omega]
    rw [hzero, zero_add, Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [vecHomogComp]
  rw [hpart]
  have hsub : Finset.range ((v i).totalDegree + 1) ⊆ Finset.range (N - d i) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · exact MvPolynomial.sum_homogeneousComponent (v i)
  · intro r _ hr
    exact MvPolynomial.homogeneousComponent_eq_zero r (v i)
      (by simp only [Finset.mem_range, not_lt] at hr; omega)

private lemma exists_sum_vecHomogComp_eq {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ)
    (v : Fin p → MvPolynomial (Fin m) k) :
    ∃ N : ℕ, ∑ e ∈ Finset.range N, vecHomogComp d e v = v :=
  ⟨(Finset.univ.sup fun i ↦ d i + (v i).totalDegree) + 1,
    sum_vecHomogComp_eq d v fun i ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ d i + (v i).totalDegree) (Finset.mem_univ i))⟩

lemma isHomogMap_apply {k : Type u} [Field k] {m p q : ℕ} {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {f : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k)}
    (hf : IsHomogMap d₁ d₀ f) {e : ℕ} {w : Fin q → MvPolynomial (Fin m) k}
    (hw : IsHomogVec d₁ e w) :
    IsHomogVec d₀ e (f w) := by
  have hwsum : w = ∑ j : Fin q, w j • Pi.single j (1 : MvPolynomial (Fin m) k) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hwsum, map_sum]
  refine isHomogVec_sum Finset.univ _ fun j _ ↦ ?_
  rw [map_smul]
  by_cases hj : d₁ j ≤ e
  · have h := isHomogVec_smul (hw j).2 (hf j)
    rwa [Nat.sub_add_cancel hj] at h
  · rw [(hw j).1 (by omega), zero_smul]
    exact isHomogVec_zero d₀ e

private lemma isHomogMap_vecHomogComp {k : Type u} [Field k] {m p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {f : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k)}
    (hf : IsHomogMap d₁ d₀ f) (e : ℕ) (w : Fin q → MvPolynomial (Fin m) k) :
    vecHomogComp d₀ e (f w) = f (vecHomogComp d₁ e w) := by
  obtain ⟨N₀, hN₀⟩ := exists_sum_vecHomogComp_eq d₁ w
  let N := max N₀ (e + 1)
  have hsum : ∑ r ∈ Finset.range N, vecHomogComp d₁ r w = w := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left N₀ (e + 1)))]
    · exact hN₀
    · intro r _ hr
      have hcomp := congrArg (vecHomogComp d₁ r) hN₀.symm
      rw [vecHomogComp_sum] at hcomp
      rw [hcomp]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [vecHomogComp_of_isHomogVec (isHomogVec_vecHomogComp d₁ t w)]
      have hne : r ≠ t := by
        simp only [Finset.mem_range, not_lt] at hr
        have := Finset.mem_range.mp ht
        omega
      simp [hne]
  conv_lhs => rw [← hsum, map_sum, vecHomogComp_sum]
  rw [Finset.sum_eq_single e]
  · rw [vecHomogComp_of_isHomogVec (isHomogMap_apply hf (isHomogVec_vecHomogComp d₁ e w))]
    simp
  · intro r _ hne
    rw [vecHomogComp_of_isHomogVec (isHomogMap_apply hf (isHomogVec_vecHomogComp d₁ r w))]
    simp [hne.symm]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self e)
      (le_max_right N₀ (e + 1))))).elim

/-- The kernel of a homogeneous linear map between shifted polynomial modules is a homogeneous
submodule. -/
theorem isHomogSubmodule_ker {k : Type u} [Field k] {m p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ}
    {f : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k)}
    (hf : IsHomogMap d₁ d₀ f) :
    IsHomogSubmodule d₁ (LinearMap.ker f) := by
  intro w hw e
  rw [LinearMap.mem_ker] at hw ⊢
  rw [← isHomogMap_vecHomogComp hf e w, hw, vecHomogComp_zero]

/-- A finite graded free resolution of length `r` of a homogeneous submodule `K ≤ S^p`. -/
inductive GradedFreeRes (k : Type u) [Field k] (m : ℕ) :
    ℕ → (p : ℕ) → (Fin p → ℕ) →
      Submodule (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k) → Type u
  | free {p : ℕ} {d : Fin p → ℕ}
      {K : Submodule (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k)}
      (q : ℕ) (d' : Fin q → ℕ)
      (φ : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
        (Fin p → MvPolynomial (Fin m) k))
      (hφ_hom : IsHomogMap d' d φ)
      (hφ_inj : Function.Injective φ)
      (hφ_range : LinearMap.range φ = K) :
      GradedFreeRes k m 0 p d K
  | step {r p : ℕ} {d : Fin p → ℕ}
      {K : Submodule (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k)}
      (q : ℕ) (d' : Fin q → ℕ)
      (φ : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
        (Fin p → MvPolynomial (Fin m) k))
      (hφ_hom : IsHomogMap d' d φ)
      (hφ_range : LinearMap.range φ = K)
      (tail : GradedFreeRes k m r q d' (LinearMap.ker φ)) :
      GradedFreeRes k m (r + 1) p d K

private lemma isHomogSubmodule_zero_vars_res {k : Type u} [Field k] (p : ℕ) (d : Fin p → ℕ)
    (K : Submodule (MvPolynomial (Fin 0) k) (Fin p → MvPolynomial (Fin 0) k))
    (hK : IsHomogSubmodule d K) :
    Nonempty (GradedFreeRes k 0 0 p d K) := by
  classical
  let e₀ : MvPolynomial (Fin 0) k ≃+* k := MvPolynomial.isEmptyRingEquiv k (Fin 0)
  have hC (f : MvPolynomial (Fin 0) k) : MvPolynomial.C (e₀ f) = f := by
    have h1 : e₀ (MvPolynomial.C (e₀ f)) = e₀ f := by simp [e₀]
    exact e₀.injective h1
  have hhom0 (f : MvPolynomial (Fin 0) k) : f.IsHomogeneous 0 := by
    rw [← hC f]
    exact MvPolynomial.isHomogeneous_C (Fin 0) (e₀ f)
  -- Each degree piece `K_e` as a `k`-subspace of `Fin p → MvPolynomial (Fin 0) k`.
  let Kdeg (e : ℕ) : Submodule k (Fin p → MvPolynomial (Fin 0) k) :=
    { carrier := {v | v ∈ K ∧ IsHomogVec d e v}
      zero_mem' := ⟨K.zero_mem, isHomogVec_zero d e⟩
      add_mem' := fun ⟨hvK, hvh⟩ ⟨hwK, hwh⟩ ↦ ⟨K.add_mem hvK hwK, isHomogVec_add hvh hwh⟩
      smul_mem' := fun c v ⟨hvK, hvh⟩ ↦ by
        have hsmul : c • v = (MvPolynomial.C c : MvPolynomial (Fin 0) k) • v := by
          funext i
          simp [MvPolynomial.smul_eq_C_mul]
        refine ⟨hsmul ▸ K.smul_mem (MvPolynomial.C c) hvK, ?_⟩
        rw [hsmul]
        simpa using isHomogVec_smul (MvPolynomial.isHomogeneous_C (Fin 0) c) hvh }
  -- Every homogeneous vector in `K` of degree `e` is supported only on indices `i` with `d i = e`.
  have hdeg_eq (e : ℕ) (v : Fin p → MvPolynomial (Fin 0) k) (hv : IsHomogVec d e v) (i : Fin p)
      (hne : d i ≠ e) : v i = 0 := by
    by_cases hlt : e < d i
    · exact (hv i).1 hlt
    · have hpos : 0 < e - d i := by omega
      have h1 := (hv i).2.coeff_eq_zero (d := 0) (by simp; omega)
      have h2 : MvPolynomial.C (e₀ (v i)) = v i := hC (v i)
      rw [← h2, MvPolynomial.coeff_zero_C] at h1
      rw [← h2, h1, map_zero]
  -- `Fin p → MvPolynomial (Fin 0) k` is finite-dimensional over `k`.
  let eVec : (Fin p → MvPolynomial (Fin 0) k) ≃ₗ[k] (Fin p → k) :=
    { toFun := fun v i ↦ e₀ (v i)
      invFun := fun v i ↦ MvPolynomial.C (v i)
      left_inv := fun v ↦ funext fun i ↦ hC (v i)
      right_inv := fun v ↦ funext fun i ↦ by simp [e₀]
      map_add' := fun v w ↦ funext fun i ↦ map_add e₀ (v i) (w i)
      map_smul' := fun c v ↦ funext fun i ↦ by
        change e₀ (c • v i) = c * e₀ (v i)
        rw [MvPolynomial.smul_eq_C_mul, map_mul]
        simp [e₀] }
  have _ : FiniteDimensional k (Fin p → MvPolynomial (Fin 0) k) :=
    eVec.symm.finiteDimensional
  let E : Finset ℕ := Finset.image d Finset.univ
  have hfin (e : E) : FiniteDimensional k (Kdeg e.1) := inferInstance
  let b (e : E) : Module.Basis (Fin (Module.finrank k (Kdeg e.1))) k (Kdeg e.1) :=
    Module.finBasis k (Kdeg e.1)
  -- Reindex the disjoint union of bases over `e : E` by `Fin q`.
  let ι := Σ e : E, Fin (Module.finrank k (Kdeg e.1))
  let eqFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q := Fintype.card ι
  let d' : Fin q → ℕ := fun j ↦ (eqFin.symm j).1.1
  let gen : Fin q → (Fin p → MvPolynomial (Fin 0) k) :=
    fun j ↦ (b (eqFin.symm j).1 (eqFin.symm j).2).1
  let φ : (Fin q → MvPolynomial (Fin 0) k) →ₗ[MvPolynomial (Fin 0) k]
      (Fin p → MvPolynomial (Fin 0) k) :=
    LinearMap.lsum (MvPolynomial (Fin 0) k) (fun _ ↦ MvPolynomial (Fin 0) k)
      (MvPolynomial (Fin 0) k) fun j ↦
        (LinearMap.id : MvPolynomial (Fin 0) k →ₗ[_] _).smulRight (gen j)
  have hφ_single (j : Fin q) : φ (Pi.single j 1) = gen j := by
    simp [φ]
  have hφ_apply (c : Fin q → MvPolynomial (Fin 0) k) : φ c = ∑ j : Fin q, c j • gen j := by
    simp [φ, LinearMap.lsum_apply]
  have hφ_hom : IsHomogMap d' d φ := fun j ↦ by
    rw [hφ_single]
    exact (b (eqFin.symm j).1 (eqFin.symm j).2).2.2
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hφ_apply] at hc
    funext j
    let e : E := (eqFin.symm j).1
    have hcomp := congrArg (vecHomogComp d e.1) hc
    rw [vecHomogComp_zero, vecHomogComp_sum] at hcomp
    have hterm (j' : Fin q) :
        vecHomogComp d e.1 (c j' • gen j') = if d' j' = e.1 then c j' • gen j' else 0 := by
      have hsmul : IsHomogVec d (d' j') (c j' • gen j') := by
        simpa using isHomogVec_smul (hhom0 (c j')) (b (eqFin.symm j').1 (eqFin.symm j').2).2.2
      rw [vecHomogComp_of_isHomogVec hsmul]
      by_cases h : d' j' = e.1
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm, ← Finset.sum_filter] at hcomp
    let coeffE : Fin (Module.finrank k (Kdeg e.1)) → k := fun r ↦ e₀ (c (eqFin ⟨e, r⟩))
    have hlin : ∑ r : Fin (Module.finrank k (Kdeg e.1)), coeffE r • b e r = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have hbij :
          ∑ r : Fin (Module.finrank k (Kdeg e.1)), (coeffE r • b e r).1 =
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin q ↦ d' j' = e.1), c j' • gen j' := by
        refine Finset.sum_bij (fun r _ ↦ eqFin ⟨e, r⟩) ?_ ?_ ?_ ?_
        · intro r _
          simp [d']
        · intro r₁ _ r₂ _ h
          have := eqFin.injective h
          exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
        · intro j' hj'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, d'] at hj'
          have heqE : (eqFin.symm j').1 = e := Subtype.ext hj'
          refine ⟨cast (congrArg (fun x : E ↦ Fin (Module.finrank k (Kdeg x.1))) heqE)
            (eqFin.symm j').2, Finset.mem_univ _, ?_⟩
          have hsig : (⟨e, cast (congrArg (fun x : E ↦ Fin (Module.finrank k (Kdeg x.1))) heqE)
              (eqFin.symm j').2⟩ : ι) = eqFin.symm j' :=
            Sigma.ext heqE.symm (by simp)
          rw [hsig, Equiv.apply_symm_apply]
        · intro r _
          funext i
          change coeffE r • (b e r).1 i = c (eqFin ⟨e, r⟩) * gen (eqFin ⟨e, r⟩) i
          simp only [gen, coeffE, MvPolynomial.smul_eq_C_mul, hC]
          have hpair : eqFin.symm (eqFin ⟨e, r⟩) = ⟨e, r⟩ := Equiv.symm_apply_apply _ _
          generalize eqFin.symm (eqFin ⟨e, r⟩) = z at hpair ⊢
          subst hpair
          rfl
      rw [hbij, hcomp]
    have hcoeff0 := Fintype.linearIndependent_iff.mp (b e).linearIndependent coeffE hlin
      (eqFin.symm j).2
    have hcj : c j = MvPolynomial.C (coeffE (eqFin.symm j).2) := by
      simp only [coeffE]
      have : eqFin ⟨e, (eqFin.symm j).2⟩ = j := by
        change eqFin ⟨(eqFin.symm j).1, (eqFin.symm j).2⟩ = j
        simp
      rw [this, hC]
    rw [hcj, hcoeff0, map_zero]
    rfl
  have hφ_range : LinearMap.range φ = K := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [hφ_apply]
      exact K.sum_mem fun j _ ↦ K.smul_mem (c j) (b (eqFin.symm j).1 (eqFin.symm j).2).2.1
    · intro v hv
      obtain ⟨N, hN⟩ := exists_sum_vecHomogComp_eq d v
      rw [← hN]
      refine Submodule.sum_mem _ fun e _ ↦ ?_
      by_cases heE : e ∈ E
      · let ve : Kdeg e := ⟨vecHomogComp d e v, hK v hv e, isHomogVec_vecHomogComp d e v⟩
        have hrepr := (b ⟨e, heE⟩).sum_repr ve
        let c : Fin q → MvPolynomial (Fin 0) k := fun j ↦
          if h : (eqFin.symm j).1 = ⟨e, heE⟩ then
            MvPolynomial.C ((b ⟨e, heE⟩).repr ve
              (cast (congrArg (fun x : E ↦ Fin (Module.finrank k (Kdeg x.1))) h)
                (eqFin.symm j).2))
          else 0
        refine ⟨c, ?_⟩
        rw [hφ_apply]
        have hval := congrArg Subtype.val hrepr
        rw [Submodule.coe_sum] at hval
        refine Eq.trans ?_ hval
        rw [← Finset.sum_subset (Finset.subset_univ
          ((Finset.univ : Finset (Fin (Module.finrank k (Kdeg e)))).image
            (fun r ↦ eqFin ⟨⟨e, heE⟩, r⟩)))]
        · rw [Finset.sum_image (by
            intro r₁ _ r₂ _ h
            exact eq_of_heq (Sigma.mk.inj_iff.mp (eqFin.injective h)).2)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          funext i
          change c (eqFin ⟨⟨e, heE⟩, r⟩) * gen (eqFin ⟨⟨e, heE⟩, r⟩) i =
            ((b ⟨e, heE⟩).repr ve r) • (b ⟨e, heE⟩ r).1 i
          have hpair : eqFin.symm (eqFin ⟨⟨e, heE⟩, r⟩) = ⟨⟨e, heE⟩, r⟩ :=
            Equiv.symm_apply_apply _ _
          simp only [c, gen, MvPolynomial.smul_eq_C_mul]
          generalize eqFin.symm (eqFin ⟨⟨e, heE⟩, r⟩) = z at hpair ⊢
          subst hpair
          simp
        · intro j _ hj
          have hne : (eqFin.symm j).1 ≠ ⟨e, heE⟩ := by
            intro heq
            apply hj
            refine Finset.mem_image.mpr ⟨cast (congrArg (fun x : E ↦
                Fin (Module.finrank k (Kdeg x.1))) heq) (eqFin.symm j).2, Finset.mem_univ _, ?_⟩
            have hsig : (⟨⟨e, heE⟩, cast (congrArg (fun x : E ↦
                Fin (Module.finrank k (Kdeg x.1))) heq) (eqFin.symm j).2⟩ : ι) = eqFin.symm j :=
              Sigma.ext heq.symm (by simp)
            rw [hsig, Equiv.apply_symm_apply]
          simp [c, hne]
      · have h0 : vecHomogComp d e v = 0 := funext fun i ↦
          hdeg_eq e _ (isHomogVec_vecHomogComp d e v) i fun hdi ↦
            heE (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hdi⟩)
        rw [h0]
        exact Submodule.zero_mem _
  exact ⟨GradedFreeRes.free q d' φ hφ_hom hφ_inj hφ_range⟩

/-! #### Reduction modulo the last variable `X (Fin.last m)` -/

private def killLast (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) k →+* MvPolynomial (Fin m) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)

private def inclLast (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (Fin m) k →+* MvPolynomial (Fin (m + 1)) k :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

private lemma killLast_C {k : Type u} [Field k] (m : ℕ) (a : k) :
    killLast k m (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [killLast]

private lemma killLast_X_last {k : Type u} [Field k] (m : ℕ) :
    killLast k m (MvPolynomial.X (Fin.last m)) = 0 := by
  simp [killLast]

private lemma killLast_X_castSucc {k : Type u} [Field k] (m : ℕ) (i : Fin m) :
    killLast k m (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  simp [killLast]

private lemma killLast_inclLast {k : Type u} [Field k] (m : ℕ) (f : MvPolynomial (Fin m) k) :
    killLast k m (inclLast k m f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [inclLast, killLast]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf]
    simp [inclLast, killLast]

private lemma exists_eq_inclLast_killLast_add_X_last_mul {k : Type u} [Field k] (m : ℕ)
    (f : MvPolynomial (Fin (m + 1)) k) :
    ∃ g : MvPolynomial (Fin (m + 1)) k,
      f = inclLast k m (killLast k m f) + MvPolynomial.X (Fin.last m) * g := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [killLast, inclLast]⟩
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨g₁, hg₁⟩ := h₁
    obtain ⟨g₂, hg₂⟩ := h₂
    refine ⟨g₁ + g₂, ?_⟩
    rw [map_add, map_add]
    linear_combination hg₁ + hg₂
  | mul_X f i hf =>
    obtain ⟨g, hg⟩ := hf
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · refine ⟨f, ?_⟩
      simp [killLast_X_last, mul_comm]
    · refine ⟨g * MvPolynomial.X j.castSucc, ?_⟩
      have h1 : inclLast k m (killLast k m (f * MvPolynomial.X j.castSucc)) =
          inclLast k m (killLast k m f) * MvPolynomial.X j.castSucc := by
        simp [map_mul, killLast_X_castSucc, inclLast]
      rw [h1]
      linear_combination hg * MvPolynomial.X j.castSucc

private lemma killLast_eq_zero_iff_dvd {k : Type u} [Field k] (m : ℕ)
    (f : MvPolynomial (Fin (m + 1)) k) :
    killLast k m f = 0 ↔ MvPolynomial.X (Fin.last m) ∣ f := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := exists_eq_inclLast_killLast_add_X_last_mul m f
    rw [hf, map_zero, zero_add] at hg
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    simp [map_mul, killLast_X_last]

private lemma killLast_monomial {k : Type u} [Field k] (m : ℕ)
    (s : Fin (m + 1) →₀ ℕ) (c : k) :
    killLast k m (MvPolynomial.monomial s c) =
      if s (Fin.last m) = 0 then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (s ∘ Fin.castSucc)) c
      else 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, killLast_C,
    Finsupp.prod_fintype _ _ (by simp), map_prod, Fin.prod_univ_castSucc]
  simp only [map_pow, killLast_X_castSucc, killLast_X_last]
  split_ifs with h
  · rw [h, pow_zero, mul_one, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (by simp)]
    simp
  · rw [zero_pow h, mul_zero, mul_zero]

private lemma isHomogeneous_killLast {k : Type u} [Field k] {m e : ℕ}
    {f : MvPolynomial (Fin (m + 1)) k} (hf : f.IsHomogeneous e) :
    (killLast k m f).IsHomogeneous e := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [killLast_monomial]
  split_ifs with hlast
  · refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hdeg := hf (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_castSucc,
      hlast] at hdeg
    simpa [Finsupp.degree_eq_sum] using hdeg
  · exact MvPolynomial.isHomogeneous_zero _ _ _

private lemma isHomogeneous_inclLast {k : Type u} [Field k] {m e : ℕ}
    {f : MvPolynomial (Fin m) k} (hf : f.IsHomogeneous e) :
    (inclLast k m f).IsHomogeneous e :=
  hf.rename_isHomogeneous

private lemma killLast_homogeneousComponent {k : Type u} [Field k] (m e : ℕ)
    (f : MvPolynomial (Fin (m + 1)) k) :
    killLast k m (MvPolynomial.homogeneousComponent e f) =
      MvPolynomial.homogeneousComponent e (killLast k m f) := by
  let N := max (f.totalDegree + 1) (e + 1)
  have hsum : ∑ r ∈ Finset.range N, MvPolynomial.homogeneousComponent r f = f := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _))]
    · exact MvPolynomial.sum_homogeneousComponent f
    · intro r _ hr
      exact MvPolynomial.homogeneousComponent_eq_zero r f
        (by simp only [Finset.mem_range, not_lt] at hr; omega)
  conv_rhs => rw [← hsum, map_sum, map_sum]
  rw [Finset.sum_eq_single e]
  · rw [homogeneousComponent_eq_of_isHomogeneous
      (isHomogeneous_killLast (MvPolynomial.homogeneousComponent_isHomogeneous e f))]
    simp
  · intro r _ hne
    rw [homogeneousComponent_eq_of_isHomogeneous
      (isHomogeneous_killLast (MvPolynomial.homogeneousComponent_isHomogeneous r f))]
    simp [hne.symm]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self e)
      (le_max_right _ _)))).elim

private lemma isHomogeneous_of_X_last_mul {k : Type u} [Field k] {m e : ℕ}
    {g : MvPolynomial (Fin (m + 1)) k}
    (hg : (MvPolynomial.X (Fin.last m) * g).IsHomogeneous e) :
    (e = 0 → g = 0) ∧ g.IsHomogeneous (e - 1) := by
  have hcoeff (s : Fin (m + 1) →₀ ℕ) (hs : g.coeff s ≠ 0) :
      Finsupp.weight 1 s + 1 = e := by
    have hmul :
        (MvPolynomial.X (Fin.last m) * g).coeff (s + Finsupp.single (Fin.last m) 1) ≠ 0 := by
      rw [mul_comm, MvPolynomial.coeff_mul_X]
      exact hs
    have hdeg := hg hmul
    simpa [map_add, Finsupp.weight_apply, Finsupp.sum_single_index] using hdeg
  refine ⟨fun he ↦ ?_, fun s hs ↦ ?_⟩
  · ext s
    by_contra hs
    have h1 := hcoeff s (by simpa [AddMonoidAlgebra.coeff_zero] using hs)
    omega
  · have h1 := hcoeff s hs
    omega

private def piVec {k : Type u} [Field k] {m p : ℕ}
    (v : Fin p → MvPolynomial (Fin (m + 1)) k) : Fin p → MvPolynomial (Fin m) k :=
  fun i ↦ killLast k m (v i)

private def liftVec {k : Type u} [Field k] {m p : ℕ}
    (v : Fin p → MvPolynomial (Fin m) k) : Fin p → MvPolynomial (Fin (m + 1)) k :=
  fun i ↦ inclLast k m (v i)

private lemma piVec_liftVec {k : Type u} [Field k] {m p : ℕ}
    (v : Fin p → MvPolynomial (Fin m) k) : piVec (liftVec v) = v :=
  funext fun i ↦ killLast_inclLast m (v i)

private lemma piVec_vecHomogComp {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ) (e : ℕ)
    (v : Fin p → MvPolynomial (Fin (m + 1)) k) :
    piVec (vecHomogComp d e v) = vecHomogComp d e (piVec v) := by
  ext i
  by_cases h : d i ≤ e
  · simp [piVec, vecHomogComp, h, killLast_homogeneousComponent]
  · simp [piVec, vecHomogComp, h]

private lemma isHomogVec_piVec {k : Type u} [Field k] {m p : ℕ} {d : Fin p → ℕ} {e : ℕ}
    {v : Fin p → MvPolynomial (Fin (m + 1)) k} (hv : IsHomogVec d e v) :
    IsHomogVec d e (piVec v) := fun i ↦
  ⟨fun h ↦ by simp [piVec, (hv i).1 h], isHomogeneous_killLast (hv i).2⟩

private lemma isHomogVec_liftVec {k : Type u} [Field k] {m p : ℕ} {d : Fin p → ℕ} {e : ℕ}
    {v : Fin p → MvPolynomial (Fin m) k} (hv : IsHomogVec d e v) :
    IsHomogVec d e (liftVec v) := fun i ↦
  ⟨fun h ↦ by simp [liftVec, (hv i).1 h], isHomogeneous_inclLast (hv i).2⟩

private def modZSubmodule {k : Type u} [Field k] {m p : ℕ}
    (K : Submodule (MvPolynomial (Fin (m + 1)) k) (Fin p → MvPolynomial (Fin (m + 1)) k)) :
    Submodule (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k) where
  carrier := piVec '' (K : Set _)
  zero_mem' := ⟨0, K.zero_mem, funext fun _ ↦ map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, K.add_mem hv hw, funext fun i ↦ map_add _ (v i) (w i)⟩
  smul_mem' := by
    rintro r _ ⟨v, hv, rfl⟩
    refine ⟨inclLast k m r • v, K.smul_mem (inclLast k m r) hv, funext fun i ↦ ?_⟩
    simp [piVec, map_mul, killLast_inclLast]

private lemma isHomogSubmodule_modZ {k : Type u} [Field k] {m p : ℕ} {d : Fin p → ℕ}
    {K : Submodule (MvPolynomial (Fin (m + 1)) k) (Fin p → MvPolynomial (Fin (m + 1)) k)}
    (hK : IsHomogSubmodule d K) :
    IsHomogSubmodule d (modZSubmodule K) := by
  rintro _ ⟨v, hv, rfl⟩ e
  exact ⟨vecHomogComp d e v, hK v hv e, piVec_vecHomogComp d e v⟩

private lemma exists_lift_homogMap {k : Type u} [Field k] {m p q : ℕ}
    {d : Fin p → ℕ} {d' : Fin q → ℕ}
    {K : Submodule (MvPolynomial (Fin (m + 1)) k) (Fin p → MvPolynomial (Fin (m + 1)) k)}
    (hK_hom : IsHomogSubmodule d K)
    (hK_pure : ∀ w, (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • w ∈ K →
      w ∈ K)
    (φBar : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k))
    (hφBar_hom : IsHomogMap d' d φBar)
    (hφBar_range : LinearMap.range φBar = modZSubmodule K) :
    ∃ φ : (Fin q → MvPolynomial (Fin (m + 1)) k) →ₗ[MvPolynomial (Fin (m + 1)) k]
        (Fin p → MvPolynomial (Fin (m + 1)) k),
      IsHomogMap d' d φ ∧
      (∀ x, piVec (φ x) = φBar (piVec x)) ∧
      LinearMap.range φ = K := by
  have hmem (j : Fin q) : φBar (Pi.single j 1) ∈ modZSubmodule K := by
    rw [← hφBar_range]
    exact LinearMap.mem_range_self φBar _
  choose w hwK hwpi using fun j ↦ hmem j
  let u : Fin q → (Fin p → MvPolynomial (Fin (m + 1)) k) := fun j ↦ vecHomogComp d (d' j) (w j)
  have huK (j : Fin q) : u j ∈ K := hK_hom (w j) (hwK j) (d' j)
  have huhom (j : Fin q) : IsHomogVec d (d' j) (u j) := isHomogVec_vecHomogComp d (d' j) (w j)
  have hupi (j : Fin q) : piVec (u j) = φBar (Pi.single j 1) := by
    rw [piVec_vecHomogComp, hwpi j, vecHomogComp_of_isHomogVec (hφBar_hom j)]
    simp
  let φ : (Fin q → MvPolynomial (Fin (m + 1)) k) →ₗ[MvPolynomial (Fin (m + 1)) k]
      (Fin p → MvPolynomial (Fin (m + 1)) k) :=
    LinearMap.lsum (MvPolynomial (Fin (m + 1)) k) (fun _ ↦ MvPolynomial (Fin (m + 1)) k)
      (MvPolynomial (Fin (m + 1)) k) fun j ↦
        (LinearMap.id : MvPolynomial (Fin (m + 1)) k →ₗ[_] _).smulRight (u j)
  have hφ_single (j : Fin q) : φ (Pi.single j 1) = u j := by
    simp [φ]
  have hφ_apply (x : Fin q → MvPolynomial (Fin (m + 1)) k) : φ x = ∑ j : Fin q, x j • u j := by
    simp [φ, LinearMap.lsum_apply]
  have hφ_hom : IsHomogMap d' d φ := fun j ↦ by rw [hφ_single]; exact huhom j
  have hφ_pi (x : Fin q → MvPolynomial (Fin (m + 1)) k) : piVec (φ x) = φBar (piVec x) := by
    have hxsum : piVec x = ∑ j : Fin q, piVec x j • Pi.single j (1 : MvPolynomial (Fin m) k) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hφ_apply, hxsum, map_sum]
    funext i
    simp only [piVec, Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (fun a ↦ killLast k m (x j) * a) (congrFun (hupi j) i)
  have hφ_range : LinearMap.range φ = K := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hφ_apply]
      exact K.sum_mem fun j _ ↦ K.smul_mem (x j) (huK j)
    · -- Prove every homogeneous vector `v ∈ K` of degree `e` lies in `range φ` by induction on `e`.
      have hhom_mem : ∀ e : ℕ, ∀ v ∈ K, IsHomogVec d e v → v ∈ LinearMap.range φ := by
        intro e
        induction e with
        | zero =>
          intro v hvK hvhom
          have hvbar : piVec v ∈ LinearMap.range φBar := hφBar_range.symm ▸ ⟨v, hvK, rfl⟩
          obtain ⟨xBar₀, hxBar₀⟩ := hvbar
          let xBar := vecHomogComp d' 0 xBar₀
          have hxBar : φBar xBar = piVec v := by
            rw [← isHomogMap_vecHomogComp hφBar_hom 0 xBar₀, hxBar₀,
              vecHomogComp_of_isHomogVec (isHomogVec_piVec hvhom)]
            simp
          let x := liftVec xBar
          have hv1_hom : IsHomogVec d 0 (v - φ x) :=
            isHomogVec_sub hvhom
              (isHomogMap_apply hφ_hom (isHomogVec_liftVec (isHomogVec_vecHomogComp d' 0 xBar₀)))
          have hv1_pi : piVec (v - φ x) = 0 := by
            funext i
            have := congrFun (hφ_pi x) i
            simp only [piVec, Pi.sub_apply, map_sub] at this ⊢
            simp only [this, x, piVec_liftVec, hxBar, piVec, sub_self]
            rfl
          have hv1_zero : v - φ x = 0 := by
            funext i
            have hdvd : MvPolynomial.X (Fin.last m) ∣ (v - φ x) i :=
              (killLast_eq_zero_iff_dvd m _).mp (congrFun hv1_pi i)
            obtain ⟨g, hg⟩ := hdvd
            have h0 := (isHomogeneous_of_X_last_mul (hg ▸ (hv1_hom i).2)).1 (by omega)
            rw [hg, h0, mul_zero]
            rfl
          exact ⟨x, (sub_eq_zero.mp hv1_zero).symm⟩
        | succ e ih =>
          intro v hvK hvhom
          have hvbar : piVec v ∈ LinearMap.range φBar := hφBar_range.symm ▸ ⟨v, hvK, rfl⟩
          obtain ⟨xBar₀, hxBar₀⟩ := hvbar
          let xBar := vecHomogComp d' (e + 1) xBar₀
          have hxBar : φBar xBar = piVec v := by
            rw [← isHomogMap_vecHomogComp hφBar_hom (e + 1) xBar₀, hxBar₀,
              vecHomogComp_of_isHomogVec (isHomogVec_piVec hvhom)]
            simp
          let x := liftVec xBar
          have hx_hom : IsHomogVec d' (e + 1) x :=
            isHomogVec_liftVec (isHomogVec_vecHomogComp d' (e + 1) xBar₀)
          have hv1_K : v - φ x ∈ K := K.sub_mem hvK (by
            rw [hφ_apply]; exact K.sum_mem fun j _ ↦ K.smul_mem _ (huK j))
          have hv1_hom : IsHomogVec d (e + 1) (v - φ x) :=
            isHomogVec_sub hvhom (isHomogMap_apply hφ_hom hx_hom)
          have hv1_pi : piVec (v - φ x) = 0 := by
            funext i
            have := congrFun (hφ_pi x) i
            simp only [piVec, Pi.sub_apply, map_sub] at this ⊢
            simp only [this, x, piVec_liftVec, hxBar, piVec, sub_self]
            rfl
          have hdvd (i : Fin p) : ∃ g, (v - φ x) i = MvPolynomial.X (Fin.last m) * g :=
            (killLast_eq_zero_iff_dvd m _).mp (congrFun hv1_pi i)
          choose v₂ hv₂ using hdvd
          have hv1_eq : v - φ x =
              (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • v₂ :=
            funext fun i ↦ by rw [Pi.smul_apply, smul_eq_mul, hv₂ i]
          have hv₂_K : v₂ ∈ K := hK_pure v₂ (hv1_eq ▸ hv1_K)
          have hv₂_hom : IsHomogVec d e v₂ := fun i ↦ by
            have hmul := isHomogeneous_of_X_last_mul (hv₂ i ▸ (hv1_hom i).2)
            refine ⟨fun hlt ↦ ?_, ?_⟩
            · by_cases hlt' : e + 1 < d i
              · have h0 := (hv1_hom i).1 hlt'
                rw [hv₂ i] at h0
                exact (mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero _)
              · exact hmul.1 (by omega)
            · by_cases hle : d i ≤ e
              · simpa [show e + 1 - d i - 1 = e - d i by omega] using hmul.2
              · have h0 : v₂ i = 0 := by
                  by_cases hlt' : e + 1 < d i
                  · have hz := (hv1_hom i).1 hlt'
                    rw [hv₂ i] at hz
                    exact (mul_eq_zero.mp hz).resolve_left (MvPolynomial.X_ne_zero _)
                  · exact hmul.1 (by omega)
                rw [h0]
                exact MvPolynomial.isHomogeneous_zero _ _ _
          obtain ⟨y, hy⟩ := ih v₂ hv₂_K hv₂_hom
          refine ⟨x + (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • y, ?_⟩
          rw [map_add, map_smul, hy, ← hv1_eq]
          abel
      intro v hvK
      obtain ⟨N, hN⟩ := exists_sum_vecHomogComp_eq d v
      rw [← hN]
      exact Submodule.sum_mem _ fun e _ ↦
        hhom_mem e (vecHomogComp d e v) (hK_hom v hvK e) (isHomogVec_vecHomogComp d e v)
  exact ⟨φ, hφ_hom, hφ_pi, hφ_range⟩

private lemma lift_gradedFreeRes {k : Type u} [Field k] {m : ℕ} :
    ∀ {r p : ℕ} {d : Fin p → ℕ}
      {K : Submodule (MvPolynomial (Fin (m + 1)) k) (Fin p → MvPolynomial (Fin (m + 1)) k)},
      IsHomogSubmodule d K →
      (∀ w, (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • w ∈ K → w ∈ K) →
      GradedFreeRes k m r p d (modZSubmodule K) →
      Nonempty (GradedFreeRes k (m + 1) r p d K)
  | 0, p, d, K, hK_hom, hK_pure, GradedFreeRes.free q d' φBar hφBar_hom hφBar_inj hφBar_range => by
    obtain ⟨φ, hφ_hom, hφ_pi, hφ_range⟩ :=
      exists_lift_homogMap hK_hom hK_pure φBar hφBar_hom hφBar_range
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      have hhom_ker : ∀ e : ℕ, ∀ x, φ x = 0 → IsHomogVec d' e x → x = 0 := by
        intro e
        induction e with
        | zero =>
          intro x hx hxhom
          have hxpi : piVec x = 0 := hφBar_inj
            (by rw [← hφ_pi, hx, map_zero]; exact funext fun _ ↦ map_zero _)
          funext j
          obtain ⟨g, hg⟩ := (killLast_eq_zero_iff_dvd m _).mp (congrFun hxpi j)
          have h0 := (isHomogeneous_of_X_last_mul (hg ▸ (hxhom j).2)).1 (by omega)
          rw [hg, h0, mul_zero]
          rfl
        | succ e ih =>
          intro x hx hxhom
          have hxpi : piVec x = 0 := hφBar_inj
            (by rw [← hφ_pi, hx, map_zero]; exact funext fun _ ↦ map_zero _)
          have hdvd (j : Fin q) : ∃ g, x j = MvPolynomial.X (Fin.last m) * g :=
            (killLast_eq_zero_iff_dvd m _).mp (congrFun hxpi j)
          choose x₂ hx₂ using hdvd
          have hx_eq : x =
              (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • x₂ :=
            funext fun j ↦ by rw [Pi.smul_apply, smul_eq_mul, hx₂ j]
          have hx₂_ker : φ x₂ = 0 := by
            have h0 :
                (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • φ x₂ = 0 := by
              rw [← map_smul, ← hx_eq, hx]
            funext i
            exact (mul_eq_zero.mp (congrFun h0 i)).resolve_left (MvPolynomial.X_ne_zero _)
          have hx₂_hom : IsHomogVec d' e x₂ := fun j ↦ by
            have hmul := isHomogeneous_of_X_last_mul (hx₂ j ▸ (hxhom j).2)
            refine ⟨fun hlt ↦ ?_, ?_⟩
            · by_cases hlt' : e + 1 < d' j
              · have hz := (hxhom j).1 hlt'
                rw [hx₂ j] at hz
                exact (mul_eq_zero.mp hz).resolve_left (MvPolynomial.X_ne_zero _)
              · exact hmul.1 (by omega)
            · by_cases hle : d' j ≤ e
              · simpa [show e + 1 - d' j - 1 = e - d' j by omega] using hmul.2
              · have h0 : x₂ j = 0 := by
                  by_cases hlt' : e + 1 < d' j
                  · have hz := (hxhom j).1 hlt'
                    rw [hx₂ j] at hz
                    exact (mul_eq_zero.mp hz).resolve_left (MvPolynomial.X_ne_zero _)
                  · exact hmul.1 (by omega)
                rw [h0]
                exact MvPolynomial.isHomogeneous_zero _ _ _
          rw [hx_eq, ih x₂ hx₂_ker hx₂_hom, smul_zero]
      intro x hx
      obtain ⟨N, hN⟩ := exists_sum_vecHomogComp_eq d' x
      rw [← hN]
      refine Finset.sum_eq_zero fun e _ ↦ hhom_ker e (vecHomogComp d' e x) ?_
        (isHomogVec_vecHomogComp d' e x)
      rw [← isHomogMap_vecHomogComp hφ_hom e x, hx, vecHomogComp_zero]
    exact ⟨GradedFreeRes.free q d' φ hφ_hom hφ_inj hφ_range⟩
  | r + 1, p, d, K, hK_hom, hK_pure,
      GradedFreeRes.step q d' φBar hφBar_hom hφBar_range tailBar => by
    obtain ⟨φ, hφ_hom, hφ_pi, hφ_range⟩ :=
      exists_lift_homogMap hK_hom hK_pure φBar hφBar_hom hφBar_range
    have hker_eq : modZSubmodule (LinearMap.ker φ) = LinearMap.ker φBar := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
        rw [LinearMap.mem_ker, ← hφ_pi, hx]
        exact funext fun _ ↦ map_zero _
      · intro xBar hxBar
        rw [LinearMap.mem_ker] at hxBar
        let x₀ := liftVec xBar
        have hfx₀_pi : piVec (φ x₀) = 0 := by rw [hφ_pi, piVec_liftVec, hxBar]
        have hdvd (i : Fin p) : ∃ g, (φ x₀) i = MvPolynomial.X (Fin.last m) * g :=
          (killLast_eq_zero_iff_dvd m _).mp (congrFun hfx₀_pi i)
        choose v hv using hdvd
        have hv_eq : φ x₀ =
            (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • v :=
          funext fun i ↦ by rw [Pi.smul_apply, smul_eq_mul, hv i]
        have hv_K : v ∈ K := hK_pure v (hv_eq ▸ (hφ_range ▸ LinearMap.mem_range_self φ x₀))
        obtain ⟨y, hy⟩ := hφ_range.symm ▸ hv_K
        refine ⟨x₀ - (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • y, ?_, ?_⟩
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hy, ← hv_eq, sub_self]
        · funext j
          simp [piVec, x₀, liftVec, map_sub, map_mul, killLast_inclLast, killLast_X_last]
    have hker_pure : ∀ w,
        (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • w ∈ LinearMap.ker φ →
        w ∈ LinearMap.ker φ := by
      intro w hw
      rw [LinearMap.mem_ker, map_smul] at hw
      rw [LinearMap.mem_ker]
      funext i
      exact (mul_eq_zero.mp (congrFun hw i)).resolve_left (MvPolynomial.X_ne_zero _)
    have ⟨tail⟩ := lift_gradedFreeRes (isHomogSubmodule_ker hφ_hom) hker_pure (hker_eq ▸ tailBar)
    exact ⟨GradedFreeRes.step q d' φ hφ_hom hφ_range tail⟩

private lemma exists_homog_surj {k : Type u} [Field k] {m p : ℕ} (d : Fin p → ℕ)
    (K : Submodule (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k))
    (hK : IsHomogSubmodule d K) :
    ∃ (q : ℕ) (d' : Fin q → ℕ)
      (φ : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
        (Fin p → MvPolynomial (Fin m) k)),
      IsHomogMap d' d φ ∧ LinearMap.range φ = K := by
  classical
  have _ : IsNoetherian (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k) :=
    inferInstance
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian K
  choose N hN using fun g : S ↦ exists_sum_vecHomogComp_eq d g.1
  let ι := Σ g : S, Fin (N g)
  let eqFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q := Fintype.card ι
  let d' : Fin q → ℕ := fun j ↦ (eqFin.symm j).2.1
  let u : Fin q → (Fin p → MvPolynomial (Fin m) k) :=
    fun j ↦ vecHomogComp d (eqFin.symm j).2.1 (eqFin.symm j).1.1
  have huK (j : Fin q) : u j ∈ K :=
    hK _ (hS ▸ Submodule.subset_span (eqFin.symm j).1.2) _
  let φ : (Fin q → MvPolynomial (Fin m) k) →ₗ[MvPolynomial (Fin m) k]
      (Fin p → MvPolynomial (Fin m) k) :=
    LinearMap.lsum (MvPolynomial (Fin m) k) (fun _ ↦ MvPolynomial (Fin m) k)
      (MvPolynomial (Fin m) k) fun j ↦
        (LinearMap.id : MvPolynomial (Fin m) k →ₗ[_] _).smulRight (u j)
  have hφ_single (j : Fin q) : φ (Pi.single j 1) = u j := by
    simp [φ]
  refine ⟨q, d', φ, fun j ↦ ?_, le_antisymm ?_ ?_⟩
  · rw [hφ_single]
    exact isHomogVec_vecHomogComp d (d' j) _
  · rintro _ ⟨x, rfl⟩
    simp only [φ, LinearMap.lsum_apply, LinearMap.coe_sum, LinearMap.coe_comp,
      LinearMap.smulRight_apply, LinearMap.id_apply, Finset.sum_apply, Function.comp_apply,
      LinearMap.proj_apply]
    exact K.sum_mem fun j _ ↦ K.smul_mem (x j) (huK j)
  · rw [← hS, Submodule.span_le]
    intro g hg
    change (⟨g, hg⟩ : S).1 ∈ LinearMap.range φ
    rw [← hN ⟨g, hg⟩]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    let j := eqFin ⟨⟨g, hg⟩, ⟨e, Finset.mem_range.mp he⟩⟩
    refine ⟨Pi.single j 1, ?_⟩
    rw [hφ_single]
    have hpair : eqFin.symm j = ⟨⟨g, hg⟩, ⟨e, Finset.mem_range.mp he⟩⟩ :=
      Equiv.symm_apply_apply _ _
    simp only [u]
    generalize eqFin.symm j = z at hpair ⊢
    subst hpair
    rfl

/-- **Graded Hilbert Syzygy Theorem**: every homogeneous submodule of a finitely generated shifted
free module over `k[X₀, …, X_{m-1}]` admits a finite graded free resolution of length at most `m`.
-/
theorem graded_hilbert_syzygy (k : Type u) [Field k] :
    ∀ (m p : ℕ) (d : Fin p → ℕ)
      (K : Submodule (MvPolynomial (Fin m) k) (Fin p → MvPolynomial (Fin m) k)),
      IsHomogSubmodule d K → Nonempty (GradedFreeRes k m m p d K)
  | 0, p, d, K, hK => isHomogSubmodule_zero_vars_res p d K hK
  | m + 1, p, d, K, hK => by
    obtain ⟨q, d', φ, hφ_hom, hφ_range⟩ := exists_homog_surj d K hK
    have hker_hom : IsHomogSubmodule d' (LinearMap.ker φ) := isHomogSubmodule_ker hφ_hom
    have hker_pure : ∀ w,
        (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) k) • w ∈ LinearMap.ker φ →
        w ∈ LinearMap.ker φ := by
      intro w hw
      rw [LinearMap.mem_ker, map_smul] at hw
      rw [LinearMap.mem_ker]
      funext i
      exact (mul_eq_zero.mp (congrFun hw i)).resolve_left (MvPolynomial.X_ne_zero _)
    have ⟨resBar⟩ := graded_hilbert_syzygy k m q d' (modZSubmodule (LinearMap.ker φ))
      (isHomogSubmodule_modZ hker_hom)
    have ⟨tail⟩ := lift_gradedFreeRes hker_hom hker_pure resBar
    exact ⟨GradedFreeRes.step q d' φ hφ_hom hφ_range tail⟩

end GradedSyzygy

section Dehomogenization

/-! #### Exactness of dehomogenization on `k[X₀, …, Xₙ] → k[Y₀, …, Yₙ₋₁]` -/

/-- Dehomogenization of a linear map `φ : S^q →ₗ[S] S^p` at the `l`-th variable `Xₗ = 1`. -/
def dehomLinearMap {k : Type u} [Field k] {n p q : ℕ} (l : Fin (n + 1))
    (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k)) :
    (Fin q → MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Fin p → MvPolynomial (Fin n) k) where
  toFun v i := ∑ j : Fin q, TauCeti.dehomogenize l (φ (Pi.single j 1) i) * v j
  map_add' v w := funext fun i ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
lemma dehomLinearMap_apply {k : Type u} [Field k] {n p q : ℕ} (l : Fin (n + 1))
    (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k))
    (v : Fin q → MvPolynomial (Fin n) k) (i : Fin p) :
    dehomLinearMap l φ v i = ∑ j : Fin q, TauCeti.dehomogenize l (φ (Pi.single j 1) i) * v j :=
  rfl

private def dehomVec {k : Type u} [Field k] {n p : ℕ} (l : Fin (n + 1))
    (v : Fin p → MvPolynomial (Fin (n + 1)) k) : Fin p → MvPolynomial (Fin n) k :=
  fun i ↦ TauCeti.dehomogenize l (v i)

private lemma dehomVec_apply_hom {k : Type u} [Field k] {n p q : ℕ} (l : Fin (n + 1))
    (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k))
    (v : Fin q → MvPolynomial (Fin (n + 1)) k) :
    dehomVec l (φ v) = dehomLinearMap l φ (dehomVec l v) := by
  have hvsum : v = ∑ j : Fin q, v j • Pi.single j (1 : MvPolynomial (Fin (n + 1)) k) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvsum, map_sum]
  funext i
  simp only [dehomVec, dehomLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    map_sum, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma dehomLinearMap_comp {k : Type u} [Field k] {n p q s : ℕ} (l : Fin (n + 1))
    (φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k))
    (ψ : (Fin s → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin q → MvPolynomial (Fin (n + 1)) k)) :
    dehomLinearMap l (φ.comp ψ) = (dehomLinearMap l φ).comp (dehomLinearMap l ψ) := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  have h1 := dehomVec_apply_hom l (φ.comp ψ) (fun j ↦ MvPolynomial.rename l.succAbove (v j))
  have h2 := dehomVec_apply_hom l φ (ψ (fun j ↦ MvPolynomial.rename l.succAbove (v j)))
  have h3 := dehomVec_apply_hom l ψ (fun j ↦ MvPolynomial.rename l.succAbove (v j))
  have hren : dehomVec l (fun j ↦ MvPolynomial.rename l.succAbove (v j)) = v :=
    funext fun j ↦ TauCeti.dehomogenize_rename_succAbove l (v j)
  rw [hren] at h1 h3
  rw [h3] at h2
  exact congrFun (h1.symm.trans h2) i

private lemma dehomVec_eq_zero_of_isHomogVec {k : Type u} [Field k] {n p : ℕ}
    {d : Fin p → ℕ} {e : ℕ} (l : Fin (n + 1))
    {v : Fin p → MvPolynomial (Fin (n + 1)) k} (hv : IsHomogVec d e v)
    (h0 : dehomVec l v = 0) : v = 0 := by
  funext i
  exact TauCeti.dehomogenize_injOn l (e - d i) (hv i).2
    (MvPolynomial.isHomogeneous_zero _ _ _) (by simpa [dehomVec] using congrFun h0 i)

private lemma exists_homog_lift_dehomVec {k : Type u} [Field k] {n q : ℕ}
    (d : Fin q → ℕ) (l : Fin (n + 1)) (vBar : Fin q → MvPolynomial (Fin n) k) :
    ∃ (E : ℕ) (v : Fin q → MvPolynomial (Fin (n + 1)) k),
      IsHomogVec d E v ∧ dehomVec l v = vBar := by
  let E := Finset.univ.sup fun j : Fin q ↦ d j + (vBar j).totalDegree
  have hle (j : Fin q) : d j + (vBar j).totalDegree ≤ E :=
    Finset.le_sup (f := fun j : Fin q ↦ d j + (vBar j).totalDegree) (Finset.mem_univ j)
  have hlift (j : Fin q) : ∃ p : MvPolynomial (Fin (n + 1)) k,
      p.IsHomogeneous (E - d j) ∧ TauCeti.dehomogenize l p = vBar j :=
    TauCeti.exists_isHomogeneous_dehomogenize_eq l (by have := hle j; omega)
  choose v hv_hom hv_dehom using hlift
  refine ⟨E, v, fun j ↦ ⟨fun hlt ↦ ?_, hv_hom j⟩, funext hv_dehom⟩
  have := hle j
  omega

lemma injective_dehomLinearMap {k : Type u} [Field k] {n p q : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ} (l : Fin (n + 1))
    {φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k)}
    (hφ_hom : IsHomogMap d₁ d₀ φ) (hφ_inj : Function.Injective φ) :
    Function.Injective (dehomLinearMap l φ) := by
  rw [injective_iff_map_eq_zero]
  intro vBar hvBar
  obtain ⟨E, v, hv_hom, hv_dehom⟩ := exists_homog_lift_dehomVec d₁ l vBar
  have hfv0 : dehomVec l (φ v) = 0 := by rw [dehomVec_apply_hom, hv_dehom, hvBar]
  have hfv : φ v = 0 := dehomVec_eq_zero_of_isHomogVec l (isHomogMap_apply hφ_hom hv_hom) hfv0
  have hv0 : v = 0 := hφ_inj (hfv.trans (map_zero φ).symm)
  rw [← hv_dehom, hv0]
  exact funext fun _ ↦ map_zero _

lemma range_eq_ker_dehomLinearMap {k : Type u} [Field k] {n p q s : ℕ}
    {d₁ : Fin q → ℕ} {d₀ : Fin p → ℕ} (l : Fin (n + 1))
    {ψ : (Fin s → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin q → MvPolynomial (Fin (n + 1)) k)}
    {φ : (Fin q → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k]
      (Fin p → MvPolynomial (Fin (n + 1)) k)}
    (hφ_hom : IsHomogMap d₁ d₀ φ)
    (hex : LinearMap.range ψ = LinearMap.ker φ) :
    LinearMap.range (dehomLinearMap l ψ) = LinearMap.ker (dehomLinearMap l φ) := by
  apply le_antisymm
  · rintro _ ⟨wBar, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← dehomLinearMap_comp]
    have hcomp0 : φ.comp ψ = 0 := by
      refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
      have hw : ψ w ∈ LinearMap.ker φ := hex ▸ LinearMap.mem_range_self ψ w
      exact congrFun (LinearMap.mem_ker.mp hw) i
    rw [hcomp0]
    funext i
    simp [dehomLinearMap]
  · intro vBar hvBar
    rw [LinearMap.mem_ker] at hvBar
    obtain ⟨E, v, hv_hom, hv_dehom⟩ := exists_homog_lift_dehomVec d₁ l vBar
    have hfv0 : dehomVec l (φ v) = 0 := by rw [dehomVec_apply_hom, hv_dehom, hvBar]
    have hfv : φ v = 0 := dehomVec_eq_zero_of_isHomogVec l (isHomogMap_apply hφ_hom hv_hom) hfv0
    have hv_range : v ∈ LinearMap.range ψ := hex.symm ▸ LinearMap.mem_ker.mpr hfv
    obtain ⟨w, hw⟩ := hv_range
    refine ⟨dehomVec l w, ?_⟩
    rw [← dehomVec_apply_hom, hw, hv_dehom]


end Dehomogenization

end AlgebraicGeometry
