module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbAffineChart
public import Mathlib.RingTheory.RingHom.Etale

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Étale Functoriality of Affine Hilbert Charts

This module develops functorial chart maps for affine Hilbert schemes `hilbScheme R S k` and
proves their unconditional étaleness.

## Main declarations

* `TauCeti.AlgebraicGeometry.hilbChartRingMap`: any `R`-algebra morphism `φ : P →ₐ[R] B` and tuple
  `c : Fin m → P` induce `HilbChartRing R P m c →ₐ[R] HilbChartRing R B m (φ ∘ c)`.
* `TauCeti.AlgebraicGeometry.hilbChartRingMap_apply_universalLinearMap`,
  `TauCeti.AlgebraicGeometry.chartEquiv_hilbChartHomEquiv_comp_hilbChartRingMap`.
* `TauCeti.AlgebraicGeometry.formallyEtale_hilbChartRingMap`: if `φ` is formally étale, then
  `hilbChartRingMap R φ c` is formally étale.
* `TauCeti.AlgebraicGeometry.etale_hilbChartRingMap`: if `R` is Noetherian, `P` is of finite type
  over `R`, and `φ` is étale, then `hilbChartRingMap R φ c` is étale.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Functorial Hilbert chart maps and unconditional étaleness -/

section EtaleChartMap

variable (R : Type u) [CommRing R]
variable {P B : Type u} [CommRing P] [CommRing B] [Algebra R P] [Algebra R B]

private noncomputable def lTensorAlgHom (A : Type u) [CommRing A] [Algebra R A]
    (φ : P →ₐ[R] B) : A ⊗[R] P →ₗ[A] A ⊗[R] B where
  toFun := Algebra.TensorProduct.map (AlgHom.id R A) φ
  map_add' := map_add _
  map_smul' a z := by
    induction z using TensorProduct.inductionOn with
    | tmul x p =>
      change Algebra.TensorProduct.map (AlgHom.id R A) φ ((a * x) ⊗ₜ[R] p) =
        a • Algebra.TensorProduct.map (AlgHom.id R A) φ (x ⊗ₜ[R] p)
      simp [TensorProduct.smul_tmul']
    | add z₁ z₂ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]

private noncomputable def pullChartPoint {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : G(m, A ⊗[R] B; A) //
      N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i) ∧ N.hilbIdealLocus = ⊥}) :
    {N' : G(m, A ⊗[R] P; A) //
      N' ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i) ∧ N'.hilbIdealLocus = ⊥} :=
  let eB : A ⊗[R] B →ₗ[A] Fin m → A :=
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i) ⟨N.1, N.2.1⟩).1
  let eP : A ⊗[R] P →ₗ[A] Fin m → A := eB ∘ₗ lTensorAlgHom R A φ
  let N' : chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i) :=
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i)).symm
      ⟨eP, fun i ↦ by
        change eB ((1 : A) ⊗ₜ[R] (φ ∘ c) i) = Pi.single i 1
        exact chartEquiv_apply_apply_self (fun j ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) j) ⟨N.1, N.2.1⟩ i⟩
  ⟨N'.1, N'.2, (hilbIdealLocus_eq_bot_iff N'.1).2
    ⟨(N.1.hilbIdeal N.2.2).comap (Algebra.TensorProduct.map (AlgHom.id R A) φ).toRingHom, by
      ext z
      rw [Submodule.restrictScalars_mem, Ideal.mem_comap, mem_hilbIdeal,
        ← ker_chartEquiv_apply (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i) ⟨N.1, N.2.1⟩,
        LinearMap.mem_ker, toSubmodule_chartEquiv_symm_apply, LinearMap.mem_ker]
      rfl⟩⟩

/-- The canonical `R`-algebra map `HilbChartRing R P m c →ₐ[R] HilbChartRing R B m (φ ∘ c)` induced
by `φ : P →ₐ[R] B`. -/
noncomputable def hilbChartRingMap {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P) :
    HilbChartRing R P m c →ₐ[R] HilbChartRing R B m (φ ∘ c) :=
  (hilbChartHomEquiv R P m c (HilbChartRing R B m (φ ∘ c))).symm <|
    pullChartPoint R φ c
      ⟨(hilbChartUniversalPoint R B m (φ ∘ c)).1,
       (hilbChartUniversalPoint R B m (φ ∘ c)).2,
       hilbIdealLocus_hilbChartUniversalPoint (φ ∘ c)⟩

/-- On universal chart generators, `hilbChartRingMap R φ c` maps the `j`-th coordinate of `p : P`
to the `j`-th coordinate of `φ p : B`. -/
@[simp]
theorem hilbChartRingMap_apply_universalLinearMap {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    (p : P) (j : Fin m) :
    hilbChartRingMap R φ c (hilbChartMk R P m c (ChartAlgebra.universalLinearMap R c p j)) =
      hilbChartMk R B m (φ ∘ c) (ChartAlgebra.universalLinearMap R (φ ∘ c) (φ p) j) := by
  have h1 := chartEquiv_chartHomEquiv_apply_tmul c
    ((hilbChartRingMap R φ c).comp (hilbChartMk R P m c)) p j
  let pt := pullChartPoint R φ c
    ⟨(hilbChartUniversalPoint R B m (φ ∘ c)).1,
     (hilbChartUniversalPoint R B m (φ ∘ c)).2,
     hilbIdealLocus_hilbChartUniversalPoint (φ ∘ c)⟩
  have heq : chartHomEquiv R c (HilbChartRing R B m (φ ∘ c))
      ((hilbChartRingMap R φ c).comp (hilbChartMk R P m c)) = ⟨pt.1, pt.2.1⟩ := by
    rw [← chart_hilbChartHomEquiv_eq]
    have hpt := (hilbChartHomEquiv R P m c (HilbChartRing R B m (φ ∘ c))).apply_symm_apply pt
    have hval : (hilbChartHomEquiv R P m c (HilbChartRing R B m (φ ∘ c))
        (hilbChartRingMap R φ c)).1 = pt.1 := congrArg Subtype.val hpt
    exact Subtype.ext hval
  have h2 : (chartEquiv (HilbChartRing R B m (φ ∘ c))
      (fun i ↦ (1 : HilbChartRing R B m (φ ∘ c)) ⊗ₜ[R] c i)
      (chartHomEquiv R c (HilbChartRing R B m (φ ∘ c))
        ((hilbChartRingMap R φ c).comp (hilbChartMk R P m c)))).1
      ((1 : HilbChartRing R B m (φ ∘ c)) ⊗ₜ[R] p) j =
      (chartEquiv (HilbChartRing R B m (φ ∘ c))
        (fun i ↦ (1 : HilbChartRing R B m (φ ∘ c)) ⊗ₜ[R] (φ ∘ c) i)
        (hilbChartUniversalPoint R B m (φ ∘ c))).1
        ((1 : HilbChartRing R B m (φ ∘ c)) ⊗ₜ[R] φ p) j := by
    rw [heq]
    dsimp only [pt, pullChartPoint]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← AlgHom.comp_apply, ← h1, h2, hilbChartUniversalPoint_def]
  exact chartEquiv_chartHomEquiv_apply_tmul (φ ∘ c) (hilbChartMk R B m (φ ∘ c)) (φ p) j

/-- Compatibility of `chartEquiv` with pullback along `hilbChartRingMap R φ c`: the chart linear
map for `g.comp (hilbChartRingMap R φ c)` is the composition of the chart linear map for `g` with
`id_A ⊗ φ`. -/
theorem chartEquiv_hilbChartHomEquiv_comp_hilbChartRingMap {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (g : HilbChartRing R B m (φ ∘ c) →ₐ[R] A)
    (z : A ⊗[R] P) :
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i)
      ⟨(hilbChartHomEquiv R P m c A (g.comp (hilbChartRingMap R φ c))).1,
       (hilbChartHomEquiv R P m c A (g.comp (hilbChartRingMap R φ c))).2.1⟩).1 z =
      (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i)
        ⟨(hilbChartHomEquiv R B m (φ ∘ c) A g).1,
         (hilbChartHomEquiv R B m (φ ∘ c) A g).2.1⟩).1
        (Algebra.TensorProduct.map (AlgHom.id R A) φ z) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | tmul a p =>
    have hsmul1 : a ⊗ₜ[R] p = a • ((1 : A) ⊗ₜ[R] p) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsmul2 : Algebra.TensorProduct.map (AlgHom.id R A) φ (a ⊗ₜ[R] p) =
        a • ((1 : A) ⊗ₜ[R] φ p) := by
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
    rw [hsmul2, map_smul, hsmul1, map_smul]
    congr 1
    funext j
    rw [chart_hilbChartHomEquiv_eq, chart_hilbChartHomEquiv_eq,
      chartEquiv_chartHomEquiv_apply_tmul, chartEquiv_chartHomEquiv_apply_tmul]
    simp only [AlgHom.comp_apply, hilbChartRingMap_apply_universalLinearMap]

private noncomputable def chartQuotToVec {S : Type u} [CommRing S] [Algebra R S] {m : ℕ}
    (c : Fin m → S) {A : Type u} [CommRing A] [Algebra R A]
    (g : HilbChartRing R S m c →ₐ[R] A) :
    ((A ⊗[R] S) ⧸ (hilbChartHomEquiv R S m c A g).1.hilbIdeal
      (hilbChartHomEquiv R S m c A g).2.2) ≃ₗ[A] Fin m → A :=
  let N := hilbChartHomEquiv R S m c A g
  (quotHilbIdealLinearEquiv N.1 N.2.2).trans
    (chartQuotEquiv (⟨N.1, N.2.1⟩ : chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i))).symm

private lemma chartQuotToVec_mk {S : Type u} [CommRing S] [Algebra R S] {m : ℕ}
    (c : Fin m → S) {A : Type u} [CommRing A] [Algebra R A]
    (g : HilbChartRing R S m c →ₐ[R] A) (z : A ⊗[R] S) :
    chartQuotToVec R c g (Ideal.Quotient.mk _ z) =
      (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i)
        ⟨(hilbChartHomEquiv R S m c A g).1, (hilbChartHomEquiv R S m c A g).2.1⟩).1 z := by
  apply (chartQuotEquiv
    (⟨(hilbChartHomEquiv R S m c A g).1, (hilbChartHomEquiv R S m c A g).2.1⟩ :
      chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i))).injective
  dsimp only [chartQuotToVec]
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, chartQuotEquiv_chartEquiv_apply]
  rfl

private lemma chartQuotToVec_symm_apply {S : Type u} [CommRing S] [Algebra R S] {m : ℕ}
    (c : Fin m → S) {A : Type u} [CommRing A] [Algebra R A]
    (g : HilbChartRing R S m c →ₐ[R] A) (v : Fin m → A) :
    (chartQuotToVec R c g).symm v =
      ∑ i : Fin m, v i • Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] c i) := by
  apply (chartQuotToVec R c g).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  funext j
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, chartQuotToVec_mk,
    chartEquiv_apply_apply_self, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private noncomputable def chartQuotMap {S : Type u} [CommRing S] [Algebra R S] {m : ℕ}
    (c : Fin m → S) {A A' : Type u} [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    (π : A →ₐ[R] A') (g : HilbChartRing R S m c →ₐ[R] A) :
    ((A ⊗[R] S) ⧸ (hilbChartHomEquiv R S m c A g).1.hilbIdeal
        (hilbChartHomEquiv R S m c A g).2.2) →ₐ[R]
      ((A' ⊗[R] S) ⧸ (hilbChartHomEquiv R S m c A' (π.comp g)).1.hilbIdeal
        (hilbChartHomEquiv R S m c A' (π.comp g)).2.2) :=
  let N := hilbChartHomEquiv R S m c A g
  let N' := hilbChartHomEquiv R S m c A' (π.comp g)
  have hvec (z : A ⊗[R] S) (j : Fin m) :
      (chartEquiv A' (fun i ↦ (1 : A') ⊗ₜ[R] c i) ⟨N'.1, N'.2.1⟩).1
          (Algebra.TensorProduct.map π (AlgHom.id R S) z) j =
        π ((chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i) ⟨N.1, N.2.1⟩).1 z j) := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, map_add, h₁, h₂]
    | tmul a s =>
      have hs1 : a ⊗ₜ[R] s = a • ((1 : A) ⊗ₜ[R] s) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hs2 : Algebra.TensorProduct.map π (AlgHom.id R S) (a ⊗ₜ[R] s) =
          π a • ((1 : A') ⊗ₜ[R] s) := by
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      rw [hs2, map_smul, Pi.smul_apply, smul_eq_mul, hs1, map_smul, Pi.smul_apply, smul_eq_mul,
        map_mul]
      congr 1
      dsimp only [N, N']
      rw [chart_hilbChartHomEquiv_eq, chart_hilbChartHomEquiv_eq,
        chartEquiv_chartHomEquiv_apply_tmul, chartEquiv_chartHomEquiv_apply_tmul]
      rfl
  Ideal.Quotient.liftₐ (N.1.hilbIdeal N.2.2)
    ((Ideal.Quotient.mkₐ R (N'.1.hilbIdeal N'.2.2)).comp
      (Algebra.TensorProduct.map π (AlgHom.id R S))) fun z hz ↦ by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      mem_hilbIdeal, ← ker_chartEquiv_apply _ ⟨N'.1, N'.2.1⟩, LinearMap.mem_ker]
    rw [mem_hilbIdeal, ← ker_chartEquiv_apply _ ⟨N.1, N.2.1⟩, LinearMap.mem_ker] at hz
    funext j
    rw [hvec z j, congrFun hz j, Pi.zero_apply, map_zero, Pi.zero_apply]

private lemma chartQuotToVec_chartQuotMap {S : Type u} [CommRing S] [Algebra R S] {m : ℕ}
    (c : Fin m → S) {A A' : Type u} [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    (π : A →ₐ[R] A') (g : HilbChartRing R S m c →ₐ[R] A)
    (q : (A ⊗[R] S) ⧸ (hilbChartHomEquiv R S m c A g).1.hilbIdeal
      (hilbChartHomEquiv R S m c A g).2.2) (j : Fin m) :
    chartQuotToVec R c (π.comp g) (chartQuotMap R c π g q) j = π (chartQuotToVec R c g q j) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  change chartQuotToVec R c (π.comp g)
    (Ideal.Quotient.mk _ (Algebra.TensorProduct.map π (AlgHom.id R S) z)) j = _
  rw [chartQuotToVec_mk, chartQuotToVec_mk]
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, map_add, h₁, h₂]
  | tmul a s =>
    have hs1 : a ⊗ₜ[R] s = a • ((1 : A) ⊗ₜ[R] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hs2 : Algebra.TensorProduct.map π (AlgHom.id R S) (a ⊗ₜ[R] s) =
        π a • ((1 : A') ⊗ₜ[R] s) := by
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [hs2, map_smul, Pi.smul_apply, smul_eq_mul, hs1, map_smul, Pi.smul_apply, smul_eq_mul,
      map_mul]
    congr 1
    rw [chart_hilbChartHomEquiv_eq, chart_hilbChartHomEquiv_eq,
      chartEquiv_chartHomEquiv_apply_tmul, chartEquiv_chartHomEquiv_apply_tmul]
    rfl

private lemma chartQuotMap_surjective_and_ker_sq {S : Type u} [CommRing S] [Algebra R S] {m : ℕ}
    (c : Fin m → S) {A : Type u} [CommRing A] [Algebra R A]
    (g : HilbChartRing R S m c →ₐ[R] A) (J : Ideal A) (hJ : J ^ 2 = ⊥) :
    Function.Surjective (chartQuotMap R c (Ideal.Quotient.mkₐ R J) g) ∧
      (RingHom.ker (chartQuotMap R c (Ideal.Quotient.mkₐ R J) g).toRingHom) ^ 2 = ⊥ := by
  let π := Ideal.Quotient.mkₐ R J
  constructor
  · intro q'
    let v' : Fin m → A ⧸ J := chartQuotToVec R c (π.comp g) q'
    let v : Fin m → A := fun i ↦ Classical.choose (Ideal.Quotient.mk_surjective (v' i))
    refine ⟨(chartQuotToVec R c g).symm v, (chartQuotToVec R c (π.comp g)).injective ?_⟩
    funext j
    rw [chartQuotToVec_chartQuotMap, LinearEquiv.apply_symm_apply]
    exact Classical.choose_spec (Ideal.Quotient.mk_surjective (v' j))
  · rw [eq_bot_iff, sq]
    refine Submodule.mul_le.2 fun q₁ hq₁ q₂ hq₂ ↦ ?_
    rw [Ideal.mem_bot]
    have hq₁_zero : chartQuotMap R c π g q₁ = 0 := RingHom.mem_ker.1 hq₁
    have hq₂_zero : chartQuotMap R c π g q₂ = 0 := RingHom.mem_ker.1 hq₂
    have h1 : ∀ i, chartQuotToVec R c g q₁ i ∈ J := fun i ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h := chartQuotToVec_chartQuotMap R c π g q₁ i
      rw [hq₁_zero, map_zero, Pi.zero_apply] at h
      exact h.symm
    have h2 : ∀ j, chartQuotToVec R c g q₂ j ∈ J := fun j ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h := chartQuotToVec_chartQuotMap R c π g q₂ j
      rw [hq₂_zero, map_zero, Pi.zero_apply] at h
      exact h.symm
    have hq₁_eq : q₁ = ∑ i : Fin m,
        chartQuotToVec R c g q₁ i • Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] c i) := by
      rw [← chartQuotToVec_symm_apply, LinearEquiv.symm_apply_apply]
    have hq₂_eq : q₂ = ∑ j : Fin m,
        chartQuotToVec R c g q₂ j • Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] c j) := by
      rw [← chartQuotToVec_symm_apply, LinearEquiv.symm_apply_apply]
    rw [hq₁_eq, hq₂_eq, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_mul_smul_comm]
    have hprod : chartQuotToVec R c g q₁ i * chartQuotToVec R c g q₂ j = 0 := by
      have hmem : chartQuotToVec R c g q₁ i * chartQuotToVec R c g q₂ j ∈ J ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (h1 i) (h2 j)
      rwa [hJ, Ideal.mem_bot] at hmem
    rw [hprod, zero_smul]

private noncomputable def liftToQuotIso {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (gP : HilbChartRing R P m c →ₐ[R] A)
    (gB : {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP}) :
    ((A ⊗[R] P) ⧸ (hilbChartHomEquiv R P m c A gP).1.hilbIdeal
        (hilbChartHomEquiv R P m c A gP).2.2) ≃ₐ[R]
      ((A ⊗[R] B) ⧸ (hilbChartHomEquiv R B m (φ ∘ c) A gB.1).1.hilbIdeal
        (hilbChartHomEquiv R B m (φ ∘ c) A gB.1).2.2) := by
  let NP := hilbChartHomEquiv R P m c A gP
  let NB := hilbChartHomEquiv R B m (φ ∘ c) A gB.1
  let IP := NP.1.hilbIdeal NP.2.2
  let IB := NB.1.hilbIdeal NB.2.2
  have hePB (z : A ⊗[R] P) :
      (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i) ⟨NP.1, NP.2.1⟩).1 z =
        (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i) ⟨NB.1, NB.2.1⟩).1
          (Algebra.TensorProduct.map (AlgHom.id R A) φ z) := by
    have h := chartEquiv_hilbChartHomEquiv_comp_hilbChartRingMap R φ c gB.1 z
    simpa only [gB.2, NP, NB] using h
  let α : ((A ⊗[R] P) ⧸ IP) →ₐ[R] ((A ⊗[R] B) ⧸ IB) :=
    Ideal.Quotient.liftₐ IP
      ((Ideal.Quotient.mkₐ R IB).comp (Algebra.TensorProduct.map (AlgHom.id R A) φ))
      fun z hz ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          mem_hilbIdeal, ← ker_chartEquiv_apply _ ⟨NB.1, NB.2.1⟩, LinearMap.mem_ker]
        rw [mem_hilbIdeal, ← ker_chartEquiv_apply _ ⟨NP.1, NP.2.1⟩, LinearMap.mem_ker] at hz
        exact (hePB z).symm.trans hz
  have hqα (q : (A ⊗[R] P) ⧸ IP) :
      chartQuotToVec R (φ ∘ c) gB.1 (α q) = chartQuotToVec R c gP q := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    change chartQuotToVec R (φ ∘ c) gB.1
      (Ideal.Quotient.mk IB (Algebra.TensorProduct.map (AlgHom.id R A) φ z)) = _
    rw [chartQuotToVec_mk, chartQuotToVec_mk, hePB]
  have hbij : Function.Bijective α := by
    have hcomp : (chartQuotToVec R (φ ∘ c) gB.1 : _ → Fin m → A) ∘ α =
        chartQuotToVec R c gP := funext hqα
    exact (Function.Bijective.of_comp_iff' (chartQuotToVec R (φ ∘ c) gB.1).bijective α).1
      (hcomp ▸ (chartQuotToVec R c gP).bijective)
  exact AlgEquiv.ofBijective α hbij

private lemma chartQuotToVec_liftToQuotIso {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (gP : HilbChartRing R P m c →ₐ[R] A)
    (gB : {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP})
    (q : (A ⊗[R] P) ⧸ (hilbChartHomEquiv R P m c A gP).1.hilbIdeal
      (hilbChartHomEquiv R P m c A gP).2.2) :
    chartQuotToVec R (φ ∘ c) gB.1 (liftToQuotIso R φ c gP gB q) = chartQuotToVec R c gP q := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  change chartQuotToVec R (φ ∘ c) gB.1
    (Ideal.Quotient.mk _ (Algebra.TensorProduct.map (AlgHom.id R A) φ z)) = _
  rw [chartQuotToVec_mk, chartQuotToVec_mk]
  have h := chartEquiv_hilbChartHomEquiv_comp_hilbChartRingMap R φ c gB.1 z
  rw [gB.2] at h
  exact h.symm

private noncomputable def liftToQuotAlgHom {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (gP : HilbChartRing R P m c →ₐ[R] A)
    (gB : {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP}) :
    {ψ : B →ₐ[R]
        ((A ⊗[R] P) ⧸ (hilbChartHomEquiv R P m c A gP).1.hilbIdeal
          (hilbChartHomEquiv R P m c A gP).2.2) //
      ψ.comp φ =
        (Ideal.Quotient.mkₐ R ((hilbChartHomEquiv R P m c A gP).1.hilbIdeal
          (hilbChartHomEquiv R P m c A gP).2.2)).comp Algebra.TensorProduct.includeRight} := by
  let eα := liftToQuotIso R φ c gP gB
  refine ⟨eα.symm.toAlgHom.comp ((Ideal.Quotient.mkₐ R _).comp
    Algebra.TensorProduct.includeRight), AlgHom.ext fun p ↦ ?_⟩
  apply eα.injective
  change eα (eα.symm (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] φ p))) =
    eα (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] p))
  rw [AlgEquiv.apply_symm_apply]
  rfl

private lemma chartQuotToVec_liftToQuotAlgHom {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (gP : HilbChartRing R P m c →ₐ[R] A)
    (gB : {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP})
    (b : B) :
    chartQuotToVec R c gP ((liftToQuotAlgHom R φ c gP gB).1 b) =
      (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i)
        ⟨(hilbChartHomEquiv R B m (φ ∘ c) A gB.1).1,
         (hilbChartHomEquiv R B m (φ ∘ c) A gB.1).2.1⟩).1 ((1 : A) ⊗ₜ[R] b) := by
  rw [← chartQuotToVec_liftToQuotIso R φ c gP gB]
  change chartQuotToVec R (φ ∘ c) gB.1
    ((liftToQuotIso R φ c gP gB) ((liftToQuotIso R φ c gP gB).symm
      (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] b)))) = _
  rw [AlgEquiv.apply_symm_apply, chartQuotToVec_mk]

private noncomputable def quotAlgHomToLift {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (gP : HilbChartRing R P m c →ₐ[R] A)
    (ψ : {ψ : B →ₐ[R]
        ((A ⊗[R] P) ⧸ (hilbChartHomEquiv R P m c A gP).1.hilbIdeal
          (hilbChartHomEquiv R P m c A gP).2.2) //
      ψ.comp φ =
        (Ideal.Quotient.mkₐ R ((hilbChartHomEquiv R P m c A gP).1.hilbIdeal
          (hilbChartHomEquiv R P m c A gP).2.2)).comp Algebra.TensorProduct.includeRight}) :
    {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP} := by
  let NP := hilbChartHomEquiv R P m c A gP
  let IP := NP.1.hilbIdeal NP.2.2
  let Q := (A ⊗[R] P) ⧸ IP
  let Ψ : A ⊗[R] B →ₐ[R] Q :=
    Algebra.TensorProduct.lift ((Ideal.Quotient.mkₐ R IP).comp Algebra.TensorProduct.includeLeft)
      ψ.1 fun _ _ ↦ Commute.all _ _
  let ΨA : A ⊗[R] B →ₗ[A] Q :=
    { toFun := Ψ
      map_add' := map_add Ψ
      map_smul' := fun a w ↦ by
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
        | tmul x b =>
          change Ψ ((a * x) ⊗ₜ[R] b) = a • Ψ (x ⊗ₜ[R] b)
          simp only [Ψ, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
            Algebra.TensorProduct.includeLeft_apply, Ideal.Quotient.mkₐ_eq_mk,
            Algebra.smul_def]
          rw [show (a * x) ⊗ₜ[R] (1 : P) = (a ⊗ₜ[R] (1 : P)) * (x ⊗ₜ[R] (1 : P)) by
            simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, mul_assoc]
          rfl }
  let eB : A ⊗[R] B →ₗ[A] Fin m → A := (chartQuotToVec R c gP).toLinearMap ∘ₗ ΨA
  have heB_tmul (a : A) (b : B) : eB (a ⊗ₜ[R] b) = a • chartQuotToVec R c gP (ψ.1 b) := by
    have hsmul : a ⊗ₜ[R] b = a • ((1 : A) ⊗ₜ[R] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    congr 1
    change chartQuotToVec R c gP (Ψ ((1 : A) ⊗ₜ[R] b)) = chartQuotToVec R c gP (ψ.1 b)
    have hΨ : Ψ ((1 : A) ⊗ₜ[R] b) = ψ.1 b := by
      simp only [Ψ, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [show (1 : A) ⊗ₜ[R] (1 : P) = (1 : A ⊗[R] P) from rfl, map_one, one_mul]
    rw [hΨ]
  have hself (i : Fin m) : eB ((1 : A) ⊗ₜ[R] (φ ∘ c) i) = Pi.single i 1 := by
    rw [heB_tmul, one_smul]
    have hψc : ψ.1 (φ (c i)) = Ideal.Quotient.mk IP ((1 : A) ⊗ₜ[R] c i) :=
      AlgHom.congr_fun ψ.2 (c i)
    change chartQuotToVec R c gP (ψ.1 (φ (c i))) = _
    rw [hψc, chartQuotToVec_mk]
    exact chartEquiv_apply_apply_self (fun j ↦ (1 : A) ⊗ₜ[R] c j) ⟨NP.1, NP.2.1⟩ i
  let NB : chart A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i) :=
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i)).symm ⟨eB, hself⟩
  have hNB_ideal : NB.1.hilbIdealLocus = ⊥ :=
    (hilbIdealLocus_eq_bot_iff NB.1).2 ⟨RingHom.ker Ψ.toRingHom, by
      ext w
      rw [Submodule.restrictScalars_mem, RingHom.mem_ker, toSubmodule_chartEquiv_symm_apply,
        LinearMap.mem_ker]
      change Ψ w = 0 ↔ chartQuotToVec R c gP (Ψ w) = 0
      exact (map_eq_zero_iff (chartQuotToVec R c gP) (chartQuotToVec R c gP).injective).symm⟩
  let gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A :=
    (hilbChartHomEquiv R B m (φ ∘ c) A).symm ⟨NB.1, NB.2, hNB_ideal⟩
  refine ⟨gB, (hilbChartHomEquiv R P m c A).injective <| Subtype.ext ?_⟩
  have hch : (⟨(hilbChartHomEquiv R P m c A (gB.comp (hilbChartRingMap R φ c))).1,
      (hilbChartHomEquiv R P m c A (gB.comp (hilbChartRingMap R φ c))).2.1⟩ :
      chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i)) = ⟨NP.1, NP.2.1⟩ := by
    apply (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i)).injective
    refine Subtype.ext <| LinearMap.ext fun z ↦ ?_
    rw [chartEquiv_hilbChartHomEquiv_comp_hilbChartRingMap]
    have hNB_eq : (⟨(hilbChartHomEquiv R B m (φ ∘ c) A gB).1,
        (hilbChartHomEquiv R B m (φ ∘ c) A gB).2.1⟩ :
        chart A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i)) = NB := by
      have hpt := (hilbChartHomEquiv R B m (φ ∘ c) A).apply_symm_apply ⟨NB.1, NB.2, hNB_ideal⟩
      have hval : (hilbChartHomEquiv R B m (φ ∘ c) A gB).1 = NB.1 := congrArg Subtype.val hpt
      exact Subtype.ext hval
    rw [hNB_eq]
    change (chartEquiv A _ ((chartEquiv A _).symm ⟨eB, hself⟩)).1
      (Algebra.TensorProduct.map (AlgHom.id R A) φ z) = _
    rw [Equiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | tmul a p =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, heB_tmul]
      have hψp : ψ.1 (φ p) = Ideal.Quotient.mk IP ((1 : A) ⊗ₜ[R] p) :=
        AlgHom.congr_fun ψ.2 p
      rw [hψp, chartQuotToVec_mk]
      have hsmul : a ⊗ₜ[R] p = a • ((1 : A) ⊗ₜ[R] p) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, map_smul]
  exact congrArg (fun x : chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i) ↦ x.1) hch

private lemma chartEquiv_quotAlgHomToLift {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (gP : HilbChartRing R P m c →ₐ[R] A)
    (ψ : {ψ : B →ₐ[R]
        ((A ⊗[R] P) ⧸ (hilbChartHomEquiv R P m c A gP).1.hilbIdeal
          (hilbChartHomEquiv R P m c A gP).2.2) //
      ψ.comp φ =
        (Ideal.Quotient.mkₐ R ((hilbChartHomEquiv R P m c A gP).1.hilbIdeal
          (hilbChartHomEquiv R P m c A gP).2.2)).comp Algebra.TensorProduct.includeRight})
    (a : A) (b : B) :
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i)
      ⟨(hilbChartHomEquiv R B m (φ ∘ c) A (quotAlgHomToLift R φ c gP ψ).1).1,
       (hilbChartHomEquiv R B m (φ ∘ c) A (quotAlgHomToLift R φ c gP ψ).1).2.1⟩).1
      (a ⊗ₜ[R] b) = a • chartQuotToVec R c gP (ψ.1 b) := by
  dsimp only [quotAlgHomToLift]
  simp only [Equiv.apply_symm_apply, Subtype.coe_eta]
  have hsmul : a ⊗ₜ[R] b = a • ((1 : A) ⊗ₜ[R] b) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsmul, map_smul]
  congr 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [show (1 : A) ⊗ₜ[R] (1 : P) = (1 : A ⊗[R] P) from rfl, map_one, one_mul]

private noncomputable def hilbChartRingMapLiftEquiv {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A : Type u} [CommRing A] [Algebra R A] (gP : HilbChartRing R P m c →ₐ[R] A) :
    {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP} ≃
      {ψ : B →ₐ[R]
          ((A ⊗[R] P) ⧸ (hilbChartHomEquiv R P m c A gP).1.hilbIdeal
            (hilbChartHomEquiv R P m c A gP).2.2) //
        ψ.comp φ =
          (Ideal.Quotient.mkₐ R ((hilbChartHomEquiv R P m c A gP).1.hilbIdeal
            (hilbChartHomEquiv R P m c A gP).2.2)).comp Algebra.TensorProduct.includeRight} where
  toFun := liftToQuotAlgHom R φ c gP
  invFun := quotAlgHomToLift R φ c gP
  left_inv gB := by
    refine Subtype.ext <| (hilbChartHomEquiv R B m (φ ∘ c) A).injective <| Subtype.ext ?_
    have hch : (⟨(hilbChartHomEquiv R B m (φ ∘ c) A
        (quotAlgHomToLift R φ c gP (liftToQuotAlgHom R φ c gP gB)).1).1,
        (hilbChartHomEquiv R B m (φ ∘ c) A
        (quotAlgHomToLift R φ c gP (liftToQuotAlgHom R φ c gP gB)).1).2.1⟩ :
        chart A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i)) =
        ⟨(hilbChartHomEquiv R B m (φ ∘ c) A gB.1).1,
         (hilbChartHomEquiv R B m (φ ∘ c) A gB.1).2.1⟩ := by
      apply (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i)).injective
      refine Subtype.ext <| LinearMap.ext fun w ↦ ?_
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | tmul a b =>
        rw [chartEquiv_quotAlgHomToLift, chartQuotToVec_liftToQuotAlgHom]
        have hsmul : a ⊗ₜ[R] b = a • ((1 : A) ⊗ₜ[R] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsmul, map_smul]
    exact congrArg (fun x : chart A (fun i ↦ (1 : A) ⊗ₜ[R] (φ ∘ c) i) ↦ x.1) hch
  right_inv ψ := by
    refine Subtype.ext <| AlgHom.ext fun b ↦ (chartQuotToVec R c gP).injective ?_
    rw [chartQuotToVec_liftToQuotAlgHom, chartEquiv_quotAlgHomToLift, one_smul]

private lemma hilbChartRingMapLiftEquiv_comp {m : ℕ} (φ : P →ₐ[R] B) (c : Fin m → P)
    {A A' : Type u} [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    (π : A →ₐ[R] A') (gP : HilbChartRing R P m c →ₐ[R] A)
    (gB : {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP}) :
    (hilbChartRingMapLiftEquiv R φ c (π.comp gP)
      ⟨π.comp gB.1, by rw [AlgHom.comp_assoc, gB.2]⟩).1 =
      (chartQuotMap R c π gP).comp (hilbChartRingMapLiftEquiv R φ c gP gB).1 := by
  refine AlgHom.ext fun b ↦ (chartQuotToVec R c (π.comp gP)).injective ?_
  funext j
  have hcomp : (π.comp gB.1).comp (hilbChartRingMap R φ c) = π.comp gP := by
    rw [AlgHom.comp_assoc, gB.2]
  change chartQuotToVec R c (π.comp gP)
      ((liftToQuotAlgHom R φ c (π.comp gP) ⟨π.comp gB.1, hcomp⟩).1 b) j =
    chartQuotToVec R c (π.comp gP)
      (chartQuotMap R c π gP ((liftToQuotAlgHom R φ c gP gB).1 b)) j
  rw [chartQuotToVec_liftToQuotAlgHom, chartQuotToVec_chartQuotMap,
    chartQuotToVec_liftToQuotAlgHom, chart_hilbChartHomEquiv_eq, chart_hilbChartHomEquiv_eq,
    chartEquiv_chartHomEquiv_apply_tmul, chartEquiv_chartHomEquiv_apply_tmul]
  rfl

/-- **Unconditional formal étaleness of `hilbChartRingMap`.** If `φ : P →ₐ[R] B` is formally étale,
then `hilbChartRingMap R φ c : HilbChartRing R P m c →ₐ[R] HilbChartRing R B m (φ ∘ c)` is formally
étale. -/
theorem formallyEtale_hilbChartRingMap {m : ℕ} (φ : P →ₐ[R] B)
    (hφ : @Algebra.FormallyEtale P B _ _ φ.toRingHom.toAlgebra) (c : Fin m → P) :
    @Algebra.FormallyEtale (HilbChartRing R P m c) (HilbChartRing R B m (φ ∘ c))
      _ _ (hilbChartRingMap R φ c).toRingHom.toAlgebra := by
  let : Algebra (HilbChartRing R P m c) (HilbChartRing R B m (φ ∘ c)) :=
    (hilbChartRingMap R φ c).toRingHom.toAlgebra
  let : Algebra P B := φ.toRingHom.toAlgebra
  have : Algebra.FormallyEtale P B := hφ
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro A _ _ J hJ
  let : Algebra R A := Algebra.compHom A (algebraMap R (HilbChartRing R P m c))
  have : IsScalarTower R (HilbChartRing R P m c) A :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let gP : HilbChartRing R P m c →ₐ[R] A := IsScalarTower.toAlgHom R (HilbChartRing R P m c) A
  let π : A →ₐ[R] A ⧸ J := Ideal.Quotient.mkₐ R J
  let eDom : (HilbChartRing R B m (φ ∘ c) →ₐ[HilbChartRing R P m c] A) ≃
      {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A // gB.comp (hilbChartRingMap R φ c) = gP} :=
    { toFun := fun f ↦ ⟨f.restrictScalars R, AlgHom.ext fun x ↦ f.commutes x⟩
      invFun := fun gB ↦
        { __ := gB.1.toRingHom
          commutes' := fun x ↦ AlgHom.congr_fun gB.2 x }
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl) }
  let eCod : (HilbChartRing R B m (φ ∘ c) →ₐ[HilbChartRing R P m c] A ⧸ J) ≃
      {gB : HilbChartRing R B m (φ ∘ c) →ₐ[R] A ⧸ J //
        gB.comp (hilbChartRingMap R φ c) = π.comp gP} :=
    { toFun := fun f ↦ ⟨f.restrictScalars R, AlgHom.ext fun x ↦ f.commutes x⟩
      invFun := fun gB ↦
        { __ := gB.1.toRingHom
          commutes' := fun x ↦ AlgHom.congr_fun gB.2 x }
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl) }
  let NP := hilbChartHomEquiv R P m c A gP
  let NP' := hilbChartHomEquiv R P m c (A ⧸ J) (π.comp gP)
  let Q := (A ⊗[R] P) ⧸ NP.1.hilbIdeal NP.2.2
  let Q' := ((A ⧸ J) ⊗[R] P) ⧸ NP'.1.hilbIdeal NP'.2.2
  let ιP : P →ₐ[R] Q := (Ideal.Quotient.mkₐ R _).comp Algebra.TensorProduct.includeRight
  let ιP' : P →ₐ[R] Q' := (Ideal.Quotient.mkₐ R _).comp Algebra.TensorProduct.includeRight
  let : Algebra P Q := ιP.toRingHom.toAlgebra
  let : Algebra P Q' := ιP'.toRingHom.toAlgebra
  let πQ : Q →ₐ[R] Q' := chartQuotMap R c π gP
  have hπQ_surj : Function.Surjective πQ := (chartQuotMap_surjective_and_ker_sq R c gP J hJ).1
  have hπQ_sq : (RingHom.ker πQ.toRingHom) ^ 2 = ⊥ :=
    (chartQuotMap_surjective_and_ker_sq R c gP J hJ).2
  let πQP : Q →ₐ[P] Q' :=
    { __ := πQ.toRingHom
      commutes' := fun _ ↦ rfl }
  let KQ : Ideal Q := RingHom.ker πQP
  have hKQ_sq : KQ ^ 2 = ⊥ := hπQ_sq
  let eQuot : (Q ⧸ KQ) ≃ₐ[P] Q' := Ideal.quotientKerAlgEquivOfSurjective (f := πQP) hπQ_surj
  let eAlgQ : {ψ : B →ₐ[R] Q // ψ.comp φ = ιP} ≃ (B →ₐ[P] Q) :=
    { toFun := fun ψ ↦
        { __ := ψ.1.toRingHom
          commutes' := fun p ↦ AlgHom.congr_fun ψ.2 p }
      invFun := fun ψ ↦
        ⟨{ __ := ψ.toRingHom
           commutes' := fun r ↦ by
             have h1 : algebraMap R B r = φ (algebraMap R P r) := (φ.commutes r).symm
             rw [h1]
             exact (ψ.commutes (algebraMap R P r)).trans (ιP.commutes r) },
         AlgHom.ext fun p ↦ ψ.commutes p⟩
      left_inv := fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  let eAlgQ' : {ψ : B →ₐ[R] Q' // ψ.comp φ = ιP'} ≃ (B →ₐ[P] Q') :=
    { toFun := fun ψ ↦
        { __ := ψ.1.toRingHom
          commutes' := fun p ↦ AlgHom.congr_fun ψ.2 p }
      invFun := fun ψ ↦
        ⟨{ __ := ψ.toRingHom
           commutes' := fun r ↦ by
             have h1 : algebraMap R B r = φ (algebraMap R P r) := (φ.commutes r).symm
             rw [h1]
             exact (ψ.commutes (algebraMap R P r)).trans (ιP'.commutes r) },
         AlgHom.ext fun p ↦ ψ.commutes p⟩
      left_inv := fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  let eL := eDom.trans ((hilbChartRingMapLiftEquiv R φ c gP).trans eAlgQ)
  let eR := eCod.trans ((hilbChartRingMapLiftEquiv R φ c (π.comp gP)).trans eAlgQ')
  have hbij : Function.Bijective ((Ideal.Quotient.mkₐ P KQ).comp :
      (B →ₐ[P] Q) → (B →ₐ[P] Q ⧸ KQ)) :=
    Algebra.FormallyEtale.comp_bijective P B KQ hKQ_sq
  have hbij' : Function.Bijective (πQP.comp : (B →ₐ[P] Q) → (B →ₐ[P] Q')) := by
    have hcomp : (πQP.comp : (B →ₐ[P] Q) → (B →ₐ[P] Q')) =
        (eQuot.toAlgHom.comp : (B →ₐ[P] Q ⧸ KQ) → (B →ₐ[P] Q')) ∘
          ((Ideal.Quotient.mkₐ P KQ).comp : (B →ₐ[P] Q) → (B →ₐ[P] Q ⧸ KQ)) := by
      funext f
      ext b
      rfl
    rw [hcomp]
    refine Function.Bijective.comp ?_ hbij
    exact ⟨fun f₁ f₂ h ↦ AlgHom.ext fun b ↦ eQuot.injective (AlgHom.congr_fun h b),
      fun f ↦ ⟨eQuot.symm.toAlgHom.comp f, AlgHom.ext fun b ↦ eQuot.apply_symm_apply (f b)⟩⟩
  have hcomm : (eR : _ → (B →ₐ[P] Q')) ∘
      ((Ideal.Quotient.mkₐ (HilbChartRing R P m c) J).comp :
        (HilbChartRing R B m (φ ∘ c) →ₐ[HilbChartRing R P m c] A) → _) =
      (πQP.comp : (B →ₐ[P] Q) → (B →ₐ[P] Q')) ∘ eL := by
    funext f
    ext b
    exact AlgHom.congr_fun (hilbChartRingMapLiftEquiv_comp R φ c π gP (eDom f)) b
  exact (Function.Bijective.of_comp_iff' eR.bijective _).1
    (hcomm.symm ▸ hbij'.comp eL.bijective)

/-- **Unconditional étaleness of `hilbChartRingMap`.** Over a Noetherian ring `R`, if `P` is of
finite type over `R` and `φ : P →ₐ[R] B` is étale, then `hilbChartRingMap R φ c` is étale. -/
theorem etale_hilbChartRingMap [IsNoetherianRing R] [Algebra.FiniteType R P] {m : ℕ}
    (φ : P →ₐ[R] B) (hφ : φ.toRingHom.Etale) (c : Fin m → P) :
    (hilbChartRingMap R φ c).toRingHom.Etale := by
  let : Algebra P B := φ.toRingHom.toAlgebra
  have : Algebra.Etale P B := hφ
  have : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : Algebra.FiniteType R B :=
    Algebra.FiniteType.trans (R := R) (S := P) (A := B) inferInstance inferInstance
  let : Algebra (HilbChartRing R P m c) (HilbChartRing R B m (φ ∘ c)) :=
    (hilbChartRingMap R φ c).toRingHom.toAlgebra
  have : IsScalarTower R (HilbChartRing R P m c) (HilbChartRing R B m (φ ∘ c)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((hilbChartRingMap R φ c).commutes r).symm
  have : Algebra.FormallyEtale (HilbChartRing R P m c) (HilbChartRing R B m (φ ∘ c)) :=
    formallyEtale_hilbChartRingMap R φ inferInstance c
  have : IsNoetherianRing (HilbChartRing R P m c) := Algebra.FiniteType.isNoetherianRing R _
  have : Algebra.FiniteType (HilbChartRing R P m c) (HilbChartRing R B m (φ ∘ c)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : Algebra.FinitePresentation (HilbChartRing R P m c) (HilbChartRing R B m (φ ∘ c)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact ⟨inferInstance, inferInstance⟩

end EtaleChartMap

end TauCeti.AlgebraicGeometry
