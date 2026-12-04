/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.ReducibilityIdeal

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Augmentation Cotangent Modules, Wiles–Lenstra Congruence Bounds, and Divisible Duality

This module develops commutative-algebraic cotangent and Pontryagin-duality tools for Hida
congruence ideals over discrete valuation rings on top of
`PaperLib.NumberTheory.Automorphic.ReducibilityIdeal` under standard Lean axioms:

1. **Augmentation Cotangent Module and Universal Derivation Lift**:
   For an $R$-algebra augmentation $\lambda : T \to_R R$ with kernel $\mathfrak{p}_\lambda$, we
   define the augmentation cotangent $R$-module `Automorphic.augmentationCotangent`
   ($\mathfrak{p}_\lambda / \mathfrak{p}_\lambda^2$) and the canonical $\lambda$-derivation lift
   `Automorphic.augmentationCotangentLift` extending $R$-linear functionals on
   $\mathfrak{p}_\lambda / \mathfrak{p}_\lambda^2$ to $T$.
2. **Reduced Annihilator Criterion and Wiles–Lenstra Cotangent Congruence Bound**:
   We prove `Automorphic.hidaCongruenceIdeal_eq_bot_iff_annihilator_eq_bot` on reduced algebras and
   establish `Automorphic.wiles_lenstra_congruence_length_le_cotangent` (Wiles 1995, Appendix,
   Proposition 2; Lenstra 1995) bounding the length of $\mathcal{O} / \eta_\lambda(T)$ by the length
   of $\mathfrak{p}_\lambda / \mathfrak{p}_\lambda^2$ via Smith normal form, Nakayama's determinant
   lemma, and adjugate annihilation.
3. **Divisible Torsion Exhaustion and Pontryagin-Dual Length Bound**:
   Over any discrete valuation ring $\mathcal{O}$, we prove uniformizer-power torsion exhaustion on
   `Automorphic.DvrDivMod` (`Automorphic.exists_pow_smul_eq_zero_dvrDivMod`) and establish
   `Automorphic.length_le_hom_dvrDivMod` bounding the length of any finitely generated
   $\mathcal{O}$-module above by the length of its divisible dual into $\mathrm{Frac}(\mathcal{O}) /
   \mathcal{O}$.

## Main declarations

* `Automorphic.augmentationCotangent`, `Automorphic.augmentationCotangentLift`,
  `Automorphic.augmentationCotangentLift_algebraMap`,
  `Automorphic.augmentationCotangentLift_mem_ker_sq`,
  `Automorphic.augmentationCotangentLift_mul`,
  `Automorphic.augmentationCotangentLift_eq_zero_iff`.
* `Automorphic.inf_annihilator_eq_bot_of_isReduced`,
  `Automorphic.hidaCongruenceIdeal_eq_bot_iff_annihilator_eq_bot`,
  `Automorphic.wiles_lenstra_congruence_length_le_cotangent`.
* `Automorphic.exists_pow_smul_eq_zero_dvrDivMod`,
  `Automorphic.length_le_hom_dvrDivMod`.
* `Automorphic.leftMulDiv`, `Automorphic.rightMulDiv`,
  `Automorphic.trace_leftMulDiv_sub_rightMulDiv`,
  `Automorphic.map_augmentationCotangentLift_mul`,
  `Automorphic.det_of_lowerTriangular_fin`,
  `Automorphic.inv_lowerTriangular_of_lowerTriangular`,
  `Automorphic.lowerTriangular_of_intertwine`.
-/

public section

open scoped BigOperators
open IsDiscreteValuationRing

namespace PaperLib.Automorphic

/-! ### 1. Augmentation Cotangent Module and Universal Derivation Lift -/

section AugmentationCotangent

/-- **Augmentation Cotangent $R$-Module** $\mathfrak{p}_\lambda / \mathfrak{p}_\lambda^2$ attached
to an $R$-algebra augmentation $\lambda : T \to_R R$ with kernel
$\mathfrak{p}_\lambda = \ker \lambda$. -/
abbrev augmentationCotangent (R T : Type*) [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) : Type _ :=
  (RingHom.ker lam.toRingHom).restrictScalars R ⧸
    (((RingHom.ker lam.toRingHom) ^ 2).restrictScalars R).comap
      ((RingHom.ker lam.toRingHom).restrictScalars R).subtype

/-- Definitional unfolding of `Automorphic.augmentationCotangent`. -/
theorem augmentationCotangent_def (R T : Type*) [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) :
    augmentationCotangent R T lam =
      ((RingHom.ker lam.toRingHom).restrictScalars R ⧸
        (((RingHom.ker lam.toRingHom) ^ 2).restrictScalars R).comap
          ((RingHom.ker lam.toRingHom).restrictScalars R).subtype) := by
  rfl

private lemma sub_algebraMap_lam_mem_ker {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) (x : T) :
    x - algebraMap R T (lam x) ∈ RingHom.ker lam.toRingHom := by
  change lam (x - algebraMap R T (lam x)) = 0
  rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

private def augmentationKerProj {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) : T →ₗ[R] (RingHom.ker lam.toRingHom).restrictScalars R where
  toFun x := ⟨x - algebraMap R T (lam x), sub_algebraMap_lam_mem_ker lam x⟩
  map_add' x y := by
    ext
    simp only [Submodule.coe_add, map_add]
    ring
  map_smul' r x := by
    ext
    simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def, map_mul, lam.commutes,
      Algebra.algebraMap_self]
    ring

/-- **Canonical $\lambda$-Derivation Lift**:
Extends an $R$-linear functional `f : augmentationCotangent R T lam →ₗ[R] M` to `T →ₗ[R] M` via
`x ↦ f ((x - algebraMap R T (lam x)) mod (ker lam)²)`. -/
noncomputable def augmentationCotangentLift {R T M : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup M] [Module R M] (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] M) : T →ₗ[R] M :=
  f.comp ((Submodule.mkQ _).comp (augmentationKerProj lam))

/-- Definitional unfolding of `Automorphic.augmentationCotangentLift`. -/
theorem augmentationCotangentLift_def {R T M : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] M) (x : T) :
    augmentationCotangentLift lam f x =
      f (Submodule.Quotient.mk ⟨x - algebraMap R T (lam x), by
        change lam (x - algebraMap R T (lam x)) = 0
        rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩) := by
  rfl

/-- `augmentationCotangentLift` vanishes on scalars from `R`. -/
@[simp]
theorem augmentationCotangentLift_algebraMap {R T M : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup M] [Module R M] (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] M) (r : R) :
    augmentationCotangentLift lam f (algebraMap R T r) = 0 := by
  have h0 : (⟨algebraMap R T r - algebraMap R T (lam (algebraMap R T r)),
      sub_algebraMap_lam_mem_ker lam (algebraMap R T r)⟩ :
        (RingHom.ker lam.toRingHom).restrictScalars R) = 0 := by
    ext
    simp [lam.commutes]
  rw [augmentationCotangentLift_def, h0, Submodule.Quotient.mk_zero, map_zero]

/-- `augmentationCotangentLift` vanishes on `(RingHom.ker lam.toRingHom) ^ 2`. -/
theorem augmentationCotangentLift_mem_ker_sq {R T M : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup M] [Module R M] (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] M) {q : T}
    (hq : q ∈ RingHom.ker lam.toRingHom ^ 2) :
    augmentationCotangentLift lam f q = 0 := by
  have hker : q ∈ RingHom.ker lam.toRingHom := Ideal.pow_le_self (by omega) hq
  have hlam : lam q = 0 := hker
  have hmk : (Submodule.Quotient.mk ⟨q - algebraMap R T (lam q),
      sub_algebraMap_lam_mem_ker lam q⟩ : augmentationCotangent R T lam) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    change q - algebraMap R T (lam q) ∈ RingHom.ker lam.toRingHom ^ 2
    simpa [hlam] using hq
  rw [augmentationCotangentLift_def, hmk, map_zero]

/-- **Leibniz $\lambda$-Derivation Law**:
For all `x, y : T`, `D_f (x * y) = lam x • D_f y + lam y • D_f x`. -/
theorem augmentationCotangentLift_mul {R T M : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] M) (x y : T) :
    augmentationCotangentLift lam f (x * y) =
      lam x • augmentationCotangentLift lam f y + lam y • augmentationCotangentLift lam f x := by
  set p : T := x - algebraMap R T (lam x)
  set q : T := y - algebraMap R T (lam y)
  have hp : p ∈ RingHom.ker lam.toRingHom := sub_algebraMap_lam_mem_ker lam x
  have hq : q ∈ RingHom.ker lam.toRingHom := sub_algebraMap_lam_mem_ker lam y
  have hpq : p * q ∈ RingHom.ker lam.toRingHom ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul hp hq
  have hdecomp : x * y =
      algebraMap R T (lam x * lam y) + lam x • q + lam y • p + p * q := by
    simp only [p, q, Algebra.smul_def, map_mul]
    ring
  have hDp : augmentationCotangentLift lam f p = augmentationCotangentLift lam f x := by
    simp [p, map_sub]
  have hDq : augmentationCotangentLift lam f q = augmentationCotangentLift lam f y := by
    simp [q, map_sub]
  rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul,
    augmentationCotangentLift_algebraMap, augmentationCotangentLift_mem_ker_sq lam f hpq,
    hDp, hDq, zero_add, add_zero]

/-- `augmentationCotangentLift lam f` vanishes identically on `T` if and only if `f = 0`. -/
@[simp]
theorem augmentationCotangentLift_eq_zero_iff {R T M : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup M] [Module R M] (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] M) :
    augmentationCotangentLift lam f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine LinearMap.ext fun z ↦ ?_
    refine Submodule.Quotient.induction_on _ z fun p ↦ ?_
    have hp : lam p.1 = 0 := p.2
    have heq : (⟨p.1 - algebraMap R T (lam p.1), sub_algebraMap_lam_mem_ker lam p.1⟩ :
        (RingHom.ker lam.toRingHom).restrictScalars R) = p := by
      ext
      simp [hp]
    have hx := LinearMap.congr_fun h p.1
    rw [augmentationCotangentLift_def, heq, LinearMap.zero_apply] at hx
    simpa only [LinearMap.zero_apply] using hx
  · subst h
    refine LinearMap.ext fun x ↦ ?_
    rw [augmentationCotangentLift_def, LinearMap.zero_apply, LinearMap.zero_apply]

end AugmentationCotangent

/-! ### 2. Reduced Annihilator Criterion and Wiles–Lenstra Cotangent Congruence Bound -/

section WilesLenstraCotangent

/-- In a reduced commutative ring `T`, every ideal intersects its annihilator trivially. -/
theorem inf_annihilator_eq_bot_of_isReduced {T : Type*} [CommRing T] [IsReduced T]
    (I : Ideal T) :
    I ⊓ I.annihilator = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hxI, hxAnn⟩
  have hsq : x ^ 2 = 0 := by
    rw [sq]
    exact Submodule.mem_annihilator.mp hxAnn x hxI
  exact eq_zero_of_pow_eq_zero hsq

/-- Over a reduced `R`-algebra `T`, Hida's congruence ideal `hidaCongruenceIdeal R T lam` vanishes
if and only if `(RingHom.ker lam.toRingHom).annihilator = ⊥`. -/
theorem hidaCongruenceIdeal_eq_bot_iff_annihilator_eq_bot {R T : Type*} [CommRing R] [CommRing T]
    [IsReduced T] [Algebra R T] (lam : T →ₐ[R] R) :
    hidaCongruenceIdeal R T lam = ⊥ ↔ (RingHom.ker lam.toRingHom).annihilator = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hidaCongruenceIdeal_def, h, Ideal.map_bot]⟩
  rw [Submodule.eq_bot_iff]
  intro t ht
  have hmem : lam t ∈ hidaCongruenceIdeal R T lam :=
    (mem_hidaCongruenceIdeal_iff lam).mpr ⟨t, Submodule.mem_annihilator.mp ht, rfl⟩
  rw [h, Ideal.mem_bot] at hmem
  have hker : t ∈ RingHom.ker lam.toRingHom := hmem
  have hinf : t ∈ RingHom.ker lam.toRingHom ⊓ (RingHom.ker lam.toRingHom).annihilator :=
    ⟨hker, ht⟩
  rwa [inf_annihilator_eq_bot_of_isReduced, Submodule.mem_bot] at hinf

private def piSpanLinearMap (O : Type*) {M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    {k : ℕ} (g : Fin k → M) : (Fin k → O) →ₗ[O] M where
  toFun v := ∑ i : Fin k, v i • g i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum, mul_smul]

private lemma piSpanLinearMap_surjective {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    {k : ℕ} {g : Fin k → M} (hg : Submodule.span O (Set.range g) = ⊤) :
    Function.Surjective (piSpanLinearMap O g) := by
  intro m
  have hm : m ∈ Submodule.span O (Set.range g) := by
    rw [hg]
    trivial
  exact Submodule.mem_span_range_iff_exists_fun O |>.mp hm

private lemma surj_coord_of_not_surjective_snf {O : Type*} [CommRing O] {k : ℕ}
    (K : Submodule O (Fin k → O)) {n : ℕ} (snf : Module.Basis.SmithNormalForm K (Fin k) n)
    {i₀ : Fin k} (hi₀ : i₀ ∉ Set.range snf.f) :
    ∃ q : ((Fin k → O) ⧸ K) →ₗ[O] O, Function.Surjective q := by
  refine ⟨K.liftQ (snf.bM.coord i₀) (snf.le_ker_coord_of_notMem_range hi₀), fun r ↦ ?_⟩
  refine ⟨Submodule.Quotient.mk (r • snf.bM i₀), ?_⟩
  simp [Module.Basis.coord_apply]

private lemma finrank_eq_of_length_quot_ne_top {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {k : ℕ} (K : Submodule O (Fin k → O))
    (hlen : Module.length O ((Fin k → O) ⧸ K) ≠ ⊤) :
    Module.finrank O K = Module.finrank O (Fin k → O) := by
  classical
  obtain ⟨n, snf⟩ := K.smithNormalForm (Pi.basisFun O (Fin k))
  have hsurj_f : Function.Surjective snf.f := by
    by_contra hns
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, i₀ ∉ Set.range snf.f := by
      by_contra! hall
      exact hns fun i ↦ hall i
    obtain ⟨q, hq⟩ := surj_coord_of_not_surjective_snf K snf hi₀
    have htop : ⊤ ≤ Module.length O ((Fin k → O) ⧸ K) := by
      rw [← dvr_length_self_eq_top (O := O)]
      exact Module.length_le_of_surjective q hq
    exact hlen (top_le_iff.mp htop)
  have hcard : n = k := by
    have hbij : Function.Bijective snf.f := ⟨snf.f.injective, hsurj_f⟩
    simpa using Fintype.card_of_bijective hbij
  rw [Module.finrank_eq_card_basis snf.bN, Module.finrank_eq_card_basis snf.bM]
  simpa using hcard

private lemma mem_span_range_mul_ideal {T : Type*} [CommRing T] {k : ℕ} (x : Fin k → T)
    (P : Ideal T) {w : T} (hw : w ∈ Ideal.span (Set.range x) * P) :
    ∃ p : Fin k → T, (∀ j, p j ∈ P) ∧ w = ∑ j : Fin k, p j * x j := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro u hu z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun T |>.mp hu
    refine ⟨fun j ↦ a j * z, fun j ↦ P.mul_mem_left (a j) hz, ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  · rintro w₁ w₂ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
    refine ⟨fun j ↦ p₁ j + p₂ j, fun j ↦ P.add_mem (hp₁ j) (hp₂ j), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (add_mul (p₁ j) (p₂ j) (x j)).symm

/-- **Wiles–Lenstra Cotangent Congruence Bound**
(A. Wiles, *Ann. of Math.* 141 (1995), Appendix, Proposition 2; H. W. Lenstra, *Invent. Math.* 121
(1995), 1–12):
For any discrete valuation ring `O`, reduced finite free `O`-algebra `T`, and `O`-algebra
augmentation `lam : T →ₐ[O] O`, the `O`-module length of `O ⧸ hidaCongruenceIdeal O T lam` is
bounded above by the `O`-module length of `augmentationCotangent O T lam`. -/
theorem wiles_lenstra_congruence_length_le_cotangent (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (T : Type*) [CommRing T] [IsReduced T] [Algebra O T]
    [Module.Free O T] [Module.Finite O T] (lam : T →ₐ[O] O) :
    Module.length O (O ⧸ hidaCongruenceIdeal O T lam) ≤
      Module.length O (augmentationCotangent O T lam) := by
  classical
  by_cases hlen : Module.length O (augmentationCotangent O T lam) = ⊤
  · rw [hlen]
    exact le_top
  set P : Ideal T := RingHom.ker lam.toRingHom
  let bT : Module.Basis (Fin (Module.finrank O T)) O T := Module.finBasis O T
  have hNoeth : IsNoetherian O T := isNoetherian_of_linearEquiv bT.repr.symm
  have hPFG_O : (P.restrictScalars O).FG := hNoeth.noetherian (P.restrictScalars O)
  have hPFG_T : P.FG := by
    obtain ⟨s, hs⟩ := hPFG_O
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro y hy
      have hy' : y ∈ Submodule.span O (s : Set T) := Submodule.subset_span hy
      rw [hs] at hy'
      exact hy'
    · intro y hy
      have hy' : y ∈ Submodule.span O (s : Set T) := by
        rw [hs]
        exact hy
      have hle_span : Submodule.span O (s : Set T) ≤ (Ideal.span (s : Set T)).restrictScalars O :=
        Submodule.span_le.mpr Ideal.subset_span
      exact hle_span hy'
  have _ : Module.Finite O (P.restrictScalars O) := Module.Finite.iff_fg.mpr hPFG_O
  have _ : Module.Finite O (augmentationCotangent O T lam) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  obtain ⟨k, gCot, hgCot⟩ := Module.Finite.exists_fin (R := O) (M := augmentationCotangent O T lam)
  let π : (Fin k → O) →ₗ[O] augmentationCotangent O T lam := piSpanLinearMap O gCot
  have hπ : Function.Surjective π := piSpanLinearMap_surjective hgCot
  set K : Submodule O (Fin k → O) := LinearMap.ker π
  let eQuot : ((Fin k → O) ⧸ K) ≃ₗ[O] augmentationCotangent O T lam :=
    LinearMap.quotKerEquivOfSurjective π hπ
  have hlenK : Module.length O ((Fin k → O) ⧸ K) ≠ ⊤ := by
    rwa [eQuot.length_eq]
  have hr : Module.finrank O K = Module.finrank O (Fin k → O) :=
    finrank_eq_of_length_quot_ne_top K hlenK
  let bK := Pi.basisFun O (Fin k)
  set c : Fin k → O := Submodule.smithNormalFormCoeffs bK hr
  let ePi : augmentationCotangent O T lam ≃ₗ[O] ∀ i : Fin k, O ⧸ Ideal.span {c i} :=
    eQuot.symm.trans (Submodule.quotientEquivPiSpan K bK hr)
  have hlen_eq : Module.length O (augmentationCotangent O T lam) = ∑ i : Fin k, addVal O (c i) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ Ring.ord_eq_addVal (c i)
  have hc_ne_zero : ∀ i : Fin k, c i ≠ 0 := by
    intro i hci
    apply hlen
    rw [hlen_eq, eq_top_iff]
    calc ⊤ = addVal O (c i) := by rw [hci, addVal_zero]
      _ ≤ ∑ j : Fin k, addVal O (c j) :=
          Finset.single_le_sum (f := fun j ↦ addVal O (c j)) (fun _ _ ↦ zero_le)
            (Finset.mem_univ i)
  have hex_x : ∀ i : Fin k, ∃ p : P.restrictScalars O,
      (Submodule.Quotient.mk p : augmentationCotangent O T lam) =
        ePi.symm (Pi.single i (Submodule.Quotient.mk 1)) :=
    fun i ↦ Submodule.Quotient.mk_surjective _ _
  choose pSub hpSub using hex_x
  let x : Fin k → T := fun i ↦ (pSub i).1
  have hcx_mem : ∀ i : Fin k, algebraMap O T (c i) * x i ∈ P ^ 2 := by
    intro i
    have hsmul : c i • (Submodule.Quotient.mk (pSub i) : augmentationCotangent O T lam) = 0 := by
      rw [hpSub i, ← map_smul]
      have h0 : c i • (Pi.single i (Submodule.Quotient.mk (1 : O)) :
          ∀ j : Fin k, O ⧸ Ideal.span {c j}) = 0 := by
        ext j
        by_cases hij : j = i
        · subst hij
          simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, ← Submodule.Quotient.mk_smul,
            smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
          exact dvd_rfl
        · simp [hij]
      rw [h0, map_zero]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsmul
    change c i • x i ∈ P ^ 2 at hsmul
    rwa [Algebra.smul_def] at hsmul
  set N_sub : Ideal T := Ideal.span (Set.range x)
  have hP_le : P ≤ N_sub ⊔ (P ^ 2) := by
    intro y hy
    let v : ∀ i : Fin k, O ⧸ Ideal.span {c i} := ePi (Submodule.Quotient.mk ⟨y, hy⟩)
    choose r hr_mk using fun i : Fin k ↦ Submodule.Quotient.mk_surjective _ (v i)
    have hv_eq : v = ∑ i : Fin k, r i • (Pi.single i (Submodule.Quotient.mk (1 : O)) :
        ∀ j : Fin k, O ⧸ Ideal.span {c j}) := by
      ext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · rw [Pi.smul_apply, Pi.single_eq_same, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          hr_mk j]
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    let pLin : P.restrictScalars O := ∑ i : Fin k, r i • pSub i
    have hpLin_val : pLin.1 = ∑ i : Fin k, algebraMap O T (r i) * x i := by
      simp [pLin, x, Algebra.smul_def]
    have hmk_eq : (Submodule.Quotient.mk ⟨y, hy⟩ : augmentationCotangent O T lam) =
        Submodule.Quotient.mk pLin := by
      apply ePi.injective
      rw [show ePi (Submodule.Quotient.mk ⟨y, hy⟩) = v from rfl, hv_eq]
      have hsum_q : (Submodule.Quotient.mk pLin : augmentationCotangent O T lam) =
          ∑ i : Fin k, r i • Submodule.Quotient.mk (pSub i) := by
        change Submodule.mkQ _ (∑ i : Fin k, r i • pSub i) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hsum_q, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hpSub i, ePi.apply_symm_apply]
    have hdiff : y - ∑ i : Fin k, algebraMap O T (r i) * x i ∈ P ^ 2 := by
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at hmk_eq
      change y - pLin.1 ∈ P ^ 2 at hmk_eq
      rwa [hpLin_val] at hmk_eq
    have hmemN : ∑ i : Fin k, algebraMap O T (r i) * x i ∈ N_sub :=
      N_sub.sum_mem fun i _ ↦ N_sub.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
    have hy_split : y = (∑ i : Fin k, algebraMap O T (r i) * x i) +
        (y - ∑ i : Fin k, algebraMap O T (r i) * x i) := by ring
    rw [hy_split]
    exact Submodule.add_mem_sup hmemN hdiff
  set Q_mod : Submodule T (T ⧸ N_sub) := Submodule.map (Submodule.mkQ N_sub) P
  have hQ_fg : Q_mod.FG := Submodule.FG.map (Submodule.mkQ N_sub) hPFG_T
  have hQ_le : Q_mod ≤ P • Q_mod := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hP_le hy)
    have hu0 : Submodule.mkQ N_sub u = 0 := (Submodule.Quotient.mk_eq_zero N_sub).mpr hu
    rw [map_add, hu0, zero_add]
    rw [sq] at hw
    refine Submodule.mul_induction_on hw (fun p₁ hp₁ p₂ hp₂ ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hmul : Submodule.mkQ N_sub (p₁ * p₂) = p₁ • Submodule.mkQ N_sub p₂ := rfl
      rw [hmul]
      exact Submodule.smul_mem_smul hp₁ ⟨p₂, hp₂, rfl⟩
    · rw [map_add]
      exact Submodule.add_mem _ ha hb
  obtain ⟨t₀, ht₀_mem, ht₀_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P Q_mod hQ_fg hQ_le
  have ht₀_mul : ∀ y ∈ P, t₀ * y ∈ N_sub := by
    intro y hy
    have h0 : t₀ • Submodule.mkQ N_sub y = 0 := ht₀_ann _ ⟨y, hy, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero N_sub).mp h0
  have ht₀_P2 : ∀ w ∈ P ^ 2, t₀ * w ∈ N_sub * P := by
    intro w hw
    rw [sq] at hw
    refine Submodule.mul_induction_on hw (fun p₁ hp₁ p₂ hp₂ ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [← mul_assoc]
      exact Ideal.mul_mem_mul (ht₀_mul p₁ hp₁) hp₂
    · rw [mul_add]
      exact Ideal.add_mem _ ha hb
  have hex_p : ∀ i : Fin k, ∃ p : Fin k → T, (∀ j, p j ∈ P) ∧
      (t₀ * algebraMap O T (c i)) * x i = ∑ j : Fin k, p j * x j := by
    intro i
    rw [mul_assoc]
    exact mem_span_range_mul_ideal x P (ht₀_P2 _ (hcx_mem i))
  choose p hpP hp_rel using hex_p
  let M_mat : Matrix (Fin k) (Fin k) T :=
    Matrix.of fun i j ↦ (if i = j then t₀ * algebraMap O T (c i) else 0) - p i j
  have hMx : M_mat.mulVec x = 0 := by
    ext i
    simp only [M_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hp_rel i]
    · intro j _ hji
      have hij : ¬ (i = j) := Ne.symm hji
      simp [hij]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hdet_x : ∀ j : Fin k, M_mat.det * x j = 0 := by
    intro j
    have hadj : (M_mat.adjugate * M_mat).mulVec x = 0 := by
      rw [← Matrix.mulVec_mulVec, hMx, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    exact congrFun hadj j
  have hdet_N : ∀ u ∈ N_sub, M_mat.det * u = 0 := by
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun T |>.mp hu
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [smul_eq_mul]
    calc M_mat.det * (a j * x j) = a j * (M_mat.det * x j) := by ring
      _ = 0 := by rw [hdet_x j, mul_zero]
  let a₀ : T := t₀ * M_mat.det
  have ha₀_ann : a₀ ∈ P.annihilator := by
    rw [Submodule.mem_annihilator]
    intro y hy
    change (t₀ * M_mat.det) * y = 0
    calc (t₀ * M_mat.det) * y = M_mat.det * (t₀ * y) := by ring
      _ = 0 := hdet_N (t₀ * y) (ht₀_mul y hy)
  have hlam_t₀ : lam t₀ = 1 := by
    have h0 : lam (t₀ - 1) = 0 := ht₀_mem
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hlam_a₀ : lam a₀ = ∏ i : Fin k, c i := by
    change lam (t₀ * M_mat.det) = _
    rw [map_mul, hlam_t₀, one_mul]
    change lam.toRingHom M_mat.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have hmap : M_mat.map lam.toRingHom = Matrix.diagonal c := by
      ext i j
      simp only [M_mat, Matrix.map_apply, Matrix.of_apply, map_sub]
      have hp0 : lam.toRingHom (p i j) = 0 := hpP i j
      rw [hp0, sub_zero]
      by_cases hij : i = j
      · subst hij
        simp [RingHom.coe_coe, hlam_t₀, lam.commutes]
      · simp [hij]
    rw [hmap, Matrix.det_diagonal]
  have hprod_mem : (∏ i : Fin k, c i) ∈ hidaCongruenceIdeal O T lam :=
    (mem_hidaCongruenceIdeal_iff lam).mpr ⟨a₀, Submodule.mem_annihilator.mp ha₀_ann, hlam_a₀⟩
  have hprod_ne : (∏ i : Fin k, c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne_zero i
  rcases eq_or_ne (hidaCongruenceIdeal O T lam) ⊥ with hbot | _
  · have hann_bot : P.annihilator = ⊥ :=
      (hidaCongruenceIdeal_eq_bot_iff_annihilator_eq_bot lam).mp hbot
    rw [hann_bot, Submodule.mem_bot] at ha₀_ann
    rw [ha₀_ann, map_zero] at hlam_a₀
    exact absurd hlam_a₀.symm hprod_ne
  · obtain ⟨gen, hgen_eq⟩ := Submodule.IsPrincipal.principal (hidaCongruenceIdeal O T lam)
    have hgen_ideal : hidaCongruenceIdeal O T lam = Ideal.span {gen} := hgen_eq
    have hgen_dvd : gen ∣ ∏ i : Fin k, c i := by
      rw [← Ideal.mem_span_singleton, ← hgen_ideal]
      exact hprod_mem
    have hlen_gen : Module.length O (O ⧸ Ideal.span {gen}) = addVal O gen :=
      Ring.ord_eq_addVal gen
    rw [hgen_ideal, hlen_gen, hlen_eq, ← addVal_finset_prod]
    exact addVal_le_iff_dvd.mpr hgen_dvd

end WilesLenstraCotangent

/-! ### 3. Divisible Torsion Exhaustion and Pontryagin-Dual Length Bound -/

section DVRPontryaginLength

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Every element of `DvrDivMod O 1` is annihilated by a power of any uniformizer `ϖ` of `O`. -/
theorem exists_pow_smul_eq_zero_dvrDivMod {ϖ : O} (hϖ : Irreducible ϖ) (z : DvrDivMod O 1) :
    ∃ d : ℕ, (ϖ ^ d) • z = 0 := by
  refine Submodule.Quotient.induction_on _ z fun y ↦ ?_
  obtain ⟨a, b, hb, hy0⟩ := IsFractionRing.div_surjective (A := O) (y 0)
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨d, u, rfl⟩ := eq_unit_mul_pow_irreducible hb_ne hϖ
  refine ⟨d, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, dvrStdLattice_def,
    LinearMap.mem_range]
  refine ⟨fun _ ↦ ↑u⁻¹ * a, ?_⟩
  funext i
  rw [Subsingleton.elim i 0]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply, Pi.smul_apply,
    Algebra.smul_def]
  rw [← hy0]
  have hu_ne : algebraMap O (FractionRing O) (u : O) ≠ 0 :=
    fun h ↦ u.ne_zero (IsFractionRing.injective O (FractionRing O)
      (h.trans (map_zero _).symm))
  have hϖ_ne : algebraMap O (FractionRing O) (ϖ ^ d) ≠ 0 :=
    fun h ↦ pow_ne_zero d hϖ.ne_zero
      (IsFractionRing.injective O (FractionRing O) (h.trans (map_zero _).symm))
  have hu_inv : algebraMap O (FractionRing O) (↑u⁻¹ : O) *
      algebraMap O (FractionRing O) (u : O) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul, map_mul]
  field_simp [hu_ne, hϖ_ne]
  calc algebraMap O (FractionRing O) (↑u⁻¹ : O) * algebraMap O (FractionRing O) a *
        algebraMap O (FractionRing O) (u : O)
      = (algebraMap O (FractionRing O) (↑u⁻¹ : O) * algebraMap O (FractionRing O) (u : O)) *
          algebraMap O (FractionRing O) a := by ring
    _ = algebraMap O (FractionRing O) a := by rw [hu_inv, one_mul]

private lemma length_dvrDivMod_eq_top :
    Module.length O (DvrDivMod O 1) = ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  have hinj_alg : Function.Injective (algebraMap O (FractionRing O)) :=
    IsFractionRing.injective O (FractionRing O)
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ Module.length O (DvrDivMod O 1) := by
    intro n
    let z : DvrDivMod O 1 :=
      Submodule.Quotient.mk fun _ : Fin 1 ↦ (algebraMap O (FractionRing O) (ϖ ^ n))⁻¹
    have hker : LinearMap.ker (LinearMap.toSpanSingleton O (DvrDivMod O 1) z) ≤
        Ideal.span {ϖ ^ n} := by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, dvrStdLattice_def, LinearMap.mem_range] at ha
      obtain ⟨u, hu⟩ := ha
      have hu0 := congrFun hu 0
      simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
        Pi.smul_apply, Algebra.smul_def] at hu0
      have hϖ_ne : algebraMap O (FractionRing O) (ϖ ^ n) ≠ 0 :=
        fun h ↦ pow_ne_zero n hϖ.ne_zero (hinj_alg (h.trans (map_zero _).symm))
      refine Ideal.mem_span_singleton.mpr ⟨u 0, hinj_alg ?_⟩
      rw [map_mul]
      calc algebraMap O (FractionRing O) a
          = (algebraMap O (FractionRing O) a * (algebraMap O (FractionRing O) (ϖ ^ n))⁻¹) *
              algebraMap O (FractionRing O) (ϖ ^ n) := by field_simp [hϖ_ne]
        _ = algebraMap O (FractionRing O) (ϖ ^ n) * algebraMap O (FractionRing O) (u 0) := by
            rw [← hu0, mul_comm]
    have hle := length_quot_le_of_ker_le (LinearMap.toSpanSingleton O (DvrDivMod O 1) z)
      (Ideal.span {ϖ ^ n}) hker
    have hord : Module.length O (O ⧸ Ideal.span {ϖ ^ n}) = addVal O (ϖ ^ n) :=
      Ring.ord_eq_addVal (ϖ ^ n)
    rw [hord, addVal_pow, addVal_uniformizer hϖ] at hle
    simpa using hle
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hlt := key (m + 1)
  rw [← hm] at hlt
  exact absurd (ENat.natCast_le_natCast.mp hlt) (by omega)

private lemma addVal_le_length_hom_quot_span (r : O) :
    addVal O r ≤ Module.length O ((O ⧸ Ideal.span {r}) →ₗ[O] DvrDivMod O 1) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hsurj : Function.Surjective (Ideal.Quotient.mk (Ideal.span {(0 : O)})) :=
      Ideal.Quotient.mk_surjective
    have hinj : Function.Injective (Ideal.Quotient.mk (Ideal.span {(0 : O)})) := by
      intro x y hxy
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, zero_dvd_iff] at hxy
      exact sub_eq_zero.mp hxy
    let eqO : O ≃ₗ[O] (O ⧸ Ideal.span {(0 : O)}) :=
      LinearEquiv.ofBijective (Submodule.mkQ (Ideal.span {(0 : O)})) ⟨hinj, hsurj⟩
    let eqHom : (DvrDivMod O 1) ≃ₗ[O] ((O ⧸ Ideal.span {(0 : O)}) →ₗ[O] DvrDivMod O 1) :=
      (LinearMap.ringLmapEquivSelf O O (DvrDivMod O 1)).symm.trans
        (eqO.arrowCongr (LinearEquiv.refl O (DvrDivMod O 1)))
    rw [← eqHom.length_eq, length_dvrDivMod_eq_top]
    exact le_top
  · have hinj_alg : Function.Injective (algebraMap O (FractionRing O)) :=
      IsFractionRing.injective O (FractionRing O)
    have hr_ne : algebraMap O (FractionRing O) r ≠ 0 :=
      fun h ↦ hr0 (hinj_alg (h.trans (map_zero _).symm))
    let z_r : DvrDivMod O 1 :=
      Submodule.Quotient.mk fun _ : Fin 1 ↦ (algebraMap O (FractionRing O) r)⁻¹
    have hspan_le : Ideal.span {r} ≤ LinearMap.ker (LinearMap.toSpanSingleton O _ z_r) := by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, dvrStdLattice_def,
        LinearMap.mem_range]
      refine ⟨fun _ ↦ 1, ?_⟩
      funext i
      fin_cases i
      simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
        Pi.smul_apply, Algebra.smul_def, map_one]
      exact (mul_inv_cancel₀ hr_ne).symm
    let φ_r : (O ⧸ Ideal.span {r}) →ₗ[O] DvrDivMod O 1 :=
      (Ideal.span {r}).liftQ (LinearMap.toSpanSingleton O _ z_r) hspan_le
    let Ψ : O →ₗ[O] ((O ⧸ Ideal.span {r}) →ₗ[O] DvrDivMod O 1) :=
      LinearMap.toSpanSingleton O _ φ_r
    have hkerΨ : LinearMap.ker Ψ ≤ Ideal.span {r} := by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha
      have ha1 := LinearMap.congr_fun ha (Submodule.Quotient.mk 1)
      simp only [LinearMap.smul_apply, LinearMap.zero_apply, φ_r, Submodule.liftQ_apply,
        LinearMap.toSpanSingleton_apply, one_smul] at ha1
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, dvrStdLattice_def,
        LinearMap.mem_range] at ha1
      obtain ⟨u, hu⟩ := ha1
      have hu0 := congrFun hu 0
      simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
        Pi.smul_apply, Algebra.smul_def] at hu0
      refine Ideal.mem_span_singleton.mpr ⟨u 0, hinj_alg ?_⟩
      rw [map_mul]
      calc algebraMap O (FractionRing O) a
          = (algebraMap O (FractionRing O) a * (algebraMap O (FractionRing O) r)⁻¹) *
              algebraMap O (FractionRing O) r := by field_simp [hr_ne]
        _ = algebraMap O (FractionRing O) r * algebraMap O (FractionRing O) (u 0) := by
            rw [← hu0, mul_comm]
    have hord_r : Module.length O (O ⧸ Ideal.span {r}) = addVal O r := Ring.ord_eq_addVal r
    rw [← hord_r]
    exact length_quot_le_of_ker_le Ψ (Ideal.span {r}) hkerΨ

private def piHomEquiv (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (V : Type*)
    [AddCommGroup V] [Module R V] :
    ((∀ i : ι, N i) →ₗ[R] V) ≃ₗ[R] ∀ i : ι, N i →ₗ[R] V where
  toFun F i := F.comp (LinearMap.single R N i)
  map_add' F G := by ext i x; simp
  map_smul' r F := by ext i x; simp
  invFun f := ∑ i : ι, (f i).comp (LinearMap.proj i)
  left_inv F := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ i : ι, LinearMap.single R N i (v i) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    conv_rhs => rw [hv]
    simp [LinearMap.sum_apply, map_sum]
  right_inv f := by
    funext i
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [LinearMap.single_apply, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- **Divisible-Dual Length Lower Bound over a DVR**:
For every finitely generated module `M` over a discrete valuation ring `O`, the `O`-module length
of `M` is bounded above by the `O`-module length of `M →ₗ[O] DvrDivMod O 1`. -/
theorem length_le_hom_dvrDivMod (M : Type*) [AddCommGroup M] [Module O M] [Module.Finite O M] :
    Module.length O M ≤ Module.length O (M →ₗ[O] DvrDivMod O 1) := by
  classical
  obtain ⟨k, gM, hgM⟩ := Module.Finite.exists_fin (R := O) (M := M)
  let π : (Fin k → O) →ₗ[O] M := piSpanLinearMap O gM
  have hπ : Function.Surjective π := piSpanLinearMap_surjective hgM
  set K : Submodule O (Fin k → O) := LinearMap.ker π
  let eQuot : ((Fin k → O) ⧸ K) ≃ₗ[O] M := LinearMap.quotKerEquivOfSurjective π hπ
  obtain ⟨n, snf⟩ := K.smithNormalForm (Pi.basisFun O (Fin k))
  by_cases hsurj_f : Function.Surjective snf.f
  · have hcard : n = k := by
      have hbij : Function.Bijective snf.f := ⟨snf.f.injective, hsurj_f⟩
      simpa using Fintype.card_of_bijective hbij
    have hr : Module.finrank O K = Module.finrank O (Fin k → O) := by
      rw [Module.finrank_eq_card_basis snf.bN, Module.finrank_eq_card_basis snf.bM]
      simpa using hcard
    let bK := Pi.basisFun O (Fin k)
    set c : Fin k → O := Submodule.smithNormalFormCoeffs bK hr
    let eM : M ≃ₗ[O] ∀ i : Fin k, O ⧸ Ideal.span {c i} :=
      eQuot.symm.trans (Submodule.quotientEquivPiSpan K bK hr)
    let eHom1 : (M →ₗ[O] DvrDivMod O 1) ≃ₗ[O]
        ((∀ i : Fin k, O ⧸ Ideal.span {c i}) →ₗ[O] DvrDivMod O 1) :=
      LinearEquiv.congrLeft (DvrDivMod O 1) O eM
    let eHom : (M →ₗ[O] DvrDivMod O 1) ≃ₗ[O]
        ∀ i : Fin k, (O ⧸ Ideal.span {c i}) →ₗ[O] DvrDivMod O 1 :=
      eHom1.trans (piHomEquiv O (fun i ↦ O ⧸ Ideal.span {c i}) (DvrDivMod O 1))
    rw [eM.length_eq, Module.length_pi_of_fintype, eHom.length_eq, Module.length_pi_of_fintype]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hord_c : Module.length O (O ⧸ Ideal.span {c i}) = addVal O (c i) :=
      Ring.ord_eq_addVal (c i)
    rw [hord_c]
    exact addVal_le_length_hom_quot_span (c i)
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, i₀ ∉ Set.range snf.f := by
      by_contra! hall
      exact hsurj_f fun i ↦ hall i
    obtain ⟨q, hq⟩ := surj_coord_of_not_surjective_snf K snf hi₀
    let qM : M →ₗ[O] O := q.comp eQuot.symm.toLinearMap
    have hqM : Function.Surjective qM := hq.comp eQuot.symm.surjective
    let precomp : (O →ₗ[O] DvrDivMod O 1) →ₗ[O] (M →ₗ[O] DvrDivMod O 1) :=
      { toFun := fun g ↦ g.comp qM
        map_add' := fun g₁ g₂ ↦ by ext x; simp
        map_smul' := fun r g ↦ by ext x; simp }
    have hpre_inj : Function.Injective precomp := by
      intro g₁ g₂ hg
      refine LinearMap.ext fun r ↦ ?_
      obtain ⟨m, rfl⟩ := hqM r
      exact LinearMap.congr_fun hg m
    have htop : ⊤ ≤ Module.length O (M →ₗ[O] DvrDivMod O 1) := by
      calc ⊤ = Module.length O (DvrDivMod O 1) := length_dvrDivMod_eq_top.symm
        _ = Module.length O (O →ₗ[O] DvrDivMod O 1) :=
            (LinearMap.ringLmapEquivSelf O O (DvrDivMod O 1)).symm.length_eq
        _ ≤ Module.length O (M →ₗ[O] DvrDivMod O 1) :=
            Module.length_le_of_injective precomp hpre_inj
    rw [top_le_iff.mp htop]
    exact le_top

end DVRPontryaginLength

/-! ### 4. Matrix Derivation Bimodule Identities and Lower-Triangular Unit Rigidity -/

section MatrixDerivationAndTriangular

/-- Left action of `A : Matrix (Fin r) (Fin r) O` on `Matrix (Fin r) (Fin r) (DvrDivMod O 1)`. -/
noncomputable def leftMulDiv {O : Type*} [CommRing O] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) O)
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    Matrix (Fin r) (Fin r) (DvrDivMod O 1) :=
  Matrix.of fun i j ↦ ∑ k : Fin r, A i k • M k j

/-- Definitional unfolding of `Automorphic.leftMulDiv`. -/
theorem leftMulDiv_def {O : Type*} [CommRing O] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) O)
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    leftMulDiv A M = Matrix.of fun i j ↦ ∑ k : Fin r, A i k • M k j := by
  rfl

/-- Right action of `B : Matrix (Fin r) (Fin r) O` on `Matrix (Fin r) (Fin r) (DvrDivMod O 1)`. -/
noncomputable def rightMulDiv {O : Type*} [CommRing O] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (B : Matrix (Fin r) (Fin r) O) :
    Matrix (Fin r) (Fin r) (DvrDivMod O 1) :=
  Matrix.of fun i j ↦ ∑ k : Fin r, B k j • M i k

/-- Definitional unfolding of `Automorphic.rightMulDiv`. -/
theorem rightMulDiv_def {O : Type*} [CommRing O] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (B : Matrix (Fin r) (Fin r) O) :
    rightMulDiv M B = Matrix.of fun i j ↦ ∑ k : Fin r, B k j • M i k := by
  rfl

/-- Right multiplication by the identity matrix fixes `M`. -/
@[simp]
theorem rightMulDiv_one {O : Type*} [CommRing O] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    rightMulDiv M (1 : Matrix (Fin r) (Fin r) O) = M := by
  ext i j
  simp only [rightMulDiv, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Right multiplication annihilates the zero divisible matrix. -/
@[simp]
theorem rightMulDiv_zero_left {O : Type*} [CommRing O] {r : ℕ}
    (B : Matrix (Fin r) (Fin r) O) :
    rightMulDiv (0 : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) B = 0 := by
  ext i j
  simp [rightMulDiv]

/-- Right multiplication distributes over matrix addition. -/
theorem rightMulDiv_add_left {O : Type*} [CommRing O] {r : ℕ}
    (M₁ M₂ : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (B : Matrix (Fin r) (Fin r) O) :
    rightMulDiv (M₁ + M₂) B = rightMulDiv M₁ B + rightMulDiv M₂ B := by
  ext i j
  simp [rightMulDiv, smul_add, Finset.sum_add_distrib]

/-- Right multiplication distributes over matrix subtraction. -/
theorem rightMulDiv_sub_left {O : Type*} [CommRing O] {r : ℕ}
    (M₁ M₂ : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (B : Matrix (Fin r) (Fin r) O) :
    rightMulDiv (M₁ - M₂) B = rightMulDiv M₁ B - rightMulDiv M₂ B := by
  ext i j
  simp [rightMulDiv, smul_sub, Finset.sum_sub_distrib]

/-- Right multiplication commutes with scalar multiplication from `O`. -/
theorem rightMulDiv_smul_left {O : Type*} [CommRing O] {r : ℕ} (c : O)
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (B : Matrix (Fin r) (Fin r) O) :
    rightMulDiv (c • M) B = c • rightMulDiv M B := by
  ext i j
  simp only [rightMulDiv, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm]

/-- Right multiplication satisfies `rightMulDiv M (B₁ * B₂) = rightMulDiv (rightMulDiv M B₁) B₂`. -/
theorem rightMulDiv_mul {O : Type*} [CommRing O] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (B₁ B₂ : Matrix (Fin r) (Fin r) O) :
    rightMulDiv M (B₁ * B₂) = rightMulDiv (rightMulDiv M B₁) B₂ := by
  ext i j
  simp only [rightMulDiv, Matrix.of_apply, Matrix.mul_apply]
  calc ∑ k : Fin r, (∑ m : Fin r, B₁ k m * B₂ m j) • M i k
      = ∑ k : Fin r, ∑ m : Fin r, (B₂ m j * B₁ k m) • M i k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm]
    _ = ∑ m : Fin r, ∑ k : Fin r, (B₂ m j * B₁ k m) • M i k := Finset.sum_comm
    _ = ∑ m : Fin r, B₂ m j • ∑ k : Fin r, B₁ k m • M i k := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (smul_smul _ _ _).symm

/-- Left and right matrix multiplications commute on `Matrix (Fin r) (Fin r) (DvrDivMod O 1)`. -/
theorem rightMulDiv_leftMulDiv {O : Type*} [CommRing O] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) O)
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1))
    (B : Matrix (Fin r) (Fin r) O) :
    rightMulDiv (leftMulDiv A M) B = leftMulDiv A (rightMulDiv M B) := by
  ext i j
  simp only [leftMulDiv, rightMulDiv, Matrix.of_apply]
  calc ∑ b : Fin r, B b j • ∑ a : Fin r, A i a • M a b
      = ∑ b : Fin r, ∑ a : Fin r, (A i a * B b j) • M a b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul, mul_comm]
    _ = ∑ a : Fin r, ∑ b : Fin r, (A i a * B b j) • M a b := Finset.sum_comm
    _ = ∑ a : Fin r, A i a • ∑ b : Fin r, B b j • M a b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ (smul_smul _ _ _).symm

/-- The matrix trace of any commutator `leftMulDiv A M - rightMulDiv M A` vanishes. -/
theorem trace_leftMulDiv_sub_rightMulDiv {O : Type*} [CommRing O] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) O)
    (M : Matrix (Fin r) (Fin r) (DvrDivMod O 1)) :
    (leftMulDiv A M - rightMulDiv M A).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, leftMulDiv, rightMulDiv,
    Matrix.of_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i k ↦ A k i • M i k), sub_self]

/-- **Matrix Leibniz Identity for `augmentationCotangentLift`**:
Entrywise application of `augmentationCotangentLift lam f` satisfies
`(X * Y).map D_f = leftMulDiv (X.map lam) (Y.map D_f) + rightMulDiv (X.map D_f) (Y.map lam)`. -/
theorem map_augmentationCotangentLift_mul {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {r : ℕ} (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] DvrDivMod R 1)
    (X Y : Matrix (Fin r) (Fin r) T) :
    (X * Y).map (augmentationCotangentLift lam f) =
      leftMulDiv (X.map lam.toRingHom) (Y.map (augmentationCotangentLift lam f)) +
        rightMulDiv (X.map (augmentationCotangentLift lam f)) (Y.map lam.toRingHom) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, leftMulDiv, rightMulDiv,
    Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum,
    augmentationCotangentLift_mul, Finset.sum_add_distrib]

/-- Entrywise application of `augmentationCotangentLift lam f` sends `1` to `0`. -/
@[simp]
theorem map_augmentationCotangentLift_one {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {r : ℕ} (lam : T →ₐ[R] R)
    (f : augmentationCotangent R T lam →ₗ[R] DvrDivMod R 1) :
    (1 : Matrix (Fin r) (Fin r) T).map (augmentationCotangentLift lam f) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.map_apply, Matrix.one_apply_eq, Matrix.zero_apply, ← map_one (algebraMap R T)]
    exact augmentationCotangentLift_algebraMap lam f 1
  · simp [hij]

/-- The determinant of a lower-triangular matrix in `Matrix (Fin r) (Fin r) R` equals the product
of its diagonal entries. -/
theorem det_of_lowerTriangular_fin {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (hM : ∀ i j : Fin r, i < j → M i j = 0) :
    M.det = ∏ i : Fin r, M i i := by
  classical
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp
  · intro σ _ hσ
    have hex : ∃ j : Fin r, σ j < j := by
      by_contra! hle
      apply hσ
      ext i
      have hsum : ∑ k : Fin r, (σ k : ℕ) = ∑ k : Fin r, (k : ℕ) :=
        Equiv.sum_comp σ fun k : Fin r ↦ (k : ℕ)
      have hi : (i : ℕ) = (σ i : ℕ) := by
        by_contra hne
        have hlt : (i : ℕ) < (σ i : ℕ) := lt_of_le_of_ne (hle i) hne
        have hstrict : ∑ k : Fin r, (k : ℕ) < ∑ k : Fin r, (σ k : ℕ) :=
          Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      exact hi.symm
    obtain ⟨j, hj⟩ := hex
    have hprod : (∏ i : Fin r, M (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hM (σ j) j hj)
    simp [hprod]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

/-- Over an integral domain `R`, the inverse of a lower-triangular unit in `GL_r(R)` is again
lower-triangular. -/
theorem inv_lowerTriangular_of_lowerTriangular {R : Type*} [CommRing R] [IsDomain R]
    {r : ℕ} (L : Matrix.GeneralLinearGroup (Fin r) R)
    (hL : ∀ i j : Fin r, i < j → L.1 i j = 0) :
    ∀ i j : Fin r, i < j → (L⁻¹).1 i j = 0 := by
  have hdet_mul : L.1.det * (L⁻¹).1.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hdet_ne : L.1.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
  rw [det_of_lowerTriangular_fin L.1 hL] at hdet_ne
  have hdiag_ne : ∀ i : Fin r, L.1 i i ≠ 0 :=
    fun i ↦ (Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i)
  have key : ∀ m : ℕ, ∀ i j : Fin r, (i : ℕ) = m → i < j → (L⁻¹).1 i j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j him hij
      have hmul : (L.1 * (L⁻¹).1) i j = 0 := by
        have hone : L.1 * (L⁻¹).1 = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hone, Matrix.one_apply_ne (ne_of_lt hij)]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hmul
      have hrest : ∑ k ∈ Finset.univ.erase i, L.1 i k * (L⁻¹).1 k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · have hlt_m : (k : ℕ) < m := by omega
          rw [ih (k : ℕ) hlt_m k j rfl (lt_trans hlt hij), mul_zero]
        · exact absurd rfl hki
        · rw [hL i k hgt, zero_mul]
      rw [hrest, add_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (hdiag_ne i)
  exact fun i j hij ↦ key (i : ℕ) i j rfl hij

/-- **Lower-Triangular Intertwining Rigidity**:
Over an integral domain `R` with a ring homomorphism `res : R →+* k`, if `A, B : G → Matrix (Fin r)
(Fin r) R` are lower-triangular with diagonal reductions matching pairwise distinct monoid
homomorphisms `χ i : G →* kˣ`, then any matrix `L` satisfying `A g * L = L * B g` for all `g : G`
is lower-triangular. -/
theorem lowerTriangular_of_intertwine {G R k : Type*} [Monoid G] [CommRing R] [IsDomain R]
    [CommRing k] {r : ℕ} (res : R →+* k) (A B : G → Matrix (Fin r) (Fin r) R)
    (L : Matrix (Fin r) (Fin r) R) (χ : Fin r → G →* kˣ)
    (hA_low : ∀ g : G, ∀ i j : Fin r, i < j → A g i j = 0)
    (hB_low : ∀ g : G, ∀ i j : Fin r, i < j → B g i j = 0)
    (hA_diag : ∀ g : G, ∀ i : Fin r, res (A g i i) = (χ i g : k))
    (hB_diag : ∀ g : G, ∀ i : Fin r, res (B g i i) = (χ i g : k))
    (hχ_dist : ∀ i j : Fin r, i ≠ j → χ i ≠ χ j)
    (hinter : ∀ g : G, A g * L = L * B g) :
    ∀ i j : Fin r, i < j → L i j = 0 := by
  have key : ∀ d : ℕ, ∀ i j : Fin r, r - ((j : ℕ) - (i : ℕ)) = d → i < j → L i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd hij
      have hrel : ∀ g : G, (A g i i - B g j j) * L i j = 0 := by
        intro g
        have hentry := congrFun (congrFun (hinter g) i) j
        rw [Matrix.mul_apply, Matrix.mul_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hentry
        have hsumL : ∑ k ∈ Finset.univ.erase i, A g i k * L k j = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          rcases lt_trichotomy k i with hlt | rfl | hgt
          · have hkj : k < j := lt_trans hlt hij
            have hd' : r - ((j : ℕ) - (k : ℕ)) < d := by omega
            rw [ih _ hd' k j rfl hkj, mul_zero]
          · exact absurd rfl hki
          · rw [hA_low g i k hgt, zero_mul]
        have hsumR : ∑ k ∈ Finset.univ.erase j, L i k * B g k j = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          rcases lt_trichotomy k j with hlt | rfl | hgt
          · rw [hB_low g k j hlt, mul_zero]
          · exact absurd rfl hkj
          · have hik : i < k := lt_trans hij hgt
            have hd' : r - ((k : ℕ) - (i : ℕ)) < d := by omega
            rw [ih _ hd' i k rfl hik, zero_mul]
        rw [hsumL, hsumR, add_zero, add_zero] at hentry
        calc (A g i i - B g j j) * L i j
            = A g i i * L i j - L i j * B g j j := by ring
          _ = 0 := sub_eq_zero.mpr hentry
      have hne_hom : χ i ≠ χ j := hχ_dist i j (ne_of_lt hij)
      obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, χ i g₀ ≠ χ j g₀ := by
        by_contra! hall
        exact hne_hom (MonoidHom.ext hall)
      have hdiff_ne : A g₀ i i - B g₀ j j ≠ 0 := by
        intro h0
        have hz : res (A g₀ i i - B g₀ j j) = 0 := by rw [h0, map_zero]
        rw [map_sub, hA_diag g₀ i, hB_diag g₀ j, sub_eq_zero] at hz
        exact hg₀ (Units.ext hz)
      exact (mul_eq_zero.mp (hrel g₀)).resolve_left hdiff_ne
  exact fun i j hij ↦ key (r - ((j : ℕ) - (i : ℕ))) i j rfl hij

end MatrixDerivationAndTriangular

end PaperLib.Automorphic
