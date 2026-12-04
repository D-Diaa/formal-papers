module

public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SummandFiltration
public import PaperLib.RingTheory.DedekindDomain.Steinitz
public import Mathlib.NumberTheory.NumberField.ClassNumber

import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Steinitz Classification of Projective Modules and Finite Generation of `K_0(𝓞 F)`

Following Quillen (1973, §3–4), Borel–Serre (1973, §9), and Weibel (*The K-Book*, Ch. II.2), this
module establishes Steinitz's classification of finitely generated projective modules over any
Dedekind domain, the canonical split exact structure of `K_0(R)` and `ReducedProjectiveK0 R`, and
the unconditional `i = 0` case of Quillen's Finite Generation Theorem for every algebraic number
field `F`:

1. **Steinitz classification of projective modules and split structure of `K_0(R)`**:
   * `projectiveRank`, `moduleSteinitzClass`, `steinitzModelObj`,
     `nonempty_linearEquiv_iff_rank_and_steinitzClass`, and
     `exists_projective_of_rank_and_steinitzClass`.
   * `dedekindRankHom`, `steinitzK0Hom`, `reducedProjectiveK0DedekindEquiv`,
     `dedekindK0RankSplittingEquiv`, and `exactK0DedekindEquiv`:
     `ReducedProjectiveK0 R ≃+ Additive (ClassGroup R)` and
     `K_0(R) ≃+ ℤ × Additive (ClassGroup R)`, together with the split short exact sequence
     `0 → ℤ →[freeClassHom] K_0(R) →[steinitzK0Hom] Additive (ClassGroup R) → 0`.

2. **Unconditional finite generation of `K_0(𝓞 F)` for every number field `F`**:
   * `RankProjectiveIsoClass`, `rankZeroProjectiveIsoClassEquivUnit`,
     `rankPosProjectiveIsoClassEquivClassGroup`, `finite_rankProjectiveIsoClass_ringOfIntegers`,
     and `natCard_rankPosProjectiveIsoClass_ringOfIntegers`.
   * `finite_reducedProjectiveK0_ringOfIntegers`, `natCard_reducedProjectiveK0_ringOfIntegers`, and
     `fg_exactK0_ringOfIntegers`: for every `[Field F] [NumberField F]`,
     `AddGroup.FG (TauCeti.ExactK0 (TauCeti.finiteProjectiveModulesExactStructure (𝓞 F)))`.

3. **Concrete class-group witnesses and sharpness of the Steinitz invariant**:
   * `natCard_reducedProjectiveK0_rat` (`= 1`) vs `natCard_reducedProjectiveK0_sqrtNegFive` (`= 2`).
   * `sqrtNegFiveTrivialRankOneClass`, `sqrtNegFiveRamifiedRankOneClass`, and
     `sqrtNegFiveRamifiedRankOneClass_ne_trivial`: two explicit rank-`1` finitely generated
     projective `𝓞(ℚ(√-5))`-modules that are NOT `𝓞(ℚ(√-5))`-linearly isomorphic, demonstrating
     that projective rank alone fails to classify projective `𝓞 F`-modules when `h_F > 1`.
-/

@[expose] public section

namespace NumberTheory.KTheory.QuillenFiniteGeneration

open CategoryTheory NumberField
open scoped NumberField TensorProduct nonZeroDivisors

universe u v w

/-! ### 1. Projective rank, Steinitz class, and classification over Dedekind domains -/

/-- Projective rank `finrank_{Frac(R)} (Frac(R) ⊗_R P)` over a commutative ring `R`
(`\label{def:qfg-projective-rank-steinitz-class}`). -/
noncomputable def projectiveRank (R : Type u) [CommRing R]
    (P : Type v) [AddCommGroup P] [Module R P] : ℕ :=
  Module.finrank (FractionRing R) (FractionRing R ⊗[R] P)

theorem projectiveRank_def (R : Type u) [CommRing R]
    (P : Type v) [AddCommGroup P] [Module R P] :
    projectiveRank R P = Module.finrank (FractionRing R) (FractionRing R ⊗[R] P) := rfl

/-- `projectiveRank` is invariant under `R`-linear equivalences
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem projectiveRank_congr {R : Type u} [CommRing R]
    {P : Type v} {Q : Type w} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (e : P ≃ₗ[R] Q) : projectiveRank R P = projectiveRank R Q :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (FractionRing R) (FractionRing R))
    e).finrank_eq

@[simp]
theorem projectiveRank_self (R : Type u) [CommRing R] [IsDomain R] :
    projectiveRank R R = 1 := by
  rw [projectiveRank_def]
  rw [(TensorProduct.AlgebraTensorModule.rid R (FractionRing R) (FractionRing R)).finrank_eq]
  exact Module.finrank_self (FractionRing R)

/-- `projectiveRank` is additive on binary products of finitely generated modules
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem projectiveRank_prod {R : Type u} [CommRing R] [IsDomain R]
    (P Q : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] :
    projectiveRank R (P × Q) = projectiveRank R P + projectiveRank R Q := by
  let K := FractionRing R
  have _ : FiniteDimensional K (K ⊗[R] P) := finiteDimensional_tensorProduct_of_finite R K P
  have _ : FiniteDimensional K (K ⊗[R] Q) := finiteDimensional_tensorProduct_of_finite R K Q
  rw [projectiveRank_def, projectiveRank_def, projectiveRank_def]
  rw [(TensorProduct.prodRight R K K P Q).finrank_eq]
  exact Module.finrank_prod

@[simp]
theorem projectiveRank_fin_fun (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    projectiveRank R (Fin n → R) = n := by
  induction n with
  | zero =>
    have _ : Subsingleton (FractionRing R ⊗[R] (Fin 0 → R)) := by
      refine ⟨fun x y ↦ ?_⟩
      suffices ∀ z : FractionRing R ⊗[R] (Fin 0 → R), z = 0 by rw [this x, this y]
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c f =>
        rw [Subsingleton.elim f 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact Module.finrank_zero_of_subsingleton
  | succ m ih =>
    have heq := projectiveRank_congr (Fin.consLinearEquiv R (fun _ : Fin (m + 1) ↦ R)).symm
    rw [heq, projectiveRank_prod, projectiveRank_self, ih, add_comm]

/-- Steinitz class `cl(P) ∈ ClassGroup R` of an `R`-module `P` over a Dedekind domain `R`
(`\label{def:qfg-projective-rank-steinitz-class}`). -/
noncomputable def moduleSteinitzClass (R : Type u) [CommRing R] [IsDedekindDomain R]
    (P : Type v) [AddCommGroup P] [Module R P] : ClassGroup R := by
  classical
  exact if hP : Module.Finite R P then
    let _ : FiniteDimensional (FractionRing R) (FractionRing R ⊗[R] P) :=
      @finiteDimensional_tensorProduct_of_finite R (FractionRing R) P _ _ _ _ _ hP
    (LinearMap.range (TensorProduct.mk R (FractionRing R) P 1)).steinitzClass (FractionRing R)
  else 1

theorem moduleSteinitzClass_of_finite {R : Type u} [CommRing R] [IsDedekindDomain R]
    (P : Type v) [AddCommGroup P] [Module R P] [hP : Module.Finite R P] :
    moduleSteinitzClass R P =
      let _ : FiniteDimensional (FractionRing R) (FractionRing R ⊗[R] P) :=
        finiteDimensional_tensorProduct_of_finite R (FractionRing R) P
      (LinearMap.range (TensorProduct.mk R (FractionRing R) P 1)).steinitzClass
        (FractionRing R) := by
  classical
  simp [moduleSteinitzClass, hP]

/-- `moduleSteinitzClass` is invariant under `R`-linear equivalences
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem moduleSteinitzClass_congr {R : Type u} [CommRing R] [IsDedekindDomain R]
    {P Q : Type v} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (e : P ≃ₗ[R] Q) :
    moduleSteinitzClass R P = moduleSteinitzClass R Q := by
  classical
  by_cases hP : Module.Finite R P
  · have _ : Module.Finite R Q := Module.Finite.equiv e
    let K := FractionRing R
    have _ : FiniteDimensional K (K ⊗[R] P) := finiteDimensional_tensorProduct_of_finite R K P
    have _ : FiniteDimensional K (K ⊗[R] Q) := finiteDimensional_tensorProduct_of_finite R K Q
    have hΛP := isLattice_range_tensorProduct_mk_of_finite R K P
    let eK : (K ⊗[R] P) ≃ₗ[K] (K ⊗[R] Q) := baseChangeLinearEquiv K e
    have hmap : (LinearMap.range (TensorProduct.mk R K P 1)).map
        (eK.toLinearMap.restrictScalars R) =
        LinearMap.range (TensorProduct.mk R K Q 1) := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨e p, by simp [eK]⟩
      · rintro ⟨q, rfl⟩
        refine ⟨(1 : K) ⊗ₜ[R] (e.symm q), ⟨e.symm q, rfl⟩, ?_⟩
        simp [eK]
    rw [moduleSteinitzClass_of_finite P, moduleSteinitzClass_of_finite Q, ← hmap]
    exact ((Submodule.IsLattice.steinitzClass_map_linearEquiv hΛP) eK).symm
  · have hQ : ¬ Module.Finite R Q := fun hQ ↦ hP (Module.Finite.equiv e.symm)
    simp [moduleSteinitzClass, hP, hQ]

/-- Every finitely generated free module over a Dedekind domain has trivial Steinitz class
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem moduleSteinitzClass_of_free {R : Type u} [CommRing R] [IsDedekindDomain R]
    (P : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Free R P] :
    moduleSteinitzClass R P = 1 := by
  let K := FractionRing R
  have _ : FiniteDimensional K (K ⊗[R] P) := finiteDimensional_tensorProduct_of_finite R K P
  have _ : Module.Projective R P := Module.Projective.of_free
  have _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
  have hΛ : (LinearMap.range (TensorProduct.mk R K P 1)).IsFreeFullLattice K :=
    ⟨isLattice_range_tensorProduct_mk_of_finite R K P,
      Module.Free.of_equiv (toTensorLatticeLinearEquiv R K P)⟩
  rw [moduleSteinitzClass_of_finite P]
  exact hΛ.steinitzClass_eq_one

@[simp]
theorem moduleSteinitzClass_self (R : Type u) [CommRing R] [IsDedekindDomain R] :
    moduleSteinitzClass R R = 1 := moduleSteinitzClass_of_free R

@[simp]
theorem moduleSteinitzClass_fin_fun (R : Type u) [CommRing R] [IsDedekindDomain R] (n : ℕ) :
    moduleSteinitzClass R (Fin n → R) = 1 := moduleSteinitzClass_of_free (Fin n → R)

private noncomputable def tensorIdealLinearEquiv {R : Type u} [CommRing R] [IsDedekindDomain R]
    (I : (Ideal R)⁰) :
    (FractionRing R ⊗[R] (I : Ideal R)) ≃ₗ[FractionRing R] FractionRing R :=
  let K := FractionRing R
  let hex := (I : Ideal R).ne_bot_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
  let a : R := hex.choose
  have haI : a ∈ (I : Ideal R) := hex.choose_spec.1
  have haK : algebraMap R K a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hex.choose_spec.2)
  let fwd : (K ⊗[R] (I : Ideal R)) →ₗ[K] K :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦ c • ((Algebra.linearMap R K).comp (I : Ideal R).subtype)
        map_add' := fun _ _ ↦ by
          ext x
          simp [add_smul]
        map_smul' := fun _ _ ↦ by
          ext x
          simp [mul_smul] }
  let bwd : K →ₗ[K] (K ⊗[R] (I : Ideal R)) :=
    { toFun := fun c ↦ (c * (algebraMap R K a)⁻¹) ⊗ₜ[R] ⟨a, haI⟩
      map_add' := fun c₁ c₂ ↦ by rw [add_mul, TensorProduct.add_tmul]
      map_smul' := fun k c ↦ by
        rw [RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_assoc] }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun c ↦ by
      change (c * (algebraMap R K a)⁻¹) * algebraMap R K a = c
      rw [mul_assoc, inv_mul_cancel₀ haK, mul_one])
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        change (c * algebraMap R K x.1 * (algebraMap R K a)⁻¹) ⊗ₜ[R] (⟨a, haI⟩ : (I : Ideal R)) =
          c ⊗ₜ[R] x
        have hsc : c * algebraMap R K x.1 * (algebraMap R K a)⁻¹ =
            x.1 • (c * (algebraMap R K a)⁻¹) := by
          rw [Algebra.smul_def]
          ring
        have hidl : x.1 • (⟨a, haI⟩ : (I : Ideal R)) = a • x := Subtype.ext (mul_comm x.1 a)
        have hcan : algebraMap R K a * (c * (algebraMap R K a)⁻¹) = c := by
          rw [mul_comm (algebraMap R K a), mul_assoc, inv_mul_cancel₀ haK, mul_one]
        rw [hsc, TensorProduct.smul_tmul, hidl, ← TensorProduct.smul_tmul, Algebra.smul_def, hcan]
      | add u v hu hv => rw [map_add, map_add, hu, hv])

private lemma tensorIdealLinearEquiv_tmul {R : Type u} [CommRing R] [IsDedekindDomain R]
    (I : (Ideal R)⁰) (c : FractionRing R) (x : (I : Ideal R)) :
    tensorIdealLinearEquiv I (c ⊗ₜ[R] x) = c * algebraMap R (FractionRing R) x.1 := rfl

@[simp]
theorem projectiveRank_ideal {R : Type u} [CommRing R] [IsDedekindDomain R] (I : (Ideal R)⁰) :
    projectiveRank R (I : Ideal R) = 1 := by
  rw [projectiveRank_def, (tensorIdealLinearEquiv I).finrank_eq]
  exact Module.finrank_self (FractionRing R)

@[simp]
theorem moduleSteinitzClass_ideal {R : Type u} [CommRing R] [IsDedekindDomain R]
    (I : (Ideal R)⁰) : moduleSteinitzClass R (I : Ideal R) = ClassGroup.mk0 I := by
  let K := FractionRing R
  have _ : Module.Finite R (I : Ideal R) := Module.IsNoetherian.finite R (I : Ideal R)
  have _ : FiniteDimensional K (K ⊗[R] (I : Ideal R)) :=
    finiteDimensional_tensorProduct_of_finite R K (I : Ideal R)
  have hΛ := isLattice_range_tensorProduct_mk_of_finite R K (I : Ideal R)
  let e := tensorIdealLinearEquiv I
  have hmap : (LinearMap.range (TensorProduct.mk R K (I : Ideal R) 1)).map
      (e.toLinearMap.restrictScalars R) =
      ((FractionalIdeal.mk0 K I : (FractionalIdeal R⁰ K)ˣ) : Submodule R K) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, FractionalIdeal.coe_mk0,
      FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x.1, x.2, ?_⟩
      change algebraMap R K x.1 = tensorIdealLinearEquiv I ((1 : K) ⊗ₜ[R] x)
      rw [tensorIdealLinearEquiv_tmul, one_mul]
    · rintro ⟨a, haI, rfl⟩
      refine ⟨(1 : K) ⊗ₜ[R] ⟨a, haI⟩, ⟨⟨a, haI⟩, rfl⟩, ?_⟩
      change tensorIdealLinearEquiv I ((1 : K) ⊗ₜ[R] ⟨a, haI⟩) = algebraMap R K a
      rw [tensorIdealLinearEquiv_tmul, one_mul]
  have hM_lat : Submodule.IsFullLattice K
      ((FractionalIdeal.mk0 K I : (FractionalIdeal R⁰ K)ˣ) : Submodule R K) := by
    rw [← hmap]
    refine { toIsLattice := .of_fg K (hΛ.fg.map (e.toLinearMap.restrictScalars R)), span_eq_top :=
      ?_ }
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← LinearMap.map_span, hΛ.span_eq_top,
      Submodule.map_top, LinearEquiv.range]
  let β : Module.Basis Unit K K := Module.Basis.singleton Unit K
  have hP : Submodule.IsPseudoBasis β
      (fun _ ↦ ((FractionalIdeal.mk0 K I : (FractionalIdeal R⁰ K)ˣ) : Submodule R K))
      ((FractionalIdeal.mk0 K I : (FractionalIdeal R⁰ K)ˣ) : Submodule R K) :=
    fun x ↦ by simp [β, Module.Basis.singleton_repr]
  have hdet : ((FractionalIdeal.mk0 K I : (FractionalIdeal R⁰ K)ˣ) : Submodule R K).det β =
      ((FractionalIdeal.mk0 K I : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
    rw [hP.det_eq_prod hM_lat.fg, Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
  rw [moduleSteinitzClass_of_finite (I : Ideal R), ←
    (Submodule.IsLattice.steinitzClass_map_linearEquiv hΛ) e, hmap,
    (Submodule.IsLattice.steinitzClass_eq_mk hM_lat) β, ← ClassGroup.mk_mk0 K I]
  exact congrArg (ClassGroup.mk K) (Units.ext hdet)

/-- Multiplicativity of `moduleSteinitzClass` on binary products of finitely generated modules
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem moduleSteinitzClass_prod {R : Type u} [CommRing R] [IsDedekindDomain R]
    (P Q : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] :
    moduleSteinitzClass R (P × Q) = moduleSteinitzClass R P * moduleSteinitzClass R Q := by
  classical
  let K := FractionRing R
  let V₁ := K ⊗[R] P
  let V₂ := K ⊗[R] Q
  have _ : FiniteDimensional K V₁ := finiteDimensional_tensorProduct_of_finite R K P
  have _ : FiniteDimensional K V₂ := finiteDimensional_tensorProduct_of_finite R K Q
  have _ : FiniteDimensional K (K ⊗[R] (P × Q)) :=
    finiteDimensional_tensorProduct_of_finite R K (P × Q)
  let Λ₁ : Submodule R V₁ := LinearMap.range (TensorProduct.mk R K P 1)
  let Λ₂ : Submodule R V₂ := LinearMap.range (TensorProduct.mk R K Q 1)
  have hΛ₁ : Submodule.IsFullLattice K Λ₁ := isLattice_range_tensorProduct_mk_of_finite R K P
  have hΛ₂ : Submodule.IsFullLattice K Λ₂ := isLattice_range_tensorProduct_mk_of_finite R K Q
  have hΛ₁₂ : Submodule.IsFullLattice K (LinearMap.range (TensorProduct.mk R K (P × Q) 1)) :=
    isLattice_range_tensorProduct_mk_of_finite R K (P × Q)
  let eProd : (K ⊗[R] (P × Q)) ≃ₗ[K] V₁ × V₂ := TensorProduct.prodRight R K K P Q
  have hmap : (LinearMap.range (TensorProduct.mk R K (P × Q) 1)).map
      (eProd.toLinearMap.restrictScalars R) = Λ₁.prod Λ₂ := by
    ext z
    simp only [Submodule.mem_map, Submodule.mem_prod, LinearMap.mem_range, Λ₁, Λ₂]
    constructor
    · rintro ⟨_, ⟨⟨p, q⟩, rfl⟩, rfl⟩
      exact ⟨⟨p, by simp [eProd, V₁, V₂]⟩, ⟨q, by simp [eProd, V₁, V₂]⟩⟩
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      refine ⟨(1 : K) ⊗ₜ[R] (p, q), ⟨(p, q), rfl⟩, ?_⟩
      apply Prod.ext
      · simpa [eProd, V₁, V₂] using hp
      · simpa [eProd, V₁, V₂] using hq
  have hΛprod : Submodule.IsFullLattice K (Λ₁.prod Λ₂) := by
    rw [← hmap]
    refine { toIsLattice := .of_fg K ?_, span_eq_top := ?_ }
    · exact hΛ₁₂.fg.map (eProd.toLinearMap.restrictScalars R)
    · rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← LinearMap.map_span,
        hΛ₁₂.span_eq_top, Submodule.map_top, LinearEquiv.range]
  obtain ⟨b₁, I₁, hP₁⟩ := (Submodule.IsLattice.exists_isPseudoBasis hΛ₁) (Fintype.card_fin
    (Module.finrank K V₁))
  obtain ⟨b₂, I₂, hP₂⟩ := (Submodule.IsLattice.exists_isPseudoBasis hΛ₂) (Fintype.card_fin
    (Module.finrank K V₂))
  let b := b₁.prod b₂
  let J := Sum.elim I₁ I₂
  have hP : Submodule.IsPseudoBasis b
      (fun k ↦ ((J k : FractionalIdeal R⁰ K) : Submodule R K)) (Λ₁.prod Λ₂) := by
    intro x
    rw [Submodule.mem_prod, hP₁ x.1, hP₂ x.2]
    exact ⟨fun h k ↦ k.casesOn (fun i ↦ by simpa [b, J] using h.1 i)
        (fun j ↦ by simpa [b, J] using h.2 j),
      fun h ↦ ⟨fun i ↦ by simpa [b, J] using h (Sum.inl i),
        fun j ↦ by simpa [b, J] using h (Sum.inr j)⟩⟩
  have hdet : (Λ₁.prod Λ₂).det b = Λ₁.det b₁ * Λ₂.det b₂ := by
    rw [hP.det_eq_prod hΛprod.fg, hP₁.det_eq_prod hΛ₁.fg, hP₂.det_eq_prod hΛ₂.fg]
    exact Fintype.prod_sum_type fun k ↦ (J k : FractionalIdeal R⁰ K)
  rw [moduleSteinitzClass_of_finite (P × Q), moduleSteinitzClass_of_finite P,
    moduleSteinitzClass_of_finite Q, ← (Submodule.IsLattice.steinitzClass_map_linearEquiv hΛ₁₂)
      eProd, hmap,
    (Submodule.IsLattice.steinitzClass_eq_mk hΛprod) b, (Submodule.IsLattice.steinitzClass_eq_mk
      hΛ₁) b₁, (Submodule.IsLattice.steinitzClass_eq_mk hΛ₂) b₂,
    ← map_mul]
  exact congrArg (ClassGroup.mk K) (Units.ext hdet)

private noncomputable def fractionalIdealLinearEquivOfMkEq {R : Type u} [CommRing R]
    [IsDedekindDomain R] {J₁ J₂ : (FractionalIdeal R⁰ (FractionRing R))ˣ}
    (h : ClassGroup.mk (FractionRing R) J₁ = ClassGroup.mk (FractionRing R) J₂) :
    (J₁ : Submodule R (FractionRing R)) ≃ₗ[R] (J₂ : Submodule R (FractionRing R)) :=
  let K := FractionRing R
  have hprin : ((J₂ * J₁⁻¹ : (FractionalIdeal R⁰ K)ˣ) : Submodule R K).IsPrincipal := by
    apply (ClassGroup.mk_eq_one_iff (R := R) (K := K)).mp
    rw [map_mul, map_inv, h, mul_inv_cancel]
  let c : K := Submodule.IsPrincipal.generator
    ((J₂ * J₁⁻¹ : (FractionalIdeal R⁰ K)ˣ) : Submodule R K)
  have hc_span : Submodule.span R {c} =
      ((J₂ * J₁⁻¹ : (FractionalIdeal R⁰ K)ˣ) : Submodule R K) :=
    Submodule.IsPrincipal.span_singleton_generator _
  have hc_ne : c ≠ 0 := fun hc0 ↦
    FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero (J₂ * J₁⁻¹))
      (by rw [← hc_span, hc0, Set.singleton_zero, Submodule.span_zero])
  have hJ_eq : (J₂ : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ c * (J₁ : FractionalIdeal R⁰ K) := by
    have h1 : FractionalIdeal.spanSingleton R⁰ c = ((J₂ * J₁⁻¹ : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) := by
      apply FractionalIdeal.coeToSubmodule_injective
      change (FractionalIdeal.spanSingleton R⁰ c : Submodule R K) = _
      rw [FractionalIdeal.coeToSubmodule_spanSingleton, hc_span]
    rw [h1, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  { toFun := fun x ↦ ⟨c * x.1, by
      have hmul : (J₂ : Submodule R K) =
          (FractionalIdeal.spanSingleton R⁰ c : Submodule R K) * (J₁ : Submodule R K) := by
        rw [hJ_eq, FractionalIdeal.coeToSubmodule_mul]
      rw [hmul, FractionalIdeal.coeToSubmodule_spanSingleton]
      exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self c) x.2⟩
    invFun := fun y ↦ ⟨c⁻¹ * y.1, by
      have hmul : (J₂ : Submodule R K) = Submodule.span R {c} * (J₁ : Submodule R K) := by
        rw [hJ_eq, FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton]
      have hy : y.1 ∈ Submodule.span R {c} * (J₁ : Submodule R K) := hmul ▸ y.2
      rw [Submodule.span_singleton_mul, Submodule.mem_smul_pointwise_iff_exists] at hy
      rcases hy with ⟨x, hx, hxy⟩
      rw [← hxy, smul_eq_mul, inv_mul_cancel_left₀ hc_ne]
      exact hx⟩
    map_add' := fun x₁ x₂ ↦ Subtype.ext (mul_add c x₁.1 x₂.1)
    map_smul' := fun r x ↦ Subtype.ext (by
      change c * (r • x.1) = r • (c * x.1)
      rw [Algebra.smul_def, Algebra.smul_def]
      ring)
    left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ hc_ne x.1)
    right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left₀ hc_ne y.1) }

/-- **Steinitz Classification of Projective Modules**: two finitely generated projective modules
over a Dedekind domain `R` are `R`-linearly isomorphic if and only if they have the same rank and
the same Steinitz class (`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem nonempty_linearEquiv_iff_rank_and_steinitzClass
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (P Q : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q] :
    Nonempty (P ≃ₗ[R] Q) ↔
      projectiveRank R P = projectiveRank R Q ∧
        moduleSteinitzClass R P = moduleSteinitzClass R Q := by
  refine ⟨fun ⟨e⟩ ↦ ⟨projectiveRank_congr e, moduleSteinitzClass_congr e⟩, ?_⟩
  rintro ⟨hrk, hcls⟩
  let K := FractionRing R
  have _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
  have _ : Module.IsTorsionFree R Q := isTorsionFree_of_projective R Q
  have _ : FiniteDimensional K (K ⊗[R] P) := finiteDimensional_tensorProduct_of_finite R K P
  have _ : FiniteDimensional K (K ⊗[R] Q) := finiteDimensional_tensorProduct_of_finite R K Q
  rcases Nat.eq_zero_or_pos (projectiveRank R P) with h0 | hpos
  · have h0Q : Module.finrank K (K ⊗[R] Q) = 0 := hrk.symm.trans h0
    have _ : Subsingleton (K ⊗[R] P) := Module.finrank_zero_iff.mp h0
    have _ : Subsingleton (K ⊗[R] Q) := Module.finrank_zero_iff.mp h0Q
    have _ : Subsingleton P := (injective_tensorProduct_mk_of_isTorsionFree R K P).subsingleton
    have _ : Subsingleton Q := (injective_tensorProduct_mk_of_isTorsionFree R K Q).subsingleton
    exact ⟨{
      toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ Subsingleton.elim _ _, map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩
  · have hposQ : 0 < Module.finrank K (K ⊗[R] Q) := by
      rw [← projectiveRank_def, ← hrk]
      exact hpos
    have hΛP := isLattice_range_tensorProduct_mk_of_finite R K P
    have hΛQ := isLattice_range_tensorProduct_mk_of_finite R K Q
    obtain ⟨JP, hJP_cls, ⟨eP⟩⟩ := (Submodule.IsLattice.exists_linearEquiv_fin_prod_fractionalIdeal
      hΛP) hpos
    obtain ⟨JQ, hJQ_cls, ⟨eQ⟩⟩ := (Submodule.IsLattice.exists_linearEquiv_fin_prod_fractionalIdeal
      hΛQ) hposQ
    have hmk_eq : ClassGroup.mk K JP = ClassGroup.mk K JQ := by
      rw [hJP_cls, hJQ_cls]
      simpa [moduleSteinitzClass_of_finite P, moduleSteinitzClass_of_finite Q] using hcls
    have hsub : Module.finrank K (K ⊗[R] P) - 1 = Module.finrank K (K ⊗[R] Q) - 1 :=
      congrArg (· - 1) hrk
    let eFree := LinearEquiv.funCongrLeft R R (finCongr hsub.symm)
    let eIdeal := fractionalIdealLinearEquivOfMkEq hmk_eq
    exact ⟨(toTensorLatticeLinearEquiv R K P).trans
      (eP.trans ((eFree.prodCongr eIdeal).trans
        (eQ.symm.trans (toTensorLatticeLinearEquiv R K Q).symm)))⟩

/-- Canonical model `(Fin m → R) × I` realizing rank `m + 1` and Steinitz class `ClassGroup.mk0 I`
(`\label{def:qfg-projective-rank-steinitz-class}`). -/
def steinitzModelObj (R : Type u) [CommRing R] [IsDedekindDomain R] (m : ℕ) (I : (Ideal R)⁰) :
    (TauCeti.finiteProjectiveModules R).FullSubcategory :=
  have _ : Module.Finite R (I : Ideal R) := Module.IsNoetherian.finite R (I : Ideal R)
  have _ : Module.IsTorsionFree R (I : Ideal R) :=
    Function.Injective.moduleIsTorsionFree (I : Ideal R).subtype (I : Ideal R).injective_subtype
      (I : Ideal R).subtype.map_smul
  have _ : Module.Projective R (I : Ideal R) := Module.projective_of_finite_of_isTorsionFree R
  ⟨ModuleCat.of R ((Fin m → R) × (I : Ideal R)),
    TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩

scoped instance instModuleFinite_steinitzModelObj {R : Type u} [CommRing R] [IsDedekindDomain R]
    (m : ℕ) (I : (Ideal R)⁰) : Module.Finite R (steinitzModelObj R m I).obj :=
  (TauCeti.finiteProjectiveModules_iff.mp (steinitzModelObj R m I).property).1

scoped instance instModuleProjective_steinitzModelObj {R : Type u} [CommRing R]
    [IsDedekindDomain R] (m : ℕ) (I : (Ideal R)⁰) :
    Module.Projective R (steinitzModelObj R m I).obj :=
  (TauCeti.finiteProjectiveModules_iff.mp (steinitzModelObj R m I).property).2

@[simp]
theorem projectiveRank_steinitzModelObj {R : Type u} [CommRing R] [IsDedekindDomain R]
    (m : ℕ) (I : (Ideal R)⁰) :
    projectiveRank R (steinitzModelObj R m I).obj = m + 1 := by
  have _ : Module.Finite R (I : Ideal R) := Module.IsNoetherian.finite R (I : Ideal R)
  change projectiveRank R ((Fin m → R) × (I : Ideal R)) = m + 1
  rw [projectiveRank_prod, projectiveRank_fin_fun, projectiveRank_ideal]

@[simp]
theorem moduleSteinitzClass_steinitzModelObj {R : Type u} [CommRing R] [IsDedekindDomain R]
    (m : ℕ) (I : (Ideal R)⁰) :
    moduleSteinitzClass R (steinitzModelObj R m I).obj = ClassGroup.mk0 I := by
  have _ : Module.Finite R (I : Ideal R) := Module.IsNoetherian.finite R (I : Ideal R)
  change moduleSteinitzClass R ((Fin m → R) × (I : Ideal R)) = ClassGroup.mk0 I
  rw [moduleSteinitzClass_prod, moduleSteinitzClass_fin_fun, one_mul, moduleSteinitzClass_ideal]

/-- Every pair `(r, c)` with `r ≥ 1` and `c : ClassGroup R` is realized by a finitely generated
projective `R`-module (`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem exists_projective_of_rank_and_steinitzClass
    (R : Type u) [CommRing R] [IsDedekindDomain R] {r : ℕ} (hr : 1 ≤ r) (c : ClassGroup R) :
    ∃ P : (TauCeti.finiteProjectiveModules R).FullSubcategory,
      projectiveRank R P.obj = r ∧ moduleSteinitzClass R P.obj = c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  refine ⟨steinitzModelObj R (r - 1) I, ?_, moduleSteinitzClass_steinitzModelObj (r - 1) I⟩
  rw [projectiveRank_steinitzModelObj]
  omega

/-! ### 2. Split exact structure of `K_0(R)` and `ReducedProjectiveK0 R` -/

/-- Additive invariant on `SplitK0` sending `P` to `projectiveRank R P.obj` in `ℤ`. -/
noncomputable def dedekindRankSplitInvariant (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.SplitK0.AdditiveInvariant (TauCeti.finiteProjectiveModules R).FullSubcategory ℤ where
  obj P := (projectiveRank R P.obj : ℤ)
  map_iso _ _ e :=
    congrArg Nat.cast
      (projectiveRank_congr ((TauCeti.finiteProjectiveModules R).ι.mapIso e).toLinearEquiv)
  map_biprod P Q := by
    have h := (projectiveRank_congr (TauCeti.FiniteProjectiveModules.biprodLinearEquiv P Q)).trans
      (projectiveRank_prod P.obj Q.obj)
    exact_mod_cast h

/-- Rank homomorphism `K_0(R) →+ ℤ` over a Dedekind domain `R`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
noncomputable def dedekindRankHom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+ ℤ :=
  (TauCeti.SplitK0.lift.{u, u, u + 1, 0} (dedekindRankSplitInvariant R)).comp
    (TauCeti.finiteProjectiveModulesFromSplitEquiv R).symm.toAddMonoidHom

@[simp]
theorem dedekindRankHom_of {R : Type u} [CommRing R] [IsDedekindDomain R]
    (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    dedekindRankHom R (TauCeti.ExactK0.of.{u, u, u + 1} P) = (projectiveRank R P.obj : ℤ) := by
  change TauCeti.SplitK0.lift.{u, u, u + 1, 0} (dedekindRankSplitInvariant R)
    ((TauCeti.finiteProjectiveModulesFromSplitEquiv R).symm
      (TauCeti.ExactK0.of.{u, u, u + 1} P)) = _
  rw [TauCeti.finiteProjectiveModulesFromSplitEquiv_symm_of, TauCeti.SplitK0.lift_of]
  rfl

theorem dedekindRankHom_freeUnitObj (R : Type u) [CommRing R] [IsDedekindDomain R] :
    dedekindRankHom R (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj R)) = 1 := by
  rw [dedekindRankHom_of]
  have hrk :=
    projectiveRank_congr (CategoryTheory.eqToIso (TauCeti.freeUnitObj_obj R)).toLinearEquiv
  rw [hrk, projectiveRank_self, Nat.cast_one]

@[simp]
theorem dedekindRankHom_comp_freeClassHom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    (dedekindRankHom R).comp (TauCeti.freeClassHom R) = AddMonoidHom.id ℤ := by
  refine AddMonoidHom.ext_int ?_
  rw [AddMonoidHom.comp_apply, TauCeti.freeClassHom_one, dedekindRankHom_freeUnitObj,
    AddMonoidHom.id_apply]

theorem dedekindRankHom_freeClassHom (R : Type u) [CommRing R] [IsDedekindDomain R] (m : ℤ) :
    dedekindRankHom R (TauCeti.freeClassHom R m) = m :=
  DFunLike.congr_fun (dedekindRankHom_comp_freeClassHom R) m

/-- Additive invariant on `SplitK0` sending `P` to `Additive.ofMul (moduleSteinitzClass R P.obj)`.
-/
noncomputable def steinitzSplitInvariant (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.SplitK0.AdditiveInvariant
      (TauCeti.finiteProjectiveModules R).FullSubcategory (Additive (ClassGroup R)) where
  obj P := Additive.ofMul (moduleSteinitzClass R P.obj)
  map_iso _ _ e :=
    congrArg Additive.ofMul
      (moduleSteinitzClass_congr ((TauCeti.finiteProjectiveModules R).ι.mapIso e).toLinearEquiv)
  map_biprod P Q := by
    have h := (moduleSteinitzClass_congr
      (TauCeti.FiniteProjectiveModules.biprodLinearEquiv P Q)).trans
      (moduleSteinitzClass_prod P.obj Q.obj)
    rw [h, ofMul_mul]

/-- Steinitz determinant homomorphism `K_0(R) →+ Additive (ClassGroup R)` over a Dedekind domain
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
noncomputable def steinitzK0Hom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+
      Additive (ClassGroup R) :=
  (TauCeti.SplitK0.lift.{u, u, u + 1, u} (steinitzSplitInvariant R)).comp
    (TauCeti.finiteProjectiveModulesFromSplitEquiv R).symm.toAddMonoidHom

@[simp]
theorem steinitzK0Hom_of {R : Type u} [CommRing R] [IsDedekindDomain R]
    (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    steinitzK0Hom R (TauCeti.ExactK0.of.{u, u, u + 1} P) =
      Additive.ofMul (moduleSteinitzClass R P.obj) := by
  change TauCeti.SplitK0.lift.{u, u, u + 1, u} (steinitzSplitInvariant R)
    ((TauCeti.finiteProjectiveModulesFromSplitEquiv R).symm
      (TauCeti.ExactK0.of.{u, u, u + 1} P)) = _
  rw [TauCeti.finiteProjectiveModulesFromSplitEquiv_symm_of, TauCeti.SplitK0.lift_of]
  rfl

theorem steinitzK0Hom_freeUnitObj (R : Type u) [CommRing R] [IsDedekindDomain R] :
    steinitzK0Hom R (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj R)) = 0 := by
  rw [steinitzK0Hom_of]
  have hcls := moduleSteinitzClass_congr
    (CategoryTheory.eqToIso (TauCeti.freeUnitObj_obj R)).toLinearEquiv
  rw [hcls, moduleSteinitzClass_self, ofMul_one]

/-- Descended Steinitz homomorphism `ReducedProjectiveK0 R →+ Additive (ClassGroup R)`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
noncomputable def reducedK0ToClassGroupHom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.ReducedProjectiveK0 R →+ Additive (ClassGroup R) :=
  TauCeti.ReducedProjectiveK0.lift (steinitzK0Hom R) (steinitzK0Hom_freeUnitObj R)

@[simp]
theorem reducedK0ToClassGroupHom_mk {R : Type u} [CommRing R] [IsDedekindDomain R]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    reducedK0ToClassGroupHom R (TauCeti.ReducedProjectiveK0.mk R x) = steinitzK0Hom R x :=
  TauCeti.ReducedProjectiveK0.lift_mk (steinitzK0Hom R) (steinitzK0Hom_freeUnitObj R) x

/-- Reduced `K_0` class of `steinitzModelObj R 0 I` depends only on `ClassGroup.mk0 I`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem reducedClass_steinitzModelObj_zero_congr {R : Type u} [CommRing R]
    [IsDedekindDomain R] {I J : (Ideal R)⁰} (hIJ : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I)) =
      TauCeti.ReducedProjectiveK0.mk R
        (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 J)) := by
  obtain ⟨e⟩ := (nonempty_linearEquiv_iff_rank_and_steinitzClass
    (steinitzModelObj R 0 I).obj (steinitzModelObj R 0 J).obj).mpr
    ⟨by rw [projectiveRank_steinitzModelObj, projectiveRank_steinitzModelObj],
      by rw [moduleSteinitzClass_steinitzModelObj, moduleSteinitzClass_steinitzModelObj, hIJ]⟩
  congr 1
  exact TauCeti.ExactK0.of_congr (ObjectProperty.isoMk _ e.toModuleIso)

/-- Decomposition `[R^m × I] = m [R] + [I]` in `K_0(R)` (`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem exactK0_steinitzModelObj_eq {R : Type u} [CommRing R] [IsDedekindDomain R]
    (m : ℕ) (I : (Ideal R)⁰) :
    (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R m I) :
        TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
      TauCeti.freeClassHom R (m : ℤ) +
        TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I) := by
  let Fm : (TauCeti.finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R (Fin m → R),
      TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  let e0 : (steinitzModelObj R 0 I).obj ≃ₗ[R] (I : Ideal R) :=
    { toFun := fun p ↦ p.2
      invFun := fun y ↦ (0, y)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl
      right_inv := fun _ ↦ rfl }
  let eProd : (steinitzModelObj R m I).obj ≃ₗ[R] Fm.obj × (steinitzModelObj R 0 I).obj :=
    (LinearEquiv.refl R (Fin m → R)).prodCongr e0.symm
  let eUnit : (TauCeti.freeUnitObj R).obj ≃ₗ[R] R :=
    (CategoryTheory.eqToIso (TauCeti.freeUnitObj_obj R)).toLinearEquiv
  have hsplit_add : TauCeti.SplitK0.of.{u} (steinitzModelObj R m I) =
      TauCeti.SplitK0.of.{u} Fm + TauCeti.SplitK0.of.{u} (steinitzModelObj R 0 I) :=
    TauCeti.SplitK0.of_eq_add_of_linearEquiv_prod eProd
  have hsplit_free : TauCeti.SplitK0.of.{u} Fm =
      m • TauCeti.SplitK0.of.{u} (TauCeti.freeUnitObj R) :=
    TauCeti.SplitK0.of_eq_nsmul_of_linearEquiv_fin (LinearEquiv.refl R (Fin m → R)) eUnit
  rw [hsplit_free] at hsplit_add
  have hex := congrArg (TauCeti.finiteProjectiveModulesFromSplitEquiv R) hsplit_add
  simpa [TauCeti.freeClassHom_apply, natCast_zsmul] using hex

/-- Inverse homomorphism `Additive (ClassGroup R) →+ ReducedProjectiveK0 R` sending
`ClassGroup.mk0 I` to the reduced class of `I` (`\label{thm:qfg-steinitz-k0-dedekind}`). -/
noncomputable def classGroupToReducedK0Hom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Additive (ClassGroup R) →+ TauCeti.ReducedProjectiveK0 R where
  toFun c :=
    TauCeti.ReducedProjectiveK0.mk R
      (TauCeti.ExactK0.of.{u, u, u + 1}
        (steinitzModelObj R 0 (Function.surjInv ClassGroup.mk0_surjective (Additive.toMul c))))
  map_zero' := by
    have h1 : ClassGroup.mk0 (1 : (Ideal R)⁰) = 1 := map_one ClassGroup.mk0
    have hsurj : ClassGroup.mk0
        (Function.surjInv ClassGroup.mk0_surjective
          (Additive.toMul (0 : Additive (ClassGroup R)))) =
        ClassGroup.mk0 (1 : (Ideal R)⁰) := by
      rw [toMul_zero, Function.surjInv_eq ClassGroup.mk0_surjective 1, h1]
    rw [reducedClass_steinitzModelObj_zero_congr hsurj]
    let eUnit : (TauCeti.freeUnitObj R).obj ≃ₗ[R] R :=
      (CategoryTheory.eqToIso (TauCeti.freeUnitObj_obj R)).toLinearEquiv
    obtain ⟨e⟩ := (nonempty_linearEquiv_iff_rank_and_steinitzClass
      (steinitzModelObj R 0 (1 : (Ideal R)⁰)).obj (TauCeti.freeUnitObj R).obj).mpr
      ⟨by
        rw [projectiveRank_steinitzModelObj, projectiveRank_congr eUnit, projectiveRank_self],
      by
        rw [moduleSteinitzClass_steinitzModelObj, h1, moduleSteinitzClass_congr eUnit,
          moduleSteinitzClass_self]⟩
    have heq : (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 (1 : (Ideal R)⁰)) :
          TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
        TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj R) :=
      TauCeti.ExactK0.of_congr (ObjectProperty.isoMk _ e.toModuleIso)
    rw [heq, TauCeti.ReducedProjectiveK0.mk_freeUnitObj]
  map_add' c₁ c₂ := by
    let I₁ := Function.surjInv ClassGroup.mk0_surjective (Additive.toMul c₁)
    let I₂ := Function.surjInv ClassGroup.mk0_surjective (Additive.toMul c₂)
    let I₁₂ := Function.surjInv ClassGroup.mk0_surjective (Additive.toMul (c₁ + c₂))
    have hmul : ClassGroup.mk0 I₁₂ = ClassGroup.mk0 (I₁ * I₂) := by
      rw [Function.surjInv_eq ClassGroup.mk0_surjective, toMul_add, map_mul,
        Function.surjInv_eq ClassGroup.mk0_surjective,
        Function.surjInv_eq ClassGroup.mk0_surjective]
    change TauCeti.ReducedProjectiveK0.mk R
        (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I₁₂)) =
      TauCeti.ReducedProjectiveK0.mk R
        (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I₁)) +
      TauCeti.ReducedProjectiveK0.mk R
        (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I₂))
    rw [reducedClass_steinitzModelObj_zero_congr hmul]
    let X₁₂ : (TauCeti.finiteProjectiveModules R).FullSubcategory :=
      ⟨ModuleCat.of R ((steinitzModelObj R 0 I₁).obj × (steinitzModelObj R 0 I₂).obj),
        TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
    obtain ⟨e⟩ := (nonempty_linearEquiv_iff_rank_and_steinitzClass
      (steinitzModelObj R 1 (I₁ * I₂)).obj X₁₂.obj).mpr
      ⟨by
        change projectiveRank R (steinitzModelObj R 1 (I₁ * I₂)).obj =
          projectiveRank R ((steinitzModelObj R 0 I₁).obj × (steinitzModelObj R 0 I₂).obj)
        rw [projectiveRank_steinitzModelObj, projectiveRank_prod,
          projectiveRank_steinitzModelObj, projectiveRank_steinitzModelObj],
      by
        change moduleSteinitzClass R (steinitzModelObj R 1 (I₁ * I₂)).obj =
          moduleSteinitzClass R ((steinitzModelObj R 0 I₁).obj × (steinitzModelObj R 0 I₂).obj)
        rw [moduleSteinitzClass_steinitzModelObj, moduleSteinitzClass_prod,
          moduleSteinitzClass_steinitzModelObj, moduleSteinitzClass_steinitzModelObj, map_mul]⟩
    have hX_eq : (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 1 (I₁ * I₂)) :
          TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
        TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I₁) +
          TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I₂) := by
      have h1 : (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 1 (I₁ * I₂)) :
            TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
          TauCeti.ExactK0.of.{u, u, u + 1} X₁₂ :=
        TauCeti.ExactK0.of_congr (ObjectProperty.isoMk _ e.toModuleIso)
      have h2 : TauCeti.SplitK0.of.{u} X₁₂ =
          TauCeti.SplitK0.of.{u} (steinitzModelObj R 0 I₁) +
            TauCeti.SplitK0.of.{u} (steinitzModelObj R 0 I₂) :=
        TauCeti.SplitK0.of_eq_add_of_linearEquiv_prod (LinearEquiv.refl R _)
      have h3 : (TauCeti.ExactK0.of.{u, u, u + 1} X₁₂ :
            TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
          TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I₁) +
            TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I₂) := by
        simpa only [map_add, TauCeti.finiteProjectiveModulesFromSplitEquiv_of] using
          congrArg (TauCeti.finiteProjectiveModulesFromSplitEquiv R) h2
      exact h1.trans h3
    have hmk := congrArg (TauCeti.ReducedProjectiveK0.mk R)
      ((exactK0_steinitzModelObj_eq 1 (I₁ * I₂)).symm.trans hX_eq)
    simpa [map_add] using hmk

/-- **Steinitz Isomorphism for Reduced `K_0`**: over any Dedekind domain `R`, the Steinitz
determinant induces `ReducedProjectiveK0 R ≃+ Additive (ClassGroup R)`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
noncomputable def reducedProjectiveK0DedekindEquiv (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.ReducedProjectiveK0 R ≃+ Additive (ClassGroup R) :=
  AddMonoidHom.toAddEquiv (reducedK0ToClassGroupHom R) (classGroupToReducedK0Hom R)
    (TauCeti.ReducedProjectiveK0.hom_ext_of fun P ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, reducedK0ToClassGroupHom_mk,
        steinitzK0Hom_of]
      rcases Nat.eq_zero_or_pos (projectiveRank R P.obj) with h0 | hpos
      · have _ : Subsingleton (FractionRing R ⊗[R] P.obj) := Module.finrank_zero_iff.mp h0
        have _ : Module.IsTorsionFree R P.obj := isTorsionFree_of_projective R P.obj
        have _ : Subsingleton P.obj :=
          (injective_tensorProduct_mk_of_isTorsionFree R (FractionRing R) P.obj).subsingleton
        let eZ : P.obj ≃ₗ[R] (Fin 0 → R) :=
          { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
            map_add' := fun _ _ ↦ Subsingleton.elim _ _
            map_smul' := fun _ _ ↦ Subsingleton.elim _ _
            left_inv := fun _ ↦ Subsingleton.elim _ _
            right_inv := fun _ ↦ Subsingleton.elim _ _ }
        have hcls1 : moduleSteinitzClass R P.obj = 1 :=
          (moduleSteinitzClass_congr eZ).trans (moduleSteinitzClass_fin_fun R 0)
        have hzero : (TauCeti.ExactK0.of.{u, u, u + 1} P :
              TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) = 0 :=
          TauCeti.ExactK0.of_eq_zero_of_isZero
            (Limits.IsZero.of_full_of_faithful_of_isZero (TauCeti.finiteProjectiveModules R).ι P
              (ModuleCat.isZero_of_subsingleton P.obj))
        rw [hcls1, ofMul_one, map_zero, hzero, map_zero]
      · let I := Function.surjInv ClassGroup.mk0_surjective (moduleSteinitzClass R P.obj)
        have hI : ClassGroup.mk0 I = moduleSteinitzClass R P.obj :=
          Function.surjInv_eq ClassGroup.mk0_surjective (moduleSteinitzClass R P.obj)
        let m : ℕ := projectiveRank R P.obj - 1
        obtain ⟨e⟩ := (nonempty_linearEquiv_iff_rank_and_steinitzClass
          P.obj (steinitzModelObj R m I).obj).mpr
          ⟨by
            rw [projectiveRank_steinitzModelObj]
            omega,
          by rw [moduleSteinitzClass_steinitzModelObj, hI]⟩
        have hP_eq : (TauCeti.ExactK0.of.{u, u, u + 1} P :
              TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
            TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R m I) :=
          TauCeti.ExactK0.of_congr (ObjectProperty.isoMk _ e.toModuleIso)
        change TauCeti.ReducedProjectiveK0.mk R
            (TauCeti.ExactK0.of.{u, u, u + 1} (steinitzModelObj R 0 I)) =
          TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of.{u, u, u + 1} P)
        rw [hP_eq, exactK0_steinitzModelObj_eq m I, map_add,
          TauCeti.ReducedProjectiveK0.mk_freeClassHom, zero_add])
    (AddMonoidHom.ext fun c ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      change reducedK0ToClassGroupHom R
          (TauCeti.ReducedProjectiveK0.mk R
            (TauCeti.ExactK0.of.{u, u, u + 1}
              (steinitzModelObj R 0
                (Function.surjInv ClassGroup.mk0_surjective (Additive.toMul c))))) = c
      rw [reducedK0ToClassGroupHom_mk, steinitzK0Hom_of, moduleSteinitzClass_steinitzModelObj,
        Function.surjInv_eq ClassGroup.mk0_surjective, ofMul_toMul])

@[simp]
theorem reducedProjectiveK0DedekindEquiv_mk {R : Type u} [CommRing R] [IsDedekindDomain R]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    reducedProjectiveK0DedekindEquiv R (TauCeti.ReducedProjectiveK0.mk R x) =
      steinitzK0Hom R x :=
  reducedK0ToClassGroupHom_mk x

/-- Canonical rank splitting `K_0(R) ≃+ ℤ × ReducedProjectiveK0 R` over a Dedekind domain `R`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
noncomputable def dedekindK0RankSplittingEquiv (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+
      ℤ × TauCeti.ReducedProjectiveK0 R :=
  let sec : TauCeti.ReducedProjectiveK0 R →+
      TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) :=
    TauCeti.ReducedProjectiveK0.lift
      (AddMonoidHom.id _ - (TauCeti.freeClassHom R).comp (dedekindRankHom R))
      (by
        rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
          dedekindRankHom_freeUnitObj, TauCeti.freeClassHom_one, sub_self])
  AddMonoidHom.toAddEquiv
    ((dedekindRankHom R).prod (TauCeti.ReducedProjectiveK0.mk R))
    ((TauCeti.freeClassHom R).coprod sec)
    (AddMonoidHom.ext fun x ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, AddMonoidHom.coprod_apply,
        AddMonoidHom.id_apply, TauCeti.ReducedProjectiveK0.lift_mk, AddMonoidHom.sub_apply,
        AddMonoidHom.id_apply, AddMonoidHom.comp_apply]
      exact add_sub_cancel _ _)
    (AddMonoidHom.ext fun ⟨m, w⟩ ↦ by
      induction w using TauCeti.ReducedProjectiveK0.induction_on with
      | mk x =>
        rw [AddMonoidHom.comp_apply, AddMonoidHom.coprod_apply, AddMonoidHom.prod_apply,
          AddMonoidHom.id_apply]
        dsimp only
        rw [TauCeti.ReducedProjectiveK0.lift_mk, AddMonoidHom.sub_apply,
          AddMonoidHom.id_apply, AddMonoidHom.comp_apply]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [map_add, map_sub, dedekindRankHom_freeClassHom, dedekindRankHom_freeClassHom,
            sub_self, add_zero]
        · dsimp only
          rw [map_add, map_sub, TauCeti.ReducedProjectiveK0.mk_freeClassHom,
            TauCeti.ReducedProjectiveK0.mk_freeClassHom, sub_zero, zero_add])

/-- **Steinitz Decomposition of `K_0(R)`**: over any Dedekind domain `R`, `(dedekindRankHom R,
steinitzK0Hom R)` is an isomorphism `K_0(R) ≃+ ℤ × Additive (ClassGroup R)`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
noncomputable def exactK0DedekindEquiv (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+
      ℤ × Additive (ClassGroup R) :=
  (dedekindK0RankSplittingEquiv R).trans
    ((AddEquiv.refl ℤ).prodCongr (reducedProjectiveK0DedekindEquiv R))

@[simp]
theorem exactK0DedekindEquiv_of {R : Type u} [CommRing R] [IsDedekindDomain R]
    (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    exactK0DedekindEquiv R (TauCeti.ExactK0.of.{u, u, u + 1} P) =
      ((projectiveRank R P.obj : ℤ), Additive.ofMul (moduleSteinitzClass R P.obj)) := by
  have happ : exactK0DedekindEquiv R (TauCeti.ExactK0.of.{u, u, u + 1} P) =
      (dedekindRankHom R (TauCeti.ExactK0.of.{u, u, u + 1} P),
        reducedProjectiveK0DedekindEquiv R
          (TauCeti.ReducedProjectiveK0.mk R (TauCeti.ExactK0.of.{u, u, u + 1} P))) := rfl
  rw [happ, dedekindRankHom_of, reducedProjectiveK0DedekindEquiv_mk, steinitzK0Hom_of]

/-- Injectivity of `freeClassHom R` over any Dedekind domain `R`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem freeClassHom_injective_of_dedekind (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Function.Injective (TauCeti.freeClassHom R) :=
  Function.LeftInverse.injective (dedekindRankHom_freeClassHom R)

/-- Surjectivity of `steinitzK0Hom R` over any Dedekind domain `R`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem steinitzK0Hom_surjective (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Function.Surjective (steinitzK0Hom R) := by
  intro c
  obtain ⟨w, rfl⟩ := (reducedProjectiveK0DedekindEquiv R).surjective c
  obtain ⟨x, rfl⟩ := TauCeti.ReducedProjectiveK0.mk_surjective R w
  exact ⟨x, (reducedProjectiveK0DedekindEquiv_mk x).symm⟩

/-- Exactness of `0 → ℤ →[freeClassHom] K_0(R) →[steinitzK0Hom] Additive (ClassGroup R) → 0`
(`\label{thm:qfg-steinitz-k0-dedekind}`). -/
theorem exact_freeClassHom_steinitzK0Hom (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Function.Exact (TauCeti.freeClassHom R) (steinitzK0Hom R) := by
  intro x
  change steinitzK0Hom R x = 0 ↔ x ∈ (TauCeti.freeClassHom R).range
  rw [← reducedProjectiveK0DedekindEquiv_mk,
    map_eq_zero_iff _ (reducedProjectiveK0DedekindEquiv R).injective,
    TauCeti.ReducedProjectiveK0.mk_eq_zero_iff]

/-! ### 3. Unconditional finite generation of `K_0(𝓞 F)` for every number field `F` -/

/-- Setoid of `R`-linear isomorphism on finitely generated projective `R`-modules of fixed rank `r`
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
def rankProjectiveSetoid (R : Type u) [CommRing R] (r : ℕ) :
    Setoid {P : (TauCeti.finiteProjectiveModules R).FullSubcategory //
      projectiveRank R P.obj = r} where
  r P Q := Nonempty (P.1.obj ≃ₗ[R] Q.1.obj)
  iseqv :=
    { refl := fun P ↦ ⟨LinearEquiv.refl R P.1.obj⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Type of `R`-linear isomorphism classes of finitely generated projective `R`-modules of rank `r`
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
def RankProjectiveIsoClass (R : Type u) [CommRing R] (r : ℕ) :
    Type (u + 1) :=
  Quotient (rankProjectiveSetoid R r)

/-- Isomorphism classes of rank-`0` finitely generated projective modules form a singleton type
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
noncomputable def rankZeroProjectiveIsoClassEquivUnit (R : Type u) [CommRing R]
    [IsDomain R] : RankProjectiveIsoClass R 0 ≃ Unit where
  toFun _ := ()
  invFun _ :=
    Quotient.mk (rankProjectiveSetoid R 0)
      ⟨⟨ModuleCat.of R (Fin 0 → R),
          TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩,
        projectiveRank_fin_fun R 0⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h P =>
      apply Quotient.sound
      have h0 : Module.finrank (FractionRing R) (FractionRing R ⊗[R] P.1.obj) = 0 := P.2
      have _ : Subsingleton (FractionRing R ⊗[R] P.1.obj) := Module.finrank_zero_iff.mp h0
      have _ : Module.IsTorsionFree R P.1.obj := isTorsionFree_of_projective R P.1.obj
      have _ : Subsingleton P.1.obj :=
        (injective_tensorProduct_mk_of_isTorsionFree R (FractionRing R) P.1.obj).subsingleton
      exact ⟨{
        toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ Subsingleton.elim _ _, map_smul' := fun _ _ ↦ Subsingleton.elim _ _
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩
  right_inv _ := rfl

/-- Every finitely generated projective `R`-module of positive rank `m + 1` is isomorphic to its
canonical Steinitz model (`\label{thm:qfg-quillen-k0-finite-generation}`). -/
theorem nonempty_steinitzModelObj_surjInv_linearEquiv {R : Type u} [CommRing R]
    [IsDedekindDomain R] (m : ℕ)
    (P : {P : (TauCeti.finiteProjectiveModules R).FullSubcategory //
      projectiveRank R P.obj = m + 1}) :
    Nonempty
      ((steinitzModelObj R m
          (Function.surjInv ClassGroup.mk0_surjective (moduleSteinitzClass R P.1.obj))).obj ≃ₗ[R]
        P.1.obj) := by
  let I := Function.surjInv ClassGroup.mk0_surjective (moduleSteinitzClass R P.1.obj)
  have hI : ClassGroup.mk0 I = moduleSteinitzClass R P.1.obj :=
    Function.surjInv_eq ClassGroup.mk0_surjective (moduleSteinitzClass R P.1.obj)
  have hP : Module.Finite R P.1.obj ∧ Module.Projective R P.1.obj :=
    TauCeti.finiteProjectiveModules_iff.mp P.1.property
  have _ : Module.Finite R P.1.obj := hP.1
  have _ : Module.Projective R P.1.obj := hP.2
  exact (nonempty_linearEquiv_iff_rank_and_steinitzClass (R := R)
    (steinitzModelObj R m I).obj P.1.obj).mpr
    ⟨(projectiveRank_steinitzModelObj m I).trans P.2.symm,
      (moduleSteinitzClass_steinitzModelObj m I).trans hI⟩

/-- For every `m : ℕ`, isomorphism classes of finitely generated projective `R`-modules of positive
rank `m + 1` are in canonical bijection with `ClassGroup R` via `moduleSteinitzClass`
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
noncomputable def rankPosProjectiveIsoClassEquivClassGroup (R : Type u) [CommRing R]
    [IsDedekindDomain R] (m : ℕ) : RankProjectiveIsoClass R (m + 1) ≃ ClassGroup R where
  toFun := Quotient.lift (fun P ↦ moduleSteinitzClass R P.1.obj) fun _ _ ⟨e⟩ ↦
    moduleSteinitzClass_congr e
  invFun c :=
    Quotient.mk (rankProjectiveSetoid R (m + 1))
      ⟨steinitzModelObj R m (Function.surjInv ClassGroup.mk0_surjective c),
        projectiveRank_steinitzModelObj m _⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h P => exact Quotient.sound (nonempty_steinitzModelObj_surjInv_linearEquiv m P)
  right_inv c := by
    change moduleSteinitzClass R
      (steinitzModelObj R m (Function.surjInv ClassGroup.mk0_surjective c)).obj = c
    rw [moduleSteinitzClass_steinitzModelObj, Function.surjInv_eq ClassGroup.mk0_surjective]

/-- For every number field `F` and rank `r : ℕ`, there are only finitely many `𝓞 F`-linear
isomorphism classes of finitely generated projective `𝓞 F`-modules of rank `r`
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
theorem finite_rankProjectiveIsoClass_ringOfIntegers (F : Type u) [Field F] [NumberField F]
    (r : ℕ) : Finite (RankProjectiveIsoClass (𝓞 F) r) := by
  cases r with
  | zero => exact Finite.of_equiv Unit (rankZeroProjectiveIsoClassEquivUnit (𝓞 F)).symm
  | succ m =>
    exact Finite.of_equiv (ClassGroup (𝓞 F))
      (rankPosProjectiveIsoClassEquivClassGroup (𝓞 F) m).symm

/-- For every number field `F` and `m : ℕ`, the number of `𝓞 F`-linear isomorphism classes of
finitely generated projective `𝓞 F`-modules of rank `m + 1` equals `NumberField.classNumber F`
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
theorem natCard_rankPosProjectiveIsoClass_ringOfIntegers (F : Type u) [Field F] [NumberField F]
    (m : ℕ) : Nat.card (RankProjectiveIsoClass (𝓞 F) (m + 1)) = NumberField.classNumber F := by
  rw [Nat.card_congr (rankPosProjectiveIsoClassEquivClassGroup (𝓞 F) m), Nat.card_eq_fintype_card]
  rfl

/-- For every number field `F`, `ReducedProjectiveK0 (𝓞 F)` is finite
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
theorem finite_reducedProjectiveK0_ringOfIntegers (F : Type u) [Field F] [NumberField F] :
    Finite (TauCeti.ReducedProjectiveK0 (𝓞 F)) :=
  Finite.of_equiv (Additive (ClassGroup (𝓞 F)))
    (reducedProjectiveK0DedekindEquiv (𝓞 F)).symm.toEquiv

/-- The cardinality of `ReducedProjectiveK0 (𝓞 F)` equals `NumberField.classNumber F`
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
theorem natCard_reducedProjectiveK0_ringOfIntegers (F : Type u) [Field F] [NumberField F] :
    Nat.card (TauCeti.ReducedProjectiveK0 (𝓞 F)) = NumberField.classNumber F := by
  rw [Nat.card_congr (reducedProjectiveK0DedekindEquiv (𝓞 F)).toEquiv,
    Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card]
  rfl

/-- **Unconditional Finite Generation of `K_0(𝓞 F)`** (`i = 0` of Quillen's Finite Generation
Theorem): for every number field `F`, `K_0(𝓞 F)` is a finitely generated abelian group
(`\label{thm:qfg-quillen-k0-finite-generation}`). -/
theorem fg_exactK0_ringOfIntegers (F : Type u) [Field F] [NumberField F] :
    AddGroup.FG (TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 F))) := by
  have _ : Finite (Additive (ClassGroup (𝓞 F))) :=
    Finite.of_equiv (ClassGroup (𝓞 F)) Additive.ofMul
  have _ : AddGroup.FG (Additive (ClassGroup (𝓞 F))) := inferInstance
  have _ : AddGroup.FG (ℤ × Additive (ClassGroup (𝓞 F))) := inferInstance
  exact (isAddFG_congr (exactK0DedekindEquiv (𝓞 F))).mpr inferInstance

/-! ### 4. Concrete quadratic class-group witnesses and Steinitz sharpness -/

/-- For `F = ℚ`, `ReducedProjectiveK0 (𝓞 ℚ)` is trivial of cardinality `1`
(`\label{prop:qfg-k0-witnesses-sharpness}`). -/
theorem natCard_reducedProjectiveK0_rat :
    Nat.card (TauCeti.ReducedProjectiveK0 (𝓞 ℚ)) = 1 :=
  (natCard_reducedProjectiveK0_ringOfIntegers ℚ).trans Rat.classNumber_eq

/-- For `F = ℚ(√-5)`, `ReducedProjectiveK0 (𝓞 F)` has cardinality `2`, witnessing nontrivial
2-torsion in `K_0(𝓞 F) ≃+ ℤ × Cl(𝓞 F)` (`\label{prop:qfg-k0-witnesses-sharpness}`). -/
theorem natCard_reducedProjectiveK0_sqrtNegFive :
    Nat.card (TauCeti.ReducedProjectiveK0 (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) = 2 :=
  (natCard_reducedProjectiveK0_ringOfIntegers (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)).trans
    TauCeti.NumberField.SqrtNegFive.classNumber_eq_two

/-- The prime ideal `(2, ω - 1)` above `2` in `𝓞(ℚ(√-5))` is nonzero
(`\label{prop:qfg-k0-witnesses-sharpness}`). -/
theorem sqrtNegFive_ramifiedIdeal_mem_nonZeroDivisors :
    let hsq : Squarefree (-5 : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
    let e := QuadraticAlgebra.ringOfIntegersEquiv hsq (by decide)
    ((Ideal.span {2, QuadraticAlgebra.omega - 1} :
        Ideal (QuadraticAlgebra ℤ (-5) 0)).map e.symm.toRingHom) ∈
      (Ideal (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))⁰ := by
  intro hsq e
  have h2_mem : (2 : 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) ∈
      (Ideal.span {2, QuadraticAlgebra.omega - 1} :
        Ideal (QuadraticAlgebra ℤ (-5) 0)).map e.symm.toRingHom := by
    have h := Ideal.mem_map_of_mem e.symm.toRingHom
      (Ideal.subset_span (by simp) :
        (2 : QuadraticAlgebra ℤ (-5) 0) ∈ Ideal.span {2, QuadraticAlgebra.omega - 1})
    have h2eq : e.symm.toRingHom 2 = (2 : 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) :=
      map_ofNat e.symm.toRingHom 2
    rwa [h2eq] at h
  exact mem_nonZeroDivisors_of_ne_zero fun hbot ↦
    two_ne_zero (Ideal.mem_bot.mp (hbot ▸ h2_mem))

/-- Nonzero ramified prime ideal `(2, √-5 - 1)` in `𝓞(ℚ(√-5))`
(`\label{prop:qfg-k0-witnesses-sharpness}`). -/
noncomputable def sqrtNegFiveRamifiedIdeal :
    (Ideal (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))⁰ :=
  let hsq : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  let e := QuadraticAlgebra.ringOfIntegersEquiv hsq (by decide)
  ⟨(Ideal.span {2, QuadraticAlgebra.omega - 1} :
      Ideal (QuadraticAlgebra ℤ (-5) 0)).map e.symm.toRingHom,
    sqrtNegFive_ramifiedIdeal_mem_nonZeroDivisors⟩

/-- `sqrtNegFiveRamifiedIdeal` defines a nontrivial ideal class in `ClassGroup (𝓞(ℚ(√-5)))`
(`\label{prop:qfg-k0-witnesses-sharpness}`). -/
theorem classGroup_mk0_sqrtNegFiveRamifiedIdeal_ne_one :
    ClassGroup.mk0 sqrtNegFiveRamifiedIdeal ≠ 1 := by
  intro h1
  rw [ClassGroup.mk0_eq_one_iff] at h1
  let hsq : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  let e := QuadraticAlgebra.ringOfIntegersEquiv hsq (by decide)
  have hprin₀ := h1.map_ringHom e.toRingHom
  have hmap_eq : (sqrtNegFiveRamifiedIdeal :
        Ideal (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))).map e.toRingHom =
      Ideal.span {2, QuadraticAlgebra.omega - 1} := by
    change ((Ideal.span {2, QuadraticAlgebra.omega - 1}).map e.symm.toRingHom).map
        e.toRingHom = _
    rw [Ideal.map_map]
    have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ e.apply_symm_apply z
    rw [hid, Ideal.map_id]
  rw [hmap_eq] at hprin₀
  exact TauCeti.NumberField.SqrtNegFive.not_isPrincipal_span_two_omega_sub_one hprin₀

/-- Free rank-`1` isomorphism class in `RankProjectiveIsoClass (𝓞(ℚ(√-5))) 1`
(`\label{prop:qfg-k0-witnesses-sharpness}`). -/
def sqrtNegFiveTrivialRankOneClass :
    RankProjectiveIsoClass (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1 :=
  Quotient.mk (rankProjectiveSetoid _ 1)
    ⟨steinitzModelObj _ 0 1, projectiveRank_steinitzModelObj 0 1⟩

/-- Non-free rank-`1` isomorphism class in `RankProjectiveIsoClass (𝓞(ℚ(√-5))) 1` represented by
`sqrtNegFiveRamifiedIdeal` (`\label{prop:qfg-k0-witnesses-sharpness}`). -/
noncomputable def sqrtNegFiveRamifiedRankOneClass :
    RankProjectiveIsoClass (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1 :=
  Quotient.mk (rankProjectiveSetoid _ 1)
    ⟨steinitzModelObj _ 0 sqrtNegFiveRamifiedIdeal,
      projectiveRank_steinitzModelObj 0 sqrtNegFiveRamifiedIdeal⟩

/-- **Sharpness of the Steinitz Invariant**: the rank-`1` projective `𝓞(ℚ(√-5))`-modules
`steinitzModelObj _ 0 sqrtNegFiveRamifiedIdeal` and `steinitzModelObj _ 0 1` have equal projective
rank `1`, yet are NOT `𝓞(ℚ(√-5))`-linearly isomorphic (`\label{prop:qfg-k0-witnesses-sharpness}`).
-/
theorem not_nonempty_linearEquiv_sqrtNegFive_ramified_trivial :
    ¬ Nonempty
      ((steinitzModelObj (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 0
          sqrtNegFiveRamifiedIdeal).obj ≃ₗ[𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)]
        (steinitzModelObj (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 0 1).obj) := by
  rw [nonempty_linearEquiv_iff_rank_and_steinitzClass]
  rintro ⟨_, hcls⟩
  rw [moduleSteinitzClass_steinitzModelObj, moduleSteinitzClass_steinitzModelObj, map_one] at hcls
  exact classGroup_mk0_sqrtNegFiveRamifiedIdeal_ne_one hcls

/-- `sqrtNegFiveRamifiedRankOneClass` and `sqrtNegFiveTrivialRankOneClass` are distinct elements of
`RankProjectiveIsoClass (𝓞(ℚ(√-5))) 1` (`\label{prop:qfg-k0-witnesses-sharpness}`). -/
theorem sqrtNegFiveRamifiedRankOneClass_ne_trivial :
    sqrtNegFiveRamifiedRankOneClass ≠ sqrtNegFiveTrivialRankOneClass := by
  intro h
  exact not_nonempty_linearEquiv_sqrtNegFive_ramified_trivial (Quotient.exact h)

end NumberTheory.KTheory.QuillenFiniteGeneration
