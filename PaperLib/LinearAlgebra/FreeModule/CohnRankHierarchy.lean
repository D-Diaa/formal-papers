module

public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.RingTheory.OreLocalization.NonZeroDivisors
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import PaperLib.RingTheory.OreLocalization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.Tactic.FinCases

/-!
# Cohn–Lam Rank Hierarchy, Noetherian & Ore Criteria, and Column-Finite Shift Failures

Formalizes the Cohn–Lam rank invariance hierarchy for semirings and rings under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hierarchy and Criteria**: `HasStrongRankCondition`, `HasUnboundedGeneratingNumber`,
   `SRC → UGN ↔ RC → IBN` and `StablyFinite → RC → IBN` (`[Nontrivial R]`), the zero-ring
   `PUnit` sharpness witness, `HasStrongRankCondition` for nontrivial left Noetherian rings and
   left Ore domains, and ring-homomorphism/quotient inheritance.
2. **Column-Finite Endomorphisms**: `ColFiniteMatrix K` (`Module.End K (ℕ →₀ K) ≃+*
   ColFiniteMatrix K`) and one-sided shift/retract failures across all six rank/finiteness levels.
-/

public section

namespace PaperLib.LinearAlgebra.RankHierarchy

universe u v

/-! ### 1. Cohn–Lam Rank Hierarchy, Noetherian & Ore Criteria, and Preservation -/

section CohnLamHierarchy

/-- Strong rank condition predicate on a semiring `R`. -/
def HasStrongRankCondition (R : Type u) [Semiring R] : Prop := StrongRankCondition R

theorem hasStrongRankCondition_def (R : Type u) [Semiring R] :
    HasStrongRankCondition R = StrongRankCondition R := by rfl

@[simp] theorem hasStrongRankCondition_iff (R : Type u) [Semiring R] :
    HasStrongRankCondition R ↔ StrongRankCondition R := by rfl

/-- Unbounded generating number (`HasUnboundedGeneratingNumber R`): for every `n : ℕ` there exists
a finitely generated left `R`-module admitting no surjective `R`-linear map from `Fin n → R`. -/
def HasUnboundedGeneratingNumber (R : Type u) [Semiring R] : Prop :=
  ∀ n : ℕ, ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M),
    Module.Finite R M ∧ ∀ f : (Fin n → R) →ₗ[R] M, ¬ Function.Surjective f

theorem hasUnboundedGeneratingNumber_def (R : Type u) [Semiring R] :
    HasUnboundedGeneratingNumber R =
      (∀ n : ℕ, ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M),
        Module.Finite R M ∧ ∀ f : (Fin n → R) →ₗ[R] M, ¬ Function.Surjective f) := by rfl

private lemma exists_surjective_fin_of_surjective_succ {R : Type u} [Semiring R] {n : ℕ}
    (s : (Fin n → R) →ₗ[R] (Fin (n + 1) → R)) (hs : Function.Surjective s) :
    ∀ d : ℕ, ∃ g : (Fin n → R) →ₗ[R] (Fin (n + d) → R), Function.Surjective g
  | 0 => ⟨LinearMap.id, Function.surjective_id⟩
  | d + 1 => by
    obtain ⟨g, hg⟩ := exists_surjective_fin_of_surjective_succ s hs d
    let e1 := (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin d) R R)
    let e2 := (LinearEquiv.sumArrowLequivProdArrow (Fin (n + 1)) (Fin d) R R).symm.trans
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
    let e3 : (Fin (n + 1 + d) → R) ≃ₗ[R] (Fin (n + (d + 1)) → R) :=
      LinearEquiv.funCongrLeft R R (finCongr (by omega))
    exact ⟨(e3.toLinearMap ∘ₗ e2.toLinearMap ∘ₗ (s.prodMap LinearMap.id) ∘ₗ e1.toLinearMap).comp g,
      (e3.surjective.comp (e2.surjective.comp
        ((hs.prodMap Function.surjective_id).comp e1.surjective))).comp hg⟩

private lemma exists_surjective_fin_all {R : Type u} [Semiring R] {n m : ℕ} (hnm : n < m)
    (f : (Fin n → R) →ₗ[R] (Fin m → R)) (hf : Function.Surjective f) :
    ∀ k : ℕ, ∃ g : (Fin n → R) →ₗ[R] (Fin k → R), Function.Surjective g := by
  let proj : (Fin m → R) →ₗ[R] (Fin (n + 1) → R) := LinearMap.funLeft R R (Fin.castLE hnm)
  have hs : Function.Surjective (proj.comp f) :=
    (LinearMap.funLeft_surjective_of_injective R R _ (Fin.castLE_injective hnm)).comp hf
  intro k
  by_cases hk : n ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact exists_surjective_fin_of_surjective_succ (proj.comp f) hs d
  · have hkn : k ≤ n := Nat.le_of_not_le hk
    exact ⟨LinearMap.funLeft R R (Fin.castLE hkn),
      LinearMap.funLeft_surjective_of_injective R R _ (Fin.castLE_injective hkn)⟩

/-- Unbounded generating number is equivalent to having no surjective `R`-linear map
`(Fin n → R) →ₗ[R] (Fin (n + 1) → R)` for every `n : ℕ`. -/
theorem hasUnboundedGeneratingNumber_iff_forall_not_surjective_succ (R : Type u) [Semiring R] :
    HasUnboundedGeneratingNumber R ↔
      ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] (Fin (n + 1) → R)), ¬ Function.Surjective f := by
  classical
  refine ⟨fun h n f hf ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨M, _, _, _, hM⟩ := h n
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
    let e := S.equivFin.symm
    let toM : (Fin S.card → R) →ₗ[R] M :=
      { toFun := fun w ↦ ∑ i, w i • (e i : M)
        map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by simp [Finset.smul_sum, smul_smul] }
    have htoM : Function.Surjective toM := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hS, Submodule.span_le]
      exact fun m hm ↦ ⟨Pi.single (e.symm ⟨m, hm⟩) 1, by simp [toM]⟩
    obtain ⟨g, hg⟩ := exists_surjective_fin_all (Nat.lt_succ_self n) f hf S.card
    exact hM (toM.comp g) (htoM.comp hg)
  · exact ⟨Fin (n + 1) → R, inferInstance, inferInstance, inferInstance, h n⟩

/-- Over any semiring `R`, `HasUnboundedGeneratingNumber R ↔ RankCondition R`. -/
theorem hasUnboundedGeneratingNumber_iff_rankCondition (R : Type u) [Semiring R] :
    HasUnboundedGeneratingNumber R ↔ RankCondition R := by
  rw [hasUnboundedGeneratingNumber_iff_forall_not_surjective_succ]
  refine ⟨fun h ↦ ⟨fun {n m} f hf ↦ ?_⟩, fun h n f hf ↦ ?_⟩
  · by_contra! hnm
    exact h n ((LinearMap.funLeft R R (Fin.castLE hnm)).comp f)
      ((LinearMap.funLeft_surjective_of_injective R R _ (Fin.castLE_injective hnm)).comp hf)
  · have hle : n + 1 ≤ n := @RankCondition.le_of_fin_surjective R _ h n (n + 1) f hf; omega

/-- `HasUnboundedGeneratingNumber R` holds iff every `n : ℕ` admits a finitely generated `R`-module
not spanned by any `Finset` of size `≤ n`. -/
theorem hasUnboundedGeneratingNumber_iff_exists_finset_span_ne_top (R : Type u) [Semiring R] :
    HasUnboundedGeneratingNumber R ↔
      ∀ n : ℕ, ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M),
        Module.Finite R M ∧ ∀ S : Finset M, S.card ≤ n → Submodule.span R (S : Set M) ≠ ⊤ := by
  classical
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨M, _, _, hfin, hM⟩ := h n
    refine ⟨M, inferInstance, inferInstance, hfin, fun S hcard hspan ↦ ?_⟩
    by_cases hne : S.Nonempty
    · obtain ⟨s₀, _⟩ := hne
      let e := S.equivFin.symm
      let v : Fin n → M := fun i ↦ if hi : i.val < S.card then (e ⟨i.val, hi⟩ : M) else s₀
      let f : (Fin n → R) →ₗ[R] M :=
        { toFun := fun w ↦ ∑ i, w i • v i
          map_add' := fun u w ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by simp [Finset.smul_sum, smul_smul] }
      have hf : Function.Surjective f := by
        rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
        intro m hm; let idx := e.symm ⟨m, hm⟩; let i₀ : Fin n :=
          ⟨idx.val, lt_of_lt_of_le idx.isLt hcard⟩
        refine ⟨Pi.single i₀ 1, ?_⟩
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [v, i₀, idx, idx.isLt]
      exact hM f hf
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      simp only [Finset.coe_empty, Submodule.span_empty] at hspan
      have : Subsingleton M := subsingleton_iff.mpr fun x y ↦ by
        have hx : x ∈ (⊥ : Submodule R M) := hspan.symm ▸ Submodule.mem_top
        have hy : y ∈ (⊥ : Submodule R M) := hspan.symm ▸ Submodule.mem_top
        simp only [Submodule.mem_bot] at hx hy; rw [hx, hy]
      exact hM 0 fun m ↦ ⟨0, Subsingleton.elim _ m⟩
  · obtain ⟨M, _, _, hfin, hS⟩ := h n
    refine ⟨M, inferInstance, inferInstance, hfin, fun f hf ↦ ?_⟩
    let S : Finset M := Finset.univ.image fun i : Fin n ↦ f (Pi.single i 1)
    refine hS S (Finset.card_image_le.trans_eq (Finset.card_fin n)) ?_
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hf]; rintro m ⟨w, rfl⟩
    have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]; simp_rw [map_smul]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem hasUnboundedGeneratingNumber_of_hasStrongRankCondition {R : Type u} [Semiring R]
    (h : HasStrongRankCondition R) : HasUnboundedGeneratingNumber R := by
  have : StrongRankCondition R := (hasStrongRankCondition_iff R).mp h
  exact (hasUnboundedGeneratingNumber_iff_rankCondition R).mpr inferInstance

theorem rankCondition_of_hasUnboundedGeneratingNumber {R : Type u} [Semiring R]
    (h : HasUnboundedGeneratingNumber R) : RankCondition R :=
  (hasUnboundedGeneratingNumber_iff_rankCondition R).mp h

theorem invariantBasisNumber_of_rankCondition_prop {R : Type u} [Semiring R]
    (h : RankCondition R) : InvariantBasisNumber R :=
  @invariantBasisNumber_of_rankCondition R _ h

/-- Cohn–Lam hierarchy chain: `HasStrongRankCondition R → HasUnboundedGeneratingNumber R →
RankCondition R → InvariantBasisNumber R`. -/
theorem strongRank_imp_ugn_imp_rankCond_imp_ibn (R : Type u) [Semiring R] :
    (HasStrongRankCondition R → HasUnboundedGeneratingNumber R) ∧
      (HasUnboundedGeneratingNumber R → RankCondition R) ∧
      (RankCondition R → InvariantBasisNumber R) :=
  ⟨hasUnboundedGeneratingNumber_of_hasStrongRankCondition,
   rankCondition_of_hasUnboundedGeneratingNumber, invariantBasisNumber_of_rankCondition_prop⟩

theorem nontrivial_of_rankCondition {R : Type u} [Semiring R] (h : RankCondition R) :
    Nontrivial R := by
  have : InvariantBasisNumber R := @invariantBasisNumber_of_rankCondition R _ h; exact inferInstance

theorem nontrivial_of_hasUnboundedGeneratingNumber {R : Type u} [Semiring R]
    (h : HasUnboundedGeneratingNumber R) : Nontrivial R :=
  nontrivial_of_rankCondition (rankCondition_of_hasUnboundedGeneratingNumber h)

theorem nontrivial_of_hasStrongRankCondition {R : Type u} [Semiring R]
    (h : HasStrongRankCondition R) : Nontrivial R :=
  nontrivial_of_hasUnboundedGeneratingNumber
    (hasUnboundedGeneratingNumber_of_hasStrongRankCondition h)

/-- For nontrivial semirings `R`, `IsStablyFiniteRing R → RankCondition R →
InvariantBasisNumber R`. -/
theorem stablyFinite_imp_rankCondition_imp_ibn (R : Type u) [Semiring R] [Nontrivial R] :
    (IsStablyFiniteRing R → RankCondition R) ∧ (RankCondition R → InvariantBasisNumber R) :=
  ⟨fun _ ↦ inferInstance, invariantBasisNumber_of_rankCondition_prop⟩

/-- Zero-ring sharpness witness: `PUnit.{u + 1}` is stably finite yet fails all rank conditions. -/
theorem isStablyFiniteRing_punit_and_not_rankCondition :
    IsStablyFiniteRing PUnit.{u + 1} ∧ ¬ InvariantBasisNumber PUnit.{u + 1} ∧
      ¬ RankCondition PUnit.{u + 1} ∧ ¬ HasUnboundedGeneratingNumber PUnit.{u + 1} ∧
      ¬ HasStrongRankCondition PUnit.{u + 1} := by
  have hsf : IsStablyFiniteRing PUnit.{u + 1} := ⟨fun _ ↦ ⟨fun {_ _} _ ↦ Subsingleton.elim _ _⟩⟩
  have hibn : ¬ InvariantBasisNumber PUnit.{u + 1} := fun h ↦ by
    have : InvariantBasisNumber PUnit.{u + 1} := h
    exact false_of_nontrivial_of_subsingleton PUnit.{u + 1}
  exact ⟨hsf, hibn, fun h ↦ hibn (@invariantBasisNumber_of_rankCondition PUnit.{u + 1} _ h),
    fun h ↦ hibn (@invariantBasisNumber_of_rankCondition PUnit.{u + 1} _
      (rankCondition_of_hasUnboundedGeneratingNumber h)),
    fun h ↦ hibn (@invariantBasisNumber_of_rankCondition PUnit.{u + 1} _
      (rankCondition_of_hasUnboundedGeneratingNumber
        (hasUnboundedGeneratingNumber_of_hasStrongRankCondition h)))⟩

/-- Every nontrivial left Noetherian ring satisfies `HasStrongRankCondition`. -/
theorem noetherianRing_hasStrongRankCondition (R : Type u) [Ring R] [Nontrivial R]
    [IsNoetherianRing R] : HasStrongRankCondition R :=
  (hasStrongRankCondition_iff R).mpr inferInstance

/-- Every nontrivial left Ore domain satisfies `HasStrongRankCondition` via Ore common
denominators into `R[R⁰⁻¹]`. -/
theorem oreDomain_hasStrongRankCondition (R : Type u) [Ring R] [Nontrivial R]
    [NoZeroDivisors R] [OreLocalization.OreSet (nonZeroDivisors R)] :
    HasStrongRankCondition R := by
  rw [hasStrongRankCondition_iff, strongRankCondition_iff_succ]; intro n f hf
  let ι : R →+* OreLocalization (nonZeroDivisors R) R :=
    OreLocalization.numeratorRingHom (R := R) (S := nonZeroDivisors R)
  have hS : (nonZeroDivisors R : Submonoid R) ≤ nonZeroDivisorsLeft R :=
    fun _ hx ↦ (mem_nonZeroDivisors_iff.mp hx).1
  have hloc := OreLocalization.isLeftOreLocalization_numeratorRingHom hS
  let M : Matrix (Fin (n + 1)) (Fin n) R := fun i j ↦ f (Pi.single i 1) j
  have hf_eq : ∀ (w : Fin (n + 1) → R) (j : Fin n), f w j = ∑ i, w i * M i j := fun w j ↦ by
    have hw : w = ∑ i : Fin (n + 1), w i • Pi.single i (1 : R) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp [M, Finset.sum_apply, smul_eq_mul]
  let fD : (Fin (n + 1) →
    OreLocalization (nonZeroDivisors R) R) →ₗ[OreLocalization (nonZeroDivisors R) R]
      (Fin n → OreLocalization (nonZeroDivisors R) R) :=
    { toFun := fun v j ↦ ∑ i, v i * ι (M i j)
      map_add' := fun u v ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hD_not_inj : ¬ Function.Injective fD :=
    (@strongRankCondition_iff_succ (OreLocalization (nonZeroDivisors R) R) _).mp inferInstance n fD
  obtain ⟨v, hv_ne, hv_ker⟩ :
      ∃ v : Fin (n + 1) → OreLocalization (nonZeroDivisors R) R, v ≠ 0 ∧ fD v = 0 := by
    by_contra! hno; refine hD_not_inj fun u v huv ↦ sub_eq_zero.mp ?_
    by_contra hne; exact hno (u - v) hne (by rw [map_sub, huv, sub_self])
  obtain ⟨s, a, hsa⟩ := hloc.exists_common_left_denom v
  have ha_ne : a ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne; intro ha0
    have hs_ne : ι (s : R) ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero s.prop (OreLocalization.numeratorHom_inj hS (by simpa [ι] using h0))
    have ha0i : a i₀ = 0 := congrFun ha0 i₀
    exact (mul_eq_zero.mp (by rw [hsa i₀, ha0i, map_zero] : ι (s : R) * v i₀ = 0)).elim hs_ne hi₀
  have hfa : f a = 0 := by
    ext j; refine OreLocalization.numeratorHom_inj hS ?_; change ι (f a j) = ι 0
    rw [map_zero, hf_eq a j, map_sum]
    have hterm : ∀ i, ι (a i * M i j) = ι (s : R) * (v i * ι (M i j)) := fun i ↦ by
      rw [map_mul, ← hsa i, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    exact (congrArg (ι (s : R) * ·) (congrFun hv_ker j)).trans (mul_zero _)
  exact ha_ne (hf (by rw [hfa, map_zero]))

theorem rankCondition_of_ringHom {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (hS : RankCondition S) : RankCondition R := by
  rw [rankCondition_iff_matrix] at hS ⊢; intro n m f g hgf
  exact hS n m (f.map φ) (g.map φ)
    (by rw [← Matrix.map_mul, hgf, Matrix.map_one _ (map_zero _) (map_one _)])

theorem invariantBasisNumber_of_ringHom {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (hS : InvariantBasisNumber S) : InvariantBasisNumber R := by
  rw [invariantBasisNumber_iff_matrix] at hS ⊢; intro n m f g hfg hgf
  exact hS n m (f.map φ) (g.map φ)
    (by rw [← Matrix.map_mul, hfg, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← Matrix.map_mul, hgf, Matrix.map_one _ (map_zero _) (map_one _)])

theorem hasUnboundedGeneratingNumber_of_ringHom {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (hS : HasUnboundedGeneratingNumber S) : HasUnboundedGeneratingNumber R :=
  (hasUnboundedGeneratingNumber_iff_rankCondition R).mpr
    (rankCondition_of_ringHom φ ((hasUnboundedGeneratingNumber_iff_rankCondition S).mp hS))

theorem hasStrongRankCondition_of_surjective_noetherian {R : Type u} {S : Type v}
    [Ring R] [Ring S] [Nontrivial S] [IsNoetherianRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsNoetherianRing S ∧ HasStrongRankCondition S := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S φ hφ
  exact ⟨inferInstance, noetherianRing_hasStrongRankCondition S⟩

theorem hasStrongRankCondition_quotient_noetherian {R : Type u} [Ring R] [IsNoetherianRing R]
    (I : TwoSidedIdeal R) [Nontrivial I.ringCon.Quotient] :
    IsNoetherianRing I.ringCon.Quotient ∧ HasStrongRankCondition I.ringCon.Quotient :=
  hasStrongRankCondition_of_surjective_noetherian I.ringCon.mk'
    (fun q ↦ Quotient.inductionOn' q fun r ↦ ⟨r, rfl⟩)

end CohnLamHierarchy

/-! ### 2. Column-Finite Matrices and Shift Failures Across All Levels -/

noncomputable section ColFiniteEndomorphisms

/-- Column-finite `ℕ × ℕ` matrices over `K`, represented by columns `col : ℕ → (ℕ →₀ K)`. -/
@[ext]
structure ColFiniteMatrix (K : Type u) [Semiring K] where
  /-- The `j`-th column of the matrix. -/
  col : ℕ → (ℕ →₀ K)

/-- Entry `(i, j)` of a column-finite matrix `A`. -/
def ColFiniteMatrix.entry {K : Type u} [Semiring K] (A : ColFiniteMatrix K) (i j : ℕ) : K :=
  A.col j i

theorem colFiniteMatrix_entry_def {K : Type u} [Semiring K] (A : ColFiniteMatrix K) (i j : ℕ) :
    A.entry i j = A.col j i := by rfl

section ColFiniteRing

variable {K : Type u} [Semiring K]

instance instSemiringColFiniteMatrix : Semiring (ColFiniteMatrix K) where
  zero := ⟨fun _ ↦ 0⟩
  one := ⟨fun j ↦ Finsupp.single j 1⟩
  add A B := ⟨fun j ↦ A.col j + B.col j⟩
  mul A B := ⟨fun j ↦ (B.col j).sum fun k b ↦ b • A.col k⟩
  nsmul n A := ⟨fun j ↦ n • A.col j⟩
  natCast n := ⟨fun j ↦ Finsupp.single j (n : K)⟩
  npow n A := @npowRec _ ⟨⟨fun j ↦ Finsupp.single j 1⟩⟩
    ⟨fun A B ↦ ⟨fun j ↦ (B.col j).sum fun k b ↦ b • A.col k⟩⟩ n A
  add_assoc _ _ _ := by ext j i; exact add_assoc _ _ _
  zero_add _ := by ext j i; exact zero_add _
  add_zero _ := by ext j i; exact add_zero _
  nsmul_zero A := by ext j i; exact zero_smul ℕ (A.col j i)
  nsmul_succ n A := by ext j i; exact succ_nsmul (A.col j i) n
  add_comm _ _ := by ext j i; exact add_comm _ _
  mul_assoc A B C := by
    ext j i
    change ((C.col j).sum fun l c ↦ c • (B.col l).sum fun k b ↦ b • A.col k) i =
      (((C.col j).sum fun l c ↦ c • B.col l).sum fun k b ↦ b • A.col k) i
    symm
    rw [Finsupp.sum_sum_index (fun k ↦ zero_smul K (A.col k))
      (fun k b₁ b₂ ↦ add_smul b₁ b₂ (A.col k))]
    congr 1; refine Finsupp.sum_congr fun l _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun k ↦ zero_smul K (A.col k)), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun k _ ↦ smul_assoc ((C.col j) l) _ (A.col k)
  zero_mul A := by ext j i; change ((A.col j).sum fun _ b ↦ b • (0 : ℕ →₀ K)) i = 0; simp
  mul_zero A := by ext j i; change ((0 : ℕ →₀ K).sum fun k b ↦ b • A.col k) i = 0; simp
  one_mul A := by
    ext j i; change ((A.col j).sum fun k b ↦ b • Finsupp.single k (1 : K)) i = A.col j i
    have hs : (A.col j).sum (fun k b ↦ b • Finsupp.single k (1 : K)) = A.col j := by
      simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single]
    rw [hs]
  mul_one A := by
    ext j i; change ((Finsupp.single j (1 : K)).sum fun k b ↦ b • A.col k) i = A.col j i
    rw [Finsupp.sum_single_index (zero_smul K (A.col j)), one_smul]
  left_distrib A B C := by
    ext j i; change ((B.col j + C.col j).sum fun k b ↦ b • A.col k) i =
      ((B.col j).sum (fun k b ↦ b • A.col k) + (C.col j).sum fun k b ↦ b • A.col k) i
    rw [Finsupp.sum_add_index' (fun k ↦ zero_smul K (A.col k))
      (fun k b₁ b₂ ↦ add_smul b₁ b₂ (A.col k))]
  right_distrib A B C := by
    ext j i; change ((C.col j).sum fun k b ↦ b • (A.col k + B.col k)) i =
      ((C.col j).sum (fun k b ↦ b • A.col k) + (C.col j).sum fun k b ↦ b • B.col k) i
    simp only [smul_add, Finsupp.sum_add]
  natCast_zero := by ext j i; change (Finsupp.single j ((0 : ℕ) : K)) i = 0; simp
  natCast_succ n := by
    ext j i; change (Finsupp.single j ((n + 1 : ℕ) : K)) i =
      (Finsupp.single j (n : K) + Finsupp.single j (1 : K)) i
    simp [Nat.cast_succ, Finsupp.single_add]
  npow_zero _ := rfl
  npow_succ _ _ := rfl

@[simp] theorem colFiniteMatrix_one_apply (i j : ℕ) :
    (1 : ColFiniteMatrix K).entry i j = if j = i then 1 else 0 := by
  classical
  change (Finsupp.single j (1 : K)) i = _
  simp [Finsupp.single_apply]

@[simp] theorem colFiniteMatrix_mul_col (A B : ColFiniteMatrix K) (j : ℕ) :
    (A * B).col j = (B.col j).sum fun k b ↦ b • A.col k := by rfl

end ColFiniteRing

instance instRingColFiniteMatrix {R : Type u} [Ring R] : Ring (ColFiniteMatrix R) where
  neg A := ⟨fun j ↦ -A.col j⟩
  sub A B := ⟨fun j ↦ A.col j - B.col j⟩
  zsmul z A := ⟨fun j ↦ z • A.col j⟩
  intCast z := ⟨fun j ↦ Finsupp.single j (z : R)⟩
  neg_add_cancel A := by
    ext j i; change -A.col j i + A.col j i = 0; exact neg_add_cancel (A.col j i)
  sub_eq_add_neg A B := by
    ext j i; change A.col j i - B.col j i = A.col j i + -B.col j i
    exact sub_eq_add_neg (A.col j i) (B.col j i)
  zsmul_zero' A := by
    ext j i; change (0 : ℤ) • A.col j i = 0; exact zero_smul ℤ (A.col j i)
  zsmul_succ' n A := by
    ext j i; change ((n.succ : ℤ) • A.col j i) = (n : ℤ) • A.col j i + A.col j i
    exact add_one_zsmul (A.col j i) n
  zsmul_neg' n A := by
    ext j i
    change ((Int.negSucc n : ℤ) • A.col j i) = -(((n + 1 : ℕ) : ℤ) • A.col j i)
    exact Ring.zsmul_neg' n (A.col j i)
  intCast_ofNat n := by
    ext j i
    change (Finsupp.single j (((n : ℕ) : ℤ) : R)) i = (Finsupp.single j (n : R)) i
    rw [Int.cast_natCast]
  intCast_negSucc n := by
    ext j i; change (Finsupp.single j ((Int.negSucc n : ℤ) : R)) i =
      -(Finsupp.single j ((n + 1 : ℕ) : R)) i; simp [Int.cast_negSucc]

/-- Explicit ring equivalence `Module.End K (ℕ →₀ K) ≃+* ColFiniteMatrix K`. -/
def endNatFinsuppRingEquivColFiniteMatrix (K : Type u) [Semiring K] :
    Module.End K (ℕ →₀ K) ≃+* ColFiniteMatrix K where
  toFun T := ⟨fun j ↦ T (Finsupp.single j 1)⟩
  invFun A := Finsupp.linearCombination K A.col
  left_inv _ := Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring <| by simp
  right_inv _ := by ext j i; simp
  map_mul' T U := by
    ext j i
    change ((T (U (Finsupp.single j 1)))) i =
      ((U (Finsupp.single j 1)).sum fun k b ↦ b • T (Finsupp.single k 1)) i
    have hl : U (Finsupp.single j 1) =
        (U (Finsupp.single j 1)).sum fun k b ↦ b • Finsupp.single k 1 := by
      simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single]
    conv_lhs => rw [hl, Finsupp.sum, map_sum]
    simp_rw [map_smul, Finsupp.sum]
  map_add' _ _ := by ext j i; rfl

/-- Unilateral upward shift `e_n ↦ e_{n+1}` in `Module.End K (ℕ →₀ K)`. -/
def endShiftUp (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.lmapDomain K K Nat.succ

/-- Unilateral downward shift `e_0 ↦ 0`, `e_{n+1} ↦ e_n` in `Module.End K (ℕ →₀ K)`. -/
def endShiftDown (K : Type u) [Semiring K] : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n : ℕ ↦ match n with | 0 => 0 | k + 1 => Finsupp.single k 1

theorem endShiftUp_def (K : Type u) [Semiring K] :
    endShiftUp K = Finsupp.lmapDomain K K Nat.succ := by rfl

theorem endShiftDown_def (K : Type u) [Semiring K] :
    endShiftDown K = Finsupp.linearCombination K
      fun n : ℕ ↦ match n with | 0 => 0 | k + 1 => Finsupp.single k 1 := by rfl

@[simp] theorem endShiftUp_single (K : Type u) [Semiring K] (n : ℕ) (c : K) :
    endShiftUp K (Finsupp.single n c) = Finsupp.single (n + 1) c := by simp [endShiftUp_def]

@[simp] theorem endShiftDown_single_zero (K : Type u) [Semiring K] (c : K) :
    endShiftDown K (Finsupp.single 0 c) = 0 := by simp [endShiftDown_def]

@[simp] theorem endShiftDown_single_succ (K : Type u) [Semiring K] (n : ℕ) (c : K) :
    endShiftDown K (Finsupp.single (n + 1) c) = Finsupp.single n c := by simp [endShiftDown_def]

theorem endShiftDown_mul_endShiftUp (K : Type u) [Semiring K] :
    endShiftDown K * endShiftUp K = 1 :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by simp

theorem endShiftUp_mul_endShiftDown_ne_one (K : Type u) [Semiring K] [Nontrivial K] :
    endShiftUp K * endShiftDown K ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun f : Module.End K (ℕ →₀ K) ↦ f (Finsupp.single 0 1) 0) h
  simp [mul_apply_eq_comp] at h0

/-- Unilateral upward shift in `ColFiniteMatrix K` corresponding to `endShiftUp K`. -/
def colShiftUp (K : Type u) [Semiring K] : ColFiniteMatrix K :=
  endNatFinsuppRingEquivColFiniteMatrix K (endShiftUp K)

/-- Unilateral downward shift in `ColFiniteMatrix K` corresponding to `endShiftDown K`. -/
def colShiftDown (K : Type u) [Semiring K] : ColFiniteMatrix K :=
  endNatFinsuppRingEquivColFiniteMatrix K (endShiftDown K)

theorem colShiftDown_mul_colShiftUp (K : Type u) [Semiring K] :
    colShiftDown K * colShiftUp K = 1 := by
  rw [colShiftDown, colShiftUp, ← map_mul, endShiftDown_mul_endShiftUp, map_one]

theorem colShiftUp_mul_colShiftDown_ne_one (K : Type u) [Semiring K] [Nontrivial K] :
    colShiftUp K * colShiftDown K ≠ 1 := fun h ↦ by
  rw [colShiftUp, colShiftDown, ← map_mul] at h
  exact endShiftUp_mul_endShiftDown_ne_one K
    ((endNatFinsuppRingEquivColFiniteMatrix K).injective (h.trans (map_one _).symm))

/-- Both `Module.End K (ℕ →₀ K)` and `ColFiniteMatrix K` violate all six rank/finiteness levels. -/
theorem end_nat_finsupp_and_colFiniteMatrix_fail_all (K : Type u) [Semiring K] [Nontrivial K] :
    (¬ IsDedekindFiniteMonoid (Module.End K (ℕ →₀ K)) ∧
      ¬ IsStablyFiniteRing (Module.End K (ℕ →₀ K)) ∧
      ¬ InvariantBasisNumber (Module.End K (ℕ →₀ K)) ∧
      ¬ RankCondition (Module.End K (ℕ →₀ K)) ∧
      ¬ HasUnboundedGeneratingNumber (Module.End K (ℕ →₀ K)) ∧
      ¬ HasStrongRankCondition (Module.End K (ℕ →₀ K))) ∧
    (¬ IsDedekindFiniteMonoid (ColFiniteMatrix K) ∧
      ¬ IsStablyFiniteRing (ColFiniteMatrix K) ∧
      ¬ InvariantBasisNumber (ColFiniteMatrix K) ∧
      ¬ RankCondition (ColFiniteMatrix K) ∧
      ¬ HasUnboundedGeneratingNumber (ColFiniteMatrix K) ∧
      ¬ HasStrongRankCondition (ColFiniteMatrix K)) := by
  have hnotdf_end : ¬ IsDedekindFiniteMonoid (Module.End K (ℕ →₀ K)) := fun h ↦
    endShiftUp_mul_endShiftDown_ne_one K
      (@IsDedekindFiniteMonoid.mul_eq_one_symm _ _ h _ _ (endShiftDown_mul_endShiftUp K))
  have hnotsf_end : ¬ IsStablyFiniteRing (Module.End K (ℕ →₀ K)) := fun _ ↦ hnotdf_end inferInstance
  have hnotibn_end : ¬ InvariantBasisNumber (Module.End K (ℕ →₀ K)) := by
    intro hibn
    let E := Module.End K (ℕ →₀ K)
    let u0 : E := Finsupp.lmapDomain K K (fun q : ℕ ↦ 2 * q)
    let u1 : E := Finsupp.lmapDomain K K (fun q : ℕ ↦ 2 * q + 1)
    let v0 : E := Finsupp.linearCombination K fun n : ℕ ↦
      if n % 2 = 0 then Finsupp.single (n / 2) 1 else 0
    let v1 : E := Finsupp.linearCombination K fun n : ℕ ↦
      if n % 2 = 1 then Finsupp.single (n / 2) 1 else 0
    have hv0u0 : v0 * u0 = 1 := Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring <| by simp [v0, u0]
    have hv1u1 : v1 * u1 = 1 := Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring <| by
      simp [v1, u1, Nat.mul_add_div]
    have hv0u1 : v0 * u1 = 0 := Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring <| by simp [v0, u1]
    have hv1u0 : v1 * u0 = 0 := Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring <| by simp [v1, u0]
    have hsum : u0 * v0 + u1 * v1 = 1 := Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <| by
      change u0 (v0 (Finsupp.single n 1)) + u1 (v1 (Finsupp.single n 1)) = Finsupp.single n 1
      dsimp only [u0, u1, v0, v1]
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have hdiv : 2 * (n / 2) = n := by omega
        simp [h, hdiv]
      · have hdiv : 2 * (n / 2) + 1 = n := by omega
        simp [h, hdiv]
    let toTwo : (Fin 1 → E) →ₗ[E] (Fin 2 → E) :=
      { toFun := fun f i ↦ if i = 0 then f 0 * u0 else f 0 * u1
        map_add' := fun a b ↦ by funext i; split_ifs with hi <;> simp [hi, add_mul]
        map_smul' := fun r a ↦ by funext i; split_ifs with hi <;> simp [hi, smul_eq_mul,
          mul_assoc] }
    let fromTwo : (Fin 2 → E) →ₗ[E] (Fin 1 → E) :=
      { toFun := fun g _ ↦ g 0 * v0 + g 1 * v1
        map_add' := fun a b ↦ by funext _; simp [add_mul, add_assoc, add_left_comm]
        map_smul' := fun r a ↦ by funext _; simp [smul_eq_mul, mul_add, mul_assoc] }
    have hcomp1 : toTwo.comp fromTwo = LinearMap.id := by
      ext g i x m; fin_cases i <;>
        simp [toTwo, fromTwo, add_mul, mul_assoc, hv0u0, hv1u0, hv0u1, hv1u1]
    have hcomp2 : fromTwo.comp toTwo = LinearMap.id := by
      ext f j x m; fin_cases j; simp [toTwo, fromTwo, mul_assoc, ← mul_add, hsum]
    have h12 : 1 = 2 := @eq_of_fin_equiv E _ hibn 1 2
      (LinearEquiv.ofLinearMap toTwo fromTwo hcomp1 hcomp2)
    omega
  have hnotrc_end : ¬ RankCondition (Module.End K (ℕ →₀ K)) :=
    fun h ↦ hnotibn_end (@invariantBasisNumber_of_rankCondition _ _ h)
  have hnotugn_end : ¬ HasUnboundedGeneratingNumber (Module.End K (ℕ →₀ K)) :=
    fun h ↦ hnotrc_end (rankCondition_of_hasUnboundedGeneratingNumber h)
  have hnotsrc_end : ¬ HasStrongRankCondition (Module.End K (ℕ →₀ K)) :=
    fun h ↦ hnotugn_end (hasUnboundedGeneratingNumber_of_hasStrongRankCondition h)
  have hnotdf_col : ¬ IsDedekindFiniteMonoid (ColFiniteMatrix K) := fun h ↦
    colShiftUp_mul_colShiftDown_ne_one K
      (@IsDedekindFiniteMonoid.mul_eq_one_symm _ _ h _ _ (colShiftDown_mul_colShiftUp K))
  have hnotsf_col : ¬ IsStablyFiniteRing (ColFiniteMatrix K) := fun _ ↦ hnotdf_col inferInstance
  have hnotibn_col : ¬ InvariantBasisNumber (ColFiniteMatrix K) := fun h ↦
    hnotibn_end
      (invariantBasisNumber_of_ringHom (endNatFinsuppRingEquivColFiniteMatrix K).toRingHom h)
  have hnotrc_col : ¬ RankCondition (ColFiniteMatrix K) :=
    fun h ↦ hnotibn_col (@invariantBasisNumber_of_rankCondition _ _ h)
  have hnotugn_col : ¬ HasUnboundedGeneratingNumber (ColFiniteMatrix K) :=
    fun h ↦ hnotrc_col (rankCondition_of_hasUnboundedGeneratingNumber h)
  have hnotsrc_col : ¬ HasStrongRankCondition (ColFiniteMatrix K) :=
    fun h ↦ hnotugn_col (hasUnboundedGeneratingNumber_of_hasStrongRankCondition h)
  exact ⟨⟨hnotdf_end, hnotsf_end, hnotibn_end, hnotrc_end, hnotugn_end, hnotsrc_end⟩,
    ⟨hnotdf_col, hnotsf_col, hnotibn_col, hnotrc_col, hnotugn_col, hnotsrc_col⟩⟩

end ColFiniteEndomorphisms

end PaperLib.LinearAlgebra.RankHierarchy
