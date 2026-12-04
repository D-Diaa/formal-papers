module

public import PaperLib.RingTheory.GradedResolution.MinimalResolution

import PaperLib.RingTheory.GradedResolution.Polarization
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Graded Betti Numbers Modulo Homogeneous Non-Zerodivisors and Artinian Reduction

Over a field `k` and finite variable type `V`, this module develops graded Betti numbers, bigraded
Betti series, Castelnuovo–Mumford regularity, and projective dimension modulo a homogeneous
non-zerodivisor (`quotSMulObj`, `smulShortComplex`), along the evaluation-at-zero pushforward
`evalZeroAlgHom V k` (`pushForwardEvalZeroObj`), and under module-level and ideal-level linear
Artinian reduction, accompanied by positive and hypothesis-sharpness witnesses over `ℚ`.

## Main declarations

* `TauCeti.smulHom`, `TauCeti.quotSMulObj`, `TauCeti.quotSMulπ`, `TauCeti.quotSMulDesc`,
  `TauCeti.smulShortComplex`, `TauCeti.smulShortComplex_shortExact`,
  `TauCeti.quotSMulQuotientIdealIso`, `TauCeti.isSMulRegular_quotientIdealObj_iff`.
* `TauCeti.polyBetti_quotSMulObj`, `TauCeti.polyBettiSeries_quotSMulObj`,
  `TauCeti.polyReg_quotSMulObj`, `TauCeti.polyPd_quotSMulObj`, `TauCeti.nontrivial_quotSMulObj`,
  `TauCeti.polyBetti_quotientIdealObj_sup_span_singleton_of_colon_eq_self` (and `polyBettiSeries`,
  `polyReg`, `polyPd` companions).
* `TauCeti.evalZeroAlgHom`, `TauCeti.ker_evalZeroAlgHom`, `TauCeti.pushForwardEvalZeroObj`,
  `TauCeti.pushForwardEvalZeroQuotientIso`, `TauCeti.polyBetti_pushForwardEvalZeroObj`,
  `TauCeti.polyBettiSeries_pushForwardEvalZeroObj`, `TauCeti.polyReg_pushForwardEvalZeroObj`,
  `TauCeti.polyPd_pushForwardEvalZeroObj`.
* `TauCeti.polyBetti_eq_of_isSMulRegular_X_none` (and `polyBettiSeries`, `polyReg`, `polyPd`),
  `TauCeti.sup_span_X_none_eq_map_rename_some_map_evalZeroAlgHom`,
  `TauCeti.polyBetti_quotientIdealObj_eq_map_evalZeroAlgHom` (and `polyBettiSeries`, `polyReg`,
  `polyPd`), `TauCeti.polyBetti_quotientIdealObj_of_linear_regular` (and `polyBettiSeries`,
  `polyReg`, `polyPd`).
* `TauCeti.witness_artinianReduction_optionFinTwo_rat`,
  `TauCeti.witness_artinianReduction_not_regular_sharp_rat`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Graded quotient by a homogeneous non-zerodivisor -/

section QuotSMulCommRing
universe u
variable {V k : Type u} [CommRing k]
attribute [local instance] mvPolynomialGradedAlgebra

section ExplicitM
variable (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
  {d : ℤ} {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k d)

/-- Degree-zero graded morphism `M.shiftObj d ⟶ M` given by scalar multiplication by `u`. -/
noncomputable def smulHom : M.shiftObj d ⟶ M :=
  GradedModuleCat.ofHom (M := M.shiftObj d) (N := M) (LinearMap.lsmul (MvPolynomial V k) M u)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]; rw [GradedModuleCat.mem_shiftObj_piece_iff] at hx
      simpa [add_sub_cancel] using SetLike.GradedSMul.smul_mem hu hx)
theorem smulHom_def : smulHom M hu = GradedModuleCat.ofHom (M := M.shiftObj d) (N := M)
    (LinearMap.lsmul (MvPolynomial V k) M u)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]; rw [GradedModuleCat.mem_shiftObj_piece_iff] at hx
      simpa [add_sub_cancel] using SetLike.GradedSMul.smul_mem hu hx) := rfl
@[simp, grind =] theorem hom_smulHom_apply (x : M) : (smulHom M hu).hom x = u • x := rfl

/-- Canonical graded quotient module `M ⧸ uM` built as the graded cokernel of `smulHom M hu`. -/
noncomputable def quotSMulObj : GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  GradedModuleCat.cokernelObj (smulHom M hu)
theorem quotSMulObj_def : quotSMulObj M hu = GradedModuleCat.cokernelObj (smulHom M hu) := rfl

/-- Canonical degree-zero quotient projection `M ⟶ quotSMulObj M hu`. -/
noncomputable def quotSMulπ : M ⟶ quotSMulObj M hu := GradedModuleCat.cokernelπ (smulHom M hu)
theorem quotSMulπ_def : quotSMulπ M hu = GradedModuleCat.cokernelπ (smulHom M hu) := rfl

/-- Homogeneous piece membership in `quotSMulObj M hu` via `quotSMulπ M hu`. -/
@[simp, grind =] theorem mem_quotSMulObj_piece_iff {p : ℤ} {y : quotSMulObj M hu} :
    y ∈ (quotSMulObj M hu).grading.piece p ↔
      ∃ x ∈ M.grading.piece p, (quotSMulπ M hu).hom x = y :=
  GradedModuleCat.mem_cokernelGrading_piece_iff (smulHom M hu)
theorem quotSMulπ_surjective : Function.Surjective (quotSMulπ M hu).hom :=
  Submodule.mkQ_surjective _
@[simp] theorem smulHom_comp_quotSMulπ : smulHom M hu ≫ quotSMulπ M hu = 0 :=
  GradedModuleCat.comp_cokernelπ (smulHom M hu)
@[grind =] theorem hom_quotSMulπ_smul (x : M) : (quotSMulπ M hu).hom (u • x) = 0 :=
  LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (smulHom_comp_quotSMulπ M hu)) x
instance instModuleFiniteQuotSMulObj [Module.Finite (MvPolynomial V k) M] :
    Module.Finite (MvPolynomial V k) (quotSMulObj M hu) :=
  Module.Finite.of_surjective (quotSMulπ M hu).hom (quotSMulπ_surjective M hu)

/-- Graded short complex `0 → M.shiftObj d →[· u] M → quotSMulObj M hu → 0`. -/
noncomputable def smulShortComplex : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  ShortComplex.mk (smulHom M hu) (quotSMulπ M hu) (smulHom_comp_quotSMulπ M hu)
theorem smulShortComplex_def : smulShortComplex M hu =
    ShortComplex.mk (smulHom M hu) (quotSMulπ M hu) (smulHom_comp_quotSMulπ M hu) := rfl
@[simp] theorem smulShortComplex_X₁ : (smulShortComplex M hu).X₁ = M.shiftObj d := rfl
@[simp] theorem smulShortComplex_X₂ : (smulShortComplex M hu).X₂ = M := rfl
@[simp] theorem smulShortComplex_X₃ : (smulShortComplex M hu).X₃ = quotSMulObj M hu := rfl
@[simp] theorem smulShortComplex_f : (smulShortComplex M hu).f = smulHom M hu := rfl
@[simp] theorem smulShortComplex_g : (smulShortComplex M hu).g = quotSMulπ M hu := rfl
end ExplicitM

/-- Universal property of `quotSMulObj M hu`: morphisms killing `u • x` descend. -/
noncomputable def quotSMulDesc {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {d : ℤ} {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k d)
    (g : M ⟶ N) (hg : ∀ x : M, g.hom (u • x) = 0) : quotSMulObj M hu ⟶ N :=
  (GradedModuleCat.cokernelIsColimit (smulHom M hu)).desc
    (Limits.CokernelCofork.ofπ g (GradedModuleCat.hom_ext <| LinearMap.ext hg))
@[simp] theorem quotSMulπ_comp_quotSMulDesc {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {d : ℤ} {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k d)
    (g : M ⟶ N) (hg : ∀ x : M, g.hom (u • x) = 0) : quotSMulπ M hu ≫ quotSMulDesc hu g hg = g :=
  (GradedModuleCat.cokernelIsColimit (smulHom M hu)).fac
    (Limits.CokernelCofork.ofπ g (GradedModuleCat.hom_ext <| LinearMap.ext hg))
    Limits.WalkingParallelPair.one
@[simp, grind =] theorem hom_quotSMulDesc_quotSMulπ
    {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)} {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) (g : M ⟶ N) (hg : ∀ x : M, g.hom (u • x) = 0) (x : M) :
    (quotSMulDesc hu g hg).hom ((quotSMulπ M hu).hom x) = g.hom x :=
  LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (quotSMulπ_comp_quotSMulDesc hu g hg)) x

/-- When `IsSMulRegular M u`, `smulShortComplex M hu` is short exact in `GradedModuleCat`. -/
theorem smulShortComplex_shortExact {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {d : ℤ} {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k d)
    (hreg : IsSMulRegular M u) : (smulShortComplex M hu).ShortExact := by
  have : Mono (smulHom M hu) := (GradedModuleCat.mono_iff_injective _).mpr hreg
  exact GradedModuleCat.shortExact_cokernelπ (smulHom M hu)

/-- `u` is `IsSMulRegular` on `quotientIdealObj V k I hI` if and only if `I.colon {u} = I`. -/
theorem isSMulRegular_quotientIdealObj_iff {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) {u : MvPolynomial V k} :
    IsSMulRegular (quotientIdealObj V k I hI) u ↔ I.colon ({u} : Set _) = I := by
  refine ⟨fun hreg ↦ le_antisymm (fun f hf ↦ ?_) fun f hf ↦ ?_, fun hcol x y hxy ↦ ?_⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hf
    have h0 : u • (Ideal.Quotient.mk I f : quotientIdealObj V k I hI) =
        u • (0 : quotientIdealObj V k I hI) := by
      rw [smul_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg h0)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul]; exact I.mul_mem_right u hf
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    change Ideal.Quotient.mk I (u * a) = Ideal.Quotient.mk I (u * b) at hxy
    rw [Ideal.Quotient.eq, ← mul_sub, mul_comm] at hxy
    exact Ideal.Quotient.eq.mpr (hcol ▸ Submodule.mem_colon_singleton.mpr hxy)

/-- Canonical graded isomorphism identifying `quotSMulObj (S ⧸ I) hu` with `S ⧸ (I ⊔ (u))`. -/
noncomputable def quotSMulQuotientIdealIso {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    quotSMulObj (quotientIdealObj V k I hI) hu ≅
      quotientIdealObj V k (I ⊔ Ideal.span {u})
        (hI.sup (Ideal.isHomogeneous_span_singleton _ ⟨d, hu⟩)) := by
  let Q := quotientIdealObj V k I hI; let I' := I ⊔ Ideal.span {u}
  have hI' := hI.sup (Ideal.isHomogeneous_span_singleton _ ⟨d, hu⟩)
  let Q' := quotientIdealObj V k I' hI'
  let fac : Q ⟶ Q' := GradedModuleCat.ofHom (Submodule.factor (le_sup_left : I ≤ I'))
    (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ by
      rw [add_zero]; obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hI).mp hy
      exact (mem_quotientIdealGrading_piece_iff V k hI').mpr ⟨a, ha, rfl⟩)
  have hfac : ∀ y : Q, fac.hom (u • y) = 0 := fun y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self u)))
  let fwd : quotSMulObj Q hu ⟶ Q' := quotSMulDesc hu fac hfac
  let toQuot := LinearMap.toSpanSingleton (MvPolynomial V k) (quotSMulObj Q hu)
    ((quotSMulπ Q hu).hom (1 : MvPolynomial V k ⧸ I))
  have hker : I' ≤ LinearMap.ker toQuot := sup_le
    (fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul]
      change (quotSMulπ Q hu).hom (Ideal.Quotient.mk I a * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul,
        hom_quotSMulπ_smul])
  let invMap := Submodule.liftQ I' toQuot hker
  have hlr : ∀ z : quotSMulObj Q hu, invMap (fwd.hom z) = z := fun z ↦ by
    obtain ⟨y, rfl⟩ := quotSMulπ_surjective Q hu z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    rw [hom_quotSMulDesc_quotSMulπ]
    change a • (quotSMulπ Q hu).hom (1 : MvPolynomial V k ⧸ I) = _
    rw [← map_smul]; congr 1; exact mul_one (Ideal.Quotient.mk I a)
  have hrl : ∀ w : Q', fwd.hom (invMap w) = w := fun w ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I') w
    change fwd.hom (a • (quotSMulπ Q hu).hom (1 : MvPolynomial V k ⧸ I)) = _
    rw [map_smul, hom_quotSMulDesc_quotSMulπ]; exact mul_one (Ideal.Quotient.mk I' a)
  have : IsIso fwd := (GradedModuleCat.isIso_iff_bijective fwd).mpr
    ⟨Function.LeftInverse.injective hlr, Function.RightInverse.surjective hrl⟩
  exact asIso fwd

end QuotSMulCommRing

section QuotSMulField
universe u
variable {V k : Type u} [Field k] [Finite V]
attribute [local instance] mvPolynomialGradedAlgebra

private theorem coeff_mul_one_add_single (P : Bigraded.Series) (d m j : ℤ) :
    (P * (1 + AddMonoidAlgebra.single ((1 : ℤ), d) 1)).coeff (m, j) =
      P.coeff (m, j) + P.coeff (m - 1, j - d) := by
  rw [mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; congr 1
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hf hg =>
      rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hf, hg]
  | single a _ =>
      rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      have h : a + ((1 : ℤ), d) = (m, j) ↔ a = (m - 1, j - d) := by
        rcases a with ⟨a₁, a₂⟩; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega
      simp [h]

private theorem exists_polyBetti_ne_zero_of_polyPd_eq_coe
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {p : ℕ} (hp : polyPd M = (p : WithBot ℕ)) : ∃ j : ℤ, polyBetti M p j ≠ 0 := by
  by_contra hall; push Not at hall
  cases p with
  | zero =>
      have hreg : polyReg M = ⊥ := by
        rw [← le_bot_iff, polyReg_le_withBot_iff]; intro i j _
        cases i with
        | zero => exact hall j
        | succ m => exact (polyPd_le_iff M 0).mp hp.le (m + 1) (Nat.succ_pos m) j
      exact WithBot.coe_ne_bot
        (hp.symm.trans ((polyPd_eq_bot_iff M).mpr ((polyReg_eq_bot_iff M).mp hreg)))
  | succ m =>
      have hle : polyPd M ≤ (m : WithBot ℕ) := (polyPd_le_iff M m).mpr fun i hi j ↦ by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
        · exact hall j
        · exact (polyPd_le_iff M (m + 1)).mp hp.le i hgt j
      rw [hp] at hle; exact Nat.not_succ_le_self m (WithBot.coe_le_coe.mp hle)

section ModuleQuotSMul
variable (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
  {d : ℤ} (hd : 0 < d) {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k d)
  (hreg : IsSMulRegular M u)
include hd hreg

/-- **Graded Betti formula modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyBetti_quotSMulObj (i : ℕ) (j : ℤ) :
    polyBetti (quotSMulObj M hu) i j =
      polyBetti M i j + if i = 0 then 0 else polyBetti M (i - 1) (j - d) := by
  have : Module.Finite (MvPolynomial V k) (smulShortComplex M hu).X₁ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  have : Module.Finite (MvPolynomial V k) (smulShortComplex M hu).X₂ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  have : Module.Finite (MvPolynomial V k) (smulShortComplex M hu).X₃ :=
    instModuleFiniteQuotSMulObj M hu
  simpa only [smulShortComplex_X₁, smulShortComplex_X₂, smulShortComplex_X₃, polyBetti_shiftObj]
    using polyBetti_eq_of_shortExact_precomp_eq_zero (smulShortComplex_shortExact hu hreg)
      (precomp_smul_eq_zero_on_ext hd hu) i j

/-- **Bigraded Betti series modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyBettiSeries_quotSMulObj :
    polyBettiSeries (quotSMulObj M hu) =
      polyBettiSeries M * (1 + AddMonoidAlgebra.single ((1 : ℤ), d) 1) := by
  ext ⟨m, j⟩
  rw [coeff_mul_one_add_single, coeff_polyBettiSeries, coeff_polyBettiSeries, coeff_polyBettiSeries]
  rcases lt_or_ge m 0 with hm | hm
  · split_ifs <;> omega
  · lift m to ℕ using hm
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
      polyBetti_quotSMulObj M hd hu hreg m j]
    cases m with
    | zero => split_ifs <;> omega
    | succ _ => simp

/-- **Castelnuovo–Mumford regularity modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyReg_quotSMulObj :
    polyReg (quotSMulObj M hu) = polyReg M + ((d - 1 : ℤ) : WithBot ℤ) := by
  have h1 : Bigraded.regularity (1 : Bigraded.Series) = ((0 : ℤ) : WithBot ℤ) := by
    rw [AddMonoidAlgebra.one_def, show (0 : ℤ × ℤ) = (0, 0) from rfl,
      Bigraded.regularity_single one_ne_zero, sub_self]
  have hmax : max ((0 : ℤ) : WithBot ℤ) ((d - 1 : ℤ) : WithBot ℤ) = ((d - 1 : ℤ) : WithBot ℤ) :=
    max_eq_right (WithBot.coe_le_coe.mpr (by omega))
  rw [polyReg_def, polyReg_def, polyBettiSeries_quotSMulObj M hd hu hreg, Bigraded.regularity_mul,
    Bigraded.regularity_add, h1, Bigraded.regularity_single one_ne_zero, hmax]

/-- **Projective dimension modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyPd_quotSMulObj : polyPd (quotSMulObj M hu) = polyPd M + 1 := by
  cases hp : polyPd M with
  | bot =>
      have : Subsingleton M := (polyPd_eq_bot_iff M).mp hp
      have : Subsingleton (quotSMulObj M hu) := (quotSMulπ_surjective M hu).subsingleton
      rw [WithBot.bot_add, (polyPd_eq_bot_iff _).mpr inferInstance]
  | coe p =>
      rw [← WithBot.coe_one, ← WithBot.coe_add]
      refine le_antisymm ((polyPd_le_iff _ (p + 1)).mpr fun i hi j ↦ ?_) ?_
      · rw [polyBetti_quotSMulObj M hd hu hreg i j]
        have h1 := (polyPd_le_iff M p).mp hp.le i (by omega) j
        have hi0 : i ≠ 0 := by omega
        have h2 := (polyPd_le_iff M p).mp hp.le (i - 1) (by omega) (j - d)
        simp [h1, hi0, h2]
      · obtain ⟨j₀, hj₀⟩ := exists_polyBetti_ne_zero_of_polyPd_eq_coe M hp
        refine le_polyPd_of_polyBetti_ne_zero (i := p + 1) (j := j₀ + d) ?_
        rw [polyBetti_quotSMulObj M hd hu hreg (p + 1) (j₀ + d)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, add_sub_cancel_right]; omega
end ModuleQuotSMul

/-- **Graded Nakayama nontriviality**: for `[Nontrivial M]` and `0 < d`, `quotSMulObj M hu` is
nontrivial whenever `IsSMulRegular M u`. -/
theorem nontrivial_quotSMulObj (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Nontrivial M] {d : ℤ} (hd : 0 < d)
    {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k d) (hreg : IsSMulRegular M u) :
    Nontrivial (quotSMulObj M hu) := by
  rw [← not_subsingleton_iff_nontrivial, ← polyPd_eq_bot_iff, polyPd_quotSMulObj M hd hu hreg]
  cases hp : polyPd M with
  | bot => exact absurd ((polyPd_eq_bot_iff M).mp hp) (not_subsingleton M)
  | coe _ => rw [← WithBot.coe_one, ← WithBot.coe_add]; exact WithBot.coe_ne_bot

section IdealQuotSMul
variable {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
  {d : ℤ} (hd : 0 < d) {u : MvPolynomial V k} (hu : u ∈ mvPolynomialGrade V k d)
  (hcol : I.colon ({u} : Set (MvPolynomial V k)) = I)
include hd hcol

/-- **Ideal Betti formula modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyBetti_quotientIdealObj_sup_span_singleton_of_colon_eq_self (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj V k (I ⊔ Ideal.span {u})
        (hI.sup (Ideal.isHomogeneous_span_singleton _ ⟨d, hu⟩))) i j =
      polyBetti (quotientIdealObj V k I hI) i j +
        if i = 0 then 0 else polyBetti (quotientIdealObj V k I hI) (i - 1) (j - d) :=
  (polyBetti_of_iso (quotSMulQuotientIdealIso hu hI) i j).symm.trans
    (polyBetti_quotSMulObj _ hd hu ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol) i j)

/-- **Ideal Betti series formula modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyBettiSeries_quotientIdealObj_sup_span_singleton_of_colon_eq_self :
    polyBettiSeries (quotientIdealObj V k (I ⊔ Ideal.span {u})
        (hI.sup (Ideal.isHomogeneous_span_singleton _ ⟨d, hu⟩))) =
      polyBettiSeries (quotientIdealObj V k I hI) *
        (1 + AddMonoidAlgebra.single ((1 : ℤ), d) 1) :=
  (polyBettiSeries_of_iso (quotSMulQuotientIdealIso hu hI)).symm.trans
    (polyBettiSeries_quotSMulObj _ hd hu ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol))

/-- **Ideal regularity formula modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyReg_quotientIdealObj_sup_span_singleton_of_colon_eq_self :
    polyReg (quotientIdealObj V k (I ⊔ Ideal.span {u})
        (hI.sup (Ideal.isHomogeneous_span_singleton _ ⟨d, hu⟩))) =
      polyReg (quotientIdealObj V k I hI) + ((d - 1 : ℤ) : WithBot ℤ) :=
  (polyReg_of_iso (quotSMulQuotientIdealIso hu hI)).symm.trans
    (polyReg_quotSMulObj _ hd hu ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol))

/-- **Ideal projective dimension formula modulo a positive-degree homogeneous non-zerodivisor**. -/
theorem polyPd_quotientIdealObj_sup_span_singleton_of_colon_eq_self :
    polyPd (quotientIdealObj V k (I ⊔ Ideal.span {u})
        (hI.sup (Ideal.isHomogeneous_span_singleton _ ⟨d, hu⟩))) =
      polyPd (quotientIdealObj V k I hI) + 1 :=
  (polyPd_of_iso (quotSMulQuotientIdealIso hu hI)).symm.trans
    (polyPd_quotSMulObj _ hd hu ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol))
end IdealQuotSMul
end QuotSMulField

/-! ### 2. Evaluation-at-zero pushforward and exact Betti formula -/

section EvalZeroAlgebra
universe uV uk
variable (V : Type uV) (k : Type uk) [CommRing k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- The `k`-algebra homomorphism `MvPolynomial (Option V) k →ₐ[k] MvPolynomial V k` evaluating
`X none ↦ 0` and `X (some v) ↦ X v`. -/
noncomputable def evalZeroAlgHom : MvPolynomial (Option V) k →ₐ[k] MvPolynomial V k :=
  MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
theorem evalZeroAlgHom_def :
    evalZeroAlgHom V k = MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X) := rfl
@[simp, grind =] theorem evalZeroAlgHom_X_none : evalZeroAlgHom V k (MvPolynomial.X none) = 0 := by
  simp [evalZeroAlgHom]
@[simp, grind =] theorem evalZeroAlgHom_X_some (v : V) :
    evalZeroAlgHom V k (MvPolynomial.X (some v)) = MvPolynomial.X v := by simp [evalZeroAlgHom]

/-- `evalZeroAlgHom V k` is a left inverse to `MvPolynomial.rename Option.some`. -/
theorem evalZeroAlgHom_comp_rename_some :
    (evalZeroAlgHom V k).comp (MvPolynomial.rename Option.some) =
      AlgHom.id k (MvPolynomial V k) := MvPolynomial.algHom_ext fun _ ↦ by simp
@[simp] theorem evalZeroAlgHom_rename_some (f : MvPolynomial V k) :
    evalZeroAlgHom V k (MvPolynomial.rename Option.some f) = f :=
  AlgHom.congr_fun (evalZeroAlgHom_comp_rename_some V k) f
theorem evalZeroAlgHom_surjective : Function.Surjective (evalZeroAlgHom V k) :=
  fun f ↦ ⟨MvPolynomial.rename Option.some f, evalZeroAlgHom_rename_some V k f⟩

private theorem evalZeroAlgHom_eq_coeff_zero_optionEquivLeft (f : MvPolynomial (Option V) k) :
    evalZeroAlgHom V k f = (MvPolynomial.optionEquivLeft k V f).coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun _ ↦ by simp)
    (fun o ↦ by cases o <;> simp) : (evalZeroAlgHom V k).toRingHom =
      (Polynomial.evalRingHom 0).comp (MvPolynomial.optionEquivLeft k V).toRingHom) f

/-- The kernel of `evalZeroAlgHom V k` is the principal ideal generated by `MvPolynomial.X none`. -/
theorem ker_evalZeroAlgHom :
    RingHom.ker (evalZeroAlgHom V k).toRingHom = Ideal.span {MvPolynomial.X none} := by
  ext f; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    evalZeroAlgHom_eq_coeff_zero_optionEquivLeft, ← Polynomial.X_dvd_iff, Ideal.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨(MvPolynomial.optionEquivLeft k V).symm q,
      (MvPolynomial.optionEquivLeft k V).injective
        (by simp [hq, MvPolynomial.optionEquivLeft_X_none])⟩,
    fun ⟨g, hg⟩ ↦ ⟨MvPolynomial.optionEquivLeft k V g,
      by simp [hg, MvPolynomial.optionEquivLeft_X_none]⟩⟩

/-- `evalZeroAlgHom V k` preserves every homogeneous piece `mvPolynomialGrade`. -/
theorem evalZeroAlgHom_mem_mvPolynomialGrade {p : ℤ} {f : MvPolynomial (Option V) k}
    (hf : f ∈ mvPolynomialGrade (Option V) k p) :
    evalZeroAlgHom V k f ∈ mvPolynomialGrade V k p := by
  rcases lt_or_ge p 0 with hneg | hnonneg
  · rw [mvPolynomialGrade_of_neg (Option V) k hneg, Submodule.mem_bot] at hf
    rw [hf, map_zero]; exact Submodule.zero_mem _
  · lift p to ℕ using hnonneg
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hf ⊢
    rw [evalZeroAlgHom_def V k, ← one_mul p]
    exact hf.aeval _ (Option.rec (MvPolynomial.isHomogeneous_zero _ _ 1)
      (MvPolynomial.isHomogeneous_X k))
end EvalZeroAlgebra
section
universe uV uk
variable {V : Type uV} {k : Type uk} [CommRing k]
attribute [local instance] mvPolynomialGradedAlgebra
/-- Mapping a homogeneous ideal along `evalZeroAlgHom V k` yields a homogeneous ideal. -/
theorem isHomogeneous_map_evalZeroAlgHom {I : Ideal (MvPolynomial (Option V) k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade (Option V) k)) :
    (Ideal.map (evalZeroAlgHom V k).toRingHom I).IsHomogeneous (mvPolynomialGrade V k) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (mvPolynomialGrade (Option V) k) I).mp hI
  rw [hS, Ideal.map_span]; refine Ideal.homogeneous_span (mvPolynomialGrade V k) _ ?_
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
  exact ⟨a.2.choose, evalZeroAlgHom_mem_mvPolynomialGrade V k a.2.choose_spec⟩

/-- Pulling back `J` along `evalZeroAlgHom V k` gives `J_ext ⊔ Ideal.span {X none}`. -/
theorem comap_evalZeroAlgHom_eq (J : Ideal (MvPolynomial V k)) :
    Ideal.comap (evalZeroAlgHom V k).toRingHom J =
      Ideal.map (MvPolynomial.rename Option.some).toRingHom J ⊔
        Ideal.span {MvPolynomial.X none} := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le ?_ ?_)
  · rw [Ideal.mem_comap] at hf
    have hsplit : f = MvPolynomial.rename Option.some (evalZeroAlgHom V k f) +
        (f - MvPolynomial.rename Option.some (evalZeroAlgHom V k f)) := by ring
    rw [hsplit]; refine Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hf) ?_
    rw [← ker_evalZeroAlgHom V k, RingHom.mem_ker]
    change evalZeroAlgHom V k (f - MvPolynomial.rename Option.some (evalZeroAlgHom V k f)) = 0
    rw [map_sub, evalZeroAlgHom_rename_some, sub_self]
  · rw [Ideal.map_le_iff_le_comap]; intro g hg; rw [Ideal.mem_comap]
    change evalZeroAlgHom V k (MvPolynomial.rename Option.some g) ∈ J
    rwa [evalZeroAlgHom_rename_some]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    change evalZeroAlgHom V k (MvPolynomial.X none) ∈ J
    rw [evalZeroAlgHom_X_none]; exact J.zero_mem
end
section PushForwardEvalZero
universe u
variable {V k : Type u} [CommRing k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- Pushforward of a graded `MvPolynomial V k`-module `N` via `evalZeroAlgHom V k`. -/
noncomputable def pushForwardEvalZeroObj (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    GradedModuleCat.{u} (mvPolynomialGrade (Option V) k) :=
  GradedModuleCat.restrictScalarsObj (evalZeroAlgHom V k)
    (fun _ _ hf ↦ evalZeroAlgHom_mem_mvPolynomialGrade V k hf) N
theorem pushForwardEvalZeroObj_def (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    pushForwardEvalZeroObj N = GradedModuleCat.restrictScalarsObj (evalZeroAlgHom V k)
      (fun _ _ hf ↦ evalZeroAlgHom_mem_mvPolynomialGrade V k hf) N := rfl
private def toPush {N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (x : N) : pushForwardEvalZeroObj N := x
private def ofPush {N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (x : pushForwardEvalZeroObj N) : N := x
@[simp] theorem pushForwardEvalZeroObj_smul (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (f : MvPolynomial (Option V) k) (y : pushForwardEvalZeroObj N) :
    (f • y : pushForwardEvalZeroObj N) = (evalZeroAlgHom V k f • (show N from y)) := rfl
@[simp, grind =] theorem mem_pushForwardEvalZeroObj_piece_iff
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) (p : ℤ) (y : pushForwardEvalZeroObj N) :
    y ∈ (pushForwardEvalZeroObj N).grading.piece p ↔ (show N from y) ∈ N.grading.piece p := Iff.rfl

/-- `pushForwardEvalZeroObj N` is finitely generated iff `N` is finitely generated. -/
theorem finite_pushForwardEvalZeroObj_iff (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    Module.Finite (MvPolynomial (Option V) k) (pushForwardEvalZeroObj N) ↔
      Module.Finite (MvPolynomial V k) N :=
  GradedModuleCat.finite_restrictScalarsObj_iff (evalZeroAlgHom V k)
    (fun _ _ hf ↦ evalZeroAlgHom_mem_mvPolynomialGrade V k hf) (evalZeroAlgHom_surjective V k) N
instance instModuleFinitePushForwardEvalZeroObj (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) N] :
    Module.Finite (MvPolynomial (Option V) k) (pushForwardEvalZeroObj N) :=
  (finite_pushForwardEvalZeroObj_iff N).mpr inferInstance

/-- Canonical graded isomorphism identifying `pushForwardEvalZeroObj (quotientIdealObj V k J hJ)`
with `quotientIdealObj (Option V) k (Ideal.map (rename Option.some) J ⊔ Ideal.span {X none})`. -/
noncomputable def pushForwardEvalZeroQuotientIso
    (J : Ideal (MvPolynomial V k)) (hJ : J.IsHomogeneous (mvPolynomialGrade V k)) :
    pushForwardEvalZeroObj (quotientIdealObj V k J hJ) ≅
      quotientIdealObj (Option V) k
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom J ⊔ Ideal.span {MvPolynomial.X none})
        ((isHomogeneous_map_rename Option.some hJ).sup
          (Ideal.isHomogeneous_span_singleton _ ⟨1, X_mem_mvPolynomialGrade_one _ _ none⟩)) := by
  let J_ext : Ideal (MvPolynomial (Option V) k) :=
    Ideal.map (MvPolynomial.rename Option.some).toRingHom J ⊔ Ideal.span {MvPolynomial.X none}
  have hJ_ext := (isHomogeneous_map_rename Option.some hJ).sup
    (Ideal.isHomogeneous_span_singleton _ ⟨1, X_mem_mvPolynomialGrade_one _ _ none⟩)
  let P := pushForwardEvalZeroObj (quotientIdealObj V k J hJ)
  let : Module (MvPolynomial (Option V) k) P := P.isModule
  let Q := quotientIdealObj (Option V) k J_ext hJ_ext
  let toFunRing : (MvPolynomial V k ⧸ J) →+* (MvPolynomial (Option V) k ⧸ J_ext) :=
    Ideal.Quotient.lift J
      ((Ideal.Quotient.mk J_ext).comp (MvPolynomial.rename Option.some).toRingHom)
      fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  let invFunRing : (MvPolynomial (Option V) k ⧸ J_ext) →+* (MvPolynomial V k ⧸ J) :=
    Ideal.Quotient.lift J_ext ((Ideal.Quotient.mk J).comp (evalZeroAlgHom V k).toRingHom)
      fun _ hf ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_comap.mp ((comap_evalZeroAlgHom_eq J).symm ▸ hf))
  have hli : ∀ x : MvPolynomial V k ⧸ J, invFunRing (toFunRing x) = x := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
    change Ideal.Quotient.mk J (evalZeroAlgHom V k (MvPolynomial.rename Option.some a)) = _
    rw [evalZeroAlgHom_rename_some]
  have hri : ∀ y : MvPolynomial (Option V) k ⧸ J_ext, toFunRing (invFunRing y) = y := fun y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := J_ext) y
    change Ideal.Quotient.mk J_ext (MvPolynomial.rename Option.some (evalZeroAlgHom V k f)) =
      Ideal.Quotient.mk J_ext f
    rw [Ideal.Quotient.eq]; refine Ideal.mem_sup_right ((ker_evalZeroAlgHom V k) ▸ ?_)
    rw [RingHom.mem_ker]
    change evalZeroAlgHom V k (MvPolynomial.rename Option.some (evalZeroAlgHom V k f) - f) = 0
    rw [map_sub, evalZeroAlgHom_rename_some, sub_self]
  refine GradedModuleCat.isoMk (M := P) (N := Q)
    { toFun := fun x ↦ toFunRing x, invFun := fun y ↦ invFunRing y,
      left_inv := fun x ↦ hli x, right_inv := fun y ↦ hri y,
      map_add' := fun x₁ x₂ ↦ toFunRing.map_add x₁ x₂,
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
        change toFunRing (Ideal.Quotient.mk J (evalZeroAlgHom V k r * a)) =
          Ideal.Quotient.mk J_ext r * toFunRing (Ideal.Quotient.mk J a)
        rw [map_mul (Ideal.Quotient.mk J), map_mul toFunRing,
          ← hri (Ideal.Quotient.mk J_ext r)]; rfl } fun p x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
  change Ideal.Quotient.mk J a ∈ (quotientIdealObj V k J hJ).grading.piece p ↔
    Ideal.Quotient.mk J_ext (MvPolynomial.rename Option.some a) ∈ Q.grading.piece p
  rw [mem_quotientIdealGrading_piece_iff, mem_quotientIdealGrading_piece_iff]
  refine ⟨fun ⟨b, hb, hmk⟩ ↦ ⟨MvPolynomial.rename Option.some b,
      rename_mem_mvPolynomialGrade Option.some hb, Ideal.Quotient.eq.mpr ?_⟩,
    fun ⟨c, hc, hmk⟩ ↦ ⟨evalZeroAlgHom V k c, evalZeroAlgHom_mem_mvPolynomialGrade V k hc, ?_⟩⟩
  · rw [← map_sub]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp hmk))
  · simpa [invFunRing, toFunRing, evalZeroAlgHom_rename_some] using congrArg invFunRing hmk
end PushForwardEvalZero
private theorem polyPd_eq_of_polyBettiSeries_eq.{u} {V₁ V₂ k : Type u} [Field k]
    [Finite V₁] [Finite V₂] {M : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    [Module.Finite (MvPolynomial V₁ k) M] {N : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)}
    [Module.Finite (MvPolynomial V₂ k) N] (hser : polyBettiSeries M = polyBettiSeries N) :
    polyPd M = polyPd N := by
  have hle : ∀ {W₁ W₂ : Type u} [Finite W₁] [Finite W₂]
      {A : GradedModuleCat.{u} (mvPolynomialGrade W₁ k)} [Module.Finite (MvPolynomial W₁ k) A]
      {B : GradedModuleCat.{u} (mvPolynomialGrade W₂ k)} [Module.Finite (MvPolynomial W₂ k) B],
      polyBettiSeries A = polyBettiSeries B → polyPd A ≤ polyPd B := by
    intro W₁ W₂ _ _ A _ B _ hAB; cases hB : polyPd B with
    | bot => exact ((polyPd_eq_bot_iff A).mpr ((polyReg_eq_bot_iff A).mp (by
        rw [polyReg_def, hAB, ← polyReg_def, polyReg_eq_bot_iff, ← polyPd_eq_bot_iff]
        exact hB))).le
    | coe q =>
        refine (polyPd_le_iff A q).mpr fun i hi j ↦
          Eq.trans ?_ ((polyPd_le_iff B q).mp hB.le i hi j)
        simpa only [coeff_polyBettiSeries_natCast] using
          congrArg (fun S : Bigraded.Series ↦ S.coeff ((i : ℤ), j)) hAB
  exact le_antisymm (hle hser) (hle hser.symm)
section PushForwardEvalZeroBetti
universe u
variable {V k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra
private theorem end_mul_apply {X : Type*} [AddCommGroup X] [Module k X]
    (f g : Module.End k X) (x : X) : (f * g) x = f (g x) := rfl
private noncomputable def polyExtendBaseAct (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    MvPolynomial V k →+* Module.End k (⨁ _ : ℕ, M) where
  toFun b := DirectSum.lmap fun _ ↦ (LinearMap.lsmul (MvPolynomial V k) M b).restrictScalars k
  map_one' := DirectSum.linearMap_ext k fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_mul' b₁ b₂ := DirectSum.linearMap_ext k fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [mul_smul, mul_comm b₁ b₂]
  map_zero' := DirectSum.linearMap_ext k fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := DirectSum.linearMap_ext k fun _ ↦ LinearMap.ext fun _ ↦ by simp
private noncomputable def polyExtendShiftEnd (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    Module.End k (⨁ _ : ℕ, M) :=
  DirectSum.toModule k ℕ (⨁ _ : ℕ, M) fun m ↦ DirectSum.lof k ℕ (fun _ ↦ M) (m + 1)
private theorem polyExtendBaseAct_commute_shiftEnd
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) (b : MvPolynomial V k) :
    Commute (polyExtendBaseAct M b) (polyExtendShiftEnd M) :=
  DirectSum.linearMap_ext k fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [polyExtendBaseAct, polyExtendShiftEnd]
private noncomputable def polyExtendRingHom (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    MvPolynomial (Option V) k →+* Module.End k (⨁ _ : ℕ, M) :=
  (Polynomial.eval₂RingHom' (polyExtendBaseAct M) (polyExtendShiftEnd M)
    (polyExtendBaseAct_commute_shiftEnd M)).comp (MvPolynomial.optionEquivLeft k V).toRingHom
private theorem optionEquivLeft_rename_some (b : MvPolynomial V k) :
    MvPolynomial.optionEquivLeft k V (MvPolynomial.rename Option.some b) = Polynomial.C b := by
  induction b using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ _ hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.C_mul]
private theorem polyExtendRingHom_X_none (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    polyExtendRingHom M (MvPolynomial.X none) = polyExtendShiftEnd M := by
  simp [polyExtendRingHom, MvPolynomial.optionEquivLeft_X_none]
private theorem polyExtendRingHom_rename_some (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (b : MvPolynomial V k) :
    polyExtendRingHom M (MvPolynomial.rename Option.some b) = polyExtendBaseAct M b := by
  simp [polyExtendRingHom, optionEquivLeft_rename_some]
private theorem polyExtendShiftEnd_of (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (m : ℕ) (x : M) : polyExtendShiftEnd M (DirectSum.of (fun _ : ℕ ↦ (M : Type u)) m x) =
      DirectSum.of (fun _ : ℕ ↦ (M : Type u)) (m + 1) x := by
  rw [← DirectSum.lof_eq_of k, polyExtendShiftEnd, DirectSum.toModule_lof, DirectSum.lof_eq_of]
private theorem polyExtendBaseAct_of (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (b : MvPolynomial V k) (m : ℕ) (x : M) :
    polyExtendBaseAct M b (DirectSum.of (fun _ : ℕ ↦ (M : Type u)) m x) =
      DirectSum.of (fun _ : ℕ ↦ (M : Type u)) m (b • x) := by
  rw [← DirectSum.lof_eq_of k]; simp [polyExtendBaseAct, DirectSum.lof_eq_of]
private theorem polyExtendShiftEnd_apply_zero (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (v : ⨁ _ : ℕ, M) : polyExtendShiftEnd M v 0 = 0 := by
  refine DirectSum.induction_on v (by simp) (fun m x ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  rw [polyExtendShiftEnd_of,
    DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) (m + 1) 0 x (Nat.zero_ne_add_one m)]
private theorem polyExtendShiftEnd_apply_succ (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (v : ⨁ _ : ℕ, M) (m : ℕ) : polyExtendShiftEnd M v (m + 1) = v m := by
  refine DirectSum.induction_on v (by simp) (fun j x ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  rw [polyExtendShiftEnd_of]; by_cases hjm : j = m
  · subst hjm; simp
  · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) (j + 1) (m + 1) x (by omega),
      DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) j m x (Ne.symm hjm)]
private theorem polyExtendBaseAct_apply (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (b : MvPolynomial V k) (v : ⨁ _ : ℕ, M) (m : ℕ) : polyExtendBaseAct M b v m = b • v m := by
  refine DirectSum.induction_on v (by simp) (fun j _ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂, smul_add])
  rw [polyExtendBaseAct_of]; by_cases hjm : j = m
  · subst hjm; simp
  · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) j m _ (Ne.symm hjm),
      DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M) j m _ (Ne.symm hjm), smul_zero]

private theorem polyExtendRingHom_smul_mem (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    {d p : ℤ} {a : MvPolynomial (Option V) k} {u : ⨁ _ : ℕ, M}
    (ha : a ∈ mvPolynomialGrade (Option V) k d)
    (hu : u ∈ (InternalGrading.directSum (fun m : ℕ ↦ (M.shiftObj (m : ℤ)).grading)).piece p) :
    polyExtendRingHom M a u ∈
      (InternalGrading.directSum (fun m : ℕ ↦ (M.shiftObj (m : ℤ)).grading)).piece (d + p) := by
  classical
  let G := InternalGrading.directSum (fun m : ℕ ↦ (M.shiftObj (m : ℤ)).grading)
  have hmem_iff (q : ℤ) (v : ⨁ _ : ℕ, M) :
      v ∈ G.piece q ↔ ∀ m : ℕ, v m ∈ M.grading.piece (q - m) := by
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
    exact forall_congr' fun _ ↦ GradedModuleCat.mem_shiftObj_piece_iff _ _ _ _
  have hshift_pow (m : ℕ) : ∀ (q : ℤ) (v : ⨁ _ : ℕ, M), v ∈ G.piece q →
      polyExtendRingHom M ((MvPolynomial.X none : MvPolynomial (Option V) k) ^ m) v ∈
        G.piece (q + m) := by
    induction m with
    | zero => intro _ _ hv; simpa using hv
    | succ m ih =>
        intro q v hv; rw [pow_succ', map_mul, end_mul_apply, polyExtendRingHom_X_none]
        have hv' := (hmem_iff _ _).mp (ih q v hv); refine (hmem_iff _ _).mpr fun j ↦ ?_
        cases j with
        | zero => rw [polyExtendShiftEnd_apply_zero]; exact Submodule.zero_mem _
        | succ r =>
            rw [polyExtendShiftEnd_apply_succ,
              show q + ((m + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = q + (m : ℤ) - (r : ℤ) by omega]
            exact hv' r
  have hbase (r q : ℤ) (b : MvPolynomial V k) (hb : b ∈ mvPolynomialGrade V k r)
      (v : ⨁ _ : ℕ, M) (hv : v ∈ G.piece q) :
      polyExtendRingHom M (MvPolynomial.rename Option.some b) v ∈ G.piece (r + q) := by
    rw [polyExtendRingHom_rename_some, hmem_iff]; intro m
    rw [polyExtendBaseAct_apply, show r + q - (m : ℤ) = r + (q - (m : ℤ)) by omega]
    exact SetLike.GradedSMul.smul_mem hb ((hmem_iff q v).mp hv m)
  rcases lt_or_ge d 0 with hd | hd
  · rw [mvPolynomialGrade_of_neg (Option V) k hd, Submodule.mem_bot] at ha
    rw [ha, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · lift d to ℕ using hd
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
    rw [MvPolynomial.as_sum a, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hs_deg : s.degree = d := by
      have h1 := ha (MvPolynomial.mem_support_iff.mp hs); rw [Finsupp.weight_apply] at h1
      simpa only [Finsupp.degree_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h1
    let s' : V →₀ ℕ := s.comapDomain Option.some (Option.some_injective V).injOn
    have hs_eq : Finsupp.single none (s none) + Finsupp.mapDomain Option.some s' = s := by
      ext (⟨⟩ | v)
      · simp [Finsupp.mapDomain_of_notMem_range]
      · simp [s', Finsupp.mapDomain_apply_of_injective (Option.some_injective V)]
    have hs_deg_add : s none + s'.degree = d := by
      have hsum : (Finsupp.single none (s none) + Finsupp.mapDomain Option.some s').sum
          (fun _ c ↦ c) = s none + s'.sum (fun _ c ↦ c) := by
        rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
          Finsupp.sum_mapDomain_index (f := Option.some) (h := fun _ c ↦ c)
            (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
      rw [Finsupp.degree_apply] at hs_deg ⊢
      simpa only [Finsupp.sum, hs_eq, hs_deg] using hsum.symm
    have hmon : MvPolynomial.monomial s (a.coeff s) =
        (MvPolynomial.X none : MvPolynomial (Option V) k) ^ s none *
          MvPolynomial.rename Option.some (MvPolynomial.monomial s' (a.coeff s)) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, hs_eq]
    rw [hmon, map_mul, end_mul_apply]
    have h2 := hshift_pow (s none) _ _
      (hbase (s'.degree : ℤ) p _ (monomial_mem_mvPolynomialGrade V k s' (a.coeff s)) u hu)
    rwa [show (s'.degree : ℤ) + p + (s none : ℤ) = (d : ℤ) + p by omega] at h2

private noncomputable def polyExtendObj (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    GradedModuleCat.{u} (mvPolynomialGrade (Option V) k) :=
  let _ : Module (MvPolynomial (Option V) k) (⨁ _ : ℕ, M) :=
    Module.compHom (⨁ _ : ℕ, M) (polyExtendRingHom M)
  { carrier := ⨁ _ : ℕ, M, isModule := inferInstance
    isScalarTower := ⟨fun c a u ↦ by
      change polyExtendRingHom M (c • a) u = c • polyExtendRingHom M a u
      rw [Algebra.smul_def, map_mul, end_mul_apply, MvPolynomial.algebraMap_eq,
        ← MvPolynomial.rename_C Option.some c, polyExtendRingHom_rename_some]
      exact DFinsupp.ext fun m ↦ by
        rw [polyExtendBaseAct_apply, DirectSum.smul_apply, ← MvPolynomial.algebraMap_eq,
          algebraMap_smul]⟩
    grading := InternalGrading.directSum (fun m : ℕ ↦ (M.shiftObj (m : ℤ)).grading)
    gradedSMul := ⟨fun {_ _} _ _ ha hu ↦ polyExtendRingHom_smul_mem M ha hu⟩ }

private def toSum {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (u : polyExtendObj M) : ⨁ _ : ℕ, M := u
private def ofSum {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (u : ⨁ _ : ℕ, M) : polyExtendObj M := u
@[simp] private theorem toSum_ofSum {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (u : ⨁ _ : ℕ, M) : toSum (ofSum u) = u := rfl
@[simp] private theorem ofSum_zero {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} :
    ofSum (0 : ⨁ _ : ℕ, M) = 0 := rfl
@[simp] private theorem ofSum_add {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (u v : ⨁ _ : ℕ, M) : ofSum (u + v) = ofSum u + ofSum v := rfl
private theorem toSum_ext {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {u v : polyExtendObj M} (h : ∀ m : ℕ, toSum u m = toSum v m) : u = v := DFinsupp.ext h
private theorem toSum_smul {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (a : MvPolynomial (Option V) k) (u : polyExtendObj M) :
    toSum (a • u) = polyExtendRingHom M a (toSum u) := rfl
private theorem mem_polyExtendObj_piece_iff {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {p : ℤ} {u : polyExtendObj M} :
    u ∈ (polyExtendObj M).grading.piece p ↔ ∀ m : ℕ, toSum u m ∈ M.grading.piece (p - m) := by
  change toSum u ∈
    (InternalGrading.directSum (fun m : ℕ ↦ (M.shiftObj (m : ℤ)).grading)).piece p ↔ _
  rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
  exact forall_congr' fun _ ↦ GradedModuleCat.mem_shiftObj_piece_iff _ _ _ _
private theorem lmap_apply_coord {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : M₁ ⟶ M₂) (v : ⨁ _ : ℕ, M₁) (m : ℕ) :
    (DirectSum.lmap fun _ : ℕ ↦ f.hom.restrictScalars k) v m = f.hom (v m) := by
  refine DirectSum.induction_on v (by simp) (fun j _ ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
  rw [← DirectSum.lof_eq_of k, DirectSum.lmap_lof, LinearMap.restrictScalars_apply,
    DirectSum.lof_eq_of, DirectSum.lof_eq_of]; by_cases hjm : j = m
  · subst hjm; simp
  · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₂) j m _ (Ne.symm hjm),
      DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ M₁) j m _ (Ne.symm hjm), map_zero]

private noncomputable def polyExtendMap {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : M₁ ⟶ M₂) : polyExtendObj M₁ ⟶ polyExtendObj M₂ :=
  let g : (⨁ _ : ℕ, M₁) →ₗ[k] (⨁ _ : ℕ, M₂) := DirectSum.lmap fun _ ↦ f.hom.restrictScalars k
  have hsmul : ∀ (a : MvPolynomial (Option V) k) (v : ⨁ _ : ℕ, M₁),
      g (polyExtendRingHom M₁ a v) = polyExtendRingHom M₂ a (g v) := fun a v ↦ by
    induction a using MvPolynomial.induction_on generalizing v with
    | C c =>
        rw [← MvPolynomial.rename_C Option.some c, polyExtendRingHom_rename_some,
          polyExtendRingHom_rename_some]
        exact DFinsupp.ext fun m ↦ by
          rw [lmap_apply_coord, polyExtendBaseAct_apply, polyExtendBaseAct_apply,
            lmap_apply_coord, f.hom.map_smul]
    | add _ _ hp hq =>
        simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) (hp v) (hq v)
    | mul_X _ o hp =>
        rw [map_mul, map_mul, end_mul_apply, end_mul_apply,
          hp (polyExtendRingHom M₁ (MvPolynomial.X o) v)]
        congr 1; rcases o with _ | w
        · rw [polyExtendRingHom_X_none, polyExtendRingHom_X_none]; refine DFinsupp.ext fun m ↦ ?_
          cases m with
          | zero => rw [lmap_apply_coord, polyExtendShiftEnd_apply_zero,
              polyExtendShiftEnd_apply_zero, map_zero]
          | succ _ => rw [lmap_apply_coord, polyExtendShiftEnd_apply_succ,
              polyExtendShiftEnd_apply_succ, lmap_apply_coord]
        · rw [← MvPolynomial.rename_X Option.some w, polyExtendRingHom_rename_some,
            polyExtendRingHom_rename_some]
          exact DFinsupp.ext fun m ↦ by
            rw [lmap_apply_coord, polyExtendBaseAct_apply, polyExtendBaseAct_apply,
              lmap_apply_coord, f.hom.map_smul]
  GradedModuleCat.ofHom (M := polyExtendObj M₁) (N := polyExtendObj M₂)
    { toFun := fun u ↦ ofSum (g (toSum u)), map_add' := fun u v ↦ g.map_add (toSum u) (toSum v),
      map_smul' := fun a u ↦ hsmul a (toSum u) }
    (LinearMap.isHomogeneous_def.mpr fun p u hu ↦ by
      let G₁ := InternalGrading.directSum (fun m : ℕ ↦ (M₁.shiftObj (m : ℤ)).grading)
      let G₂ := InternalGrading.directSum (fun m : ℕ ↦ (M₂.shiftObj (m : ℤ)).grading)
      change toSum u ∈ G₁.piece p at hu; change g (toSum u) ∈ G₂.piece (p + 0); rw [add_zero]
      rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hu ⊢
      intro m; rw [GradedModuleCat.mem_shiftObj_piece_iff, lmap_apply_coord]
      exact GradedModuleCat.map_mem f ((GradedModuleCat.mem_shiftObj_piece_iff ..).mp (hu m)))
private theorem polyExtendMap_apply_coord {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : M₁ ⟶ M₂) (u : polyExtendObj M₁) (m : ℕ) :
    toSum ((polyExtendMap f).hom u) m = f.hom (toSum u m) := lmap_apply_coord f (toSum u) m
private theorem polyExtendRingHom_X_none_pow_of_zero
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) (m : ℕ) (x : M) :
    polyExtendRingHom M ((MvPolynomial.X none : MvPolynomial (Option V) k) ^ m)
        (DirectSum.of (fun _ : ℕ ↦ (M : Type u)) 0 x) =
      DirectSum.of (fun _ : ℕ ↦ (M : Type u)) m x := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', map_mul, end_mul_apply, ih, polyExtendRingHom_X_none, polyExtendShiftEnd_of]

private noncomputable def polyExtendFreeIso {J : Type u} (d : J → ℤ) :
    polyExtendObj (GradedModuleCat.free (mvPolynomialGrade V k) d) ≅
      GradedModuleCat.free (mvPolynomialGrade (Option V) k) d := by
  classical
  let FV := GradedModuleCat.free (mvPolynomialGrade V k) d
  let FO := GradedModuleCat.free (mvPolynomialGrade (Option V) k) d
  let x0 : MvPolynomial (Option V) k := MvPolynomial.X none
  let genO := GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade (Option V) k) (d := d)
  let g : FO ⟶ polyExtendObj FV := GradedModuleCat.freeLift fun i : J ↦
    ⟨ofSum (DirectSum.of (fun _ : ℕ ↦ (FV : Type u)) 0 (GradedModuleCat.freeGenerator i)),
      mem_polyExtendObj_piece_iff.mpr fun m ↦ by
        rw [toSum_ofSum]; rcases eq_or_ne m 0 with rfl | hm
        · simpa using GradedModuleCat.freeGenerator_mem_free_piece i
        · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ (FV : Type u)) 0 m _ hm]
          exact Submodule.zero_mem _⟩
  let invk : (⨁ _ : ℕ, FV) →ₗ[k] FO :=
    DirectSum.toModule k ℕ FO fun m ↦ DirectSum.toModule k J FO fun i ↦
      { toFun := fun a ↦ (x0 ^ m * MvPolynomial.rename Option.some a) • genO i
        map_add' := fun _ _ ↦ by rw [map_add, mul_add, add_smul]
        map_smul' := fun _ _ ↦ by
          simp only [RingHom.id_apply]; rw [map_smul, mul_smul_comm, smul_assoc] }
  have hof_gen : ∀ {W : Type u} (d' : J → ℤ) (i : J) (a : MvPolynomial W k),
      DirectSum.of (fun _ : J ↦ MvPolynomial W k) i a =
        a • GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade W k) (d := d') i := fun _ _ _ ↦ by
    rw [GradedModuleCat.freeGenerator_eq_lof, ← map_smul]; simp [DirectSum.lof_eq_of]
  have hfg_sum : ∀ v : ⨁ _ : ℕ, FV, toSum (g.hom (invk v)) = v := fun v ↦ by
    refine DirectSum.induction_on v (by rw [map_zero, map_zero]; rfl) (fun m x ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂)
    refine DirectSum.induction_on x (by rw [map_zero, map_zero, map_zero]; rfl) (fun i a ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂)
    have hinv : invk (DirectSum.of (fun _ : ℕ ↦ (FV : Type u)) m
        (DirectSum.of (fun _ : J ↦ MvPolynomial V k) i a)) =
        (x0 ^ m * MvPolynomial.rename Option.some a) • genO i := by
      rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, ← DirectSum.lof_eq_of k,
        DirectSum.toModule_lof]; rfl
    rw [hinv, map_smul, GradedModuleCat.freeLift_generator, toSum_smul, toSum_ofSum, map_mul,
      end_mul_apply, polyExtendRingHom_rename_some, polyExtendBaseAct_of, ← hof_gen d i a,
      polyExtendRingHom_X_none_pow_of_zero]
  have hgf : ∀ w : FO, invk (toSum (g.hom w)) = w := fun w ↦ by
    refine DirectSum.induction_on w (by rw [map_zero]; exact map_zero invk) (fun i f ↦ ?_)
      (fun u₁ u₂ h₁ h₂ ↦ by
        rw [map_add g.hom]; change invk (toSum (g.hom u₁) + toSum (g.hom u₂)) = _
        rw [map_add invk, h₁, h₂])
    rw [hof_gen d i f, map_smul, GradedModuleCat.freeLift_generator, toSum_smul, toSum_ofSum,
      ← (MvPolynomial.optionEquivLeft k V).symm_apply_apply f]
    generalize MvPolynomial.optionEquivLeft k V f = p
    induction p using Polynomial.induction_on' with
    | add _ _ hp₁ hp₂ => rw [map_add, map_add, LinearMap.add_apply, map_add, hp₁, hp₂, add_smul]
    | monomial m a =>
        have hma : (MvPolynomial.optionEquivLeft k V).symm (Polynomial.monomial m a) =
            x0 ^ m * MvPolynomial.rename Option.some a :=
          (MvPolynomial.optionEquivLeft k V).injective <| by
            rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none,
              optionEquivLeft_rename_some, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hma, map_mul, end_mul_apply, polyExtendRingHom_rename_some, polyExtendBaseAct_of,
          ← hof_gen d i a, polyExtendRingHom_X_none_pow_of_zero, ← DirectSum.lof_eq_of k,
          DirectSum.toModule_lof, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]; rfl
  have hfg : Function.RightInverse (fun u ↦ invk (toSum u)) g.hom := fun u ↦
    toSum_ext fun m ↦ congrArg (· m) (hfg_sum (toSum u))
  have : IsIso g := (GradedModuleCat.isIso_iff_bijective g).mpr
    ⟨Function.LeftInverse.injective hgf, hfg.surjective⟩
  exact (asIso g).symm

private theorem isSMulRegular_polyExtendObj_X_none
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    IsSMulRegular (polyExtendObj N)
      (MvPolynomial.X (none : Option V) : MvPolynomial (Option V) k) := fun u₁ u₂ hu ↦ by
  have hu' : polyExtendShiftEnd N (toSum u₁) = polyExtendShiftEnd N (toSum u₂) := by
    simpa only [toSum_smul, polyExtendRingHom_X_none] using congrArg toSum hu
  exact toSum_ext fun m ↦ by
    have hm := congrArg (fun w : ⨁ _ : ℕ, N ↦ w (m + 1)) hu'
    rwa [polyExtendShiftEnd_apply_succ, polyExtendShiftEnd_apply_succ] at hm

private noncomputable def quotSMulPolyExtendIso (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    quotSMulObj (polyExtendObj N) (X_mem_mvPolynomialGrade_one (Option V) k none) ≅
      pushForwardEvalZeroObj N := by
  let hX := X_mem_mvPolynomialGrade_one (Option V) k none
  let ofN := DirectSum.of (fun _ : ℕ ↦ (N : Type u))
  have hε_smul : ∀ (a : MvPolynomial (Option V) k) (v : ⨁ _ : ℕ, N),
      polyExtendRingHom N a v 0 = evalZeroAlgHom V k a • (v 0) := fun a v ↦ by
    induction a using MvPolynomial.induction_on generalizing v with
    | C c => rw [← MvPolynomial.rename_C Option.some c, polyExtendRingHom_rename_some,
        polyExtendBaseAct_apply, evalZeroAlgHom_rename_some]
    | add _ _ hp hq =>
        rw [map_add, LinearMap.add_apply, DirectSum.add_apply, hp, hq, map_add, add_smul]
    | mul_X _ o hp =>
        rw [map_mul, end_mul_apply, hp (polyExtendRingHom N (MvPolynomial.X o) v)]
        rcases o with _ | w
        · rw [polyExtendRingHom_X_none, polyExtendShiftEnd_apply_zero, smul_zero, map_mul,
            evalZeroAlgHom_X_none, mul_zero, zero_smul]
        · rw [← MvPolynomial.rename_X Option.some w, polyExtendRingHom_rename_some,
            polyExtendBaseAct_apply, map_mul, evalZeroAlgHom_rename_some, mul_smul]
  let ε : polyExtendObj N ⟶ pushForwardEvalZeroObj N :=
    GradedModuleCat.ofHom (M := polyExtendObj N) (N := pushForwardEvalZeroObj N)
      { toFun := fun u ↦ toPush (toSum u 0), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun a u ↦ hε_smul a (toSum u) }
      (LinearMap.isHomogeneous_def.mpr fun r u hu ↦ by
        rw [add_zero]; have h0 := mem_polyExtendObj_piece_iff.mp hu 0
        rw [Nat.cast_zero, sub_zero] at h0
        exact (mem_pushForwardEvalZeroObj_piece_iff N r (toPush (toSum u 0))).mpr h0)
  have hεX : ∀ u : polyExtendObj N,
      ε.hom ((MvPolynomial.X (none : Option V) : MvPolynomial (Option V) k) • u) = 0 := fun u ↦ by
    change toPush (polyExtendRingHom N (MvPolynomial.X none) (toSum u) 0) = 0
    rw [polyExtendRingHom_X_none, polyExtendShiftEnd_apply_zero]; rfl
  let fwd := quotSMulDesc hX ε hεX
  let invFun : pushForwardEvalZeroObj N → quotSMulObj (polyExtendObj N) hX := fun x ↦
    (quotSMulπ (polyExtendObj N) hX).hom (ofSum (ofN 0 (ofPush x)))
  have hrl : ∀ x : pushForwardEvalZeroObj N, fwd.hom (invFun x) = x := fun x ↦ by
    dsimp only [fwd, invFun, ofN]; rw [hom_quotSMulDesc_quotSMulπ]
    change toPush (DirectSum.of (fun _ : ℕ ↦ (N : Type u)) 0 (ofPush x) 0) = x
    rw [DirectSum.of_eq_same]; rfl
  have hlr_sum : ∀ v : ⨁ _ : ℕ, N,
      invFun (toPush (v 0)) = (quotSMulπ (polyExtendObj N) hX).hom (ofSum v) := fun v ↦ by
    refine DirectSum.induction_on v ?_ (fun m x ↦ ?_) (fun v₁ v₂ h₁ h₂ ↦ ?_)
    · dsimp only [invFun, ofPush, toPush, ofN]
      rw [DirectSum.zero_apply, map_zero (ofN 0), ofSum_zero, map_zero]
    · cases m with
      | zero => dsimp only [invFun, ofPush, toPush, ofN]; rw [DirectSum.of_eq_same]
      | succ r =>
          dsimp only [invFun, ofPush, toPush, ofN]
          rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ (N : Type u)) (r + 1) 0 x
            (Nat.zero_ne_add_one r), map_zero (ofN 0), ofSum_zero, map_zero]
          have hsh : ofSum (ofN (r + 1) x) =
              (MvPolynomial.X none : MvPolynomial (Option V) k) • ofSum (ofN r x) :=
            toSum_ext fun _ ↦ by
              rw [toSum_smul, toSum_ofSum, toSum_ofSum, polyExtendRingHom_X_none,
                polyExtendShiftEnd_of]
          rw [hsh, hom_quotSMulπ_smul]
    · dsimp only [invFun, ofPush, toPush, ofN]
      rw [DirectSum.add_apply, map_add (ofN 0), ofSum_add, map_add, ofSum_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
  have hlr : ∀ w : quotSMulObj (polyExtendObj N) hX, invFun (fwd.hom w) = w := fun w ↦ by
    obtain ⟨u, rfl⟩ := quotSMulπ_surjective (polyExtendObj N) hX w
    rw [hom_quotSMulDesc_quotSMulπ]; exact hlr_sum (toSum u)
  have : IsIso fwd := (GradedModuleCat.isIso_iff_bijective fwd).mpr
    ⟨Function.LeftInverse.injective hlr, Function.RightInverse.surjective hrl⟩
  exact asIso fwd
private theorem sum_support_of_coord {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (s : Finset ℕ) (y : ℕ → M) (m : ℕ) :
    (∑ j ∈ s, DirectSum.of (fun _ : ℕ ↦ (M : Type u)) j (y j)) m = if m ∈ s then y m else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, DirectSum.add_apply, ih]; by_cases hma : m = a
      · subst hma; simp [ha]
      · rw [DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ (M : Type u)) a m _ hma, zero_add]; simp [hma]
private theorem ofSum_sum {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (s : Finset ℕ) (f : ℕ → ⨁ _ : ℕ, M) : ∑ j ∈ s, ofSum (f j) = ofSum (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ofSum_add]
private theorem exists_preimage_polyExtendMap {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : M₁ ⟶ M₂) (u : polyExtendObj M₂) (h : ∀ m : ℕ, ∃ y : M₁, f.hom y = toSum u m) :
    ∃ v : polyExtendObj M₁, (polyExtendMap f).hom v = u := by
  classical
  choose y hy using h
  refine ⟨ofSum (∑ m ∈ (toSum u).support,
      DirectSum.of (fun _ : ℕ ↦ (M₁ : Type u)) m (y m)), toSum_ext fun m ↦ ?_⟩
  rw [polyExtendMap_apply_coord, toSum_ofSum, sum_support_of_coord]; split_ifs with hm
  · exact hy m
  · rw [map_zero, DFinsupp.notMem_support_iff.mp hm]
private theorem polyExtendMap_comp_id {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₁) (h : f ≫ g = 𝟙 M₁) :
    polyExtendMap f ≫ polyExtendMap g = 𝟙 (polyExtendObj M₁) :=
  GradedModuleCat.hom_ext <| LinearMap.ext fun u ↦ toSum_ext fun m ↦ by
    rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, polyExtendMap_apply_coord,
      polyExtendMap_apply_coord, ← LinearMap.comp_apply, ← GradedModuleCat.hom_comp, h]; rfl
private noncomputable def polyExtendIso {M₁ M₂ : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (e : M₁ ≅ M₂) : polyExtendObj M₁ ≅ polyExtendObj M₂ where
  hom := polyExtendMap e.hom
  inv := polyExtendMap e.inv
  hom_inv_id := polyExtendMap_comp_id e.hom e.inv e.hom_inv_id
  inv_hom_id := polyExtendMap_comp_id e.inv e.hom e.inv_hom_id
private theorem polyExtend_finite_and_betti [Finite V]
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) N] :
    Module.Finite (MvPolynomial (Option V) k) (polyExtendObj N) ∧
      ∀ (i : ℕ) (j : ℤ), polyBetti (polyExtendObj N) i j = polyBetti N i j := by
  classical
  obtain ⟨J, hJ, d, r, hr, hiso⟩ := exists_minimal_free_resolution N
  let P (n : ℕ) := polyExtendObj (r.termObj n)
  let leqv {A B : GradedModuleCat.{u} (mvPolynomialGrade (Option V) k)} (e : A ≅ B) :
      B ≃ₗ[MvPolynomial (Option V) k] A :=
    LinearEquiv.ofLinearMap e.inv.hom e.hom.hom
      (congrArg GradedModuleCat.Hom.hom e.hom_inv_id)
      (congrArg GradedModuleCat.Hom.hom e.inv_hom_id)
  have hiso' (n : ℕ) :
      Nonempty (P n ≅ GradedModuleCat.free (mvPolynomialGrade (Option V) k) (d n)) :=
    ⟨polyExtendIso (hiso n).some ≪≫ polyExtendFreeIso (d n)⟩
  have hsurj : Function.Surjective (polyExtendMap r.augmentation).hom := fun u ↦
    exists_preimage_polyExtendMap r.augmentation u fun m ↦ r.surjective_π (toSum u m)
  have : Module.Finite (MvPolynomial (Option V) k) (P 0) :=
    have : Module.Finite (MvPolynomial (Option V) k)
        (GradedModuleCat.free (mvPolynomialGrade (Option V) k) (d 0)) :=
      Module.Finite.instDirectSum _
    Module.Finite.equiv (leqv (hiso' 0).some)
  have hfinN : Module.Finite (MvPolynomial (Option V) k) (polyExtendObj N) :=
    Module.Finite.of_surjective (polyExtendMap r.augmentation).hom hsurj
  let r' : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade (Option V) k)
      (polyExtendObj N).grading :=
    { X := fun n ↦ (P n).carrier, addCommGroup := fun n ↦ (P n).isAddCommGroup
      module := fun n ↦ (P n).isModule, moduleBase := fun n ↦ (P n).isModuleBase
      isScalarTower := fun n ↦ (P n).isScalarTower, grading := fun n ↦ (P n).grading
      gradedSMul := fun n ↦ (P n).gradedSMul
      projective := fun n ↦
        have : Module.Projective (MvPolynomial (Option V) k)
            (GradedModuleCat.free (mvPolynomialGrade (Option V) k) (d n)) :=
          Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
        Module.Projective.of_equiv (leqv (hiso' n).some)
      d := fun n ↦ (polyExtendMap (r.differential n)).hom, π := (polyExtendMap r.augmentation).hom
      isHomogeneous_d := fun n ↦ (polyExtendMap (r.differential n)).isHomogeneous
      isHomogeneous_π := (polyExtendMap r.augmentation).isHomogeneous, surjective_π := hsurj
      exact_d_π := fun u ↦
        ⟨fun hu ↦ exists_preimage_polyExtendMap (r.differential 0) u fun m ↦
            (r.exact_d_π (toSum (M := r.termObj 0) u m)).mp (by
              rw [← polyExtendMap_apply_coord r.augmentation u m]
              exact congrArg (fun w : polyExtendObj N ↦ toSum w m) hu),
          fun ⟨v, hv⟩ ↦ toSum_ext fun m ↦ by
            rw [← hv, polyExtendMap_apply_coord, polyExtendMap_apply_coord]
            exact (r.exact_d_π _).mpr ⟨toSum (M := r.termObj 1) v m, rfl⟩⟩
      exact_d_d := fun n u ↦
        ⟨fun hu ↦ exists_preimage_polyExtendMap (r.differential (n + 1)) u fun m ↦
            (r.exact_d_d n (toSum (M := r.termObj (n + 1)) u m)).mp (by
              rw [← polyExtendMap_apply_coord (r.differential n) u m]
              exact congrArg (fun w : P n ↦ toSum w m) hu),
          fun ⟨v, hv⟩ ↦ toSum_ext fun m ↦ by
            rw [← hv, polyExtendMap_apply_coord, polyExtendMap_apply_coord]
            exact (r.exact_d_d n _).mpr ⟨toSum (M := r.termObj (n + 2)) v m, rfl⟩⟩ }
  have hr'_min : r'.IsMinimal := GradedProjectiveResolution.isMinimal_iff.mpr fun n u ↦ by
    let AposO : Submodule k (MvPolynomial (Option V) k) :=
      ⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade (Option V) k q
    have hle : (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) ≤
        AposO.comap (MvPolynomial.rename Option.some).toLinearMap :=
      iSup₂_le fun q hq _ ha ↦ Submodule.mem_comap.mpr (Submodule.mem_iSup_of_mem q
        (Submodule.mem_iSup_of_mem hq (rename_mem_mvPolynomialGrade Option.some ha)))
    let u' : P (n + 1) := u; let w : P n := (polyExtendMap (r.differential n)).hom u'
    have hw_eq : ∑ m ∈ (toSum w).support,
        ofSum (DirectSum.of (fun _ : ℕ ↦ (r.termObj n : Type u)) m (toSum w m)) = w := by
      rw [ofSum_sum]; refine toSum_ext fun m ↦ ?_
      rw [toSum_ofSum, sum_support_of_coord]
      split_ifs with hm <;> [rfl; exact (DFinsupp.notMem_support_iff.mp hm).symm]
    change w ∈ AposO • (⊤ : Submodule k (P n))
    rw [← hw_eq]; refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hwm : toSum w m ∈ (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) •
        (⊤ : Submodule k (r.X n)) := by
      simpa only [w, polyExtendMap_apply_coord] using
        GradedProjectiveResolution.isMinimal_iff.mp hr n (toSum u' m)
    exact Submodule.smul_induction_on hwm
      (fun a ha y _ ↦ by
        have hsm : ofSum (DirectSum.of (fun _ : ℕ ↦ (r.termObj n : Type u)) m (a • y)) =
            MvPolynomial.rename Option.some a •
              ofSum (DirectSum.of (fun _ : ℕ ↦ (r.termObj n : Type u)) m y) := toSum_ext fun _ ↦ by
          rw [toSum_smul, toSum_ofSum, toSum_ofSum, polyExtendRingHom_rename_some,
            polyExtendBaseAct_of]
        rw [hsm]; exact Submodule.smul_mem_smul (Submodule.mem_comap.mp (hle ha)) Submodule.mem_top)
      (fun _ _ h₁ h₂ ↦ by
        rw [map_add (DirectSum.of _ m), ofSum_add]; exact Submodule.add_mem _ h₁ h₂)
  exact ⟨hfinN, fun i j ↦ (polyBetti_eq_card_of_minimal_free hr'_min (hiso' i).some j).trans
    (polyBetti_eq_card_of_minimal_free hr (hiso i).some j).symm⟩
private instance instModuleFinitePolyExtendObj [Finite V]
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) N] :
    Module.Finite (MvPolynomial (Option V) k) (polyExtendObj N) := (polyExtend_finite_and_betti N).1
private theorem polyBettiSeries_polyExtendObj [Finite V]
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) N] :
    polyBettiSeries (polyExtendObj N) = polyBettiSeries N := by
  ext ⟨m, j⟩; simp only [coeff_polyBettiSeries]
  split_ifs <;> [exact (polyExtend_finite_and_betti N).2 m.toNat j; rfl]

section PushForwardBettiFormulas
variable [Finite V] (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
  [Module.Finite (MvPolynomial V k) N]

/-- **Exact Betti formula for evaluation-at-zero pushforward**. -/
theorem polyBetti_pushForwardEvalZeroObj (i : ℕ) (j : ℤ) :
    polyBetti (pushForwardEvalZeroObj N) i j =
      polyBetti N i j + if i = 0 then 0 else polyBetti N (i - 1) (j - 1) := by
  have hbetti := (polyExtend_finite_and_betti N).2
  rw [← polyBetti_of_iso (quotSMulPolyExtendIso N) i j, polyBetti_quotSMulObj (polyExtendObj N)
    zero_lt_one (X_mem_mvPolynomialGrade_one _ _ none) (isSMulRegular_polyExtendObj_X_none N) i j,
    hbetti i j]
  split_ifs <;> [rfl; exact congrArg (polyBetti N i j + ·) (hbetti (i - 1) (j - 1))]

/-- **Bigraded Betti series of `pushForwardEvalZeroObj N`**. -/
theorem polyBettiSeries_pushForwardEvalZeroObj :
    polyBettiSeries (pushForwardEvalZeroObj N) =
      polyBettiSeries N * (1 + AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) 1) := by
  rw [← polyBettiSeries_of_iso (quotSMulPolyExtendIso N), polyBettiSeries_quotSMulObj
    (polyExtendObj N) zero_lt_one (X_mem_mvPolynomialGrade_one _ _ none)
    (isSMulRegular_polyExtendObj_X_none N), polyBettiSeries_polyExtendObj N]

/-- **Evaluation-at-zero pushforward preserves Castelnuovo–Mumford regularity**. -/
@[simp]
theorem polyReg_pushForwardEvalZeroObj : polyReg (pushForwardEvalZeroObj N) = polyReg N := by
  rw [← polyReg_of_iso (quotSMulPolyExtendIso N), polyReg_quotSMulObj (polyExtendObj N) zero_lt_one
    (X_mem_mvPolynomialGrade_one _ _ none) (isSMulRegular_polyExtendObj_X_none N), sub_self,
    WithBot.coe_zero, add_zero, polyReg_def, polyReg_def, polyBettiSeries_polyExtendObj N]

/-- **Evaluation-at-zero pushforward shifts projective dimension by `+ 1`**. -/
@[simp]
theorem polyPd_pushForwardEvalZeroObj : polyPd (pushForwardEvalZeroObj N) = polyPd N + 1 := by
  rw [← polyPd_of_iso (quotSMulPolyExtendIso N), polyPd_quotSMulObj (polyExtendObj N) zero_lt_one
    (X_mem_mvPolynomialGrade_one _ _ none) (isSMulRegular_polyExtendObj_X_none N),
    polyPd_eq_of_polyBettiSeries_eq (polyBettiSeries_polyExtendObj N)]

end PushForwardBettiFormulas
end PushForwardEvalZeroBetti

/-! ### 3. Artinian reduction and linear non-zerodivisor Betti invariance -/

section ArtinianReductionIdeals
universe u
variable {V k : Type u} [CommRing k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- Adjoining `X none` to `I` agrees with extending `Ideal.map (evalZeroAlgHom V k).toRingHom I`
along `MvPolynomial.rename Option.some` and adjoining `X none`. -/
theorem sup_span_X_none_eq_map_rename_some_map_evalZeroAlgHom
    (I : Ideal (MvPolynomial (Option V) k)) : I ⊔ Ideal.span {MvPolynomial.X none} =
      Ideal.map (MvPolynomial.rename Option.some).toRingHom
        (Ideal.map (evalZeroAlgHom V k).toRingHom I) ⊔ Ideal.span {MvPolynomial.X none} := by
  have h1 := Ideal.comap_map_of_surjective (evalZeroAlgHom V k).toRingHom
    (evalZeroAlgHom_surjective V k) I
  have hker : Ideal.comap (evalZeroAlgHom V k).toRingHom ⊥ = Ideal.span {MvPolynomial.X none} :=
    ker_evalZeroAlgHom V k
  rw [hker, comap_evalZeroAlgHom_eq] at h1; exact h1.symm

/-- Homogeneity of `Ideal.map ((evalZeroAlgHom V k).comp e.toAlgHom) I` for graded `e`. -/
theorem isHomogeneous_map_evalZeroAlgHom_comp {W : Type u}
    (e : MvPolynomial W k ≃ₐ[k] MvPolynomial (Option V) k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial W k⦄,
      e g ∈ mvPolynomialGrade (Option V) k p ↔ g ∈ mvPolynomialGrade W k p)
    {I : Ideal (MvPolynomial W k)} (hI : I.IsHomogeneous (mvPolynomialGrade W k)) :
    (Ideal.map ((evalZeroAlgHom V k).comp e.toAlgHom).toRingHom I).IsHomogeneous
      (mvPolynomialGrade V k) := by
  change Ideal.IsHomogeneous (mvPolynomialGrade V k)
    (Ideal.map ((evalZeroAlgHom V k).toRingHom.comp e.toRingHom) I)
  rw [← Ideal.map_map]
  exact isHomogeneous_map_evalZeroAlgHom (isHomogeneous_map_of_gradedAlgEquiv e he hI)

private theorem colon_map_algEquiv_eq_self {W₁ W₂ : Type u}
    (e : MvPolynomial W₁ k ≃ₐ[k] MvPolynomial W₂ k)
    {ℓ₁ : MvPolynomial W₁ k} {ℓ₂ : MvPolynomial W₂ k} (hℓ : e ℓ₁ = ℓ₂)
    {I : Ideal (MvPolynomial W₁ k)} (hcol : I.colon ({ℓ₁} : Set (MvPolynomial W₁ k)) = I) :
    (Ideal.map e.toRingHom I).colon ({ℓ₂} : Set (MvPolynomial W₂ k)) = Ideal.map e.toRingHom I := by
  refine le_antisymm (fun f hf ↦ ?_) fun _ hf ↦ by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact (Ideal.map e.toRingHom I).mul_mem_right _ hf
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf; obtain ⟨g, rfl⟩ := e.surjective f
  have hmap : e (g * ℓ₁) ∈ Ideal.map e.toRingHom I := by rwa [map_mul, hℓ]
  obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmap
  refine Ideal.mem_map_of_mem e.toRingHom ?_
  rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]; exact e.injective hye ▸ hy
end ArtinianReductionIdeals
section ArtinianReductionBetti
universe u
variable {V k : Type u} [Field k] [Finite V]
attribute [local instance] mvPolynomialGradedAlgebra

section ModuleInvariance
variable {M : GradedModuleCat.{u} (mvPolynomialGrade (Option V) k)}
  [Module.Finite (MvPolynomial (Option V) k) M]
  {N : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) N]
  (hreg : IsSMulRegular M (MvPolynomial.X (none : Option V) : MvPolynomial (Option V) k))
  (e : quotSMulObj M (X_mem_mvPolynomialGrade_one (Option V) k none) ≅ pushForwardEvalZeroObj N)
include hreg e

/-- **Module-level linear non-zerodivisor Betti invariance**. -/
theorem polyBetti_eq_of_isSMulRegular_X_none (i : ℕ) (j : ℤ) :
    polyBetti M i j = polyBetti N i j := by
  induction i generalizing j with
  | zero =>
      have h1 := polyBetti_quotSMulObj M zero_lt_one (X_mem_mvPolynomialGrade_one _ _ none) hreg 0 j
      have h2 := polyBetti_pushForwardEvalZeroObj N 0 j; have h3 := polyBetti_of_iso e 0 j
      simp only [↓reduceIte, add_zero] at h1 h2; omega
  | succ n ih =>
      have h1 := polyBetti_quotSMulObj M zero_lt_one
        (X_mem_mvPolynomialGrade_one _ _ none) hreg (n + 1) j
      have h2 := polyBetti_pushForwardEvalZeroObj N (n + 1) j
      have h3 := polyBetti_of_iso e (n + 1) j; have hprev := ih (j - 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at h1 h2; omega

/-- **Module-level linear non-zerodivisor Betti series invariance**. -/
theorem polyBettiSeries_eq_of_isSMulRegular_X_none : polyBettiSeries M = polyBettiSeries N := by
  ext ⟨m, j⟩; simp only [coeff_polyBettiSeries]
  split_ifs <;> [exact polyBetti_eq_of_isSMulRegular_X_none hreg e m.toNat j; rfl]

/-- **Module-level linear non-zerodivisor regularity invariance**. -/
theorem polyReg_eq_of_isSMulRegular_X_none : polyReg M = polyReg N := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_eq_of_isSMulRegular_X_none hreg e]

/-- **Module-level linear non-zerodivisor projective dimension invariance**. -/
theorem polyPd_eq_of_isSMulRegular_X_none : polyPd M = polyPd N :=
  polyPd_eq_of_polyBettiSeries_eq (polyBettiSeries_eq_of_isSMulRegular_X_none hreg e)

end ModuleInvariance

private noncomputable def artinianReductionQuotientIso {I : Ideal (MvPolynomial (Option V) k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade (Option V) k)) :
    quotSMulObj (quotientIdealObj (Option V) k I hI) (X_mem_mvPolynomialGrade_one _ _ none) ≅
      pushForwardEvalZeroObj (quotientIdealObj V k (Ideal.map (evalZeroAlgHom V k).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom hI)) :=
  quotSMulQuotientIdealIso (X_mem_mvPolynomialGrade_one _ _ none) hI ≪≫
    eqToIso (by congr 1; exact sup_span_X_none_eq_map_rename_some_map_evalZeroAlgHom I) ≪≫
    (pushForwardEvalZeroQuotientIso _ (isHomogeneous_map_evalZeroAlgHom hI)).symm

section IdealEvalZero
variable {I : Ideal (MvPolynomial (Option V) k)}
  (hI : I.IsHomogeneous (mvPolynomialGrade (Option V) k))
  (hcol : I.colon ({MvPolynomial.X (none : Option V)} : Set (MvPolynomial (Option V) k)) = I)
include hcol

/-- **Ideal Artinian reduction (graded Betti numbers)**. -/
theorem polyBetti_quotientIdealObj_eq_map_evalZeroAlgHom (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj (Option V) k I hI) i j =
      polyBetti (quotientIdealObj V k (Ideal.map (evalZeroAlgHom V k).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom hI)) i j :=
  polyBetti_eq_of_isSMulRegular_X_none
    ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol) (artinianReductionQuotientIso hI) i j

/-- **Ideal Artinian reduction (bigraded Betti series)**. -/
theorem polyBettiSeries_quotientIdealObj_eq_map_evalZeroAlgHom :
    polyBettiSeries (quotientIdealObj (Option V) k I hI) =
      polyBettiSeries (quotientIdealObj V k (Ideal.map (evalZeroAlgHom V k).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom hI)) :=
  polyBettiSeries_eq_of_isSMulRegular_X_none
    ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol) (artinianReductionQuotientIso hI)

/-- **Ideal Artinian reduction (Castelnuovo–Mumford regularity)**. -/
theorem polyReg_quotientIdealObj_eq_map_evalZeroAlgHom :
    polyReg (quotientIdealObj (Option V) k I hI) =
      polyReg (quotientIdealObj V k (Ideal.map (evalZeroAlgHom V k).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom hI)) :=
  polyReg_eq_of_isSMulRegular_X_none
    ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol) (artinianReductionQuotientIso hI)

/-- **Ideal Artinian reduction (projective dimension)**. -/
theorem polyPd_quotientIdealObj_eq_map_evalZeroAlgHom :
    polyPd (quotientIdealObj (Option V) k I hI) =
      polyPd (quotientIdealObj V k (Ideal.map (evalZeroAlgHom V k).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom hI)) :=
  polyPd_eq_of_isSMulRegular_X_none
    ((isSMulRegular_quotientIdealObj_iff hI).mpr hcol) (artinianReductionQuotientIso hI)

end IdealEvalZero

/-- **General linear-form Artinian reduction (graded Betti numbers)**. -/
theorem polyBetti_quotientIdealObj_of_linear_regular {W : Type u}
    (e : MvPolynomial W k ≃ₐ[k] MvPolynomial (Option V) k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial W k⦄,
      e g ∈ mvPolynomialGrade (Option V) k p ↔ g ∈ mvPolynomialGrade W k p)
    {ℓ : MvPolynomial W k} (hℓ : e ℓ = MvPolynomial.X none)
    {I : Ideal (MvPolynomial W k)} (hI : I.IsHomogeneous (mvPolynomialGrade W k))
    (hcol : I.colon ({ℓ} : Set (MvPolynomial W k)) = I) (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj W k I hI) i j =
      polyBetti (quotientIdealObj V k (Ideal.map ((evalZeroAlgHom V k).comp e.toAlgHom).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom_comp e he hI)) i j := by
  rw [← polyBetti_quotientIdealObj_of_gradedAlgEquiv e he I hI i j,
    polyBetti_quotientIdealObj_eq_map_evalZeroAlgHom
      (isHomogeneous_map_of_gradedAlgEquiv e he hI) (colon_map_algEquiv_eq_self e hℓ hcol) i j]
  exact polyBetti_of_iso (eqToIso (by congr 1; rw [Ideal.map_map]; rfl)) i j

section LinearRegularSeries
variable {W : Type u} [Finite W] (e : MvPolynomial W k ≃ₐ[k] MvPolynomial (Option V) k)
  (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial W k⦄,
    e g ∈ mvPolynomialGrade (Option V) k p ↔ g ∈ mvPolynomialGrade W k p)
  {ℓ : MvPolynomial W k} (hℓ : e ℓ = MvPolynomial.X none)
  {I : Ideal (MvPolynomial W k)} (hI : I.IsHomogeneous (mvPolynomialGrade W k))
  (hcol : I.colon ({ℓ} : Set (MvPolynomial W k)) = I)
include hℓ hcol

/-- **General linear-form Artinian reduction (bigraded Betti series)**. -/
theorem polyBettiSeries_quotientIdealObj_of_linear_regular :
    polyBettiSeries (quotientIdealObj W k I hI) =
      polyBettiSeries (quotientIdealObj V k
        (Ideal.map ((evalZeroAlgHom V k).comp e.toAlgHom).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom_comp e he hI)) := by
  ext ⟨m, j⟩; simp only [coeff_polyBettiSeries]
  split_ifs <;> [exact polyBetti_quotientIdealObj_of_linear_regular e he hℓ hI hcol m.toNat j; rfl]

/-- **General linear-form Artinian reduction (Castelnuovo–Mumford regularity)**. -/
theorem polyReg_quotientIdealObj_of_linear_regular :
    polyReg (quotientIdealObj W k I hI) =
      polyReg (quotientIdealObj V k (Ideal.map ((evalZeroAlgHom V k).comp e.toAlgHom).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom_comp e he hI)) := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_quotientIdealObj_of_linear_regular e he hℓ hI hcol]

/-- **General linear-form Artinian reduction (projective dimension)**. -/
theorem polyPd_quotientIdealObj_of_linear_regular :
    polyPd (quotientIdealObj W k I hI) =
      polyPd (quotientIdealObj V k (Ideal.map ((evalZeroAlgHom V k).comp e.toAlgHom).toRingHom I)
        (isHomogeneous_map_evalZeroAlgHom_comp e he hI)) :=
  polyPd_eq_of_polyBettiSeries_eq
    (polyBettiSeries_quotientIdealObj_of_linear_regular e he hℓ hI hcol)

end LinearRegularSeries
end ArtinianReductionBetti

/-! ### 4. Concrete `[Nontrivial]` and hypothesis-sharpness witnesses over `ℚ` -/

section Witnesses
attribute [local instance] mvPolynomialGradedAlgebra

private theorem polyReg_polyPd_span_deg_two {W : Type} [Finite W] {g : MvPolynomial W ℚ}
    (hg : g ∈ mvPolynomialGrade W ℚ 2) (hg_ne : g ≠ 0) (hcc : MvPolynomial.constantCoeff g = 0) :
    polyReg (quotientIdealObj W ℚ (Ideal.span {g})
        (Ideal.isHomogeneous_span_singleton _ ⟨2, hg⟩)) = 1 ∧
      polyPd (quotientIdealObj W ℚ (Ideal.span {g})
        (Ideal.isHomogeneous_span_singleton _ ⟨2, hg⟩)) = 1 := by
  let A : Ideal (MvPolynomial W ℚ) := Ideal.span {g}
  have hA := Ideal.isHomogeneous_span_singleton (mvPolynomialGrade W ℚ) ⟨2, hg⟩
  have hAbot : A ≠ ⊥ := fun hb ↦
    hg_ne ((Submodule.eq_bot_iff _).mp hb _ (Ideal.mem_span_singleton_self _))
  have hAtop : A ≠ ⊤ := fun ht ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (ht ▸ Submodule.mem_top : (1 : _) ∈ A)
    exact (one_ne_zero : (1 : ℚ) ≠ 0)
      (by simpa [hcc] using (congrArg MvPolynomial.constantCoeff hq).symm)
  refine ⟨?_, by rw [← polyPd_ofIdealObj_add_one hA hAbot hAtop,
    polyPd_ofIdealObj_span_singleton hg hg_ne hA]; rfl⟩
  have h1 := polyReg_quotientIdealObj_add_one hA hAbot hAtop
  rw [polyReg_ofIdealObj_span_singleton hg hg_ne hA] at h1
  cases hq : polyReg (quotientIdealObj W ℚ A hA) with
  | bot => rw [hq] at h1; exact absurd h1 WithBot.bot_ne_coe
  | coe _ =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at h1
      exact WithBot.coe_eq_coe.mpr (by omega)

private theorem colon_eq_self_of_algEquiv_rename_some {W U : Type}
    (e : MvPolynomial W ℚ ≃ₐ[ℚ] MvPolynomial (Option U) ℚ) {ℓ : MvPolynomial W ℚ}
    (hℓ : e.symm (MvPolynomial.X none) = ℓ) {A : Ideal (MvPolynomial W ℚ)}
    {B : Ideal (MvPolynomial U ℚ)}
    (hmap : Ideal.map e.toRingHom A = Ideal.map (MvPolynomial.rename Option.some).toRingHom B) :
    A.colon ({ℓ} : Set (MvPolynomial W ℚ)) = A := by
  have h := colon_map_algEquiv_eq_self e.symm hℓ (hmap.symm ▸ colon_map_rename_some_X_none B)
  rwa [Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
    RingHom.ext e.symm_apply_apply, Ideal.map_id] at h

/-- **Concrete `[Nontrivial]` witness for Artinian reduction over `ℚ`**: in
`MvPolynomial (Option (Fin 2)) ℚ`, `I = Ideal.span {X (some 0) ^ 2, X (some 1) - X none}` has
nontrivial quotient, `X none` is regular modulo `I`, `evalZeroAlgHom (Fin 2) ℚ` maps `I` onto
`Ideal.span {X 0 ^ 2, X 1}`, and both quotients have `polyReg = 1` and `polyPd = 2`. -/
theorem witness_artinianReduction_optionFinTwo_rat :
    ∃ (I : Ideal (MvPolynomial (Option (Fin 2)) ℚ))
      (hI : I.IsHomogeneous (mvPolynomialGrade (Option (Fin 2)) ℚ)),
      Nontrivial (quotientIdealObj (Option (Fin 2)) ℚ I hI) ∧
      I.colon ({MvPolynomial.X (none : Option (Fin 2))} :
        Set (MvPolynomial (Option (Fin 2)) ℚ)) = I ∧
      Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I =
        Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X (1 : Fin 2)} ∧
      polyBettiSeries (quotientIdealObj (Option (Fin 2)) ℚ I hI) =
        polyBettiSeries (quotientIdealObj (Fin 2) ℚ
          (Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I)
          (isHomogeneous_map_evalZeroAlgHom hI)) ∧
      polyReg (quotientIdealObj (Option (Fin 2)) ℚ I hI) = 1 ∧
      polyPd (quotientIdealObj (Option (Fin 2)) ℚ I hI) = 2 := by
  let I : Ideal (MvPolynomial (Option (Fin 2)) ℚ) := Ideal.span
    {MvPolynomial.X (some (0 : Fin 2)) ^ 2, MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X none}
  have hI : I.IsHomogeneous (mvPolynomialGrade (Option (Fin 2)) ℚ) :=
    Ideal.homogeneous_span _ _ fun f hf ↦ by
      rcases hf with rfl | h
      · exact ⟨2, by simpa [nsmul_eq_mul] using
          SetLike.pow_mem_graded 2 (X_mem_mvPolynomialGrade_one _ ℚ (some 0))⟩
      · rw [Set.mem_singleton_iff] at h; subst h
        exact ⟨1, sub_mem (X_mem_mvPolynomialGrade_one _ ℚ (some 1))
          (X_mem_mvPolynomialGrade_one _ ℚ none)⟩
  let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1}
  have hmapJ : Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I = J := by
    simp [I, J, Ideal.map_span]
  let sh (sgn : MvPolynomial (Option (Fin 2)) ℚ) : Option (Fin 2) → MvPolynomial (Option (Fin 2)) ℚ
    | none => MvPolynomial.X none | some 0 => MvPolynomial.X (some 0)
    | some 1 => MvPolynomial.X (some 1) + sgn
  let τ : MvPolynomial (Option (Fin 2)) ℚ ≃ₐ[ℚ] MvPolynomial (Option (Fin 2)) ℚ :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval (sh (MvPolynomial.X none)))
      (MvPolynomial.aeval (sh (-MvPolynomial.X none)))
      (MvPolynomial.algHom_ext fun | none => by simp [sh] | some i => by fin_cases i <;> simp [sh])
      (MvPolynomial.algHom_ext fun | none => by simp [sh] | some i => by fin_cases i <;> simp [sh])
  have hcol : I.colon ({MvPolynomial.X (none : Option (Fin 2))} : Set _) = I :=
    colon_eq_self_of_algEquiv_rename_some (B := J) τ (by simp [τ, sh])
      (by simp [I, J, Ideal.map_span, τ, sh, sub_eq_add_neg])
  have hX0sq :
      (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) ∈ mvPolynomialGrade (Fin 2) ℚ 2 :=
    by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded 2 (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0)
  obtain ⟨hregA, hpdA⟩ := polyReg_polyPd_span_deg_two hX0sq
    (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)) (by simp)
  let A : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 0 ^ 2}
  have hA := Ideal.isHomogeneous_span_singleton (mvPolynomialGrade (Fin 2) ℚ) ⟨2, hX0sq⟩
  let ev2 : Fin 2 ≃ Option (Fin 1) :=
    { toFun := fun i ↦ if i = 0 then some 0 else none, invFun := fun | none => 1 | some _ => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun | none => rfl | some j => congrArg some (Subsingleton.elim 0 j) }
  have hAcol : A.colon ({MvPolynomial.X (1 : Fin 2)} : Set _) = A :=
    colon_eq_self_of_algEquiv_rename_some (B := Ideal.span {MvPolynomial.X (0 : Fin 1) ^ 2})
      (MvPolynomial.renameEquiv ℚ ev2) (by simp [ev2]) (by simp [A, ev2, Ideal.map_span])
  have hJsup : A ⊔ Ideal.span {MvPolynomial.X 1} = J := by
    rw [← Ideal.span_union, Set.singleton_union]
  have hJhom : J.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ) :=
    hmapJ ▸ isHomogeneous_map_evalZeroAlgHom hI
  have hregJ : polyReg (quotientIdealObj (Fin 2) ℚ J hJhom) = 1 := by
    have h := polyReg_quotientIdealObj_sup_span_singleton_of_colon_eq_self hA zero_lt_one
      (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 1) hAcol
    rw [hregA, sub_self, WithBot.coe_zero, add_zero] at h
    exact (polyReg_of_iso (eqToIso (by congr 1; exact hJsup.symm))).trans h
  have hpdJ : polyPd (quotientIdealObj (Fin 2) ℚ J hJhom) = 2 := by
    have h := polyPd_quotientIdealObj_sup_span_singleton_of_colon_eq_self hA zero_lt_one
      (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 1) hAcol
    rw [hpdA] at h; exact (polyPd_of_iso (eqToIso (by congr 1; exact hJsup.symm))).trans h
  have hregI : polyReg (quotientIdealObj (Option (Fin 2)) ℚ I hI) = 1 :=
    (polyReg_quotientIdealObj_eq_map_evalZeroAlgHom hI hcol).trans
      ((polyReg_of_iso (eqToIso (by congr 1))).trans hregJ)
  have hpdI : polyPd (quotientIdealObj (Option (Fin 2)) ℚ I hI) = 2 :=
    (polyPd_quotientIdealObj_eq_map_evalZeroAlgHom hI hcol).trans
      ((polyPd_of_iso (eqToIso (by congr 1))).trans hpdJ)
  have hntI : Nontrivial (quotientIdealObj (Option (Fin 2)) ℚ I hI) := by
    rw [← not_subsingleton_iff_nontrivial, ← polyPd_eq_bot_iff, hpdI]; exact WithBot.coe_ne_bot
  exact ⟨I, hI, hntI, hcol, hmapJ,
    polyBettiSeries_quotientIdealObj_eq_map_evalZeroAlgHom hI hcol, hregI, hpdI⟩

/-- **Hypothesis-sharpness counterexample over `ℚ`**: for `I = Ideal.span {X none * X (some 0)}`
in `MvPolynomial (Option (Fin 2)) ℚ`, `X none` is a zerodivisor modulo `I`, and evaluating
`X none ↦ 0` strictly alters graded Betti numbers, `polyReg` (`1 ≠ 0`), and `polyPd` (`1 ≠ 0`). -/
theorem witness_artinianReduction_not_regular_sharp_rat :
    ∃ (I : Ideal (MvPolynomial (Option (Fin 2)) ℚ))
      (hI : I.IsHomogeneous (mvPolynomialGrade (Option (Fin 2)) ℚ)),
      I.colon ({MvPolynomial.X (none : Option (Fin 2))} :
        Set (MvPolynomial (Option (Fin 2)) ℚ)) ≠ I ∧
      polyReg (quotientIdealObj (Option (Fin 2)) ℚ I hI) ≠
        polyReg (quotientIdealObj (Fin 2) ℚ (Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I)
          (isHomogeneous_map_evalZeroAlgHom hI)) ∧
      polyPd (quotientIdealObj (Option (Fin 2)) ℚ I hI) ≠
        polyPd (quotientIdealObj (Fin 2) ℚ (Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I)
          (isHomogeneous_map_evalZeroAlgHom hI)) ∧
      ∃ (i : ℕ) (j : ℤ), polyBetti (quotientIdealObj (Option (Fin 2)) ℚ I hI) i j ≠
        polyBetti (quotientIdealObj (Fin 2) ℚ (Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I)
          (isHomogeneous_map_evalZeroAlgHom hI)) i j := by
  let f : MvPolynomial (Option (Fin 2)) ℚ := MvPolynomial.X none * MvPolynomial.X (some 0)
  have hf : f ∈ mvPolynomialGrade (Option (Fin 2)) ℚ 2 := by
    simpa using SetLike.mul_mem_graded (X_mem_mvPolynomialGrade_one _ ℚ none)
      (X_mem_mvPolynomialGrade_one _ ℚ (some 0))
  let I : Ideal (MvPolynomial (Option (Fin 2)) ℚ) := Ideal.span {f}
  have hI := Ideal.isHomogeneous_span_singleton (mvPolynomialGrade (Option (Fin 2)) ℚ) ⟨2, hf⟩
  have hcol_ne : I.colon ({MvPolynomial.X (none : Option (Fin 2))} : Set _) ≠ I := fun heq ↦ by
    have hmem : MvPolynomial.X (some (0 : Fin 2)) ∈
        I.colon ({MvPolynomial.X (none : Option (Fin 2))} : Set _) := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact Ideal.mem_span_singleton_self f
    rw [heq] at hmem; obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
    let ev := MvPolynomial.aeval (R := ℚ)
      (Option.elim' (0 : ℚ) fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    have h1 := congrArg ev hg; simp [f, ev] at h1
  obtain ⟨hregI, hpdI⟩ := polyReg_polyPd_span_deg_two hf
    (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (by simp [f])
  have hmap_bot : Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I = ⊥ := by
    simp [I, f, Ideal.map_span]
  have hbot_hom : (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)).IsHomogeneous
      (mvPolynomialGrade (Fin 2) ℚ) := fun _ _ hx ↦ by rw [Submodule.mem_bot] at hx; subst hx; simp
  let e := RingEquiv.quotientBot (MvPolynomial (Fin 2) ℚ)
  let isoBot : quotientIdealObj (Fin 2) ℚ ⊥ hbot_hom ≅
      GradedModuleCat.regular (𝒜 := mvPolynomialGrade (Fin 2) ℚ) :=
    GradedModuleCat.isoMk
      { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
        right_inv := e.apply_symm_apply, map_add' := e.map_add,
        map_smul' := fun r x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
          exact map_mul e (Ideal.Quotient.mk ⊥ r) (Ideal.Quotient.mk ⊥ a) } fun p x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := ⊥) x
      change Ideal.Quotient.mk ⊥ a ∈ (quotientIdealObj (Fin 2) ℚ ⊥ hbot_hom).grading.piece p ↔
        a ∈ (GradedModuleCat.regular (𝒜 := mvPolynomialGrade (Fin 2) ℚ)).grading.piece p
      rw [mem_quotientIdealGrading_piece_iff, InternalGrading.ofDecomposition_piece]
      exact ⟨fun ⟨b, hb, hmk⟩ ↦ (sub_eq_zero.mp (Ideal.Quotient.eq.mp hmk)) ▸ hb,
        fun ha ↦ ⟨a, ha, rfl⟩⟩
  let QJ := quotientIdealObj (Fin 2) ℚ (Ideal.map (evalZeroAlgHom (Fin 2) ℚ).toRingHom I)
    (isHomogeneous_map_evalZeroAlgHom hI)
  let isoJ : QJ ≅ GradedModuleCat.regular (𝒜 := mvPolynomialGrade (Fin 2) ℚ) :=
    eqToIso (by dsimp only [QJ]; congr 1) ≪≫ isoBot
  have hregJ : polyReg QJ = 0 := by rw [polyReg_of_iso isoJ, polyReg_regular]
  have hpdJ : polyPd QJ = 0 := by rw [polyPd_of_iso isoJ, polyPd_regular]
  obtain ⟨j₀, hj₀⟩ := exists_polyBetti_ne_zero_of_polyPd_eq_coe _ hpdI
  have hj₀J : polyBetti QJ 1 j₀ = 0 := by rw [polyBetti_of_iso isoJ 1 j₀, polyBetti_regular]; simp
  refine ⟨I, hI, hcol_ne, by rw [hregI, hregJ]; exact WithBot.coe_injective.ne one_ne_zero,
    by rw [hpdI, hpdJ]; exact WithBot.coe_injective.ne one_ne_zero,
    1, j₀, fun heq ↦ hj₀ (heq.trans hj₀J)⟩
end Witnesses
end TauCeti
