module

public import PaperLib.RingTheory.OreLocalization.GoodearlLocalization
public import PaperLib.RingTheory.OreLocalization.SemiprimeGoldie

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Morita.Matrix

/-!
# Localization in Non-Artinian Two-Sided Hereditary Noetherian Prime Rings

This module generalizes Goodearl's localization theorem inside `GoldieQuotient R` from HNP domains
to arbitrary non-Artinian two-sided hereditary Noetherian prime (HNP) rings
`OreLocalization.IsTwoSidedHNPRing R`, proved under standard Lean axioms.

Over any non-Artinian two-sided HNP ring $R$, every maximal right ideal is essential, and every
quotient $R / I$ by an essential right ideal has finite length. Replacing nonzero right ideals by
essential ones yields `OreLocalization.essentialGabrielFilter` and
`OreLocalization.essentialGabrielOverring`. Every intermediate subring $\iota(R) \subseteq T \le
Q(R)$ inherits `OreLocalization.IsTwoSidedHNPRing` with `GoldieQuotient T ≃+* GoldieQuotient R`;
$X \mapsto R_X^{\mathrm{ess}}$ gives an order-reversing bijection from
`Set (SimpleRightModuleClass R)` onto intermediate subrings; and for nonempty $X$, scalar
extension $- \otimes_R R_X^{\mathrm{ess}}$ classifies simple right $R_X^{\mathrm{ess}}$-modules.
Concrete witnesses on $\mathbb{Z}$ and $M_2(\mathbb{Z})$ verify joint satisfiability.
-/

public section

open scoped BigOperators nonZeroDivisors

/-! ### 1. Two-Sided Hereditary Noetherian Prime Rings and Matrix Stability -/

namespace OreLocalization

private def mulOppositeInvolution (R : Type*) [Semiring R] : Rᵐᵒᵖᵐᵒᵖ ≃+* R :=
  ⟨⟨fun x ↦ x.unop.unop, fun r ↦ MulOpposite.op (MulOpposite.op r), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
private def commMulOppositeRingEquiv (A : Type*) [CommSemiring A] : A ≃+* Aᵐᵒᵖ :=
  ⟨⟨MulOpposite.op, MulOpposite.unop, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ by rw [← MulOpposite.op_mul, mul_comm], fun _ _ ↦ rfl⟩
private lemma eq_top_of_one_mem {R : Type*} [Ring R] {I : Submodule Rᵐᵒᵖ R} (h1 : (1 : R) ∈ I) :
    I = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦ by simpa using I.smul_mem (MulOpposite.op r) h1
private lemma exists_maximalRightIdeal_le {R : Type*} [Ring R] {I : Submodule Rᵐᵒᵖ R}
    (hI : I ≠ ⊤) : ∃ m : MaximalRightIdeal R, I ≤ m.1 := by
  obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ {J : Submodule Rᵐᵒᵖ R | I ≤ J ∧ (1 : R) ∉ J}
    (fun _ hcS hc y hy ↦ ⟨sSup _, ⟨(hcS hy).1.trans (le_sSup hy), fun h1 ↦
      let ⟨_, hJc, h1J⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp h1
      (hcS hJc).2 h1J⟩, fun _ ↦ le_sSup⟩) I ⟨le_rfl, fun h1 ↦ hI (eq_top_of_one_mem h1)⟩
  exact ⟨⟨M, isSimpleModule_iff_isCoatom.mpr ⟨fun ht ↦ hM.prop.2 (ht ▸ Submodule.mem_top),
    fun _ hMJ ↦ Classical.byContradiction fun hne ↦ hMJ.ne (hM.eq_of_le
      ⟨hM.prop.1.trans hMJ.le, fun h1 ↦ hne (eq_top_of_one_mem h1)⟩ hMJ.le)⟩⟩, hM.prop.1⟩
private noncomputable def ringSubmoduleEquiv (R : Type*) [Ring R] [OreLocalization.OreSet R⁰] :
    R ≃ₗ[Rᵐᵒᵖ] GoldieQuotient.ringSubmodule R :=
  LinearEquiv.ofBijective ((GoldieQuotient.rightLinearMap R).codRestrict
      (GoldieQuotient.ringSubmodule R) fun a ↦ GoldieQuotient.mem_ringSubmodule_iff.mpr ⟨a, rfl⟩)
    ⟨fun _ _ h ↦ GoldieQuotient.numeratorRingHom_injective (congr_arg Subtype.val h),
      fun ⟨_, hy⟩ ↦ let ⟨a, ha⟩ := GoldieQuotient.mem_ringSubmodule_iff.mp hy; ⟨a, Subtype.ext ha⟩⟩

/-- Two-sided HNP ring: prime, left/right Noetherian, and left/right hereditary. -/
def IsTwoSidedHNPRing (R : Type*) [Ring R] : Prop :=
  IsRightHereditaryRing R ∧ IsRightHereditaryRing Rᵐᵒᵖ ∧
    IsNoetherianRing R ∧ IsRightNoetherianRing R ∧ IsPrimeRing R
/-- Definitional unfolding of `OreLocalization.IsTwoSidedHNPRing`. -/
theorem isTwoSidedHNPRing_def (R : Type*) [Ring R] : IsTwoSidedHNPRing R =
    (IsRightHereditaryRing R ∧ IsRightHereditaryRing Rᵐᵒᵖ ∧
      IsNoetherianRing R ∧ IsRightNoetherianRing R ∧ IsPrimeRing R) := (rfl)

section BasicTwoSidedHNP
variable {R : Type*} [Ring R]
@[simp, grind =] theorem isTwoSidedHNPRing_iff : IsTwoSidedHNPRing R ↔ IsRightHereditaryRing R ∧
    IsRightHereditaryRing Rᵐᵒᵖ ∧ IsNoetherianRing R ∧ IsRightNoetherianRing R ∧ IsPrimeRing R :=
  Iff.rfl
/-- Right heredity projection from `IsTwoSidedHNPRing`. -/
theorem IsTwoSidedHNPRing.isRightHereditaryRing (h : IsTwoSidedHNPRing R) :
    IsRightHereditaryRing R := h.1
/-- Left heredity (`IsRightHereditaryRing Rᵐᵒᵖ`) projection from `IsTwoSidedHNPRing`. -/
theorem IsTwoSidedHNPRing.isRightHereditaryRing_op (h : IsTwoSidedHNPRing R) :
    IsRightHereditaryRing Rᵐᵒᵖ := h.2.1
/-- Left heredity (`Ring.IsHereditary R`) deduced from `IsTwoSidedHNPRing`. -/
theorem IsTwoSidedHNPRing.isHereditary (h : IsTwoSidedHNPRing R) : Ring.IsHereditary R :=
  (RingEquiv.isHereditary_iff (mulOppositeInvolution R)).mp
    (isRightHereditaryRing_iff_isHereditary_mulOpposite.mp h.isRightHereditaryRing_op)
/-- Left Noetherianity projection from `IsTwoSidedHNPRing`. -/
theorem IsTwoSidedHNPRing.isNoetherianRing (h : IsTwoSidedHNPRing R) :
    IsNoetherianRing R := h.2.2.1
/-- Right Noetherianity projection from `IsTwoSidedHNPRing`. -/
theorem IsTwoSidedHNPRing.isRightNoetherianRing (h : IsTwoSidedHNPRing R) :
    IsRightNoetherianRing R := h.2.2.2.1
/-- Primality projection from `IsTwoSidedHNPRing`. -/
theorem IsTwoSidedHNPRing.isPrimeRing (h : IsTwoSidedHNPRing R) : IsPrimeRing R := h.2.2.2.2
/-- Every two-sided HNP ring is a right HNP ring (`IsHNPRing`). -/
theorem IsTwoSidedHNPRing.toIsHNPRing (h : IsTwoSidedHNPRing R) : IsHNPRing R :=
  isHNPRing_iff.mpr ⟨h.isRightHereditaryRing, h.isRightNoetherianRing, h.isPrimeRing⟩
/-- Every two-sided HNP ring is a left Goldie ring. -/
theorem IsTwoSidedHNPRing.isLeftGoldieRing (h : IsTwoSidedHNPRing R) : IsLeftGoldieRing R :=
  have := h.isNoetherianRing; isLeftGoldieRing_of_isNoetherianRing
/-- Every two-sided HNP ring is a right Goldie ring. -/
theorem IsTwoSidedHNPRing.isRightGoldieRing (h : IsTwoSidedHNPRing R) : IsRightGoldieRing R :=
  have := isRightNoetherianRing_iff.mp h.isRightNoetherianRing
  isRightGoldieRing_of_isNoetherian_mulOpposite
end BasicTwoSidedHNP
end OreLocalization

namespace RingEquiv
/-- Transport `OreLocalization.IsTwoSidedHNPRing` along a ring isomorphism. -/
theorem isTwoSidedHNPRing {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (h : OreLocalization.IsTwoSidedHNPRing R) : OreLocalization.IsTwoSidedHNPRing S :=
  have := h.isNoetherianRing; ⟨e.isRightHereditaryRing h.isRightHereditaryRing,
    e.op.isRightHereditaryRing h.isRightHereditaryRing_op, isNoetherianRing_of_ringEquiv R e,
    e.isRightNoetherianRing h.isRightNoetherianRing, e.isPrimeRing h.isPrimeRing⟩
/-- Invariance of `OreLocalization.IsTwoSidedHNPRing` under ring isomorphism. -/
theorem isTwoSidedHNPRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    OreLocalization.IsTwoSidedHNPRing R ↔ OreLocalization.IsTwoSidedHNPRing S :=
  ⟨e.isTwoSidedHNPRing, e.symm.isTwoSidedHNPRing⟩
end RingEquiv

namespace OreLocalization
/-- Opposite-ring symmetry of `IsTwoSidedHNPRing`. -/
theorem IsTwoSidedHNPRing.mulOpposite {R : Type*} [Ring R] (h : IsTwoSidedHNPRing R) :
    IsTwoSidedHNPRing Rᵐᵒᵖ := have := h.isNoetherianRing; ⟨h.isRightHereditaryRing_op,
    (mulOppositeInvolution R).symm.isRightHereditaryRing h.isRightHereditaryRing,
    isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mp h.isRightNoetherianRing,
    isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mpr
      (isNoetherianRing_of_ringEquiv R (mulOppositeInvolution R).symm),
    isPrimeRing_mulOpposite_iff.mpr h.isPrimeRing⟩
/-- `Rᵐᵒᵖ` is a two-sided HNP ring if and only if `R` is. -/
theorem isTwoSidedHNPRing_mulOpposite_iff {R : Type*} [Ring R] :
    IsTwoSidedHNPRing Rᵐᵒᵖ ↔ IsTwoSidedHNPRing R :=
  ⟨fun h ↦ (mulOppositeInvolution R).isTwoSidedHNPRing h.mulOpposite,
    IsTwoSidedHNPRing.mulOpposite⟩
/-- Every division ring is a two-sided HNP ring. -/
theorem isTwoSidedHNPRing_of_divisionRing (K : Type*) [DivisionRing K] : IsTwoSidedHNPRing K :=
  ⟨isRightHereditaryRing_of_divisionRing K, isRightHereditaryRing_of_divisionRing Kᵐᵒᵖ,
    inferInstance, isRightNoetherianRing_of_divisionRing K, isPrimeRing_of_isDomain⟩
/-- Every commutative Dedekind domain is a two-sided HNP ring. -/
theorem isTwoSidedHNPRing_of_isDedekindDomain (A : Type*) [CommRing A] [IsDedekindDomain A] :
    IsTwoSidedHNPRing A :=
  let hHer : IsRightHereditaryRing A := isRightHereditaryRing_iff_isHereditary.mpr inferInstance
  ⟨hHer, (commMulOppositeRingEquiv A).isRightHereditaryRing hHer, inferInstance,
    isRightNoetherianRing_of_commSemiring A, isPrimeRing_of_isDomain⟩
/-- Every commutative principal ideal domain is a two-sided HNP ring. -/
theorem isTwoSidedHNPRing_of_isPrincipalIdealRing (A : Type*) [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] : IsTwoSidedHNPRing A := isTwoSidedHNPRing_of_isDedekindDomain A
/-- The ring of integers $\mathbb{Z}$ is a two-sided HNP ring. -/
theorem isTwoSidedHNPRing_int : IsTwoSidedHNPRing ℤ := isTwoSidedHNPRing_of_isPrincipalIdealRing ℤ
/-- $\mathbb{Z} / 4\mathbb{Z}$ is not a two-sided HNP ring. -/
theorem not_isTwoSidedHNPRing_zmod_four : ¬ IsTwoSidedHNPRing (ZMod 4) :=
  fun h ↦ not_isHNPRing_zmod_four h.toIsHNPRing
end OreLocalization

namespace Matrix
/-- Canonical ring isomorphism `(Matrix ι ι R)ᵐᵒᵖ ≃+* Matrix ι ι Rᵐᵒᵖ` via transpose. -/
def mulOppositeRingEquiv (ι R : Type*) [Fintype ι] [Semiring R] :
    (Matrix ι ι R)ᵐᵒᵖ ≃+* Matrix ι ι Rᵐᵒᵖ where
  toFun A := Matrix.of fun i j ↦ MulOpposite.op (A.unop j i)
  invFun B := MulOpposite.op (Matrix.of fun i j ↦ (B j i).unop)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_mul' A B := Matrix.ext fun i j ↦
    map_sum (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ) (fun x ↦ B.unop j x * A.unop x i) _
@[simp, grind =] theorem mulOppositeRingEquiv_apply {ι R : Type*} [Fintype ι] [Semiring R]
    (A : (Matrix ι ι R)ᵐᵒᵖ) (i j : ι) :
    mulOppositeRingEquiv ι R A i j = MulOpposite.op (A.unop j i) := (rfl)
@[simp, grind =] theorem mulOppositeRingEquiv_symm_apply {ι R : Type*} [Fintype ι] [Semiring R]
    (B : Matrix ι ι Rᵐᵒᵖ) :
    (mulOppositeRingEquiv ι R).symm B = MulOpposite.op (Matrix.of fun i j ↦ (B j i).unop) := (rfl)
section MatrixHNP
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
/-- Left Noetherianity passes to finite matrix rings `Matrix ι ι R`. -/
theorem isNoetherianRing [Ring R] [IsNoetherianRing R] : IsNoetherianRing (Matrix ι ι R) := by
  by_cases hι : Nonempty ι
  · have : IsScalarTower R (Matrix ι ι R) (Matrix ι ι R) := Matrix.Semiring.isScalarTower
    have : IsNoetherian R (Matrix ι ι R) := isNoetherian_of_linearEquiv
      (⟨⟨⟨fun f : ι × ι → R ↦ Matrix.of fun i j ↦ f (i, j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun A p ↦ A p.1 p.2, fun _ ↦ rfl, fun _ ↦ rfl⟩ : (ι × ι → R) ≃ₗ[R] Matrix ι ι R)
    exact isNoetherian_of_tower R (M := Matrix ι ι R) inferInstance
  · rw [not_nonempty_iff] at hι; have : Subsingleton (Matrix ι ι R) := inferInstance
    infer_instance
/-- Right Noetherianity passes to finite matrix rings `Matrix ι ι R`. -/
theorem isRightNoetherianRing [Ring R] (hR : IsRightNoetherianRing R) :
    IsRightNoetherianRing (Matrix ι ι R) :=
  have := isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mp hR
  isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mpr
    (isNoetherianRing_of_ringEquiv (Matrix ι ι Rᵐᵒᵖ) (mulOppositeRingEquiv ι R).symm)
/-- Left heredity passes to nonempty finite matrix rings `Matrix ι ι R` via Morita equivalence. -/
theorem isHereditary [Nonempty ι] [Ring R] [Ring.IsHereditary R] :
    Ring.IsHereditary (Matrix ι ι R) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have _ : IsScalarTower R (Matrix ι ι R) (Matrix ι ι R) := Matrix.Semiring.isScalarTower
  refine Ring.isHereditary_iff_forall_ideal_projective.mpr fun I ↦ ?_
  let _ := Module.compHom (ModuleCat.of (Matrix ι ι R) I) (Matrix.scalar (α := R) ι)
  have _ := MatrixModCat.isScalarTower_toModuleCat R (ModuleCat.of (Matrix ι ι R) I)
  let P := MatrixModCat.toModuleCatObj R (ModuleCat.of (Matrix ι ι R) I) i₀
  let rowI : P →ₗ[R] (ι → R) := ⟨⟨fun A j ↦ A.1.1 i₀ j, fun _ _ ↦ rfl⟩, fun r A ↦ funext fun j ↦
    by change (Matrix.scalar ι r * A.1.1) i₀ j = r * A.1.1 i₀ j; simp [Matrix.scalar_apply]⟩
  have hrow_inj : Function.Injective rowI := fun A B hAB ↦ Subtype.ext <| Subtype.ext <| by
    rcases (MatrixModCat.mem_toModuleCatObj i₀).mp A.2 with ⟨X, hX⟩
    rcases (MatrixModCat.mem_toModuleCatObj i₀).mp B.2 with ⟨Y, hY⟩
    ext u v; rw [← hX, ← hY]
    by_cases hu : u = i₀
    · subst hu; have hr : A.1.1 u v = B.1.1 u v := congr_fun hAB v; rwa [← hX, ← hY] at hr
    · change (Matrix.single i₀ i₀ (1 : R) * X.1) u v = (Matrix.single i₀ i₀ (1 : R) * Y.1) u v
      simp [Matrix.mul_apply, Ne.symm hu]
  have : Module.Free R (ι → R) := Module.Free.of_basis (Pi.basisFun R ι)
  have : Module.Projective R (LinearMap.range rowI) :=
    Ring.IsHereditary.projective_of_submodule' (LinearMap.range rowI)
  obtain ⟨σ, hσ⟩ := Module.projective_def.mp
    (Module.Projective.of_equiv (LinearEquiv.ofInjective rowI hrow_inj).symm)
  let _ := Matrix.Module.matrixModule (R := R) (M := R) (ι := ι)
  have _ : Module.Projective (Matrix ι ι R) (ι → R) := Module.Projective.of_split
    ⟨⟨fun v ↦ Matrix.of fun i j ↦ if j = i₀ then v i else 0,
      fun _ _ ↦ by ext _ j; by_cases hj : j = i₀ <;> simp [hj]⟩,
      fun A v ↦ by ext i j; by_cases hj : j = i₀ <;>
        simp [hj, Matrix.mul_apply, Matrix.Module.smul_apply]⟩
    ⟨⟨fun A i ↦ A i i₀, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (LinearMap.ext fun _ ↦ funext fun _ ↦ ite_eq_left_iff.mpr (absurd rfl))
  let _ := Matrix.Module.matrixModule (R := R) (M := P) (ι := ι)
  let _ := Matrix.Module.matrixModule (R := R) (M := P →₀ R) (ι := ι)
  let ιF : (ι → (P →₀ R)) →ₗ[Matrix ι ι R] (Π₀ _ : P, ι → R) :=
    ⟨⟨fun f ↦ ⟨fun p k ↦ f k p, Trunc.mk ⟨(Finset.univ.biUnion fun k ↦ (f k).support).val,
      fun p ↦ by_cases (fun hp : ∃ k, p ∈ (f k).support ↦ Or.inl (Finset.mem_biUnion.mpr
        ⟨hp.choose, Finset.mem_univ _, hp.choose_spec⟩))
        fun hp ↦ Or.inr (funext fun k ↦ Finsupp.notMem_support_iff.mp fun h ↦ hp ⟨k, h⟩)⟩⟩,
      fun _ _ ↦ DFinsupp.ext fun _ ↦ funext fun _ ↦ rfl⟩,
      fun A f ↦ DFinsupp.ext fun p ↦ funext fun k ↦ by
        change (∑ j, A k j • f j) p = ∑ j, A k j * f j p; simp [Finset.sum_apply']⟩
  let πF : (Π₀ _ : P, ι → R) →ₗ[Matrix ι ι R] (ι → (P →₀ R)) :=
    ⟨⟨fun g k ↦ Finsupp.ofSupportFinite (fun p ↦ g p k)
      (g.support.finite_toSet.subset fun _ hp ↦ Finset.mem_coe.mpr
        (DFinsupp.mem_support_iff.mpr fun h0 ↦ hp (by simp [h0]))),
      fun _ _ ↦ funext fun _ ↦ Finsupp.ext fun _ ↦ rfl⟩,
      fun A g ↦ funext fun k ↦ Finsupp.ext fun p ↦ by
        change (∑ j, A k j • g p j) = (∑ j, A k j • Finsupp.ofSupportFinite (fun q ↦ g q j) _) p
        simp [Finset.sum_apply']⟩
  have : Module.Projective (Matrix ι ι R) (ι → P) := Module.Projective.of_split
    (ιF.comp (σ.mapMatrixModule ι)) ((Finsupp.linearCombination R id).mapMatrixModule ι ∘ₗ πF)
    (LinearMap.ext fun v ↦ funext fun k ↦ by
      have hπ : πF (ιF (σ.mapMatrixModule ι v)) = σ.mapMatrixModule ι v :=
        funext fun _ ↦ Finsupp.ext fun _ ↦ rfl
      change (Finsupp.linearCombination R id) ((πF (ιF (σ.mapMatrixModule ι v))) k) = v k
      rw [hπ]; exact hσ (v k))
  exact Module.Projective.of_equiv (toModuleCatFromModuleCatLinearEquiv R
    (ModuleCat.of (Matrix ι ι R) I) i₀).symm
/-- Right heredity passes to nonempty finite matrix rings `Matrix ι ι R`. -/
theorem isRightHereditaryRing [Nonempty ι] [Ring R] (hR : IsRightHereditaryRing R) :
    IsRightHereditaryRing (Matrix ι ι R) :=
  have := isRightHereditaryRing_iff_isHereditary_mulOpposite.mp hR
  isRightHereditaryRing_iff_isHereditary_mulOpposite.mpr
    ((RingEquiv.isHereditary_iff (mulOppositeRingEquiv ι R).symm).mp Matrix.isHereditary)
/-- Two-sided HNP passes to nonempty finite matrix rings `Matrix ι ι R`. -/
theorem isTwoSidedHNPRing [Nonempty ι] [Ring R] (h : OreLocalization.IsTwoSidedHNPRing R) :
    OreLocalization.IsTwoSidedHNPRing (Matrix ι ι R) :=
  have := h.isNoetherianRing; ⟨Matrix.isRightHereditaryRing h.isRightHereditaryRing,
    (mulOppositeRingEquiv ι R).symm.isRightHereditaryRing
      (Matrix.isRightHereditaryRing h.isRightHereditaryRing_op),
    Matrix.isNoetherianRing, Matrix.isRightNoetherianRing h.isRightNoetherianRing,
    matrix_isPrimeRing_iff.mpr h.isPrimeRing⟩
end MatrixHNP
end Matrix

/-! ### 2. Essential Maximal Right Ideals, Regular Dual Bases, and Finite-Length Quotients -/

namespace IsPrimeRing
/-- In a prime ring $R$, every nonzero two-sided ideal viewed as a right ideal is essential. -/
theorem isEssential_of_ne_bot_twoSided {R : Type*} [Ring R] (hp : IsPrimeRing R)
    {I : Submodule Rᵐᵒᵖ R} (hI : I ≠ ⊥) (htwo : ∀ (r : R) {x : R}, x ∈ I → r * x ∈ I) :
    TauCeti.IsEssential I := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine TauCeti.isEssential_iff.mpr fun K hIK ↦ eq_bot_iff.mpr fun k hkK ↦
    (Submodule.mem_bot _).mpr ((hp.eq_zero_or_eq_zero fun r ↦ ?_).resolve_right ha0)
  have hm : k * r * a ∈ I ⊓ K :=
    ⟨htwo (k * r) haI, mul_assoc k r a ▸ K.smul_mem (MulOpposite.op (r * a)) hkK⟩
  rwa [hIK, Submodule.mem_bot] at hm
end IsPrimeRing

namespace IsSemiprimeRing
/-- **Right-Ideal Regular Element Theorem.** In a semiprime right Goldie ring $R$, a right ideal
$I \le R_R$ is essential iff $I$ contains a regular element $c \in R^0$. -/
theorem isEssential_right_iff_exists_mem_nonZeroDivisors {R : Type*} [Ring R]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) {I : Submodule Rᵐᵒᵖ R} :
    TauCeti.IsEssential I ↔ ∃ c ∈ I, c ∈ R⁰ := by
  rw [← TauCeti.isEssential_map_equiv_iff (MulOpposite.opLinearEquiv Rᵐᵒᵖ),
    (isSemiprimeRing_mulOpposite_iff.mpr hsp).isEssential_iff_exists_mem_nonZeroDivisors
      (isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG)]
  exact ⟨fun ⟨_, ⟨x, hxI, rfl⟩, hc0⟩ ↦
      ⟨x, hxI, OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp hc0⟩,
    fun ⟨c, hcI, hc0⟩ ↦ ⟨MulOpposite.op c, ⟨c, hcI, rfl⟩,
      OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr hc0⟩⟩
end IsSemiprimeRing

namespace OreLocalization
/-- In a left Artinian ring $Q$, every right-regular element is a two-sided unit. -/
theorem isUnit_of_mem_nonZeroDivisorsRight_of_isArtinianRing {Q : Type*} [Ring Q]
    [IsArtinianRing Q] {x : Q} (hx : x ∈ nonZeroDivisorsRight Q) : IsUnit x :=
  IsArtinianRing.isUnit_iff_isRightRegular.mpr
    (isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hx)
/-- Over a two-sided HNP ring $R$, right Artinianity implies left Artinianity. -/
theorem IsTwoSidedHNPRing.isArtinianRing_of_isArtinian_op {R : Type*} [Ring R]
    (h : IsTwoSidedHNPRing R) (hart : IsArtinian Rᵐᵒᵖ R) : IsArtinianRing R := by
  have : IsArtinianRing Rᵐᵒᵖ := isArtinian_of_surjective R
    (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap (MulOpposite.opLinearEquiv Rᵐᵒᵖ).surjective
  let _ : OreLocalization.OreSet R⁰ :=
    h.isPrimeRing.toIsSemiprimeRing.oreSetLeftGoldie h.isLeftGoldieRing
  have ⟨_, _⟩ := h.isPrimeRing.isSimpleRing_and_isArtinianRing_goldieQuotient h.isLeftGoldieRing
  refine (RingEquiv.ofBijective numeratorRingHom
    ⟨GoldieQuotient.numeratorRingHom_injective,
      OreLocalization.ind fun a s ↦ ?_⟩).symm.isArtinianRing
  have hmem : (s : R) ∈ nonZeroDivisorsLeft R := s.2.1
  rw [← IsArtinianRing.nonZeroDivisorsLeft_eq_isUnitSubmonoid R] at hmem; obtain ⟨u, hu⟩ := hmem
  refine ⟨↑u⁻¹ * a, (numeratorUnit s).isUnit.mul_left_cancel ?_⟩
  change numeratorRingHom (s : R) * _ =
    numeratorRingHom (s : R) * (a /ₒ s)
  rw [GoldieQuotient.numeratorRingHom_mul_oreDiv, ← hu, ← map_mul, ← mul_assoc, Units.mul_inv,
    one_mul]
/-- Over a non-Artinian two-sided HNP ring $R$, every maximal right ideal $\mathfrak{m}$ is
essential (`TauCeti.IsEssential m.1`). -/
theorem IsTwoSidedHNPRing.isEssential_maximalRightIdeal {R : Type*} [Ring R]
    (h : IsTwoSidedHNPRing R) (hns : ¬ IsArtinianRing R) (m : MaximalRightIdeal R) :
    TauCeti.IsEssential m.1 := by
  classical
  have : IsNoetherian Rᵐᵒᵖ R := isRightNoetherianRing_iff.mp h.isRightNoetherianRing
  have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m.1) := m.2
  rw [TauCeti.isEssential_iff]; intro K hIK; by_contra hK_ne
  let fK : K →ₗ[Rᵐᵒᵖ] R ⧸ m.1 := m.1.mkQ.comp K.subtype
  have hfK_inj : Function.Injective fK := fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <| by
    have hm : (x - y : K).1 ∈ m.1 ⊓ K := ⟨(Submodule.Quotient.mk_eq_zero m.1).mp
      (by change fK x - fK y = 0; rw [hxy, sub_self]), (x - y).2⟩
    rwa [hIK, Submodule.mem_bot] at hm
  obtain ⟨k₀, hk₀K, hk₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
  have hrange_top : LinearMap.range fK = ⊤ :=
    (eq_bot_or_eq_top (LinearMap.range fK)).resolve_left fun hbot ↦ hk₀0 <| by
      have hm : fK ⟨k₀, hk₀K⟩ ∈ LinearMap.range fK := ⟨⟨k₀, hk₀K⟩, rfl⟩
      rw [hbot, Submodule.mem_bot, ← fK.map_zero] at hm; exact congr_arg Subtype.val (hfK_inj hm)
  have : IsSimpleModule Rᵐᵒᵖ K := IsSimpleModule.congr
    ((LinearEquiv.ofInjective fK hfK_inj).trans (LinearEquiv.ofTop _ hrange_top))
  let L : Submodule Rᵐᵒᵖ R := ⨆ r : R, K.map (LinearMap.mulLeft Rᵐᵒᵖ r)
  have hL_ne : L ≠ ⊥ := ne_bot_of_le_ne_bot hK_ne <| (by ext; simp : K = K.map
    (LinearMap.mulLeft Rᵐᵒᵖ (1 : R))).trans_le (le_iSup (fun r ↦ K.map (LinearMap.mulLeft _ r)) 1)
  have hL_two : ∀ (u : R) {x : R}, x ∈ L → u * x ∈ L := fun u {_} hx ↦ by
    refine (?_ : L.map (LinearMap.mulLeft Rᵐᵒᵖ u) ≤ L) ⟨_, hx, rfl⟩
    rw [Submodule.map_iSup]; refine iSup_le fun r ↦ ?_; rw [← Submodule.map_comp]
    exact (LinearMap.ext fun y ↦ (mul_assoc u r y).symm : (LinearMap.mulLeft Rᵐᵒᵖ u).comp
      (LinearMap.mulLeft Rᵐᵒᵖ r) = LinearMap.mulLeft Rᵐᵒᵖ (u * r)) ▸
      le_iSup (fun t : R ↦ K.map (LinearMap.mulLeft Rᵐᵒᵖ t)) (u * r)
  obtain ⟨J₀, ⟨s, hsJ⟩, hJmax⟩ := wellFounded_gt.has_min
    {J : Submodule Rᵐᵒᵖ R | ∃ s : Finset R, J = ⨆ r ∈ s, K.map (LinearMap.mulLeft Rᵐᵒᵖ r)}
    ⟨⊥, ∅, by simp⟩
  have hL_eq : L = J₀ := le_antisymm (iSup_le fun r₀ ↦ Classical.byContradiction fun hnot ↦
    hJmax _ ⟨insert r₀ s, rfl⟩ <| lt_of_le_not_ge (hsJ ▸ biSup_mono (Finset.subset_insert r₀ s))
      fun hge ↦ hnot <| (le_iSup₂ (f := fun r (_ : r ∈ insert r₀ s) ↦
        K.map (LinearMap.mulLeft Rᵐᵒᵖ r)) r₀ (Finset.mem_insert_self r₀ s)).trans hge)
    (hsJ ▸ iSup₂_le fun r _ ↦ le_iSup (fun t : R ↦ K.map (LinearMap.mulLeft Rᵐᵒᵖ t)) r)
  let Φ₀ : (s → K) →ₗ[Rᵐᵒᵖ] R :=
    ⟨⟨fun f ↦ ∑ i : s, (i : R) * (f i : R), fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]⟩,
      fun c _ ↦ by induction c using MulOpposite.rec' with | h _ =>
        simp [MulOpposite.smul_eq_mul_unop, mul_assoc, Finset.sum_mul]⟩
  have : IsArtinian Rᵐᵒᵖ L := isArtinian_of_surjective (s → K) (Φ₀.codRestrict L fun f ↦
    Submodule.sum_mem L fun i _ ↦ (le_iSup (fun r ↦ K.map (LinearMap.mulLeft _ r)) (i : R))
      ⟨_, (f i).2, rfl⟩) fun ⟨_, hyL⟩ ↦ by
    have hle : (⨆ r ∈ s, K.map (LinearMap.mulLeft Rᵐᵒᵖ r)) ≤ LinearMap.range Φ₀ := by
      refine iSup₂_le fun r hr _ ⟨x, hxK, hrx⟩ ↦ ⟨fun i ↦ if i.1 = r then ⟨x, hxK⟩ else 0, ?_⟩
      rw [← hrx]; change ∑ i : s, (i : R) * ((if i.1 = r then (⟨x, hxK⟩ : K) else 0 : K) : R) = _
      rw [Finset.sum_eq_single ⟨r, hr⟩ (fun b _ hb ↦ by
        simp [show b.1 ≠ r from fun h ↦ hb (Subtype.ext h)]) (by simp)]; simp
    obtain ⟨f, hf⟩ := hle (by rwa [hL_eq, hsJ] at hyL); exact ⟨f, Subtype.ext hf⟩
  obtain ⟨c, hcL, hc0⟩ :=
    (h.isPrimeRing.toIsSemiprimeRing.isEssential_right_iff_exists_mem_nonZeroDivisors
      h.isRightGoldieRing).mp (h.isPrimeRing.isEssential_of_ne_bot_twoSided hL_ne hL_two)
  exact hns <| h.isArtinianRing_of_isArtinian_op <| isArtinian_of_injective
    ((LinearMap.mulLeft Rᵐᵒᵖ c).codRestrict L fun r ↦ L.smul_mem (MulOpposite.op r) hcL)
    fun x y hxy ↦ sub_eq_zero.mp <| (mem_nonZeroDivisors_iff.mp hc0).1 (x - y) <| by
      rw [mul_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hxy)

section RegularDualBasis
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]
/-- Regular dual quotient element $\iota(f(b))\, \iota(b)^{-1} \in Q(R)$ for $f : J \to_R R$,
$b \in R^0 \cap J$. -/
noncomputable def dualQuotientElemRegular {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : R⁰)
    (hb : (b : R) ∈ J) : GoldieQuotient R :=
  numeratorRingHom (S := R⁰) (f ⟨(b : R), hb⟩) *
    (((numeratorUnit b)⁻¹ : (GoldieQuotient R)ˣ) : GoldieQuotient R)
/-- Definitional unfolding of `dualQuotientElemRegular`. -/
theorem dualQuotientElemRegular_def {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : R⁰)
    (hb : (b : R) ∈ J) : dualQuotientElemRegular f b hb =
      numeratorRingHom (S := R⁰) (f ⟨(b : R), hb⟩) *
        (((numeratorUnit b)⁻¹ : (GoldieQuotient R)ˣ) : GoldieQuotient R) := (rfl)
/-- Under `SatisfiesRightOre R⁰`, $f : J \to_R R$ agrees on $J$ with left multiplication by
`dualQuotientElemRegular f b hb`. -/
theorem rightHom_eq_mul_dualQuotientElemRegular (hore : SatisfiesRightOre R⁰)
    {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : R⁰) (hb : (b : R) ∈ J) (x : J) :
    dualQuotientElemRegular f b hb * numeratorRingHom (x : R) = numeratorRingHom (f x) := by
  obtain ⟨r, t, hxt⟩ := satisfiesRightOre_iff.mp hore (x : R) b
  have hfx : f x * (t : R) = f ⟨(b : R), hb⟩ * r := by
    have hsub : MulOpposite.op (t : R) • x = MulOpposite.op r • ⟨(b : R), hb⟩ := Subtype.ext hxt
    simpa only [map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using congr_arg f hsub
  have hinv : (((numeratorUnit b)⁻¹ : (GoldieQuotient R)ˣ) : GoldieQuotient R) *
      numeratorRingHom (b : R) = 1 := Units.inv_mul _
  apply (numeratorUnit t).isUnit.mul_right_cancel
  change (dualQuotientElemRegular f b hb * numeratorRingHom (x : R)) * numeratorRingHom (t : R) =
    numeratorRingHom (f x) * numeratorRingHom (t : R)
  rw [mul_assoc, ← map_mul, hxt, map_mul, dualQuotientElemRegular_def,
    mul_assoc (numeratorRingHom _), ← mul_assoc _ (numeratorRingHom (b : R)), hinv, one_mul,
    ← map_mul, ← hfx, map_mul]
/-- Under `SatisfiesRightOre R⁰`, $J \le I_R(q_{f, b})$ for $f : J \to_R R$, $b \in R^0 \cap J$. -/
theorem le_conductorRightIdeal_dualQuotientElemRegular (hore : SatisfiesRightOre R⁰)
    {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : R⁰) (hb : (b : R) ∈ J) :
    J ≤ conductorRightIdeal R (dualQuotientElemRegular f b hb) := fun x hx ↦ by
  rw [mem_conductorRightIdeal_iff, GoldieQuotient.mem_ringSubmodule_iff]
  exact ⟨f ⟨x, hx⟩, (rightHom_eq_mul_dualQuotientElemRegular hore f b hb ⟨x, hx⟩).symm⟩
private lemma exists_dualBasis_regular {J : Submodule Rᵐᵒᵖ R} [Module.Projective Rᵐᵒᵖ J]
    (b : R⁰) (hb : (b : R) ∈ J) : ∃ (s : Finset J) (fi : J → (J →ₗ[Rᵐᵒᵖ] R)),
      (∑ i ∈ s, numeratorRingHom (i : R) * dualQuotientElemRegular (fi i) b hb) = 1 := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (Finsupp.linearCombination Rᵐᵒᵖ id)
    LinearMap.id (Finsupp.linearCombination_id_surjective Rᵐᵒᵖ J)
  let bJ : J := ⟨(b : R), hb⟩; let fi : J → (J →ₗ[Rᵐᵒᵖ] R) := fun i ↦
    (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.toLinearMap.comp (Finsupp.lapply i ∘ₗ σ)
  have hb_sum : (b : R) = ∑ i ∈ (σ bJ).support, (i : R) * fi i bJ := by
    simpa [bJ, fi, Finsupp.linearCombination_apply, Finsupp.sum, MulOpposite.smul_eq_mul_unop]
      using congr_arg Subtype.val (DFunLike.congr_fun hσ bJ).symm
  have hinv : (((numeratorUnit b)⁻¹ : (GoldieQuotient R)ˣ) : GoldieQuotient R) *
      numeratorRingHom (b : R) = 1 := Units.inv_mul _
  refine ⟨(σ bJ).support, fi, (numeratorUnit b).isUnit.mul_right_cancel ?_⟩
  change _ * numeratorRingHom (b : R) = 1 * numeratorRingHom (b : R)
  rw [Finset.sum_mul, one_mul]; nth_rw 2 [hb_sum]; rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [dualQuotientElemRegular_def, mul_assoc, mul_assoc, hinv, mul_one, ← map_mul]
/-- Dual-basis membership recovery for a projective right ideal $J$ containing $b \in R^0$. -/
theorem mem_of_forall_mem_conductorRightIdeal_dualQuotientElemRegular {J : Submodule Rᵐᵒᵖ R}
    [Module.Projective Rᵐᵒᵖ J] (b : R⁰) (hb : (b : R) ∈ J) {z : R}
    (hz : ∀ f : J →ₗ[Rᵐᵒᵖ] R, z ∈ conductorRightIdeal R (dualQuotientElemRegular f b hb)) :
    z ∈ J := by
  obtain ⟨s, fi, h1⟩ := exists_dualBasis_regular b hb
  choose c hc using fun i : J ↦
    GoldieQuotient.mem_ringSubmodule_iff.mp (mem_conductorRightIdeal_iff.mp (hz (fi i)))
  have hz_eq : z = ∑ i ∈ s, (i : R) * c i := GoldieQuotient.numeratorRingHom_injective <| by
    rw [map_sum, ← one_mul (numeratorRingHom z), ← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← hc i, ← map_mul]
  exact hz_eq ▸ Submodule.sum_mem J fun i _ ↦ by
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      J.smul_mem (MulOpposite.op (c i)) i.2
/-- Regular dual left ideal $L_b(J) = \{a \in R \mid J \le I_R(\iota(a)\, \iota(b)^{-1})\}$. -/
noncomputable def dualLeftIdealRegular (b : R⁰) (J : Submodule Rᵐᵒᵖ R) : Submodule R R where
  carrier := {a : R | J ≤ conductorRightIdeal R (numeratorRingHom (S := R⁰) a *
    (((numeratorUnit b)⁻¹ : (GoldieQuotient R)ˣ) : GoldieQuotient R))}
  zero_mem' _ _ := by simp
  add_mem' ha₁ ha₂ _ hx := by
    rw [mem_conductorRightIdeal_iff, map_add, right_distrib, right_distrib]
    exact add_mem (ha₁ hx) (ha₂ hx)
  smul_mem' r _ ha _ hx := by
    rcases GoldieQuotient.mem_ringSubmodule_iff.mp (mem_conductorRightIdeal_iff.mp (ha hx))
      with ⟨c, hc⟩
    rw [mem_conductorRightIdeal_iff, GoldieQuotient.mem_ringSubmodule_iff]
    exact ⟨r * c, by rw [smul_eq_mul, map_mul, map_mul, hc, mul_assoc, mul_assoc, ← mul_assoc]⟩
/-- Carrier characterization of `dualLeftIdealRegular`. -/
theorem dualLeftIdealRegular_def (b : R⁰) (J : Submodule Rᵐᵒᵖ R) :
    (dualLeftIdealRegular b J : Set R) = {a : R | J ≤ conductorRightIdeal R
      (numeratorRingHom (S := R⁰) a *
        (((numeratorUnit b)⁻¹ : (GoldieQuotient R)ˣ) : GoldieQuotient R))} := (rfl)
@[simp, grind =] theorem mem_dualLeftIdealRegular_iff {b : R⁰} {a : R} {J : Submodule Rᵐᵒᵖ R} :
    a ∈ dualLeftIdealRegular b J ↔ J ≤ conductorRightIdeal R (numeratorRingHom (S := R⁰) a *
        (((numeratorUnit b)⁻¹ : (GoldieQuotient R)ˣ) : GoldieQuotient R)) := Iff.rfl
/-- Antitonicity of `dualLeftIdealRegular` in the right ideal $J$. -/
theorem dualLeftIdealRegular_anti (b : R⁰) {J₁ J₂ : Submodule Rᵐᵒᵖ R} (h : J₁ ≤ J₂) :
    dualLeftIdealRegular b J₂ ≤ dualLeftIdealRegular b J₁ := fun _ ha ↦ h.trans ha
/-- Under `SatisfiesRightOre R⁰`, `dualLeftIdealRegular b J₁ ≤ dualLeftIdealRegular b J₂` implies
$J_2 \le J_1$ for projective $J_1$ with $(b : R) \in J_1$. -/
theorem le_of_dualLeftIdealRegular_le (hore : SatisfiesRightOre R⁰)
    {J₁ J₂ : Submodule Rᵐᵒᵖ R} [Module.Projective Rᵐᵒᵖ J₁] (b : R⁰) (hb₁ : (b : R) ∈ J₁)
    (hle : dualLeftIdealRegular b J₁ ≤ dualLeftIdealRegular b J₂) : J₂ ≤ J₁ := fun _ hz ↦
  mem_of_forall_mem_conductorRightIdeal_dualQuotientElemRegular b hb₁ fun f ↦
    hle (le_conductorRightIdeal_dualQuotientElemRegular hore f b hb₁) hz
end RegularDualBasis
/-- Over a two-sided HNP ring $R$, $R / I$ is right Artinian for every essential $I$. -/
theorem IsTwoSidedHNPRing.isArtinian_quotient_of_isEssential {R : Type*} [Ring R]
    (h : IsTwoSidedHNPRing R) {I : Submodule Rᵐᵒᵖ R} (hI : TauCeti.IsEssential I) :
    IsArtinian Rᵐᵒᵖ (R ⧸ I) := by
  have hsp := h.isPrimeRing.toIsSemiprimeRing; have := h.isNoetherianRing
  let _ : OreLocalization.OreSet R⁰ := hsp.oreSetLeftGoldie h.isLeftGoldieRing
  have hore := hsp.satisfiesRightOre_nonZeroDivisors h.isRightGoldieRing
  obtain ⟨b₀, hbI, hb0⟩ :=
    (hsp.isEssential_right_iff_exists_mem_nonZeroDivisors h.isRightGoldieRing).mp hI
  let b : R⁰ := ⟨b₀, hb0⟩
  have hbN (N : Submodule Rᵐᵒᵖ (R ⧸ I)) : (b : R) ∈ N.comap I.mkQ := by
    simp [b, (Submodule.Quotient.mk_eq_zero I).mpr hbI]
  exact OrderEmbedding.wellFounded (OrderEmbedding.ofMapLEIff
    (fun N : (Submodule Rᵐᵒᵖ (R ⧸ I))ᵒᵈ ↦
      dualLeftIdealRegular b ((OrderDual.ofDual N).comap I.mkQ))
    fun {_ _} ↦ ⟨fun hle ↦ (Submodule.comap_le_comap_iff_of_surjective I.mkQ_surjective).mp <|
        @le_of_dualLeftIdealRegular_le R _ _ hore _ _
          (isRightHereditaryRing_iff.mp h.isRightHereditaryRing _) b (hbN _) hle,
      fun hle ↦ dualLeftIdealRegular_anti b (Submodule.comap_mono hle)⟩).dual wellFounded_lt
/-- Over a two-sided HNP ring $R$, $R / I$ has finite length for every essential $I$. -/
theorem IsTwoSidedHNPRing.isFiniteLength_quotient_of_isEssential {R : Type*} [Ring R]
    (h : IsTwoSidedHNPRing R) {I : Submodule Rᵐᵒᵖ R} (hI : TauCeti.IsEssential I) :
    IsFiniteLength Rᵐᵒᵖ (R ⧸ I) :=
  have : IsNoetherian Rᵐᵒᵖ R := isRightNoetherianRing_iff.mp h.isRightNoetherianRing
  isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, h.isArtinian_quotient_of_isEssential hI⟩

/-! ### 3. Essential Gabriel Filters and Essential Gabriel Overrings -/

/-- The essential Gabriel filter $\mathcal{F}_X^{\mathrm{ess}}$ of essential right ideals
$I \le R_R$ such that $\mathcal{C}_R(R / I)$ is disjoint from $X$. -/
def essentialGabrielFilter (R : Type*) [Ring R] (X : Set (SimpleRightModuleClass R)) :
    Set (Submodule Rᵐᵒᵖ R) :=
  {I : Submodule Rᵐᵒᵖ R | TauCeti.IsEssential I ∧ Disjoint (simpleSubquotientClasses R (R ⧸ I)) X}
/-- Definitional unfolding of `essentialGabrielFilter`. -/
theorem essentialGabrielFilter_def (R : Type*) [Ring R] (X : Set (SimpleRightModuleClass R)) :
    essentialGabrielFilter R X = {I : Submodule Rᵐᵒᵖ R |
      TauCeti.IsEssential I ∧ Disjoint (simpleSubquotientClasses R (R ⧸ I)) X} := (rfl)

section EssentialGabrielFilterAPI
variable {R : Type*} [Ring R]
@[simp, grind =] theorem mem_essentialGabrielFilter_iff {X : Set (SimpleRightModuleClass R)}
    {I : Submodule Rᵐᵒᵖ R} : I ∈ essentialGabrielFilter R X ↔
      TauCeti.IsEssential I ∧ Disjoint (simpleSubquotientClasses R (R ⧸ I)) X := Iff.rfl
/-- An essential maximal right ideal $\mathfrak{m}$ lies in `essentialGabrielFilter R X` iff
$[R / \mathfrak{m}] \notin X$. -/
theorem maximalRightIdeal_mem_essentialGabrielFilter_iff {X : Set (SimpleRightModuleClass R)}
    (m : MaximalRightIdeal R) (hm : TauCeti.IsEssential m.1) :
    m.1 ∈ essentialGabrielFilter R X ↔ SimpleRightModuleClass.mk m ∉ X := by
  rw [mem_essentialGabrielFilter_iff, and_iff_right hm,
    simpleSubquotientClasses_quotient_maximalRightIdeal, Set.disjoint_singleton_left]
/-- The improper right ideal $\top$ belongs to `essentialGabrielFilter R X`. -/
theorem top_mem_essentialGabrielFilter (X : Set (SimpleRightModuleClass R)) :
    (⊤ : Submodule Rᵐᵒᵖ R) ∈ essentialGabrielFilter R X := by
  have : Subsingleton (R ⧸ (⊤ : Submodule Rᵐᵒᵖ R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [mem_essentialGabrielFilter_iff, simpleSubquotientClasses_eq_empty_of_subsingleton]
  exact ⟨TauCeti.isEssential_top, Set.empty_disjoint X⟩
/-- Upward closure of `essentialGabrielFilter`. -/
theorem mem_essentialGabrielFilter_of_le {X : Set (SimpleRightModuleClass R)}
    {I J : Submodule Rᵐᵒᵖ R} (hI : I ∈ essentialGabrielFilter R X) (hle : I ≤ J) :
    J ∈ essentialGabrielFilter R X :=
  ⟨hI.1.mono hle, hI.2.mono_left (simpleSubquotientClasses_le_of_surjective
    (Submodule.factor hle) (Submodule.factor_surjective hle))⟩
/-- Binary intersection closure of `essentialGabrielFilter`. -/
theorem inf_mem_essentialGabrielFilter {X : Set (SimpleRightModuleClass R)}
    {I₁ I₂ : Submodule Rᵐᵒᵖ R} (h₁ : I₁ ∈ essentialGabrielFilter R X)
    (h₂ : I₂ ∈ essentialGabrielFilter R X) : I₁ ⊓ I₂ ∈ essentialGabrielFilter R X :=
  ⟨h₁.1.inf h₂.1, (h₁.2.union_left h₂.2).mono_left
    (simpleSubquotientClasses_quotient_subset_union_of_hom (I₁.mkQ.comp I₂.subtype)
      fun x hx ↦ ⟨(Submodule.Quotient.mk_eq_zero I₁).mp hx, x.2⟩)⟩
/-- `essentialGabrielFilter R X` is an order filter on `Submodule Rᵐᵒᵖ R`. -/
theorem isPFilter_essentialGabrielFilter (X : Set (SimpleRightModuleClass R)) :
    Order.IsPFilter (essentialGabrielFilter R X) :=
  Order.IsPFilter.of_def ⟨⊤, top_mem_essentialGabrielFilter X⟩
    (fun _ h₁ _ h₂ ↦ ⟨_, inf_mem_essentialGabrielFilter h₁ h₂, inf_le_left, inf_le_right⟩)
    fun hle hI ↦ mem_essentialGabrielFilter_of_le hI hle
/-- Union law for `essentialGabrielFilter R`. -/
theorem essentialGabrielFilter_union (X Y : Set (SimpleRightModuleClass R)) :
    essentialGabrielFilter R (X ∪ Y) =
      essentialGabrielFilter R X ∩ essentialGabrielFilter R Y := by
  ext I; simp only [Set.mem_inter_iff, mem_essentialGabrielFilter_iff, Set.disjoint_union_right]
  tauto
/-- Antitonicity of `essentialGabrielFilter R`. -/
theorem essentialGabrielFilter_anti : Antitone (essentialGabrielFilter R) :=
  fun _ _ hYX _ hI ↦ ⟨hI.1, hI.2.mono_right hYX⟩
end EssentialGabrielFilterAPI
@[simp] theorem essentialGabrielFilter_empty (R : Type*) [Ring R] :
    essentialGabrielFilter R ∅ = {I : Submodule Rᵐᵒᵖ R | TauCeti.IsEssential I} := by ext I; simp
private lemma isEssential_of_isEssential_comap_subtype {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {I J : Submodule R M} (hI : TauCeti.IsEssential I)
    (hJI : TauCeti.IsEssential (J.comap I.subtype)) : TauCeti.IsEssential J :=
  TauCeti.isEssential_iff.mpr fun K hJK ↦ (TauCeti.isEssential_iff.mp hI) K <|
    (Submodule.eq_bot_iff _).mpr fun x ⟨hxI, hxK⟩ ↦ congr_arg Subtype.val <|
      (Submodule.eq_bot_iff _).mp ((TauCeti.isEssential_iff.mp hJI) (K.comap I.subtype) <|
        (Submodule.eq_bot_iff _).mpr fun ⟨_, _⟩ ⟨hyJ, hyK⟩ ↦
          Subtype.ext ((Submodule.mem_bot R).mp (hJK ▸ ⟨hyJ, hyK⟩))) ⟨x, hxI⟩ hxK
/-- Essential Gabriel overring
$R_X = \{s \in Q(R) \mid I_R(s) \in \mathcal{F}_X^{\mathrm{ess}}\} \le Q(R)$. -/
noncomputable def essentialGabrielOverring (R : Type*) [Ring R] [OreLocalization.OreSet R⁰]
    (X : Set (SimpleRightModuleClass R)) : Subring (GoldieQuotient R) where
  carrier := {s : GoldieQuotient R | conductorRightIdeal R s ∈ essentialGabrielFilter R X}
  one_mem' := by
    rw [Set.mem_ofPred_eq, conductorRightIdeal_one]; exact top_mem_essentialGabrielFilter X
  zero_mem' := by
    rw [Set.mem_ofPred_eq, conductorRightIdeal_zero]; exact top_mem_essentialGabrielFilter X
  neg_mem' {s} hs := by
    have hneg : conductorRightIdeal R (-s) = conductorRightIdeal R s := by
      ext r; rw [mem_conductorRightIdeal_iff, mem_conductorRightIdeal_iff, neg_mul]
      exact (GoldieQuotient.ringSubmodule R).neg_mem_iff
    rwa [Set.mem_ofPred_eq, hneg]
  add_mem' hs₁ hs₂ := mem_essentialGabrielFilter_of_le (inf_mem_essentialGabrielFilter hs₁ hs₂)
    fun _ ⟨hr₁, hr₂⟩ ↦ by rw [mem_conductorRightIdeal_iff, add_mul]; exact add_mem hr₁ hr₂
  mul_mem' {s₁ s₂} hs₁ hs₂ := by
    let I₁ := conductorRightIdeal R s₁; let I₂ := conductorRightIdeal R s₂
    let ψ₀ : I₂ →ₗ[Rᵐᵒᵖ] GoldieQuotient.ringSubmodule R :=
      ((GoldieQuotient.mulRightLinearMap R s₂).comp I₂.subtype).codRestrict _ fun x ↦ x.2
    let ψ : I₂ →ₗ[Rᵐᵒᵖ] R := (ringSubmoduleEquiv R).symm.toLinearMap.comp ψ₀
    have hcomap : (conductorRightIdeal R (s₁ * s₂)).comap I₂.subtype = I₁.comap ψ := by
      ext x
      have hec : numeratorRingHom (ψ x) = s₂ * numeratorRingHom (x : R) :=
        congr_arg Subtype.val ((ringSubmoduleEquiv R).apply_symm_apply (ψ₀ x))
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_conductorRightIdeal_iff, mul_assoc,
        ← hec, ← mem_conductorRightIdeal_iff]; rfl
    exact ⟨isEssential_of_isEssential_comap_subtype hs₂.1 (hcomap ▸ hs₁.1.comap ψ),
      (hs₁.2.union_left hs₂.2).mono_left
        (simpleSubquotientClasses_quotient_subset_union_of_hom (I₁.mkQ.comp ψ) fun _ hx ↦ by
          have hm : _ ∈ I₁.comap ψ := (Submodule.Quotient.mk_eq_zero I₁).mp hx
          rwa [← hcomap] at hm)⟩
/-- Carrier characterization of `essentialGabrielOverring R X`. -/
theorem essentialGabrielOverring_def (R : Type*) [Ring R] [OreLocalization.OreSet R⁰]
    (X : Set (SimpleRightModuleClass R)) :
    (essentialGabrielOverring R X : Set (GoldieQuotient R)) =
      {s : GoldieQuotient R | conductorRightIdeal R s ∈ essentialGabrielFilter R X} := (rfl)
section EssentialGabrielOverringAPI
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]
@[simp, grind =] theorem mem_essentialGabrielOverring_iff {X : Set (SimpleRightModuleClass R)}
    {s : GoldieQuotient R} : s ∈ essentialGabrielOverring R X ↔
      conductorRightIdeal R s ∈ essentialGabrielFilter R X := Iff.rfl
/-- `Set.range numeratorRingHom ⊆ essentialGabrielOverring R X`. -/
theorem range_numeratorRingHom_subset_essentialGabrielOverring
    (X : Set (SimpleRightModuleClass R)) : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆
      (essentialGabrielOverring R X : Set (GoldieQuotient R)) := by
  rintro _ ⟨_, rfl⟩; rw [SetLike.mem_coe, mem_essentialGabrielOverring_iff,
    conductorRightIdeal_numeratorRingHom]; exact top_mem_essentialGabrielFilter X
/-- Antitonicity of `essentialGabrielOverring R`. -/
theorem essentialGabrielOverring_anti : Antitone (essentialGabrielOverring R) :=
  fun _ _ hYX _ hs ↦ essentialGabrielFilter_anti hYX hs
/-- Union law: `essentialGabrielOverring R (X ∪ Y)` equals the infimum of the overrings. -/
theorem essentialGabrielOverring_union (X Y : Set (SimpleRightModuleClass R)) :
    essentialGabrielOverring R (X ∪ Y) =
      essentialGabrielOverring R X ⊓ essentialGabrielOverring R Y := by
  ext s; simp only [Subring.mem_inf, mem_essentialGabrielOverring_iff,
    essentialGabrielFilter_union, Set.mem_inter_iff]
/-- Over a semiprime right Goldie ring $R$, `conductorRightIdeal R s` is essential for all $s$. -/
theorem isEssential_conductorRightIdeal (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R)
    (s : GoldieQuotient R) : TauCeti.IsEssential (conductorRightIdeal R s) := by
  obtain ⟨c, a, hsc⟩ :=
    (hsp.isRightOreLocalization_goldieQuotient hG).exists_common_right_denom ![s]
  exact (hsp.isEssential_right_iff_exists_mem_nonZeroDivisors hG).mpr
    ⟨(c : R), GoldieQuotient.mem_ringSubmodule_iff.mpr ⟨a 0, (hsc 0).symm⟩, c.2⟩
/-- Over a semiprime right Goldie ring $R$, `essentialGabrielOverring R ∅ = ⊤`. -/
@[simp] theorem essentialGabrielOverring_empty (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) : essentialGabrielOverring R ∅ = ⊤ := by
  ext s; simp [isEssential_conductorRightIdeal hsp hG s]
end EssentialGabrielOverringAPI
/-- Underlying set of `essentialGabrielOverring R Set.univ` matches `Set.range numeratorRingHom`.
-/
theorem coe_essentialGabrielOverring_univ (R : Type*) [Ring R] [OreLocalization.OreSet R⁰] :
    (essentialGabrielOverring R Set.univ : Set (GoldieQuotient R)) =
      Set.range (numeratorRingHom (R := R) (S := R⁰)) := by
  refine Set.Subset.antisymm (fun s hs ↦ Classical.byContradiction fun hs_not ↦ ?_)
    (range_numeratorRingHom_subset_essentialGabrielOverring Set.univ)
  rw [SetLike.mem_coe, mem_essentialGabrielOverring_iff, mem_essentialGabrielFilter_iff,
    Set.disjoint_univ, Set.eq_empty_iff_forall_notMem] at hs
  obtain ⟨m, hle⟩ := exists_maximalRightIdeal_le (I := conductorRightIdeal R s) fun htop ↦
    hs_not <| by
      have h1 : (1 : R) ∈ conductorRightIdeal R s := htop ▸ Submodule.mem_top
      rwa [mem_conductorRightIdeal_iff, map_one, mul_one,
        GoldieQuotient.mem_ringSubmodule_iff] at h1
  exact hs.2 (SimpleRightModuleClass.mk m)
    (simpleSubquotientClasses_le_of_surjective (Submodule.factor hle)
      (Submodule.factor_surjective hle) (mk_mem_simpleSubquotientClasses_quotient m))
/-- `essentialGabrielOverring R Set.univ` equals the range subring of `numeratorRingHom`. -/
@[simp] theorem essentialGabrielOverring_univ (R : Type*) [Ring R] [OreLocalization.OreSet R⁰] :
    essentialGabrielOverring R Set.univ = (numeratorRingHom (R := R) (S := R⁰)).range :=
  SetLike.coe_injective (coe_essentialGabrielOverring_univ R)

/-! ### 4. Goodearl (1974), Proposition 2: Inheritance of Two-Sided HNP and Classical Quotient -/

section IntermediateSubringsPrime
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]
/-- Over a right hereditary ring $R$, $\iota(R) + t \iota(R)$ is right $R$-projective. -/
theorem prime_projective_supMulRightSubmodule (hHer : IsRightHereditaryRing R)
    (t : GoldieQuotient R) : Module.Projective Rᵐᵒᵖ (GoldieQuotient.supMulRightSubmodule R t) := by
  induction t using OreLocalization.ind with | _ r s =>
  have hmem : ∀ x ∈ GoldieQuotient.supMulRightSubmodule R (r /ₒ s),
      (numeratorRingHom (s : R) : GoldieQuotient R) * x ∈ GoldieQuotient.ringSubmodule R := by
    rintro _ hx; rw [GoldieQuotient.supMulRightSubmodule_def] at hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, _, ⟨b, rfl⟩, rfl⟩
    rcases GoldieQuotient.mem_ringSubmodule_iff.mp hu with ⟨a, rfl⟩
    refine GoldieQuotient.mem_ringSubmodule_iff.mpr ⟨(s : R) * a + r * b, ?_⟩
    rw [GoldieQuotient.mulRightLinearMap_apply, map_add, map_mul, map_mul, mul_add, ← mul_assoc,
      GoldieQuotient.numeratorRingHom_mul_oreDiv]
  let g : GoldieQuotient.supMulRightSubmodule R (r /ₒ s) →ₗ[Rᵐᵒᵖ]
      GoldieQuotient.ringSubmodule R :=
    ⟨⟨fun x ↦ ⟨numeratorRingHom (s : R) * x.1, hmem x.1 x.2⟩,
      fun _ _ ↦ Subtype.ext (mul_add _ _ _)⟩, fun c x ↦ by
      induction c using MulOpposite.rec' with | h c =>
      exact Subtype.ext (mul_assoc (numeratorRingHom (s : R)) x.1 (numeratorRingHom c)).symm⟩
  let f := (ringSubmoduleEquiv R).symm.toLinearMap.comp g
  have hf_inj : Function.Injective f := fun _ _ hxy ↦ Subtype.ext <|
    (numeratorUnit s).isUnit.mul_left_cancel
      (congr_arg Subtype.val ((ringSubmoduleEquiv R).symm.injective hxy))
  have : Module.Projective Rᵐᵒᵖ (LinearMap.range f) := isRightHereditaryRing_iff.mp hHer _
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective f hf_inj).symm
private lemma prime_apply_eq_mul_of_mem_supMulRightSubmodule (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (t : GoldieQuotient R)
    (β : GoldieQuotient.supMulRightSubmodule R t →ₗ[Rᵐᵒᵖ] GoldieQuotient R) :
    β ⟨t, GoldieQuotient.self_mem_supMulRightSubmodule t⟩ =
      β ⟨1, GoldieQuotient.one_mem_supMulRightSubmodule t⟩ * t := by
  obtain ⟨c₀, hc_mem, hc0⟩ := (hsp.isEssential_right_iff_exists_mem_nonZeroDivisors hG).mp
    (isEssential_conductorRightIdeal hsp hG t)
  rcases GoldieQuotient.mem_ringSubmodule_iff.mp (mem_conductorRightIdeal_iff.mp hc_mem)
    with ⟨d, hd⟩
  have hrel : MulOpposite.op c₀ • (⟨t, GoldieQuotient.self_mem_supMulRightSubmodule t⟩ :
      GoldieQuotient.supMulRightSubmodule R t) =
      MulOpposite.op d • ⟨1, GoldieQuotient.one_mem_supMulRightSubmodule t⟩ :=
    Subtype.ext <| by simp [op_smul_goldieQuotient, hd]
  apply (numeratorUnit ⟨c₀, hc0⟩).isUnit.mul_right_cancel
  have hβ := congr_arg β hrel
  rw [map_smul, map_smul, op_smul_goldieQuotient, op_smul_goldieQuotient] at hβ
  change β ⟨t, _⟩ * numeratorRingHom c₀ = (β ⟨1, _⟩ * t) * numeratorRingHom c₀
  rwa [mul_assoc, ← hd]
/-- **Conductor dominance**: if $I_R(t) \le I_R(q)$ then $q = \iota(a) t + \iota(b)$. -/
theorem prime_exists_eq_mul_add_of_conductorRightIdeal_le (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) {t q : GoldieQuotient R}
    (hle : conductorRightIdeal R t ≤ conductorRightIdeal R q) :
    ∃ a b : R, q = numeratorRingHom a * t + numeratorRingHom b := by
  have := prime_projective_supMulRightSubmodule hHer t
  let Qt := (GoldieQuotient.ringSubmodule R).comap
    (GoldieQuotient.supMulRightSubmodule R t).subtype
  let Qq := (GoldieQuotient.ringSubmodule R).comap
    (GoldieQuotient.supMulRightSubmodule R q).subtype
  let α := (quotientSupSpanSingletonEquivQuotientConductor R q).symm.toLinearMap.comp
    ((Submodule.factor hle).comp
      ((quotientSupSpanSingletonEquivQuotientConductor R t).toLinearMap.comp Qt.mkQ))
  obtain ⟨β₀, hβ₀⟩ := Module.projective_lifting_property Qq.mkQ α (Submodule.mkQ_surjective Qq)
  have h1 := GoldieQuotient.one_mem_supMulRightSubmodule t
  have ht : t * numeratorRingHom 1 ∈ GoldieQuotient.supMulRightSubmodule R t :=
    (GoldieQuotient.supMulRightSubmodule_def R t).symm ▸ Submodule.mem_sup_right ⟨1, rfl⟩
  have hq : q * numeratorRingHom 1 ∈ GoldieQuotient.supMulRightSubmodule R q :=
    (GoldieQuotient.supMulRightSubmodule_def R q).symm ▸ Submodule.mem_sup_right ⟨1, rfl⟩
  rcases GoldieQuotient.mem_ringSubmodule_iff.mp ((Submodule.Quotient.mk_eq_zero Qq).mp <|
      (DFunLike.congr_fun hβ₀ ⟨1, h1⟩).trans <| by
        have hmk0 : Submodule.Quotient.mk (p := Qt) ⟨1, h1⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero Qt).mpr (GoldieQuotient.mem_ringSubmodule_iff.mpr
            ⟨1, map_one _⟩)
        simp [α, Qt, Qq, hmk0]) with ⟨a, ha⟩
  have hβt : Qq.mkQ (β₀ ⟨t * numeratorRingHom 1, ht⟩) =
      Submodule.Quotient.mk ⟨q * numeratorRingHom 1, hq⟩ :=
    (DFunLike.congr_fun hβ₀ ⟨_, ht⟩).trans <| by
      dsimp only [α, Qt, Qq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.mkQ_apply]
      rw [quotientSupSpanSingletonEquivQuotientConductor_mk]
      exact quotientSupSpanSingletonEquivQuotientConductor_symm_mk R q 1
  rcases GoldieQuotient.mem_ringSubmodule_iff.mp ((Submodule.Quotient.eq Qq).mp hβt) with ⟨b, hb⟩
  have hbt0 : (⟨t * numeratorRingHom 1, ht⟩ : GoldieQuotient.supMulRightSubmodule R t) =
      ⟨t, GoldieQuotient.self_mem_supMulRightSubmodule t⟩ :=
    Subtype.ext ((congr_arg (t * ·) (map_one numeratorRingHom)).trans (mul_one t))
  have hbt : (β₀ ⟨t * numeratorRingHom 1, ht⟩).1 = numeratorRingHom a * t := by
    rw [hbt0, ← Submodule.coe_subtype, ← LinearMap.comp_apply,
      prime_apply_eq_mul_of_mem_supMulRightSubmodule hsp hG t
        ((GoldieQuotient.supMulRightSubmodule R q).subtype.comp β₀)]
    exact congr_arg (· * t) ha.symm
  rw [map_sub, Submodule.coe_subtype, hbt] at hb; dsimp only at hb; rw [map_one, mul_one] at hb
  exact ⟨a, -b, by rw [map_neg, ← sub_eq_add_neg, hb, sub_sub_cancel]⟩
/-- If $\iota(R) \subseteq T$ and $t \in T$, then $I_R(t) \le I_R(q) \implies q \in T$. -/
theorem prime_mem_subring_of_conductorRightIdeal_le (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) {T : Subring (GoldieQuotient R)}
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) {t q : GoldieQuotient R}
    (ht : t ∈ T) (hle : conductorRightIdeal R t ≤ conductorRightIdeal R q) : q ∈ T := by
  obtain ⟨a, b, rfl⟩ := prime_exists_eq_mul_add_of_conductorRightIdeal_le hsp hG hHer hle
  exact T.add_mem (T.mul_mem (hRT ⟨a, rfl⟩) ht) (hRT ⟨b, rfl⟩)
/-- **Dual basis for essential projective right ideals** in `GoldieQuotient R`. -/
theorem prime_exists_dualBasis_conductorRightIdeal (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (J : Submodule Rᵐᵒᵖ R) [Module.Projective Rᵐᵒᵖ J]
    (hJ : TauCeti.IsEssential J) : ∃ (s : Finset J) (q : J → GoldieQuotient R),
      (∀ i : J, J ≤ conductorRightIdeal R (q i)) ∧
      (∑ i ∈ s, numeratorRingHom (i : R) * q i) = 1 := by
  obtain ⟨b₀, hbJ, hb0⟩ := (hsp.isEssential_right_iff_exists_mem_nonZeroDivisors hG).mp hJ
  obtain ⟨s, fi, h1⟩ := exists_dualBasis_regular ⟨b₀, hb0⟩ hbJ
  exact ⟨s, fun i ↦ dualQuotientElemRegular (fi i) ⟨b₀, hb0⟩ hbJ, fun i ↦
    le_conductorRightIdeal_dualQuotientElemRegular (hsp.satisfiesRightOre_nonZeroDivisors hG)
      (fi i) ⟨b₀, hb0⟩ hbJ, h1⟩
/-- Every conductor right ideal $I_R(t)$ ($t \in T$) extends to $I_R(t) T = T$. -/
theorem prime_mapSubringRightIdeal_conductorRightIdeal (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {t : GoldieQuotient R} (ht : t ∈ T) :
    mapSubringRightIdeal T hRT (conductorRightIdeal R t) = ⊤ := by
  have : Module.Projective Rᵐᵒᵖ (conductorRightIdeal R t) := isRightHereditaryRing_iff.mp hHer _
  obtain ⟨s, q, hq_le, hsum⟩ := prime_exists_dualBasis_conductorRightIdeal hsp hG
    (conductorRightIdeal R t) (isEssential_conductorRightIdeal hsp hG t)
  have hqT (i) : q i ∈ T :=
    prime_mem_subring_of_conductorRightIdeal_le hsp hG hHer hRT ht (hq_le i)
  refine eq_top_of_one_mem ?_
  rw [← (Subtype.ext (by simpa using hsum) :
    (∑ i ∈ s, subringInclusion T hRT (i : R) * ⟨q i, hqT i⟩) = 1)]
  exact Submodule.sum_mem _ fun i _ ↦ (mapSubringRightIdeal T hRT _).smul_mem
    (MulOpposite.op ⟨q i, hqT i⟩) (subringInclusion_mem_mapSubringRightIdeal T hRT i.2)
/-- Dual-basis decomposition in an intermediate subring $T \le Q(R)$. -/
theorem prime_exists_dualBasis_sum_of_mem_subring (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) (t : T) :
    ∃ (s : Finset (conductorRightIdeal R t.1)) (c : conductorRightIdeal R t.1 → R)
      (q : conductorRightIdeal R t.1 → T),
      (∀ i, subringInclusion T hRT (c i) = t * subringInclusion T hRT (i : R)) ∧
      t = ∑ i ∈ s, subringInclusion T hRT (c i) * q i := by
  have : Module.Projective Rᵐᵒᵖ (conductorRightIdeal R t.1) := isRightHereditaryRing_iff.mp hHer _
  obtain ⟨s, q, hq_le, hsum⟩ := prime_exists_dualBasis_conductorRightIdeal hsp hG
    (conductorRightIdeal R t.1) (isEssential_conductorRightIdeal hsp hG t.1)
  have hqT (i) : q i ∈ T :=
    prime_mem_subring_of_conductorRightIdeal_le hsp hG hHer hRT t.2 (hq_le i)
  choose c hc using fun i : conductorRightIdeal R t.1 ↦
    GoldieQuotient.mem_ringSubmodule_iff.mp (mem_conductorRightIdeal_iff.mp i.2)
  refine ⟨s, c, fun i ↦ ⟨q i, hqT i⟩, fun i ↦ Subtype.ext (hc i), Subtype.ext <| calc
    t.1 = t.1 * (∑ i ∈ s, numeratorRingHom (i : R) * q i) := by rw [hsum, mul_one]
    _ = ∑ i ∈ s, numeratorRingHom (c i) * q i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← hc i]
    _ = (∑ i ∈ s, subringInclusion T hRT (c i) * ⟨q i, hqT i⟩ : T).1 := by simp⟩
/-- Every right ideal $J \le T_T$ is generated by its contraction: $(J \cap R) T = J$. -/
theorem prime_mapSubringRightIdeal_comapSubringRightIdeal (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (J : Submodule Tᵐᵒᵖ T) : mapSubringRightIdeal T hRT (comapSubringRightIdeal T hRT J) = J := by
  refine le_antisymm ((mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal T hRT).mpr le_rfl)
    fun t htJ ↦ ?_
  obtain ⟨s, c, q, hc, ht_eq⟩ := prime_exists_dualBasis_sum_of_mem_subring hsp hG hHer T hRT t
  rw [ht_eq]; exact Submodule.sum_mem _ fun i _ ↦
    (mapSubringRightIdeal T hRT (comapSubringRightIdeal T hRT J)).smul_mem
      (MulOpposite.op (q i)) (subringInclusion_mem_mapSubringRightIdeal T hRT <| by
        rw [mem_comapSubringRightIdeal_iff, hc i]
        exact J.smul_mem (MulOpposite.op (subringInclusion T hRT (i : R))) htJ)
private lemma isEssential_comapSubringRightIdeal_of_isEssential (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {L : Submodule Tᵐᵒᵖ T} (hL : TauCeti.IsEssential L) :
    TauCeti.IsEssential (comapSubringRightIdeal T hRT L) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]; intro r hr0
  obtain ⟨t, htL, htr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hL)
    (subringInclusion T hRT r) ((subringInclusion_eq_zero_iff T hRT).not.mpr hr0)
  obtain ⟨s, a, hts⟩ :=
    (hsp.isRightOreLocalization_goldieQuotient hG).exists_common_right_denom ![t.unop.1]
  have hts0 : t.unop.1 * numeratorRingHom (s : R) = numeratorRingHom (a 0) := by simpa using hts 0
  have hmul : subringInclusion T hRT (r * a 0) =
      MulOpposite.op (subringInclusion T hRT (s : R)) • (t • subringInclusion T hRT r) :=
    Subtype.ext <| by simp [← hts0, mul_assoc]
  refine ⟨MulOpposite.op (a 0), by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mem_comapSubringRightIdeal_iff, hmul]
    exact L.smul_mem _ htL, fun h0 ↦ htr0 ?_⟩
  have hιra : subringInclusion T hRT (r * a 0) = 0 := by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h0; rw [h0, map_zero]
  rw [hmul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hιra
  exact Subtype.ext <| (numeratorUnit s).isUnit.mul_right_cancel
    ((congr_arg Subtype.val hιra).trans (zero_mul _).symm)
/-- Intermediate subrings $T \le Q(R)$ containing $\iota(R)$ are right Noetherian. -/
theorem prime_isRightNoetherianRing_of_range_subset (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) (hNoeth : IsRightNoetherianRing R)
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) : IsRightNoetherianRing T := by
  have : IsNoetherian Rᵐᵒᵖ R := isRightNoetherianRing_iff.mp hNoeth
  rw [isRightNoetherianRing_iff, isNoetherian_iff]
  exact (OrderEmbedding.ofMapLEIff (comapSubringRightIdeal T hRT) fun {J₁ J₂} ↦ ⟨fun h ↦ by
      rw [← prime_mapSubringRightIdeal_comapSubringRightIdeal hsp hG hHer T hRT J₁,
        ← prime_mapSubringRightIdeal_comapSubringRightIdeal hsp hG hHer T hRT J₂]
      exact mapSubringRightIdeal_mono T hRT h,
    comapSubringRightIdeal_mono T hRT⟩).dual.wellFounded wellFounded_lt
/-- Intermediate subrings $T \le Q(R)$ containing $\iota(R)$ are right hereditary. -/
theorem prime_isRightHereditaryRing_of_range_subset (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) : IsRightHereditaryRing T := by
  rw [isRightHereditaryRing_iff]; intro J
  obtain ⟨K, hJK, hEss⟩ := Submodule.exists_inf_eq_bot_and_isEssential_sup J
  let L : Submodule Tᵐᵒᵖ T := J ⊔ K; let I : Submodule Rᵐᵒᵖ R := comapSubringRightIdeal T hRT L
  have : Module.Projective Rᵐᵒᵖ I := isRightHereditaryRing_iff.mp hHer I
  obtain ⟨s, q, hq_le, hsum⟩ := prime_exists_dualBasis_conductorRightIdeal hsp hG I
    (isEssential_comapSubringRightIdeal_of_isEssential hsp hG T hRT hEss)
  have hqL (i : I) (t : T) (htL : t ∈ L) : q i * t.1 ∈ T :=
    mul_mem_subring_of_mem_mapSubringRightIdeal_of_le_conductorRightIdeal hRT (hq_le i)
      ((prime_mapSubringRightIdeal_comapSubringRightIdeal hsp hG hHer T hRT L).symm ▸ htL)
  let g₀ : I → (L →ₗ[Tᵐᵒᵖ] T) := fun i ↦
    ⟨⟨fun t ↦ ⟨q i * t.1.1, hqL i t.1 t.2⟩, fun _ _ ↦ Subtype.ext (mul_add _ _ _)⟩, fun c x ↦ by
      induction c using MulOpposite.rec' with | h c =>
      exact Subtype.ext (mul_assoc (q i) x.1.1 c.1).symm⟩
  let φ : L →ₗ[Tᵐᵒᵖ] (L →₀ Tᵐᵒᵖ) := ∑ i ∈ s, (Finsupp.lsingle
    (⟨subringInclusion T hRT (i : R), i.2⟩ : L)).comp
      ((MulOpposite.opLinearEquiv Tᵐᵒᵖ).toLinearMap.comp (g₀ i))
  have hL_proj : Module.Projective Tᵐᵒᵖ L :=
    Module.Projective.of_split φ (Finsupp.linearCombination Tᵐᵒᵖ id) (LinearMap.ext fun t ↦ by
      have hmap : (Finsupp.linearCombination Tᵐᵒᵖ id) (φ t) = ∑ i ∈ s,
          (MulOpposite.opLinearEquiv Tᵐᵒᵖ (g₀ i t)) •
            (⟨subringInclusion T hRT (i : R), i.2⟩ : L) := by simp [φ, map_sum]
      rw [LinearMap.comp_apply, LinearMap.id_apply, hmap]; apply Subtype.ext; apply Subtype.ext
      calc ((∑ i ∈ s, (MulOpposite.opLinearEquiv Tᵐᵒᵖ (g₀ i t)) •
              (⟨subringInclusion T hRT (i : R), i.2⟩ : L) : L).1 : GoldieQuotient R)
          = ∑ i ∈ s, numeratorRingHom (i : R) * (q i * t.1.1) := by
            push_cast; exact Finset.sum_congr rfl fun _ _ ↦ rfl
        _ = (∑ i ∈ s, numeratorRingHom (i : R) * q i) * t.1.1 := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
        _ = t.1.1 := by rw [hsum, one_mul])
  let eJK : (J × K) ≃ₗ[Tᵐᵒᵖ] L := LinearEquiv.ofBijective
    ((J.subtype.coprod K.subtype).codRestrict L fun p ↦ Submodule.add_mem_sup p.1.2 p.2.2)
    ⟨fun p q hpq ↦ by
      have h1 : p.1.1 - q.1.1 = q.2.1 - p.2.1 :=
        sub_eq_sub_iff_add_eq_add.mpr ((congr_arg Subtype.val hpq).trans (add_comm _ _))
      have hm : p.1.1 - q.1.1 ∈ J ⊓ K := ⟨J.sub_mem p.1.2 q.1.2, h1 ▸ K.sub_mem q.2.2 p.2.2⟩
      rw [hJK, Submodule.mem_bot] at hm; exact Prod.ext (Subtype.ext (sub_eq_zero.mp hm))
        (Subtype.ext (sub_eq_zero.mp (h1.symm.trans hm)).symm),
    fun z ↦ let ⟨x, hxJ, y, hyK, hxy⟩ := Submodule.mem_sup.mp z.2
      ⟨(⟨x, hxJ⟩, ⟨y, hyK⟩), Subtype.ext hxy⟩⟩
  have : Module.Projective Tᵐᵒᵖ (J × K) := Module.Projective.of_equiv eJK.symm
  exact Module.Projective.of_split (LinearMap.inl Tᵐᵒᵖ J K) (LinearMap.fst Tᵐᵒᵖ J K) rfl
/-- Over a prime left Goldie ring $R$, every intermediate subring $\iota(R) \subseteq T \subseteq
Q(R)$ has `GoldieQuotient R` as a left Ore localization at $T^0$. -/
theorem isLeftOreLocalization_subring (hp : IsPrimeRing R) (hG : IsLeftGoldieRing R)
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    OreLocalization.IsLeftOreLocalization T⁰ T.subtype := by
  have ⟨_, _⟩ := hp.isSimpleRing_and_isArtinianRing_goldieQuotient hG
  refine ⟨Subtype.val_injective, fun s ↦ isUnit_of_mem_nonZeroDivisorsRight_of_isArtinianRing <|
    (mem_nonZeroDivisorsRight_iff _).mpr <| OreLocalization.ind fun a u hq ↦ ?_,
    OreLocalization.ind fun r s ↦ ?_⟩
  · have ha0 : numeratorRingHom a * (s : T).1 = 0 := by
      rw [← GoldieQuotient.numeratorRingHom_mul_oreDiv a u, mul_assoc]
      exact (congr_arg (numeratorRingHom (u : R) * ·) hq).trans (mul_zero _)
    rw [(subringInclusion_eq_zero_iff T hRT).mp
      ((mem_nonZeroDivisors_iff.mp s.2).2 _ (Subtype.ext ha0))]; simp
  · have hu : IsUnit ((subringInclusion T hRT (s : R)).1 : GoldieQuotient R) :=
      ⟨numeratorUnit s, rfl⟩
    exact ⟨subringInclusion T hRT r, ⟨subringInclusion T hRT (s : R), mem_nonZeroDivisors_iff.mpr
      ⟨fun _ hx ↦ Subtype.ext (hu.mul_right_eq_zero.mp (congr_arg Subtype.val hx)),
       fun _ hx ↦ Subtype.ext (hu.mul_left_eq_zero.mp (congr_arg Subtype.val hx))⟩⟩,
      GoldieQuotient.numeratorRingHom_mul_oreDiv r s⟩
/-- Canonical `OreLocalization.OreSet` structure on $T^0$ for an intermediate subring $T$. -/
@[instance_reducible] noncomputable def oreSetSubringPrimeGoldieQuotient (hp : IsPrimeRing R)
    (hG : IsLeftGoldieRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) : OreLocalization.OreSet T⁰ :=
  have ⟨_, _⟩ := hp.isSimpleRing_and_isArtinianRing_goldieQuotient hG
  have hPG := isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization
    (isLeftOreLocalization_subring hp hG T hRT)
  hPG.1.toIsSemiprimeRing.oreSetLeftGoldie hPG.2
/-- Canonical ring isomorphism $Q(T) \simeq+* Q(R)$ for an intermediate subring $T \le Q(R)$. -/
noncomputable def primeGoldieQuotientSubringEquiv (hp : IsPrimeRing R) (hG : IsLeftGoldieRing R)
    (T : Subring (GoldieQuotient R)) (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] : GoldieQuotient T ≃+* GoldieQuotient R :=
  (isLeftOreLocalization_subring hp hG T hRT).ringEquiv
private lemma isLeftOreLocalizationMulOpposite
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) :
    OreLocalization.IsLeftOreLocalization (Rᵐᵒᵖ)⁰ (numeratorRingHom (R := R) (S := R⁰)).op :=
  ⟨MulOpposite.op_injective.comp
      (GoldieQuotient.numeratorRingHom_injective.comp MulOpposite.unop_injective),
    fun s ↦ (GoldieQuotient.isLeftOreLocalization_numeratorRingHom.isUnit
      ⟨s.1.unop, mem_nonZeroDivisors_mulOpposite_iff.mp s.2⟩).op,
    fun q ↦ let ⟨a, s, has⟩ := (hsp.isRightOreLocalization_goldieQuotient hG).exists_mul_eq q.unop
      ⟨MulOpposite.op a, ⟨MulOpposite.op (s : R),
        mem_nonZeroDivisors_mulOpposite_iff.mpr s.2⟩, MulOpposite.unop_injective has⟩⟩
/-- **Goodearl (1974), Prop. 2**: every intermediate subring $\iota(R) \subseteq T \subseteq Q(R)$
over a two-sided HNP ring $R$ is again a two-sided HNP ring (`IsTwoSidedHNPRing T`). -/
theorem IsTwoSidedHNPRing.of_range_subset (h : IsTwoSidedHNPRing R)
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) : IsTwoSidedHNPRing T := by
  have hsp := h.isPrimeRing.toIsSemiprimeRing; have hop := h.mulOpposite
  have ⟨_, _⟩ := h.isPrimeRing.isSimpleRing_and_isArtinianRing_goldieQuotient h.isLeftGoldieRing
  let instOreOp : OreLocalization.OreSet (Rᵐᵒᵖ)⁰ :=
    hop.isPrimeRing.toIsSemiprimeRing.oreSetLeftGoldie hop.isLeftGoldieRing
  let hOp := isLeftOreLocalizationMulOpposite hsp h.isRightGoldieRing
  let eQ := hOp.ringEquiv
  let Top : Subring (@GoldieQuotient Rᵐᵒᵖ _ instOreOp) :=
    { carrier := {x | (eQ x).unop ∈ T}, one_mem' := by simp [map_one, T.one_mem]
      zero_mem' := by simp [map_zero, T.zero_mem]
      neg_mem' := fun hx ↦ by simpa [map_neg] using T.neg_mem hx
      add_mem' := fun hx hy ↦ by simpa [map_add] using T.add_mem hx hy
      mul_mem' := fun hx hy ↦ by simpa [map_mul] using T.mul_mem hy hx }
  have hRTop : Set.range (@numeratorRingHom Rᵐᵒᵖ _ (Rᵐᵒᵖ)⁰ instOreOp) ⊆ Top := by
    rintro _ ⟨x, rfl⟩
    change (eQ (@numeratorRingHom Rᵐᵒᵖ _ (Rᵐᵒᵖ)⁰ instOreOp x)).unop ∈ T
    rw [OreLocalization.IsLeftOreLocalization.ringEquiv_numeratorRingHom hOp]
    exact hRT ⟨x.unop, rfl⟩
  let eTop : Top ≃+* Tᵐᵒᵖ := ⟨⟨fun x ↦ MulOpposite.op ⟨(eQ x.1).unop, x.2⟩,
      fun y ↦ ⟨eQ.symm (MulOpposite.op y.unop.1), by
        change (eQ (eQ.symm (MulOpposite.op y.unop.1))).unop ∈ T; simp⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ MulOpposite.unop_injective (Subtype.ext (by simp))⟩,
      fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext (by simp [map_mul])),
      fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext (by simp [map_add]))⟩
  have : IsNoetherianRing (Tᵐᵒᵖᵐᵒᵖ) := isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mp <|
      eTop.isRightNoetherianRing <| @prime_isRightNoetherianRing_of_range_subset Rᵐᵒᵖ _ instOreOp
        hop.isPrimeRing.toIsSemiprimeRing hop.isRightGoldieRing hop.isRightHereditaryRing
        hop.isRightNoetherianRing Top hRTop
  exact ⟨prime_isRightHereditaryRing_of_range_subset hsp h.isRightGoldieRing
      h.isRightHereditaryRing T hRT,
    eTop.isRightHereditaryRing <| @prime_isRightHereditaryRing_of_range_subset Rᵐᵒᵖ _ instOreOp
      hop.isPrimeRing.toIsSemiprimeRing hop.isRightGoldieRing hop.isRightHereditaryRing Top hRTop,
    isNoetherianRing_of_ringEquiv (Tᵐᵒᵖᵐᵒᵖ) (mulOppositeInvolution T),
    prime_isRightNoetherianRing_of_range_subset hsp h.isRightGoldieRing h.isRightHereditaryRing
      h.isRightNoetherianRing T hRT,
    (isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization
      (isLeftOreLocalization_subring h.isPrimeRing h.isLeftGoldieRing T hRT)).1⟩
end IntermediateSubringsPrime

/-! ### 5. Goodearl (1974), Theorem 3: Order-Reversing Galois Correspondence -/

section EssentialGabrielCorrespondence
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]
/-- Over a semiprime right Goldie ring $R$, $T \le R_{\mathcal{C}(T)}^{\mathrm{ess}}$. -/
theorem le_essentialGabrielOverring_subringSimpleClasses (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (T : Subring (GoldieQuotient R)) :
    T ≤ essentialGabrielOverring R (subringSimpleClasses T) :=
  fun t ht ↦ ⟨isEssential_conductorRightIdeal hsp hG t,
    Set.disjoint_left.mpr fun _ hc hcT ↦ hcT t ht hc⟩
/-- Over a non-Artinian two-sided HNP ring $R$, every maximal right ideal $\mathfrak{m}$ arises
as $I_R(q)$ for some $q \in Q(R) \setminus \iota(R)$. -/
theorem prime_exists_notMem_ring_conductorRightIdeal_eq (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) (m : MaximalRightIdeal R) : ∃ q : GoldieQuotient R,
      q ∉ GoldieQuotient.ringSubmodule R ∧ conductorRightIdeal R q = m.1 := by
  have hore :=
    h.isPrimeRing.toIsSemiprimeRing.satisfiesRightOre_nonZeroDivisors h.isRightGoldieRing
  obtain ⟨b₀, hbm, hb0⟩ :=
    (h.isPrimeRing.toIsSemiprimeRing.isEssential_right_iff_exists_mem_nonZeroDivisors
      h.isRightGoldieRing).mp (h.isEssential_maximalRightIdeal hns m)
  let b : R⁰ := ⟨b₀, hb0⟩
  have : Module.Projective Rᵐᵒᵖ m.1 := isRightHereditaryRing_iff.mp h.isRightHereditaryRing m.1
  rcases Classical.not_forall.mp (fun hall : ∀ f : m.1 →ₗ[Rᵐᵒᵖ] R,
      (1 : R) ∈ conductorRightIdeal R (dualQuotientElemRegular f b hbm) ↦
    (isSimpleModule_iff_isCoatom.mp m.2).1 <| eq_top_of_one_mem <|
      mem_of_forall_mem_conductorRightIdeal_dualQuotientElemRegular b hbm hall) with ⟨f, hf⟩
  refine ⟨dualQuotientElemRegular f b hbm,
    fun hqR ↦ hf (by rwa [mem_conductorRightIdeal_iff, map_one, mul_one]),
    ((isSimpleModule_iff_isCoatom.mp m.2).le_iff.mp
      (le_conductorRightIdeal_dualQuotientElemRegular hore f b hbm)).resolve_left
        fun htop ↦ hf (htop ▸ Submodule.mem_top)⟩
/-- $\mathcal{C}(R_X^{\mathrm{ess}}) = X$ over a non-Artinian two-sided HNP ring $R$. -/
theorem subringSimpleClasses_essentialGabrielOverring (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) (X : Set (SimpleRightModuleClass R)) :
    subringSimpleClasses (essentialGabrielOverring R X) = X := by
  refine Set.Subset.antisymm (fun c hc ↦ Classical.byContradiction fun hcX ↦ ?_)
    (fun _ hcX _ ht hmem ↦ Set.disjoint_left.mp ht.2 hmem hcX)
  obtain ⟨m, rfl⟩ := Quotient.exists_rep c
  obtain ⟨q, _, hq_cond⟩ := prime_exists_notMem_ring_conductorRightIdeal_eq h hns m
  have hq_mem : q ∈ essentialGabrielOverring R X := by
    rwa [mem_essentialGabrielOverring_iff, hq_cond,
      maximalRightIdeal_mem_essentialGabrielFilter_iff m (h.isEssential_maximalRightIdeal hns m)]
  exact hc q hq_mem (hq_cond.symm ▸ mk_mem_simpleSubquotientClasses_quotient m)
/-- If $\iota(R) \subseteq T$ and $[R / \mathfrak{m}] \in \mathcal{C}_R(R / I_R(t))$ for
$t \in T$, some $t' \in T$ has $I_R(t') = \mathfrak{m}$. -/
theorem prime_exists_mem_subring_conductorRightIdeal_eq_of_mem_simpleSubquotientClasses
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R)
    {T : Subring (GoldieQuotient R)}
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {t : GoldieQuotient R} (ht : t ∈ T) (m : MaximalRightIdeal R)
    (hmem : SimpleRightModuleClass.mk m ∈
      simpleSubquotientClasses R (R ⧸ conductorRightIdeal R t)) :
    ∃ t' ∈ T, conductorRightIdeal R t' = m.1 := by
  rcases mem_simpleSubquotientClasses_iff.mp hmem with ⟨A₁, _, m', _, hm_eq, ⟨e₀⟩⟩
  obtain ⟨e₁⟩ := (SimpleRightModuleClass.mk_eq_mk_iff m' m).mp hm_eq
  let e : subquotient A₁ _ ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1) := e₀.trans e₁
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Submodule.Quotient.mk 1))
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective (conductorRightIdeal R t) y.1
  let A : Submodule Rᵐᵒᵖ R := A₁.comap (conductorRightIdeal R t).mkQ
  have hIA : conductorRightIdeal R t ≤ A := fun _ hr ↦ by
    simp [A, (Submodule.Quotient.mk_eq_zero _).mpr hr]
  have hbm_iff (r : R) : b * r ∈ A ↔ r ∈ m.1 := by
    have hsmul : Submodule.Quotient.mk (MulOpposite.op r • y) =
        e.symm (Submodule.Quotient.mk r) := (Submodule.Quotient.mk_smul _ _ _).trans <|
      hy ▸ (e.symm.map_smul _ _).symm.trans <| congr_arg e.symm <|
        (Submodule.Quotient.mk_smul _ _ _).symm.trans (congr_arg _ (one_mul r))
    rw [← Submodule.Quotient.mk_eq_zero m.1, ← e.symm.map_eq_zero_iff, ← hsmul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp [Submodule.mem_comap, ← hb, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop]
  have hb_notMem : b ∉ A := fun hbA ↦ (isSimpleModule_iff_isCoatom.mp m.2).1
    (eq_top_of_one_mem ((hbm_iff 1).mp (by simpa using hbA)))
  have : Module.Projective Rᵐᵒᵖ A := isRightHereditaryRing_iff.mp hHer A
  obtain ⟨a₀, ha₀I, ha₀0⟩ := (hsp.isEssential_right_iff_exists_mem_nonZeroDivisors hG).mp
    (isEssential_conductorRightIdeal hsp hG t)
  let b₀ : R⁰ := ⟨a₀, ha₀0⟩
  rcases Classical.not_forall.mp (fun hall : ∀ f : A →ₗ[Rᵐᵒᵖ] R,
      b ∈ conductorRightIdeal R (dualQuotientElemRegular f b₀ (hIA ha₀I)) ↦ hb_notMem
    (mem_of_forall_mem_conductorRightIdeal_dualQuotientElemRegular b₀ (hIA ha₀I) hall)) with
    ⟨f, hf⟩
  let q := dualQuotientElemRegular f b₀ (hIA ha₀I)
  have hAq := le_conductorRightIdeal_dualQuotientElemRegular
    (hsp.satisfiesRightOre_nonZeroDivisors hG) f b₀ (hIA ha₀I)
  refine ⟨q * numeratorRingHom b,
    T.mul_mem (prime_mem_subring_of_conductorRightIdeal_le hsp hG hHer hRT ht (hIA.trans hAq))
      (hRT ⟨b, rfl⟩),
    ((isSimpleModule_iff_isCoatom.mp m.2).le_iff.mp fun r hr ↦ ?_).resolve_left fun htop ↦ hf ?_⟩
  · simpa [mem_conductorRightIdeal_iff, mul_assoc, ← map_mul] using hAq ((hbm_iff r).mpr hr)
  · simpa [mem_conductorRightIdeal_iff, mul_assoc] using (htop ▸ Submodule.mem_top :
      (1 : R) ∈ conductorRightIdeal R (q * numeratorRingHom b))
/-- If $[R / \mathfrak{m}] \notin \mathcal{C}(T)$, then $\mathfrak{m} T = T$. -/
theorem prime_mapSubringRightIdeal_maximalRightIdeal_eq_top_of_notMem (hsp : IsSemiprimeRing R)
    (hG : IsRightGoldieRing R) (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) (m : MaximalRightIdeal R)
    (hnot : SimpleRightModuleClass.mk m ∉ subringSimpleClasses T) :
    mapSubringRightIdeal T hRT m.1 = ⊤ := by
  simp only [mem_subringSimpleClasses_iff, not_forall, Classical.not_not] at hnot
  rcases hnot with ⟨_, ht, hmem⟩
  obtain ⟨_, ht'T, hcond⟩ :=
    prime_exists_mem_subring_conductorRightIdeal_eq_of_mem_simpleSubquotientClasses
      hsp hG hHer hRT ht m hmem
  exact hcond ▸ prime_mapSubringRightIdeal_conductorRightIdeal hsp hG hHer T hRT ht'T
omit [OreLocalization.OreSet R⁰] in
/-- Every proper essential right ideal $A \subsetneq R$ over a two-sided HNP ring admits
$b \notin A$ with `(A :_r b)` maximal and class in $\mathcal{C}_R(R / A)$. -/
theorem prime_exists_notMem_residualRightIdeal_maximal (h : IsTwoSidedHNPRing R)
    {A : Submodule Rᵐᵒᵖ R} (hA_ess : TauCeti.IsEssential A) (hA_top : A ≠ ⊤) :
    ∃ (b : R) (_ : b ∉ A) (m : MaximalRightIdeal R), residualRightIdeal A b = m.1 ∧
      SimpleRightModuleClass.mk m ∈ simpleSubquotientClasses R (R ⧸ A) := by
  have := h.isArtinian_quotient_of_isEssential hA_ess
  have : Nontrivial (R ⧸ A) := Submodule.Quotient.nontrivial_iff.mpr hA_top
  obtain ⟨N₀, hN₀_ne, hN₀_min⟩ :=
    wellFounded_lt.has_min {N : Submodule Rᵐᵒᵖ (R ⧸ A) | N ≠ ⊥} ⟨⊤, top_ne_bot⟩
  have : Nontrivial N₀ := Submodule.nontrivial_iff_ne_bot.mpr hN₀_ne
  have : IsSimpleOrder (Submodule Rᵐᵒᵖ N₀) := IsSimpleOrder.mk fun K ↦
    (em (K = ⊥)).imp id fun hK ↦ eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨k, hkK, hkne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      have hmap_ne : K.map N₀.subtype ≠ ⊥ := fun hbot ↦ hkne <| Subtype.ext <| by
        simpa using (hbot ▸ Submodule.mem_map_of_mem hkK : (k : R ⧸ A) ∈ (⊥ : Submodule Rᵐᵒᵖ _))
      obtain ⟨y, hyK, hyx⟩ := Submodule.mem_map.mp (show (x : R ⧸ A) ∈ K.map N₀.subtype by
        rw [eq_of_le_of_not_lt (Submodule.map_subtype_le N₀ K) (hN₀_min _ hmap_ne)]; exact x.2)
      exact (Subtype.ext hyx : y = x) ▸ hyK
  have : IsSimpleModule Rᵐᵒᵖ N₀ := IsSimpleModule.mk
  obtain ⟨y₀, hy₀N, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN₀_ne
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective A y₀
  let φ : R →ₗ[Rᵐᵒᵖ] R ⧸ A := A.mkQ.comp (LinearMap.mulLeft Rᵐᵒᵖ b)
  have hrange_ne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ hy₀_ne <| by
    simpa [φ] using (hbot ▸ ⟨1, rfl⟩ : φ 1 ∈ (⊥ : Submodule Rᵐᵒᵖ (R ⧸ A)))
  have hrange_le : LinearMap.range φ ≤ N₀ := fun _ ⟨r, hr⟩ ↦ hr ▸ by
    simpa [φ, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul] using
      N₀.smul_mem (MulOpposite.op r) hy₀N
  let e₁ : (R ⧸ residualRightIdeal A b) ≃ₗ[Rᵐᵒᵖ] N₀ :=
    (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_mulLeft A b)).symm.trans (φ.quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (eq_of_le_of_not_lt hrange_le (hN₀_min _ hrange_ne))))
  let m : MaximalRightIdeal R := ⟨residualRightIdeal A b, IsSimpleModule.congr e₁⟩
  exact ⟨b, fun hb ↦ hy₀_ne ((Submodule.Quotient.mk_eq_zero A).mpr hb), m, rfl,
    mem_simpleSubquotientClasses_iff.mpr
      ⟨⊥, N₀, m, bot_le, rfl, ⟨(subquotientBotLeftEquiv N₀).trans e₁.symm⟩⟩⟩
/-- Every $I \in \mathcal{F}_{\mathcal{C}(T)}^{\mathrm{ess}}$ extends to $I T = T$. -/
theorem mapSubringRightIdeal_eq_top_of_mem_essentialGabrielFilter (h : IsTwoSidedHNPRing R)
    (T : Subring (GoldieQuotient R)) (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {I : Submodule Rᵐᵒᵖ R} (hI : I ∈ essentialGabrielFilter R (subringSimpleClasses T)) :
    mapSubringRightIdeal T hRT I = ⊤ := by
  have : IsNoetherian Rᵐᵒᵖ R := isRightNoetherianRing_iff.mp h.isRightNoetherianRing; by_contra hne
  obtain ⟨A, ⟨hIA, hAT_ne⟩, hA_max⟩ := wellFounded_gt.has_min
    {J : Submodule Rᵐᵒᵖ R | I ≤ J ∧ mapSubringRightIdeal T hRT J ≠ ⊤} ⟨I, le_rfl, hne⟩
  obtain ⟨b, hbA, m, hres, hm_mem⟩ := prime_exists_notMem_residualRightIdeal_maximal h
    (hI.1.mono hIA) (fun htop ↦ hAT_ne (htop ▸ mapSubringRightIdeal_top T hRT))
  have hb_map := subringInclusion_mem_mapSubringRightIdeal_of_residual_eq_top T hRT A b
    (hres.symm ▸ prime_mapSubringRightIdeal_maximalRightIdeal_eq_top_of_notMem
      h.isPrimeRing.toIsSemiprimeRing h.isRightGoldieRing h.isRightHereditaryRing T hRT m
      (Set.disjoint_left.mp hI.2 (simpleSubquotientClasses_le_of_surjective (Submodule.factor hIA)
        (Submodule.factor_surjective hIA) hm_mem)))
  have hBT : mapSubringRightIdeal T hRT (A ⊔ Submodule.span Rᵐᵒᵖ {b}) =
      mapSubringRightIdeal T hRT A := le_antisymm (by
    rw [mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal, sup_le_iff,
      ← mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal, Submodule.span_singleton_le_iff_mem]
    exact ⟨le_rfl, hb_map⟩) (mapSubringRightIdeal_mono T hRT le_sup_left)
  exact hA_max (A ⊔ Submodule.span Rᵐᵒᵖ {b}) ⟨hIA.trans le_sup_left, hBT ▸ hAT_ne⟩
    (lt_of_le_of_ne le_sup_left fun heq ↦
      hbA (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))
/-- **Goodearl (1974), Theorem 3 (overring recovery)**: $R_{\mathcal{C}(T)}^{\mathrm{ess}} = T$. -/
theorem essentialGabrielOverring_subringSimpleClasses (h : IsTwoSidedHNPRing R)
    (T : Subring (GoldieQuotient R)) (hRT : Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    essentialGabrielOverring R (subringSimpleClasses T) = T :=
  le_antisymm (fun _ hs ↦ mem_subring_of_mapSubringRightIdeal_conductorRightIdeal_eq_top hRT
      (mapSubringRightIdeal_eq_top_of_mem_essentialGabrielFilter h T hRT hs))
    (le_essentialGabrielOverring_subringSimpleClasses h.isPrimeRing.toIsSemiprimeRing
      h.isRightGoldieRing T)
/-- **Goodearl (1974), Theorem 3**: order-reversing isomorphism between
`(Set (SimpleRightModuleClass R))ᵒᵈ` and intermediate subrings $\iota(R) \subseteq T \le Q(R)$
for a non-Artinian two-sided HNP ring $R$. -/
noncomputable def primeGabrielOverringOrderIso (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) : (Set (SimpleRightModuleClass R))ᵒᵈ ≃o
      {T : Subring (GoldieQuotient R) //
        Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T} where
  toFun X := ⟨essentialGabrielOverring R (OrderDual.ofDual X),
    range_numeratorRingHom_subset_essentialGabrielOverring (OrderDual.ofDual X)⟩
  invFun T := OrderDual.toDual (subringSimpleClasses T.1)
  left_inv X := congr_arg OrderDual.toDual
    (subringSimpleClasses_essentialGabrielOverring h hns (OrderDual.ofDual X))
  right_inv T := Subtype.ext (essentialGabrielOverring_subringSimpleClasses h T.1 T.2)
  map_rel_iff' := @fun X Y ↦ ⟨fun hle ↦ by
      have hsub := subringSimpleClasses_anti hle
      change subringSimpleClasses (essentialGabrielOverring R (OrderDual.ofDual Y)) ⊆
        subringSimpleClasses (essentialGabrielOverring R (OrderDual.ofDual X)) at hsub
      rwa [subringSimpleClasses_essentialGabrielOverring h hns,
        subringSimpleClasses_essentialGabrielOverring h hns] at hsub,
    fun hle ↦ essentialGabrielOverring_anti hle⟩
@[simp, grind =] theorem primeGabrielOverringOrderIso_apply (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) (X : (Set (SimpleRightModuleClass R))ᵒᵈ) :
    primeGabrielOverringOrderIso h hns X = ⟨essentialGabrielOverring R (OrderDual.ofDual X),
      range_numeratorRingHom_subset_essentialGabrielOverring (OrderDual.ofDual X)⟩ := (rfl)
@[simp, grind =] theorem primeGabrielOverringOrderIso_symm_apply (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) (T : {T : Subring (GoldieQuotient R) //
      Set.range (numeratorRingHom (R := R) (S := R⁰)) ⊆ T}) :
    (primeGabrielOverringOrderIso h hns).symm T = OrderDual.toDual (subringSimpleClasses T.1) :=
  (rfl)
end EssentialGabrielCorrespondence

/-! ### 6. Goodearl (1974), Theorem 5: Simple Modules over Essential Gabriel Overrings -/

section SimpleModulesOverEssentialGabrielOverrings
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]
private noncomputable def primeCyclicResidualEquiv {S : Type*} [Ring S] (M : Submodule Sᵐᵒᵖ S)
    [IsSimpleModule Sᵐᵒᵖ (S ⧸ M)] {b : S} (hb : b ∉ M) :
    (S ⧸ residualRightIdeal M b) ≃ₗ[Sᵐᵒᵖ] (S ⧸ M) := by
  let φ := M.mkQ.comp (LinearMap.mulLeft Sᵐᵒᵖ b)
  have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp <|
    (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hb <| by
      simpa [φ, Submodule.Quotient.mk_eq_zero] using
        (hbot ▸ ⟨1, rfl⟩ : φ 1 ∈ (⊥ : Submodule Sᵐᵒᵖ (S ⧸ M)))
  exact (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_mulLeft M b)).symm.trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)
/-- $R_X^{\mathrm{ess}} / \mathfrak{m} R_X^{\mathrm{ess}}$ is simple iff $[R/\mathfrak{m}] \in X$.
-/
theorem isSimpleModule_quotient_mapSubringRightIdeal_essential_iff (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) (X : Set (SimpleRightModuleClass R)) (m : MaximalRightIdeal R) :
    IsSimpleModule (essentialGabrielOverring R X)ᵐᵒᵖ (essentialGabrielOverring R X ⧸
      mapSubringRightIdeal (essentialGabrielOverring R X)
        (range_numeratorRingHom_subset_essentialGabrielOverring X) m.1) ↔
      SimpleRightModuleClass.mk m ∈ X := by
  have hsp := h.isPrimeRing.toIsSemiprimeRing; let T := essentialGabrielOverring R X
  let hRT := range_numeratorRingHom_subset_essentialGabrielOverring (R := R) X
  rw [isSimpleModule_iff_isCoatom]; refine ⟨fun hcoatom ↦ ?_, fun hmX ↦ ?_⟩
  · rw [← subringSimpleClasses_essentialGabrielOverring h hns X]; by_contra hnot
    exact hcoatom.1 (prime_mapSubringRightIdeal_maximalRightIdeal_eq_top_of_notMem hsp
      h.isRightGoldieRing h.isRightHereditaryRing T hRT m hnot)
  · obtain ⟨q, _, hq_cond⟩ := prime_exists_notMem_ring_conductorRightIdeal_eq h hns m
    refine ⟨fun htop ↦ ?_, fun J hlt ↦ ?_⟩
    · have hqT := mem_subring_of_mapSubringRightIdeal_conductorRightIdeal_eq_top hRT
        (hq_cond.symm ▸ htop)
      rw [mem_essentialGabrielOverring_iff, hq_cond,
        maximalRightIdeal_mem_essentialGabrielFilter_iff m
          (h.isEssential_maximalRightIdeal hns m)] at hqT
      exact hqT hmX
    · rcases (isSimpleModule_iff_isCoatom.mp m.2).le_iff.mp
        ((mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal T hRT).mp hlt.le) with htop | heq
      · rw [← prime_mapSubringRightIdeal_comapSubringRightIdeal hsp h.isRightGoldieRing
            h.isRightHereditaryRing T hRT J, htop, mapSubringRightIdeal_top]
      · exact absurd ((prime_mapSubringRightIdeal_comapSubringRightIdeal hsp h.isRightGoldieRing
            h.isRightHereditaryRing T hRT J).symm.trans
          (congr_arg (mapSubringRightIdeal T hRT) heq)) hlt.ne'
/-- When $X$ is nonempty, `essentialGabrielOverring R X` is not an Artinian ring. -/
theorem not_isArtinianRing_essentialGabrielOverring_of_nonempty (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty) :
    ¬ IsArtinianRing (essentialGabrielOverring R X) := by
  intro hArt; obtain ⟨c, hcX⟩ := hX; obtain ⟨m, rfl⟩ := Quotient.exists_rep c
  let T := essentialGabrielOverring R X
  let hRT := range_numeratorRingHom_subset_essentialGabrielOverring (R := R) X
  obtain ⟨b₀, hbm, hb0⟩ :=
    (h.isPrimeRing.toIsSemiprimeRing.isEssential_right_iff_exists_mem_nonZeroDivisors
      h.isRightGoldieRing).mp (h.isEssential_maximalRightIdeal hns m)
  have hb_unit_Q : IsUnit ((subringInclusion T hRT b₀).1 : GoldieQuotient R) :=
    ⟨numeratorUnit ⟨b₀, hb0⟩, rfl⟩
  obtain ⟨u, hu⟩ := @isUnit_of_mem_nonZeroDivisorsRight_of_isArtinianRing T _ hArt _
    fun _ hx ↦ Subtype.ext (hb_unit_Q.mul_left_eq_zero.mp (congr_arg Subtype.val hx))
  have h1_mem : (1 : T) ∈ mapSubringRightIdeal T hRT m.1 :=
    (show MulOpposite.op (↑u⁻¹ : T) • subringInclusion T hRT b₀ = 1 by
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← hu, Units.mul_inv]) ▸
      (mapSubringRightIdeal T hRT m.1).smul_mem _
        (subringInclusion_mem_mapSubringRightIdeal T hRT hbm)
  exact (isSimpleModule_iff_isCoatom.mp
    ((isSimpleModule_quotient_mapSubringRightIdeal_essential_iff h hns X m).mpr hcX)).1
    (eq_top_of_one_mem h1_mem)
/-- When $X \ne \emptyset$, every maximal right ideal $M$ of `essentialGabrielOverring R X`
satisfies $R_X^{\mathrm{ess}} / M \simeq R_X^{\mathrm{ess}} / \mathfrak{m} R_X^{\mathrm{ess}}$
with $[R / \mathfrak{m}] \in X$. -/
theorem exists_mem_simpleRightModuleClass_essential_of_maximalRightIdeal (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (M : MaximalRightIdeal (essentialGabrielOverring R X)) :
    ∃ m : MaximalRightIdeal R, SimpleRightModuleClass.mk m ∈ X ∧
      Nonempty ((essentialGabrielOverring R X ⧸ M.1) ≃ₗ[(essentialGabrielOverring R X)ᵐᵒᵖ]
        (essentialGabrielOverring R X ⧸ mapSubringRightIdeal (essentialGabrielOverring R X)
          (range_numeratorRingHom_subset_essentialGabrielOverring X) m.1)) := by
  have hsp := h.isPrimeRing.toIsSemiprimeRing; let T := essentialGabrielOverring R X
  let hRT := range_numeratorRingHom_subset_essentialGabrielOverring (R := R) X
  have hM_ess := (IsTwoSidedHNPRing.of_range_subset h T hRT).isEssential_maximalRightIdeal
    (not_isArtinianRing_essentialGabrielOverring_of_nonempty h hns hX) M
  obtain ⟨b, hbI, m, hres, _⟩ := prime_exists_notMem_residualRightIdeal_maximal h
    (isEssential_comapSubringRightIdeal_of_isEssential hsp h.isRightGoldieRing T hRT hM_ess)
    fun htop ↦ (isSimpleModule_iff_isCoatom.mp M.2).1 <| by
      rw [← prime_mapSubringRightIdeal_comapSubringRightIdeal hsp h.isRightGoldieRing
        h.isRightHereditaryRing T hRT M.1, htop, mapSubringRightIdeal_top]
  have : IsSimpleModule Tᵐᵒᵖ (T ⧸ M.1) := M.2
  have hb_not : subringInclusion T hRT b ∉ M.1 := fun hbM ↦
    hbI ((mem_comapSubringRightIdeal_iff T hRT).mpr hbM)
  have hcomap : comapSubringRightIdeal T hRT (residualRightIdeal M.1 (subringInclusion T hRT b)) =
      m.1 := by ext; simp [← hres]
  have hker := (prime_mapSubringRightIdeal_comapSubringRightIdeal hsp h.isRightGoldieRing
    h.isRightHereditaryRing T hRT (residualRightIdeal M.1 (subringInclusion T hRT b))).symm.trans
    (congr_arg (mapSubringRightIdeal T hRT) hcomap)
  let e : (T ⧸ mapSubringRightIdeal T hRT m.1) ≃ₗ[Tᵐᵒᵖ] (T ⧸ M.1) :=
    (Submodule.quotEquivOfEq _ _ hker).symm.trans (primeCyclicResidualEquiv M.1 hb_not)
  exact ⟨m, (isSimpleModule_quotient_mapSubringRightIdeal_essential_iff h hns X m).mp
    (IsSimpleModule.congr e), ⟨e.symm⟩⟩
/-- **Goodearl (1974), Theorem 5 (base-change simplicity criterion)**:
$(R / \mathfrak{m}) \otimes_R R_X^{\mathrm{ess}}$ is simple iff $[R / \mathfrak{m}] \in X$. -/
theorem isSimpleModule_rightModuleTensorProduct_essential_iff (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) (X : Set (SimpleRightModuleClass R)) (m : MaximalRightIdeal R) :
    IsSimpleModule (essentialGabrielOverring R X)ᵐᵒᵖ (RightModuleTensorProduct (R ⧸ m.1)
      (subringInclusion (essentialGabrielOverring R X)
        (range_numeratorRingHom_subset_essentialGabrielOverring X))) ↔
      SimpleRightModuleClass.mk m ∈ X := by
  rw [← isSimpleModule_quotient_mapSubringRightIdeal_essential_iff h hns X m]
  exact ⟨fun _ ↦ IsSimpleModule.congr (quotientTensorSubringEquivQuotientMap _ _ m.1).symm,
    fun _ ↦ IsSimpleModule.congr (quotientTensorSubringEquivQuotientMap _ _ m.1)⟩
/-- **Goodearl (1974), Theorem 5**: when $X \ne \emptyset$, every simple right
$R_X^{\mathrm{ess}}$-module $V$ is isomorphic to $(R / \mathfrak{m}) \otimes_R R_X^{\mathrm{ess}}$
for some $[R / \mathfrak{m}] \in X$. -/
theorem exists_mem_simpleRightModuleClass_primeTensorEquiv_of_isSimpleModule
    (h : IsTwoSidedHNPRing R) (hns : ¬ IsArtinianRing R)
    {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (V : Type*) [AddCommGroup V] [Module (essentialGabrielOverring R X)ᵐᵒᵖ V]
    [IsSimpleModule (essentialGabrielOverring R X)ᵐᵒᵖ V] :
    ∃ m : MaximalRightIdeal R, SimpleRightModuleClass.mk m ∈ X ∧
      Nonempty (V ≃ₗ[(essentialGabrielOverring R X)ᵐᵒᵖ] RightModuleTensorProduct (R ⧸ m.1)
        (subringInclusion (essentialGabrielOverring R X)
          (range_numeratorRingHom_subset_essentialGabrielOverring X))) :=
  let ⟨M, ⟨eM⟩⟩ :=
    exists_maximalRightIdeal_linearEquiv_of_isSimpleModule (essentialGabrielOverring R X) V
  let ⟨m, hmX, ⟨em⟩⟩ := exists_mem_simpleRightModuleClass_essential_of_maximalRightIdeal h hns hX M
  ⟨m, hmX, ⟨(eM.trans em).trans (quotientTensorSubringEquivQuotientMap _ _ m.1).symm⟩⟩
/-- For $[R / \mathfrak{m}_1] \in X$,
$(R_X^{\mathrm{ess}} / \mathfrak{m}_1 R_X^{\mathrm{ess}}) \simeq_{R_X^{\mathrm{ess}}}
(R_X^{\mathrm{ess}} / \mathfrak{m}_2 R_X^{\mathrm{ess}}) \iff
[R / \mathfrak{m}_1] = [R / \mathfrak{m}_2]$. -/
theorem nonempty_quotient_mapSubringRightIdeal_essential_linearEquiv_iff (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} {m₁ m₂ : MaximalRightIdeal R}
    (hm₁ : SimpleRightModuleClass.mk m₁ ∈ X) :
    Nonempty ((essentialGabrielOverring R X ⧸ mapSubringRightIdeal (essentialGabrielOverring R X)
        (range_numeratorRingHom_subset_essentialGabrielOverring X) m₁.1)
      ≃ₗ[(essentialGabrielOverring R X)ᵐᵒᵖ]
      (essentialGabrielOverring R X ⧸ mapSubringRightIdeal (essentialGabrielOverring R X)
        (range_numeratorRingHom_subset_essentialGabrielOverring X) m₂.1)) ↔
      SimpleRightModuleClass.mk m₁ = SimpleRightModuleClass.mk m₂ := by
  have hsp := h.isPrimeRing.toIsSemiprimeRing; let T := essentialGabrielOverring R X
  let hRT := range_numeratorRingHom_subset_essentialGabrielOverring (R := R) X
  refine ⟨fun ⟨e⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hsimp₁ := (isSimpleModule_quotient_mapSubringRightIdeal_essential_iff h hns X m₁).mpr hm₁
    obtain ⟨t₀, ht₀⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk 1))
    have ht₀_notMem : t₀ ∉ mapSubringRightIdeal T hRT m₂.1 := fun hmem ↦
      (isSimpleModule_iff_isCoatom.mp hsimp₁).1 <| eq_top_of_one_mem <|
        (Submodule.Quotient.mk_eq_zero _).mp <| e.injective
          ((ht₀.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)).trans e.map_zero.symm)
    have hkerT : mapSubringRightIdeal T hRT m₁.1 =
        residualRightIdeal (mapSubringRightIdeal T hRT m₂.1) t₀ := by
      ext x; rw [mem_residualRightIdeal_iff,
        ← Submodule.Quotient.mk_eq_zero (mapSubringRightIdeal T hRT m₂.1),
        ← Submodule.Quotient.mk_eq_zero (mapSubringRightIdeal T hRT m₁.1), ← e.map_eq_zero_iff]
      have hx : Submodule.Quotient.mk (p := mapSubringRightIdeal T hRT m₁.1) x =
          MulOpposite.op x • Submodule.Quotient.mk 1 := by
        simp [← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop]
      rw [hx, e.map_smul, ← ht₀, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
    have hm₁_eq : m₁.1 = comapSubringRightIdeal T hRT
        (residualRightIdeal (mapSubringRightIdeal T hRT m₂.1) t₀) := by
      have hle := le_comapSubringRightIdeal_mapSubringRightIdeal T hRT m₁.1; rw [hkerT] at hle
      exact (((isSimpleModule_iff_isCoatom.mp m₁.2).le_iff.mp hle).resolve_left fun htop ↦
        (isSimpleModule_iff_isCoatom.mp hsimp₁).1 <| by
          rw [hkerT, ← prime_mapSubringRightIdeal_comapSubringRightIdeal hsp h.isRightGoldieRing
            h.isRightHereditaryRing T hRT (residualRightIdeal _ _), htop,
            mapSubringRightIdeal_top]).symm
    obtain ⟨s, c, q, hc, ht₀_eq⟩ := prime_exists_dualBasis_sum_of_mem_subring hsp
      h.isRightGoldieRing h.isRightHereditaryRing T hRT t₀
    obtain ⟨i₀, _, hci₀_not⟩ :
        ∃ i ∈ s, subringInclusion T hRT (c i) ∉ mapSubringRightIdeal T hRT m₂.1 := by
      by_contra hall; push Not at hall; apply ht₀_notMem; rw [ht₀_eq]
      exact Submodule.sum_mem _ fun i hi ↦
        (mapSubringRightIdeal T hRT m₂.1).smul_mem (MulOpposite.op (q i)) (hall i hi)
    have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m₂.1) := m₂.2; have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m₁.1) := m₁.2
    let eR₁ := primeCyclicResidualEquiv m₂.1
      (fun hm : c i₀ ∈ m₂.1 ↦ hci₀_not (subringInclusion_mem_mapSubringRightIdeal T hRT hm))
    have hkerψ_le : residualRightIdeal m₂.1 (c i₀) ≤ residualRightIdeal m₁.1 (i₀ : R) := by
      intro r hr; rw [mem_residualRightIdeal_iff, hm₁_eq, mem_comapSubringRightIdeal_iff,
        mem_residualRightIdeal_iff]
      have hmul_eq : t₀ * subringInclusion T hRT ((i₀ : R) * r) =
          subringInclusion T hRT (c i₀ * r) := by rw [map_mul, map_mul, ← mul_assoc, ← hc i₀]
      exact hmul_eq.symm ▸ subringInclusion_mem_mapSubringRightIdeal T hRT hr
    have hres_ne_top : residualRightIdeal m₁.1 (i₀ : R) ≠ ⊤ := fun htop ↦ by
      have hi₀_m₁ := (eq_top_iff_mem_of_residualRightIdeal m₁.1 i₀).mp htop
      rw [hm₁_eq, mem_comapSubringRightIdeal_iff, mem_residualRightIdeal_iff] at hi₀_m₁
      exact hci₀_not (hc i₀ ▸ hi₀_m₁)
    have hres_eq : residualRightIdeal m₂.1 (c i₀) = residualRightIdeal m₁.1 (i₀ : R) :=
      (((isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr eR₁)).le_iff.mp
        hkerψ_le).resolve_left hres_ne_top).symm
    exact (SimpleRightModuleClass.mk_eq_mk_iff m₁ m₂).mpr ⟨(primeCyclicResidualEquiv m₁.1 fun hm ↦
      hres_ne_top ((eq_top_iff_mem_of_residualRightIdeal m₁.1 i₀).mpr hm)).symm.trans
        ((Submodule.quotEquivOfEq _ _ hres_eq.symm).trans eR₁)⟩
  · obtain ⟨eR⟩ := (SimpleRightModuleClass.mk_eq_mk_iff m₁ m₂).mp heq
    let eT : RightModuleTensorProduct (R ⧸ m₁.1) (subringInclusion T hRT) ≃ₗ[Tᵐᵒᵖ]
        RightModuleTensorProduct (R ⧸ m₂.1) (subringInclusion T hRT) :=
      ⟨RightModuleTensorProduct.map (subringInclusion T hRT) eR.toLinearMap,
        RightModuleTensorProduct.map (subringInclusion T hRT) eR.symm.toLinearMap,
        fun x ↦ DFunLike.congr_fun ((RightModuleTensorProduct.map_comp _ _ _).symm.trans <| by
          rw [show eR.symm.toLinearMap ∘ₗ eR.toLinearMap = LinearMap.id from
            LinearMap.ext eR.symm_apply_apply, RightModuleTensorProduct.map_id]) x,
        fun x ↦ DFunLike.congr_fun ((RightModuleTensorProduct.map_comp _ _ _).symm.trans <| by
          rw [show eR.toLinearMap ∘ₗ eR.symm.toLinearMap = LinearMap.id from
            LinearMap.ext eR.apply_symm_apply, RightModuleTensorProduct.map_id]) x⟩
    exact ⟨(quotientTensorSubringEquivQuotientMap T hRT m₁.1).symm.trans
      (eT.trans (quotientTensorSubringEquivQuotientMap T hRT m₂.1))⟩
/-- Packaged `MaximalRightIdeal (essentialGabrielOverring R X)` for
`SimpleRightModuleClass.mk m ∈ X`. -/
noncomputable def primeGabrielOverringMaximalRightIdeal (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} (m : MaximalRightIdeal R)
    (hm : SimpleRightModuleClass.mk m ∈ X) : MaximalRightIdeal (essentialGabrielOverring R X) :=
  ⟨mapSubringRightIdeal (essentialGabrielOverring R X)
      (range_numeratorRingHom_subset_essentialGabrielOverring X) m.1,
    (isSimpleModule_quotient_mapSubringRightIdeal_essential_iff h hns X m).mpr hm⟩
/-- Scalar-extension map $X \to \mathcal{S}(R_X^{\mathrm{ess}})$ on surviving simple classes. -/
noncomputable def primeGabrielOverringSimpleClassMap (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) (X : Set (SimpleRightModuleClass R)) (c : X) :
    SimpleRightModuleClass (essentialGabrielOverring R X) :=
  SimpleRightModuleClass.mk (primeGabrielOverringMaximalRightIdeal h hns
    (SimpleRightModuleClass.mk_surjective c.1).choose
    ((SimpleRightModuleClass.mk_surjective c.1).choose_spec.symm ▸ c.2))
@[simp, grind =] theorem primeGabrielOverringSimpleClassMap_mk (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} (m : MaximalRightIdeal R)
    (hm : SimpleRightModuleClass.mk m ∈ X) :
    primeGabrielOverringSimpleClassMap h hns X ⟨SimpleRightModuleClass.mk m, hm⟩ =
      SimpleRightModuleClass.mk (primeGabrielOverringMaximalRightIdeal h hns m hm) := by
  have hrep := (SimpleRightModuleClass.mk_surjective (SimpleRightModuleClass.mk m)).choose_spec
  exact (SimpleRightModuleClass.mk_eq_mk_iff _ _).mpr <|
    (nonempty_quotient_mapSubringRightIdeal_essential_linearEquiv_iff
      h hns (hrep.symm ▸ hm)).mpr hrep
/-- **Canonical classification bijection**
`X ≃ SimpleRightModuleClass (essentialGabrielOverring R X)` for nonempty
$X \subseteq \mathcal{S}(R)$ over a non-Artinian two-sided HNP ring $R$. -/
noncomputable def primeGabrielOverringSimpleClassEquiv (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty) :
    X ≃ SimpleRightModuleClass (essentialGabrielOverring R X) :=
  Equiv.ofBijective (primeGabrielOverringSimpleClassMap h hns X)
    ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq ↦ by
      obtain ⟨m₁, rfl⟩ := SimpleRightModuleClass.mk_surjective c₁
      obtain ⟨m₂, rfl⟩ := SimpleRightModuleClass.mk_surjective c₂
      rw [primeGabrielOverringSimpleClassMap_mk h hns m₁ hc₁, primeGabrielOverringSimpleClassMap_mk
        h hns m₂ hc₂, SimpleRightModuleClass.mk_eq_mk_iff, primeGabrielOverringMaximalRightIdeal,
        primeGabrielOverringMaximalRightIdeal,
        nonempty_quotient_mapSubringRightIdeal_essential_linearEquiv_iff h hns hc₁] at heq
      exact Subtype.ext heq,
    fun C ↦ by
      obtain ⟨M, rfl⟩ := SimpleRightModuleClass.mk_surjective C
      obtain ⟨m, hmX, ⟨eM⟩⟩ :=
        exists_mem_simpleRightModuleClass_essential_of_maximalRightIdeal h hns hX M
      exact ⟨⟨SimpleRightModuleClass.mk m, hmX⟩,
        (primeGabrielOverringSimpleClassMap_mk h hns m hmX).trans
          ((SimpleRightModuleClass.mk_eq_mk_iff _ M).mpr ⟨eM.symm⟩)⟩⟩
@[simp, grind =] theorem primeGabrielOverringSimpleClassEquiv_mk (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (m : MaximalRightIdeal R) (hm : SimpleRightModuleClass.mk m ∈ X) :
    primeGabrielOverringSimpleClassEquiv h hns hX ⟨SimpleRightModuleClass.mk m, hm⟩ =
      SimpleRightModuleClass.mk (primeGabrielOverringMaximalRightIdeal h hns m hm) :=
  primeGabrielOverringSimpleClassMap_mk h hns m hm
@[simp, grind =] theorem primeGabrielOverringSimpleClassEquiv_symm_mk (h : IsTwoSidedHNPRing R)
    (hns : ¬ IsArtinianRing R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (m : MaximalRightIdeal R) (hm : SimpleRightModuleClass.mk m ∈ X) :
    (primeGabrielOverringSimpleClassEquiv h hns hX).symm
      (SimpleRightModuleClass.mk (primeGabrielOverringMaximalRightIdeal h hns m hm)) =
        ⟨SimpleRightModuleClass.mk m, hm⟩ :=
  (primeGabrielOverringSimpleClassEquiv h hns hX).injective
    (by rw [Equiv.apply_symm_apply, primeGabrielOverringSimpleClassEquiv_mk])
end SimpleModulesOverEssentialGabrielOverrings
section ConcreteWitnesses
/-- Any ring containing a non-unit regular element $c \in R^0$ is not left Artinian. -/
theorem not_isArtinianRing_of_nonUnit_regular {R : Type*} [Ring R] (c : R⁰)
    (hc : ¬ IsUnit (c : R)) : ¬ IsArtinianRing R :=
  fun _ ↦ hc (isUnit_of_mem_nonZeroDivisorsRight_of_isArtinianRing c.2.2)
/-- $\mathbb{Z}$ is not an Artinian ring. -/
theorem not_isArtinianRing_int : ¬ IsArtinianRing ℤ :=
  not_isArtinianRing_of_nonUnit_regular ⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ (by decide)
/-- The $2 \times 2$ matrix ring $M_2(\mathbb{Z})$ is a two-sided HNP ring. -/
theorem isTwoSidedHNPRing_matrix_int_fin_two : IsTwoSidedHNPRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  Matrix.isTwoSidedHNPRing isTwoSidedHNPRing_int
/-- The $2 \times 2$ matrix ring $M_2(\mathbb{Z})$ is not an Artinian ring. -/
theorem not_isArtinianRing_matrix_int_fin_two : ¬ IsArtinianRing (Matrix (Fin 2) (Fin 2) ℤ) := by
  have hc : (2 : Matrix (Fin 2) (Fin 2) ℤ) ∈ (Matrix (Fin 2) (Fin 2) ℤ)⁰ :=
    mem_nonZeroDivisors_iff.mpr ⟨fun X hX ↦ Matrix.ext fun i j ↦ by
        have h : (X + X) i j = 0 := by rw [← two_mul]; simpa using congr_fun (congr_fun hX i) j
        simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢; omega,
       fun X hX ↦ Matrix.ext fun i j ↦ by
        have h : (X + X) i j = 0 := by rw [← mul_two]; simpa using congr_fun (congr_fun hX i) j
        simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢; omega⟩
  refine not_isArtinianRing_of_nonUnit_regular ⟨2, hc⟩ fun ⟨u, hu⟩ ↦ ?_
  have hu1 : (2 : Matrix (Fin 2) (Fin 2) ℤ) * (u⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ).1 = 1 :=
    (congr_arg (· * (u⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ).1) hu.symm).trans u.mul_inv
  rw [two_mul] at hu1; have h00 := congr_fun (congr_fun hu1 0) 0
  simp only [Matrix.add_apply, Matrix.one_apply_eq] at h00; omega
/-- Canonical `OreLocalization.OreSet` on $(M_2(\mathbb{Z}))^0$. -/
@[instance_reducible] noncomputable def oreSetMatrixIntFinTwo :
    OreLocalization.OreSet (Matrix (Fin 2) (Fin 2) ℤ)⁰ :=
  isTwoSidedHNPRing_matrix_int_fin_two.isPrimeRing.toIsSemiprimeRing.oreSetLeftGoldie
    isTwoSidedHNPRing_matrix_int_fin_two.isLeftGoldieRing
/-- Goodearl's order-reversing isomorphism instantiated on $\mathbb{Z}$. -/
noncomputable def primeGabrielOverringOrderIsoInt : (Set (SimpleRightModuleClass ℤ))ᵒᵈ ≃o
    {T : Subring (GoldieQuotient ℤ) // Set.range (numeratorRingHom (R := ℤ) (S := ℤ⁰)) ⊆ T} :=
  primeGabrielOverringOrderIso isTwoSidedHNPRing_int not_isArtinianRing_int
/-- Goodearl's order-reversing isomorphism instantiated on $M_2(\mathbb{Z})$. -/
noncomputable def primeGabrielOverringOrderIsoMatrixInt :
    (Set (SimpleRightModuleClass (Matrix (Fin 2) (Fin 2) ℤ)))ᵒᵈ ≃o
      {T : Subring (@GoldieQuotient (Matrix (Fin 2) (Fin 2) ℤ) _ oreSetMatrixIntFinTwo) //
        Set.range (@numeratorRingHom (Matrix (Fin 2) (Fin 2) ℤ) _ _ oreSetMatrixIntFinTwo) ⊆ T} :=
  @primeGabrielOverringOrderIso (Matrix (Fin 2) (Fin 2) ℤ) _ oreSetMatrixIntFinTwo
    isTwoSidedHNPRing_matrix_int_fin_two not_isArtinianRing_matrix_int_fin_two
/-- Nontriviality witness: intermediate subrings of $M_2(\mathbb{Z}) \subseteq Q(M_2(\mathbb{Z}))$
form a nontrivial lattice. -/
theorem nontrivial_intermediateSubring_matrix_int :
    Nontrivial {T : Subring (@GoldieQuotient (Matrix (Fin 2) (Fin 2) ℤ) _ oreSetMatrixIntFinTwo) //
      Set.range (@numeratorRingHom (Matrix (Fin 2) (Fin 2) ℤ) _ _ oreSetMatrixIntFinTwo) ⊆ T} := by
  obtain ⟨m, -⟩ := exists_maximalRightIdeal_le
    (I := (⊥ : Submodule (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ _)) bot_ne_top
  refine ⟨primeGabrielOverringOrderIsoMatrixInt (OrderDual.toDual Set.univ),
    primeGabrielOverringOrderIsoMatrixInt (OrderDual.toDual ∅), fun heq ↦ ?_⟩
  have hset : (∅ : Set (SimpleRightModuleClass (Matrix (Fin 2) (Fin 2) ℤ))) = Set.univ :=
    congr_arg OrderDual.ofDual (primeGabrielOverringOrderIsoMatrixInt.injective heq).symm
  exact Set.notMem_empty _ (hset ▸ Set.mem_univ (SimpleRightModuleClass.mk m))
end ConcreteWitnesses
end OreLocalization
