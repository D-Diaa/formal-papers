module

public import PaperLib.RingTheory.GradedAlgebra.Noetherian
public import PaperLib.Algebra.Superalgebra.HomogeneousIdeal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.DualNumber.Grading

import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Graded-Local Structure of Nonnegatively Graded Rings

This module characterizes maximal homogeneous ideals and graded-local rings over canonically ordered
grading monoids, building on `PaperLib.RingTheory.GradedAlgebra.Noetherian` and
`PaperLib.Algebra.Superalgebra.HomogeneousIdeal`:

1. **Maximal homogeneous ideal correspondence**: every maximal homogeneous left ideal over a
   canonically ordered grading monoid contains `HomogeneousIdeal.irrelevant 𝒜`
   (`HomogeneousIdeal.irrelevant_le_of_isMaximal`), yielding the canonical bijection
   `HomogeneousIdeal.maximalEquivGradeZero` with maximal left ideals of `𝒜 0`.
2. **Graded-locality criterion**: a commutative graded ring over a canonically ordered monoid is
   graded-local (`PaperLib.GradedRing.IsLocal 𝒜`) iff `𝒜 0` is a local ring
   (`GradedRing.isLocal_iff_isLocalRing_gradeZero`), with unique maximal homogeneous ideal
   `GradedRing.maximalHomogeneousIdeal_eq_liftGradeZero`.
3. **Domain-authentic `[Nontrivial]` witnesses**: separating chain-condition and graded-local
   witnesses on `MvPolynomial Unit ℚ`, `MvPolynomial Unit ℤ`, `MvPolynomial ℕ ℚ`, and
   `DualNumber ℚ`.

## Main declarations

- `HomogeneousIdeal.irrelevant_le_of_isMaximal`,
  `HomogeneousIdeal.isMaximal_contractGradeZero_of_isMaximal`,
  `HomogeneousIdeal.isMaximal_liftGradeZero_iff`,
  `HomogeneousIdeal.maximalEquivGradeZero`.
- `GradedRing.isLocal_iff_isLocalRing_gradeZero`,
  `GradedRing.isLocal_of_isLocalRing_gradeZero`,
  `GradedRing.maximalHomogeneousIdeal_eq_liftGradeZero`.
- `GradedRing.mvPolynomial_unit_rat_witness`, `GradedRing.mvPolynomial_unit_int_witness`,
  `GradedRing.mvPolynomial_nat_rat_not_isGradedNoetherian`, `GradedRing.dualNumber_rat_witness`.
-/

@[expose] public section

/-! ### Maximal homogeneous ideals and graded-local structure over canonically ordered monoids -/

namespace HomogeneousIdeal

section MaximalCorrespondence
variable {ι σ A : Type*} [Ring A] [DecidableEq ι]
  [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- Over a canonically ordered grading monoid, every maximal homogeneous left ideal `M` of a graded
ring contains `HomogeneousIdeal.irrelevant 𝒜`. -/
theorem irrelevant_le_of_isMaximal {𝒜 : ι → σ} [GradedRing 𝒜]
    {M : HomogeneousIdeal 𝒜} (hM : PaperLib.HomogeneousIdeal.IsMaximal M) :
    irrelevant 𝒜 ≤ M := by
  by_contra hnot
  have hlt : M < M ⊔ irrelevant 𝒜 :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hnot (heq ▸ le_sup_right)
  have h1 : (1 : A) ∈ M.toIdeal ⊔ (irrelevant 𝒜).toIdeal := by
    change (1 : A) ∈ (M ⊔ irrelevant 𝒜).toIdeal
    rw [hM.eq_top_of_lt hlt, toIdeal_top]; exact Submodule.mem_top
  obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.mp h1
  have hy0 : GradedRing.projZeroRingHom 𝒜 y = 0 := (mem_irrelevant_iff 𝒜 y).mp hy
  have hm0_eq : GradedRing.projZeroRingHom 𝒜 m = 1 := by
    calc GradedRing.projZeroRingHom 𝒜 m
        = GradedRing.projZeroRingHom 𝒜 m + GradedRing.projZeroRingHom 𝒜 y := by rw [hy0, add_zero]
      _ = GradedRing.projZeroRingHom 𝒜 (m + y) := (map_add _ m y).symm
      _ = GradedRing.projZeroRingHom 𝒜 1 := by rw [hmy]
      _ = 1 := map_one _
  have hm0_mem : GradedRing.projZeroRingHom 𝒜 m ∈ M := M.isHomogeneous 0 hm
  rw [hm0_eq] at hm0_mem
  exact hM.ne_top ((eq_top_iff M).mpr (M.toIdeal.eq_top_iff_one.mpr hm0_mem))

/-- Degree-zero contraction carries maximal homogeneous left ideals of `A` to maximal left ideals
of `𝒜 0`. -/
theorem isMaximal_contractGradeZero_of_isMaximal {𝒜 : ι → σ} [GradedRing 𝒜]
    {M : HomogeneousIdeal 𝒜} (hM : PaperLib.HomogeneousIdeal.IsMaximal M) :
    (contractGradeZero 𝒜 M).IsMaximal := by
  have hirr : irrelevant 𝒜 ≤ M := irrelevant_le_of_isMaximal hM
  rw [Ideal.isMaximal_def]
  refine ⟨fun htop ↦ hM.ne_top ?_, fun J₀ hlt ↦ ?_⟩
  · rw [← liftGradeZero_contractGradeZero_of_irrelevant_le hirr, htop, liftGradeZero_top]
  · have hlt_lift : M < liftGradeZero 𝒜 J₀ := by
      conv_lhs => rw [← liftGradeZero_contractGradeZero_of_irrelevant_le hirr]
      exact lt_of_le_of_ne (liftGradeZero_mono hlt.le)
        fun heq ↦ hlt.ne (liftGradeZero_injective heq)
    rw [← contractGradeZero_liftGradeZero (𝒜 := 𝒜) J₀, hM.eq_top_of_lt hlt_lift,
      contractGradeZero_top]

/-- Augmented homogeneous lifting carries maximal left ideals of `𝒜 0` to maximal homogeneous left
ideals of `A`, and conversely. -/
@[grind =]
theorem isMaximal_liftGradeZero_iff {𝒜 : ι → σ} [GradedRing 𝒜] (m₀ : Ideal (𝒜 0)) :
    PaperLib.HomogeneousIdeal.IsMaximal (liftGradeZero 𝒜 m₀) ↔ m₀.IsMaximal := by
  refine ⟨fun hmax ↦ contractGradeZero_liftGradeZero (𝒜 := 𝒜) m₀ ▸
    isMaximal_contractGradeZero_of_isMaximal hmax, fun hmax ↦ ?_⟩
  rw [PaperLib.HomogeneousIdeal.isMaximal_iff]
  rw [Ideal.isMaximal_def] at hmax
  refine ⟨fun htop ↦ hmax.1 ?_, fun J hlt ↦ ?_⟩
  · rw [← contractGradeZero_liftGradeZero (𝒜 := 𝒜) m₀, htop, contractGradeZero_top]
  · have hirrJ : irrelevant 𝒜 ≤ J := (irrelevant_le_liftGradeZero m₀).trans hlt.le
    have hlt₀ : m₀ < contractGradeZero 𝒜 J :=
      lt_of_le_of_ne
        (contractGradeZero_liftGradeZero (𝒜 := 𝒜) m₀ ▸ contractGradeZero_mono hlt.le)
        fun heq ↦ hlt.ne (by rw [heq, liftGradeZero_contractGradeZero_of_irrelevant_le hirrJ])
    rw [← liftGradeZero_contractGradeZero_of_irrelevant_le hirrJ, hmax.2 _ hlt₀, liftGradeZero_top]

/-- The pullback of a left ideal `m₀ : Ideal (𝒜 0)` along `projZeroRingHom' 𝒜` is a maximal
homogeneous ideal of `A` if and only if `m₀` is maximal in `𝒜 0`. -/
@[simp, grind =]
theorem isMaximalHomogeneous_comap_projZeroRingHom'_iff {𝒜 : ι → σ} [GradedRing 𝒜]
    (m₀ : Ideal (𝒜 0)) :
    PaperLib.Ideal.IsMaximalHomogeneous 𝒜 (m₀.comap (GradedRing.projZeroRingHom' 𝒜)) ↔
      m₀.IsMaximal := by
  rw [← toIdeal_liftGradeZero, ← PaperLib.HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous,
    isMaximal_liftGradeZero_iff]

/-- Canonical bijection between maximal homogeneous left ideals of `A` and maximal left ideals of
`𝒜 0` over any canonically ordered grading monoid. -/
def maximalEquivGradeZero (𝒜 : ι → σ) [GradedRing 𝒜] :
    {M : HomogeneousIdeal 𝒜 // PaperLib.HomogeneousIdeal.IsMaximal M} ≃
      {m₀ : Ideal (𝒜 0) // m₀.IsMaximal} where
  toFun M := ⟨contractGradeZero 𝒜 M.1, isMaximal_contractGradeZero_of_isMaximal M.2⟩
  invFun m₀ := ⟨liftGradeZero 𝒜 m₀.1, (isMaximal_liftGradeZero_iff m₀.1).mpr m₀.2⟩
  left_inv M := Subtype.ext
    (liftGradeZero_contractGradeZero_of_irrelevant_le (irrelevant_le_of_isMaximal M.2))
  right_inv m₀ := Subtype.ext (contractGradeZero_liftGradeZero m₀.1)

/-- Unfolding lemma for `HomogeneousIdeal.maximalEquivGradeZero`. -/
theorem maximalEquivGradeZero_def (𝒜 : ι → σ) [GradedRing 𝒜] :
    maximalEquivGradeZero 𝒜 =
      { toFun := fun M ↦ ⟨contractGradeZero 𝒜 M.1, isMaximal_contractGradeZero_of_isMaximal M.2⟩
        invFun := fun m₀ ↦ ⟨liftGradeZero 𝒜 m₀.1, (isMaximal_liftGradeZero_iff m₀.1).mpr m₀.2⟩
        left_inv := fun M ↦ Subtype.ext
          (liftGradeZero_contractGradeZero_of_irrelevant_le (irrelevant_le_of_isMaximal M.2))
        right_inv := fun m₀ ↦ Subtype.ext (contractGradeZero_liftGradeZero m₀.1) } := rfl

section MaximalEquivSimp
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Coercing `maximalEquivGradeZero 𝒜 M` to `Ideal (𝒜 0)` gives `contractGradeZero 𝒜 M.1`. -/
@[simp, grind =]
theorem coe_maximalEquivGradeZero_apply
    (M : {M : HomogeneousIdeal 𝒜 // PaperLib.HomogeneousIdeal.IsMaximal M}) :
    ((maximalEquivGradeZero 𝒜 M : {m₀ : Ideal (𝒜 0) // m₀.IsMaximal}) : Ideal (𝒜 0)) =
      contractGradeZero 𝒜 M.1 := rfl

/-- Coercing `(maximalEquivGradeZero 𝒜).symm m₀` to `HomogeneousIdeal 𝒜` gives
`liftGradeZero 𝒜 m₀.1`. -/
@[simp, grind =]
theorem coe_maximalEquivGradeZero_symm_apply (m₀ : {m₀ : Ideal (𝒜 0) // m₀.IsMaximal}) :
    ((maximalEquivGradeZero 𝒜).symm m₀ : HomogeneousIdeal 𝒜) = liftGradeZero 𝒜 m₀.1 := rfl

end MaximalEquivSimp

end MaximalCorrespondence

end HomogeneousIdeal

namespace GradedRing

section GradedLocal
variable {ι σ A : Type*} [CommRing A] [DecidableEq ι]
  [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- Over a canonically ordered grading monoid, a commutative graded ring `(A, 𝒜)` is graded-local
(`PaperLib.GradedRing.IsLocal 𝒜`) if and only if its degree-zero subring `𝒜 0` is a local ring. -/
theorem isLocal_iff_isLocalRing_gradeZero (𝒜 : ι → σ) [GradedRing 𝒜] :
    PaperLib.GradedRing.IsLocal 𝒜 ↔ IsLocalRing (𝒜 0) := by
  rw [PaperLib.GradedRing.isLocal_iff_existsUnique_isMaximal]
  refine ⟨fun ⟨M, hM, hM_uniq⟩ ↦ IsLocalRing.of_unique_max_ideal ?_, fun _ ↦ ?_⟩
  · refine ⟨HomogeneousIdeal.contractGradeZero 𝒜 M,
      HomogeneousIdeal.isMaximal_contractGradeZero_of_isMaximal hM, fun m₀ hm₀ ↦ ?_⟩
    rw [← HomogeneousIdeal.contractGradeZero_liftGradeZero (𝒜 := 𝒜) m₀,
      hM_uniq _ ((HomogeneousIdeal.isMaximal_liftGradeZero_iff m₀).mpr hm₀)]
  · refine ⟨HomogeneousIdeal.liftGradeZero 𝒜 (IsLocalRing.maximalIdeal (𝒜 0)),
      (HomogeneousIdeal.isMaximal_liftGradeZero_iff _).mpr (IsLocalRing.maximalIdeal.isMaximal _),
      fun M hM ↦ ?_⟩
    rw [← HomogeneousIdeal.liftGradeZero_contractGradeZero_of_irrelevant_le
      (HomogeneousIdeal.irrelevant_le_of_isMaximal hM),
      IsLocalRing.eq_maximalIdeal (HomogeneousIdeal.isMaximal_contractGradeZero_of_isMaximal hM)]

/-- When `𝒜 0` is a local ring in a commutative graded ring `(A, 𝒜)`, `(A, 𝒜)` is graded-local. -/
theorem isLocal_of_isLocalRing_gradeZero (𝒜 : ι → σ) [GradedRing 𝒜] [IsLocalRing (𝒜 0)] :
    PaperLib.GradedRing.IsLocal 𝒜 :=
  (isLocal_iff_isLocalRing_gradeZero 𝒜).mpr inferInstance

/-- When `𝒜 0` is a local ring in a commutative graded ring `(A, 𝒜)`, the unique maximal
homogeneous ideal of `(A, 𝒜)` is the augmented homogeneous lift of `IsLocalRing.maximalIdeal (𝒜 0)`.
-/
theorem maximalHomogeneousIdeal_eq_liftGradeZero (𝒜 : ι → σ) [GradedRing 𝒜]
    [IsLocalRing (𝒜 0)] [PaperLib.GradedRing.IsLocal 𝒜] :
    PaperLib.GradedRing.maximalHomogeneousIdeal 𝒜 =
      HomogeneousIdeal.liftGradeZero 𝒜 (IsLocalRing.maximalIdeal (𝒜 0)) :=
  (PaperLib.GradedRing.eq_maximalHomogeneousIdeal
    ((HomogeneousIdeal.isMaximal_liftGradeZero_iff _).mpr
      (IsLocalRing.maximalIdeal.isMaximal (𝒜 0)))).symm

end GradedLocal

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] TauCeti.dualNumberGradedAlgebra

private lemma isLocalRing_of_ringHom_surjective_field {K B : Type*} [Field K] [CommRing B]
    [Nontrivial B] (f : K →+* B) (hf : Function.Surjective f) : IsLocalRing B :=
  IsLocalRing.of_surjective' f hf

/-- `MvPolynomial Unit ℚ` under its standard total-degree grading is `[Nontrivial]`, Noetherian,
graded-Noetherian, and graded-local, yet neither Artinian, graded-Artinian, nor an ungraded local
ring. -/
theorem mvPolynomial_unit_rat_witness :
    Nontrivial (MvPolynomial Unit ℚ) ∧
      IsNoetherianRing (MvPolynomial Unit ℚ) ∧
      IsGradedNoetherian (MvPolynomial.homogeneousSubmodule Unit ℚ) ∧
      PaperLib.GradedRing.IsLocal (MvPolynomial.homogeneousSubmodule Unit ℚ) ∧
      ¬ IsGradedArtinian (MvPolynomial.homogeneousSubmodule Unit ℚ) ∧
      ¬ IsArtinianRing (MvPolynomial Unit ℚ) ∧
      ¬ IsLocalRing (MvPolynomial Unit ℚ) := by
  have hloc₀ : IsLocalRing ↥(MvPolynomial.homogeneousSubmodule Unit ℚ 0) := by
    have : Nontrivial ↥(MvPolynomial.homogeneousSubmodule Unit ℚ 0) :=
      nontrivial_of_ne 0 1 fun h ↦ zero_ne_one (congr_arg Subtype.val h)
    refine isLocalRing_of_ringHom_surjective_field
      ((MvPolynomial.C : ℚ →+* MvPolynomial Unit ℚ).codRestrict
        (SetLike.GradeZero.subsemiring (MvPolynomial.homogeneousSubmodule Unit ℚ))
        (MvPolynomial.isHomogeneous_C Unit)) fun ⟨p, hp⟩ ↦ ?_
    rw [MvPolynomial.homogeneousSubmodule_zero Unit, Submodule.mem_one] at hp
    obtain ⟨r, rfl⟩ := hp
    exact ⟨r, Subtype.ext
      (RingHom.congr_fun (MvPolynomial.algebraMap_eq (R := ℚ) (σ := Unit)) r).symm⟩
  have hnot_grArt : ¬ IsGradedArtinian (MvPolynomial.homogeneousSubmodule Unit ℚ) := fun hArt ↦ by
    obtain ⟨k, hk⟩ :=
      isNilpotent_of_mem_of_pos_of_isGradedArtinian (MvPolynomial.homogeneousSubmodule Unit ℚ)
        one_pos (MvPolynomial.isHomogeneous_X ℚ ())
    have h1 : (MvPolynomial.eval (fun _ : Unit ↦ (1 : ℚ))) (MvPolynomial.X () ^ k) = 0 := by
      rw [hk, map_zero]
    simp at h1
  have hnot_loc : ¬ IsLocalRing (MvPolynomial Unit ℚ) := fun hloc ↦ by
    rcases hloc.isUnit_or_isUnit_of_add_one
        (add_sub_cancel (MvPolynomial.X () : MvPolynomial Unit ℚ) 1) with hu | hu
    · simpa using hu.map (MvPolynomial.eval (fun _ : Unit ↦ (0 : ℚ)))
    · simpa using hu.map (MvPolynomial.eval (fun _ : Unit ↦ (1 : ℚ)))
  exact ⟨inferInstance, inferInstance, inferInstance,
    (isLocal_iff_isLocalRing_gradeZero _).mpr hloc₀, hnot_grArt,
    fun hArt ↦ hnot_grArt (@isGradedArtinian_of_isArtinianRing _ _ _ _ _ _ _ _ _ _ hArt), hnot_loc⟩

/-- `MvPolynomial Unit ℤ` under its standard total-degree grading is `[Nontrivial]`, Noetherian,
and graded-Noetherian, but is not graded-local because its degree-zero ring `ℤ` is not local. -/
theorem mvPolynomial_unit_int_witness :
    Nontrivial (MvPolynomial Unit ℤ) ∧
      IsNoetherianRing (MvPolynomial Unit ℤ) ∧
      IsGradedNoetherian (MvPolynomial.homogeneousSubmodule Unit ℤ) ∧
      ¬ PaperLib.GradedRing.IsLocal (MvPolynomial.homogeneousSubmodule Unit ℤ) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [isLocal_iff_isLocalRing_gradeZero]
  intro hloc
  let a : ↥(MvPolynomial.homogeneousSubmodule Unit ℤ 0) :=
    ⟨MvPolynomial.C (-2), MvPolynomial.isHomogeneous_C Unit (-2)⟩
  let b : ↥(MvPolynomial.homogeneousSubmodule Unit ℤ 0) :=
    ⟨MvPolynomial.C 3, MvPolynomial.isHomogeneous_C Unit 3⟩
  have hab : a + b = 1 := Subtype.ext <| by
    change MvPolynomial.C (-2 : ℤ) + MvPolynomial.C 3 = 1; rw [← map_add]; norm_num
  rcases hloc.isUnit_or_isUnit_of_add_one hab with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hval := congr_arg (MvPolynomial.constantCoeff ∘ Subtype.val) u.val_inv
    simp only [Function.comp_apply, SetLike.GradeZero.coe_mul, SetLike.GradeZero.coe_one,
      map_mul, map_one, hu, a, MvPolynomial.constantCoeff_C] at hval
    obtain ⟨c, hc⟩ : (-2 : ℤ) ∣ 1 := ⟨_, hval.symm⟩; omega
  · have hval := congr_arg (MvPolynomial.constantCoeff ∘ Subtype.val) u.val_inv
    simp only [Function.comp_apply, SetLike.GradeZero.coe_mul, SetLike.GradeZero.coe_one,
      map_mul, map_one, hu, b, MvPolynomial.constantCoeff_C] at hval
    obtain ⟨c, hc⟩ : (3 : ℤ) ∣ 1 := ⟨_, hval.symm⟩; omega

/-- `MvPolynomial ℕ ℚ` under its standard total-degree grading is `[Nontrivial]` with a field in
degree `0`, yet is not graded-Noetherian because `(X_0, …, X_{k-1})` never stabilizes. -/
theorem mvPolynomial_nat_rat_not_isGradedNoetherian :
    Nontrivial (MvPolynomial ℕ ℚ) ∧
      ¬ IsGradedNoetherian (MvPolynomial.homogeneousSubmodule ℕ ℚ) := by
  refine ⟨inferInstance, fun hgr ↦ ?_⟩
  let J : ℕ →o HomogeneousIdeal (MvPolynomial.homogeneousSubmodule ℕ ℚ) :=
    { toFun := fun k ↦
        ⟨Ideal.span (MvPolynomial.X '' (Finset.range k : Set ℕ)),
          Ideal.homogeneous_span _ _
            (by rintro _ ⟨i, -, rfl⟩; exact ⟨1, MvPolynomial.isHomogeneous_X ℚ i⟩)⟩
      monotone' := fun _ _ hle ↦
        Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono hle))) }
  obtain ⟨k, hk⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hgr.out J
  have heq : (J k).toIdeal = (J (k + 1)).toIdeal :=
    congr_arg HomogeneousIdeal.toIdeal (hk (k + 1) k.le_succ)
  have hmem : (MvPolynomial.X k : MvPolynomial ℕ ℚ) ∈ (J k).toIdeal := by
    rw [heq]
    exact Ideal.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr k.lt_succ_self), rfl⟩
  let ev : MvPolynomial ℕ ℚ →+* ℚ := MvPolynomial.eval (fun i ↦ if i = k then 1 else 0)
  have h10 : ev (MvPolynomial.X k) = 0 := by
    refine Submodule.span_induction ?_ (map_zero ev)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [smul_eq_mul, hx]) hmem
    rintro _ ⟨i, hi, rfl⟩
    simp [ev, Nat.ne_of_lt (Finset.mem_range.mp hi)]
  simp [ev] at h10

/-- `DualNumber ℚ` under its standard nonnegative grading `TauCeti.dualNumberGrade ℚ` is
`[Nontrivial]`, Artinian, graded-Artinian, Noetherian, and graded-local, with non-zero nilpotent
irrelevant ideal. -/
theorem dualNumber_rat_witness :
    Nontrivial (DualNumber ℚ) ∧
      IsArtinianRing (DualNumber ℚ) ∧
      IsGradedArtinian (TauCeti.dualNumberGrade ℚ) ∧
      IsNoetherianRing (DualNumber ℚ) ∧
      PaperLib.GradedRing.IsLocal (TauCeti.dualNumberGrade ℚ) ∧
      HomogeneousIdeal.irrelevant (TauCeti.dualNumberGrade ℚ) ≠ ⊥ ∧
      IsNilpotent (HomogeneousIdeal.irrelevant (TauCeti.dualNumberGrade ℚ)).toIdeal := by
  have hArt : IsArtinianRing (DualNumber ℚ) := by
    let e : (ℚ × ℚ) ≃ₗ[ℚ] DualNumber ℚ :=
      { toFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        invFun := fun x ↦ (x.fst, x.snd)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := TrivSqZeroExt.inl_fst_add_inr_snd_eq
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have : Module.Finite ℚ (DualNumber ℚ) := Module.Finite.equiv e
    exact IsArtinianRing.of_finite ℚ (DualNumber ℚ)
  have hloc₀ : IsLocalRing ↥(TauCeti.dualNumberGrade ℚ 0) := by
    have : Nontrivial ↥(TauCeti.dualNumberGrade ℚ 0) :=
      nontrivial_of_ne 0 1 fun h ↦ zero_ne_one (congr_arg Subtype.val h)
    refine isLocalRing_of_ringHom_surjective_field
      ((TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ).toRingHom.codRestrict
        (SetLike.GradeZero.subsemiring (TauCeti.dualNumberGrade ℚ))
        (TauCeti.inl_mem_dualNumberGrade_zero ℚ)) fun ⟨x, hx⟩ ↦ ?_
    exact ⟨x.fst,
      Subtype.ext (TrivSqZeroExt.ext rfl ((TauCeti.mem_dualNumberGrade_zero ℚ).mp hx).symm)⟩
  have hirr_ne : HomogeneousIdeal.irrelevant (TauCeti.dualNumberGrade ℚ) ≠ ⊥ := fun hbot ↦ by
    have heps : DualNumber.eps ∈ HomogeneousIdeal.irrelevant (TauCeti.dualNumberGrade ℚ) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ two_pos (TauCeti.eps_mem_dualNumberGrade_two ℚ)
    rw [hbot] at heps
    have heps0 : (DualNumber.eps : DualNumber ℚ) = 0 := heps
    have h10 : (1 : ℚ) = 0 := by simpa using congr_arg TrivSqZeroExt.snd heps0
    exact one_ne_zero h10
  exact ⟨inferInstance, hArt,
    @isGradedArtinian_of_isArtinianRing _ _ _ _ _ _ _ _ _ _ hArt,
    @instIsNoetherianRingOfIsArtinianRing _ _ hArt,
    (isLocal_iff_isLocalRing_gradeZero _).mpr hloc₀, hirr_ne,
    ((isArtinianRing_iff_isNilpotent_irrelevant (TauCeti.dualNumberGrade ℚ)).mp hArt).2.1⟩

end Witnesses

end GradedRing
