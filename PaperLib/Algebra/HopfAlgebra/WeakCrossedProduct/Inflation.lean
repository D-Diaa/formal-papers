module

public import PaperLib.Algebra.HopfAlgebra.WeakCrossedProduct.Idempotent
public import Mathlib.RingTheory.Invariant.Basic

/-!
# Normal-Coset Invariance, Subgroup Restriction, and Inflation of Weak Two-Cocycles

For a group `G` acting by `K`-algebra automorphisms on a commutative integral domain `L` over a
commutative ring `K`, this module develops the restriction and normal-quotient inflation criteria
for normalized weak `2`-cocycles and `{0, 1}`-idempotent weak `2`-cocycles
(`PaperLib.Algebra.WeakTwoCocycle.IsIdempotent`):

1. **Normal-coset invariance (`isUnit_mul_normal_iff`, `ne_zero_mul_normal_iff`,
   `eq_zero_mul_normal_iff`)**: if `N ⊴ G` lies in `f.inertialSubgroup`, then vanishing and
   nonvanishing of `f` are invariant on `(N, N)`-cosets `(σ * n₁, τ * n₂)`, and any idempotent
   weak `2`-cocycle `e` is constant on `(N, N)`-cosets (`IsIdempotent.toFun_mul_normal_eq`).
2. **Subgroup restriction criterion (`restrict_eq_one_iff_le_inertialSubgroup`)**: for an
   idempotent weak `2`-cocycle `e` and any subgroup `M ≤ G`, `e.restrict M = 1` holds if and only
   if `M ≤ e.inertialSubgroup`.
3. **Fixed-point inflation (`inflateFixedPoints`)**: along any normal subgroup `N ⊴ G`, inflating
   `ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)` yields `inflateFixedPoints K N ε`.
   An idempotent cocycle `e` satisfies `N ≤ e.inertialSubgroup` if and only if
   `e = inflateFixedPoints K N ε` for a unique idempotent quotient cocycle `ε`, whose inertial
   subgroup is `e.inertialSubgroup.map (QuotientGroup.mk' N)`
   (`le_inertialSubgroup_iff_exists_inflateFixedPoints`,
   `inertialSubgroup_eq_map_of_inflateFixedPoints`, `exists_trivialInertial_inflateFixedPoints`,
   `inflateFixedPoints_of_trivialInertial`).

## Main definitions

* `PaperLib.Algebra.WeakTwoCocycle.inflateFixedPoints`: inflation of a quotient weak `2`-cocycle
  with values in `FixedPoints.subalgebra K L N`.
* `PaperLib.Group.SubadditiveMap.zmodFourIndicator`: indicator subadditive map on
  `Multiplicative (ZMod 4)`.

## Main results

* `PaperLib.Algebra.WeakTwoCocycle.isUnit_mul_normal_iff`,
  `PaperLib.Algebra.WeakTwoCocycle.ne_zero_mul_normal_iff`,
  `PaperLib.Algebra.WeakTwoCocycle.eq_zero_mul_normal_iff`,
  `PaperLib.Algebra.WeakTwoCocycle.IsIdempotent.toFun_mul_normal_eq`: normal-coset invariance.
* `PaperLib.Algebra.WeakTwoCocycle.restrict_eq_one_iff_le_inertialSubgroup`: subgroup restriction
  criterion for idempotent weak `2`-cocycles.
* `PaperLib.Algebra.WeakTwoCocycle.le_inertialSubgroup_iff_exists_inflateFixedPoints`,
  `PaperLib.Algebra.WeakTwoCocycle.inertialSubgroup_eq_map_of_inflateFixedPoints`,
  `PaperLib.Algebra.WeakTwoCocycle.exists_trivialInertial_inflateFixedPoints`,
  `PaperLib.Algebra.WeakTwoCocycle.inflateFixedPoints_of_trivialInertial`,
  `PaperLib.Algebra.WeakTwoCocycle.idempotentCocycle_liftQuotient_eq_inflateFixedPoints`:
  fixed-point inflation criteria and quotient inertial subgroup characterization.

## References

* Darrell E. Haile, *On crossed product algebras arising from weak cocycles*, Journal of Algebra
  (1982), `doi:10.1016/0021-8693(82)90020-5`.
* Susan Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS (1993), `doi:10.1090/cbms/082`.
* Abdullah Aljouiee, *On weak crossed products, Frobenius algebras, and the weak Bruhat ordering*,
  Journal of Algebra (2005), `doi:10.1016/j.jalgebra.2004.02.001`.
-/

public section

universe u v w

namespace PaperLib.Algebra.WeakTwoCocycle

/-! ### 1. Normal-coset invariance and subgroup restriction -/

section NormalUnit

variable {G : Type w} {L : Type v} [Group G] [CommRing L] [MulSemiringAction G L]

private lemma smul_ne_zero_iff (σ : G) (x : L) : σ • x ≠ 0 ↔ x ≠ 0 :=
  ⟨fun h hx ↦ h (by rw [hx, smul_zero]),
    fun hx h0 ↦ hx (by rw [← inv_smul_smul σ x, h0, smul_zero])⟩

private lemma isUnit_right_of_inv_unit (f : WeakTwoCocycle G L) (σ : G) {h : G}
    (hh : IsUnit (f.toFun h h⁻¹)) : IsUnit (f.toFun σ h) := by
  have hcoc := f.cocycle σ h h⁻¹
  rw [mul_inv_cancel, f.toFun_one_right, mul_one] at hcoc
  have hprod : IsUnit (f.toFun σ h * f.toFun (σ * h) h⁻¹) :=
    hcoc.symm ▸ hh.map (MulSemiringAction.toRingHom G L σ)
  exact isUnit_of_mul_isUnit_left hprod

private lemma isUnit_left_of_inv_unit (f : WeakTwoCocycle G L) {h : G}
    (hh : IsUnit (f.toFun h h⁻¹)) (σ : G) : IsUnit (f.toFun h σ) := by
  have hinv : IsUnit (f.toFun h⁻¹ h) := (f.isUnit_toFun_inv_self_iff h).mpr hh
  have hcoc := f.cocycle h⁻¹ h σ
  rw [inv_mul_cancel, f.toFun_one_left, mul_one] at hcoc
  have hsmul : IsUnit (h⁻¹ • f.toFun h σ) := isUnit_of_mul_isUnit_left (hcoc ▸ hinv)
  simpa using hsmul.map (MulSemiringAction.toRingHom G L h)

/-- **Normal-coset unit invariance**: if `N ⊴ G` satisfies `∀ n ∈ N, IsUnit (f(n, n⁻¹))`, then
`IsUnit (f(σ * n₁, τ * n₂)) ↔ IsUnit (f(σ, τ))` for all `n₁, n₂ ∈ N`. -/
theorem isUnit_mul_normal_iff (f : WeakTwoCocycle G L) {N : Subgroup G} [hNnorm : N.Normal]
    (hN : ∀ n ∈ N, IsUnit (f.toFun n n⁻¹)) {n₁ n₂ : G} (hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N)
    (σ τ : G) :
    IsUnit (f.toFun (σ * n₁) (τ * n₂)) ↔ IsUnit (f.toFun σ τ) := by
  let n : G := σ * n₁ * σ⁻¹
  have hn : IsUnit (f.toFun n n⁻¹) := hN n (hNnorm.conj_mem n₁ hn₁ σ)
  have hnσ : n * σ = σ * n₁ := by simp [n]
  have hcoc₁ := f.cocycle n σ τ
  rw [hnσ] at hcoc₁
  have hstep₁ : IsUnit (f.toFun (σ * n₁) τ) ↔ IsUnit (f.toFun σ τ) := by
    rw [← (isUnit_left_of_inv_unit f hn σ).mul_left_iff, hcoc₁,
      (isUnit_left_of_inv_unit f hn (σ * τ)).mul_right_iff]
    exact ⟨fun h ↦ by simpa using h.map (MulSemiringAction.toRingHom G L n⁻¹),
      fun h ↦ h.map (MulSemiringAction.toRingHom G L n)⟩
  have hcoc₂ := f.cocycle (σ * n₁) τ n₂
  have hv₁ : IsUnit (f.toFun (σ * n₁ * τ) n₂) := isUnit_right_of_inv_unit f _ (hN n₂ hn₂)
  have hv₂ : IsUnit ((σ * n₁) • f.toFun τ n₂) :=
    (isUnit_right_of_inv_unit f τ (hN n₂ hn₂)).map (MulSemiringAction.toRingHom G L (σ * n₁))
  have hstep₂ : IsUnit (f.toFun (σ * n₁) (τ * n₂)) ↔ IsUnit (f.toFun (σ * n₁) τ) := by
    rw [← hv₂.mul_left_iff, ← hcoc₂, hv₁.mul_right_iff]
  exact hstep₂.trans hstep₁

end NormalUnit

section NormalAndRestrict

variable {G : Type w} {L : Type v} [Group G] [CommRing L] [IsDomain L] [MulSemiringAction G L]

/-- **Normal-coset nonvanishing invariance**: if `N` is a normal subgroup of `G` contained in
`f.inertialSubgroup`, then `f(σ * n₁, τ * n₂) ≠ 0 ↔ f(σ, τ) ≠ 0` for all `n₁, n₂ ∈ N`. -/
theorem ne_zero_mul_normal_iff (f : WeakTwoCocycle G L) {N : Subgroup G} [hNnorm : N.Normal]
    (hN : N ≤ f.inertialSubgroup) {n₁ n₂ : G} (hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N) (σ τ : G) :
    f.toFun (σ * n₁) (τ * n₂) ≠ 0 ↔ f.toFun σ τ ≠ 0 := by
  let n : G := σ * n₁ * σ⁻¹
  have hn : n ∈ f.inertialSubgroup := hN (hNnorm.conj_mem n₁ hn₁ σ)
  have hnσ : n * σ = σ * n₁ := by simp [n]
  have hcoc₁ := f.cocycle n σ τ
  rw [hnσ] at hcoc₁
  have hstep₁ : f.toFun (σ * n₁) τ ≠ 0 ↔ f.toFun σ τ ≠ 0 := by
    have hu₁ : f.toFun n σ ≠ 0 := f.inertial_mul_ne_zero hn σ
    have hu₂ : f.toFun n (σ * τ) ≠ 0 := f.inertial_mul_ne_zero hn (σ * τ)
    rw [← smul_ne_zero_iff n (f.toFun σ τ)]
    exact ⟨fun h ↦ left_ne_zero_of_mul (hcoc₁ ▸ mul_ne_zero hu₁ h),
      fun h ↦ right_ne_zero_of_mul (hcoc₁.symm ▸ mul_ne_zero h hu₂)⟩
  have hcoc₂ := f.cocycle (σ * n₁) τ n₂
  have hv₁ : f.toFun (σ * n₁ * τ) n₂ ≠ 0 := f.mul_inertial_ne_zero _ (hN hn₂)
  have hv₂ : (σ * n₁) • f.toFun τ n₂ ≠ 0 :=
    (smul_ne_zero_iff (σ * n₁) _).mpr (f.mul_inertial_ne_zero τ (hN hn₂))
  have hstep₂ : f.toFun (σ * n₁) (τ * n₂) ≠ 0 ↔ f.toFun (σ * n₁) τ ≠ 0 :=
    ⟨fun h ↦ left_ne_zero_of_mul (hcoc₂.symm ▸ mul_ne_zero hv₂ h),
      fun h ↦ right_ne_zero_of_mul (hcoc₂ ▸ mul_ne_zero h hv₁)⟩
  exact hstep₂.trans hstep₁

/-- **Normal-coset vanishing invariance**: if `N ⊴ G` satisfies `N ≤ f.inertialSubgroup`, then
`f(σ * n₁, τ * n₂) = 0 ↔ f(σ, τ) = 0` for all `n₁, n₂ ∈ N`. -/
theorem eq_zero_mul_normal_iff (f : WeakTwoCocycle G L) {N : Subgroup G} [N.Normal]
    (hN : N ≤ f.inertialSubgroup) {n₁ n₂ : G} (hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N) (σ τ : G) :
    f.toFun (σ * n₁) (τ * n₂) = 0 ↔ f.toFun σ τ = 0 :=
  not_iff_not.mp (f.ne_zero_mul_normal_iff hN hn₁ hn₂ σ τ)

/-- For an idempotent weak `2`-cocycle `e` and `N ⊴ G` with `N ≤ e.inertialSubgroup`, `e` is
constant on `(N, N)`-cosets: `e(σ * n₁, τ * n₂) = e(σ, τ)` for all `n₁, n₂ ∈ N`. -/
theorem IsIdempotent.toFun_mul_normal_eq {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {N : Subgroup G} [N.Normal] (hN : N ≤ e.inertialSubgroup)
    {n₁ n₂ : G} (hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N) (σ τ : G) :
    e.toFun (σ * n₁) (τ * n₂) = e.toFun σ τ := by
  rcases he.eq_zero_or_one σ τ with h0 | h1
  · rw [h0, (e.eq_zero_mul_normal_iff hN hn₁ hn₂ σ τ).mpr h0]
  · rw [h1, he.eq_one_of_ne_zero
      ((e.ne_zero_mul_normal_iff hN hn₁ hn₂ σ τ).mpr (h1 ▸ one_ne_zero))]

/-- **Restriction criterion** for idempotent weak `2`-cocycles: `e.restrict M = 1` if and only if
`M ≤ e.inertialSubgroup`. -/
theorem restrict_eq_one_iff_le_inertialSubgroup {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    (M : Subgroup G) : e.restrict M = 1 ↔ M ≤ e.inertialSubgroup := by
  refine ⟨fun h m hm ↦ ?_, fun hM ↦ ?_⟩
  · have hval := congrArg (fun c : WeakTwoCocycle M L ↦ c.toFun ⟨m, hm⟩ ⟨m, hm⟩⁻¹) h
    rw [e.restrict_toFun, Subgroup.coe_inv, toFun_one] at hval
    exact e.mem_inertialSubgroup_iff.mpr (hval ▸ one_ne_zero)
  · ext σ τ
    rw [e.restrict_toFun, toFun_one]
    exact he.mul_inertial_eq_one σ.1 (hM τ.2)

end NormalAndRestrict

/-! ### 2. Fixed-point inflation along normal subgroups -/

section InflationBasic

variable (K : Type u) {L : Type v} {G : Type w}
  [CommRing K] [CommRing L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
  (N : Subgroup G) [N.Normal]

/-- **Inflate** a weak `2`-cocycle `ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)`
along `QuotientGroup.mk' N : G →* G ⧸ N` and the inclusion `FixedPoints.subalgebra K L N →+* L`. -/
def inflateFixedPoints (ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)) :
    WeakTwoCocycle G L :=
  ε.comap (QuotientGroup.mk' N) (FixedPoints.subalgebra K L N).val (fun _ _ ↦ rfl)

/-- Definitional unfolding of `WeakTwoCocycle.inflateFixedPoints`. -/
theorem inflateFixedPoints_def (ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)) :
    inflateFixedPoints K N ε =
      ε.comap (QuotientGroup.mk' N) (FixedPoints.subalgebra K L N).val (fun _ _ ↦ rfl) := (rfl)

@[simp, grind =]
theorem inflateFixedPoints_toFun (ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N))
    (σ τ : G) :
    (inflateFixedPoints K N ε).toFun σ τ =
      (ε.toFun (QuotientGroup.mk' N σ) (QuotientGroup.mk' N τ) : L) :=
  comap_toFun (QuotientGroup.mk' N) (FixedPoints.subalgebra K L N).val (fun _ _ ↦ rfl) ε σ τ

/-- Inflation `inflateFixedPoints K N` is injective. -/
theorem inflateFixedPoints_injective :
    Function.Injective (inflateFixedPoints (G := G) (L := L) K N) := by
  intro ε₁ ε₂ h
  ext q₁ q₂
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N q₁
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective N q₂
  simpa [inflateFixedPoints_toFun] using congrArg (fun c : WeakTwoCocycle G L ↦ c.toFun σ τ) h

/-- Inflating an idempotent weak `2`-cocycle yields an idempotent weak `2`-cocycle. -/
theorem isIdempotent_inflateFixedPoints
    {ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)} (hε : ε.IsIdempotent) :
    (inflateFixedPoints K N ε).IsIdempotent :=
  comap_isIdempotent (QuotientGroup.mk' N) (FixedPoints.subalgebra K L N).val (fun _ _ ↦ rfl) hε

@[simp] theorem isIdempotent_inflateFixedPoints_iff
    (ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)) :
    (inflateFixedPoints K N ε).IsIdempotent ↔ ε.IsIdempotent := by
  refine ⟨fun h ↦ ε.isIdempotent_iff.mpr fun q₁ q₂ ↦ ?_, isIdempotent_inflateFixedPoints K N⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N q₁
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective N q₂
  have hστ := h.eq_zero_or_one σ τ
  rw [inflateFixedPoints_toFun] at hστ
  exact hστ.imp (fun h0 ↦ Subtype.ext h0) fun h1 ↦ Subtype.ext h1

/-- Compatibility of `Group.SubadditiveMap.liftQuotient` with `WeakTwoCocycle.inflateFixedPoints`.
-/
theorem idempotentCocycle_liftQuotient_eq_inflateFixedPoints (r : Group.SubadditiveMap (G ⧸ N)) :
    (r.liftQuotient N).idempotentCocycle L =
      inflateFixedPoints K N (r.idempotentCocycle (FixedPoints.subalgebra K L N)) :=
  r.idempotentCocycle_liftQuotient N (FixedPoints.subalgebra K L N).val (fun _ _ ↦ rfl)

end InflationBasic

section InflationDomain

variable (K : Type u) {L : Type v} {G : Type w}
  [CommRing K] [CommRing L] [IsDomain L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

section FixedNormal

variable (N : Subgroup G) [N.Normal]

@[simp] theorem inertialSubgroup_inflateFixedPoints
    (ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)) :
    (inflateFixedPoints K N ε).inertialSubgroup =
      ε.inertialSubgroup.comap (QuotientGroup.mk' N) :=
  inertialSubgroup_comap (QuotientGroup.mk' N) (FixedPoints.subalgebra K L N).val
    (fun _ _ ↦ rfl) Subtype.val_injective ε

/-- The normal subgroup `N` is always contained in `(inflateFixedPoints K N ε).inertialSubgroup`.
-/
theorem le_inertialSubgroup_inflateFixedPoints
    (ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)) :
    N ≤ (inflateFixedPoints K N ε).inertialSubgroup := by
  intro n hn
  rw [inertialSubgroup_inflateFixedPoints, Subgroup.mem_comap]
  rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker] at hn
  exact hn ▸ ε.inertialSubgroup.one_mem

/-- When `e = inflateFixedPoints K N ε`, the quotient inertial subgroup `ε.inertialSubgroup` equals
`e.inertialSubgroup.map (QuotientGroup.mk' N)`. -/
theorem inertialSubgroup_eq_map_of_inflateFixedPoints
    {e : WeakTwoCocycle G L} {ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)}
    (he : e = inflateFixedPoints K N ε) :
    ε.inertialSubgroup = e.inertialSubgroup.map (QuotientGroup.mk' N) := by
  rw [he, inertialSubgroup_inflateFixedPoints,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]

private def fixedPointValOfIdempotent {e : WeakTwoCocycle G L} (he : e.IsIdempotent) (σ τ : G) :
    FixedPoints.subalgebra K L N :=
  ⟨e.toFun σ τ, (he.eq_zero_or_one σ τ).elim
    (fun h0 ↦ h0 ▸ (FixedPoints.subalgebra K L N).zero_mem)
    (fun h1 ↦ h1 ▸ (FixedPoints.subalgebra K L N).one_mem)⟩

private def descendIdempotent {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    (hN : N ≤ e.inertialSubgroup) :
    WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N) where
  toFun q₁ q₂ := Quotient.liftOn₂' q₁ q₂ (fixedPointValOfIdempotent K N he)
    (fun σ₁ τ₁ σ₂ τ₂ hσ hτ ↦ Subtype.ext <| by
      rw [QuotientGroup.leftRel_apply] at hσ hτ
      have heqσ : σ₂ = σ₁ * (σ₁⁻¹ * σ₂) := (mul_inv_cancel_left σ₁ σ₂).symm
      have heqτ : τ₂ = τ₁ * (τ₁⁻¹ * τ₂) := (mul_inv_cancel_left τ₁ τ₂).symm
      change e.toFun σ₁ τ₁ = e.toFun σ₂ τ₂
      rw [heqσ, heqτ, he.toFun_mul_normal_eq hN hσ hτ])
  map_one_left' q := by
    induction q using QuotientGroup.induction_on with | H τ =>
    exact Subtype.ext (e.toFun_one_left τ)
  map_one_right' q := by
    induction q using QuotientGroup.induction_on with | H σ =>
    exact Subtype.ext (e.toFun_one_right σ)
  cocycle' q₁ q₂ q₃ := by
    induction q₁ using QuotientGroup.induction_on with | H σ =>
    induction q₂ using QuotientGroup.induction_on with | H τ =>
    induction q₃ using QuotientGroup.induction_on with | H ρ =>
    exact Subtype.ext (e.cocycle σ τ ρ)

/-- **Inflation criterion** for idempotent weak `2`-cocycles: `N ≤ e.inertialSubgroup` if and only
if `e = inflateFixedPoints K N ε` for an idempotent weak `2`-cocycle `ε` on `G ⧸ N` with values in
`FixedPoints.subalgebra K L N`. -/
theorem le_inertialSubgroup_iff_exists_inflateFixedPoints {e : WeakTwoCocycle G L}
    (he : e.IsIdempotent) :
    N ≤ e.inertialSubgroup ↔
      ∃ ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N),
        ε.IsIdempotent ∧ inflateFixedPoints K N ε = e := by
  have hdesc (hN : N ≤ e.inertialSubgroup) :
      inflateFixedPoints K N (descendIdempotent K N he hN) = e := by
    ext σ τ; rw [inflateFixedPoints_toFun]; rfl
  refine ⟨fun hN ↦ ⟨descendIdempotent K N he hN, ?_, hdesc hN⟩,
    fun ⟨ε, _, hε⟩ ↦ hε ▸ le_inertialSubgroup_inflateFixedPoints K N ε⟩
  exact (isIdempotent_inflateFixedPoints_iff K N _).mp ((hdesc hN).symm ▸ he)

/-- If `N ⊴ G` and `ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)` has trivial inertial
subgroup `ε.inertialSubgroup = ⊥`, then `(inflateFixedPoints K N ε).inertialSubgroup = N`. -/
theorem inflateFixedPoints_of_trivialInertial
    {ε : WeakTwoCocycle (G ⧸ N) (FixedPoints.subalgebra K L N)} (hε : ε.inertialSubgroup = ⊥) :
    (inflateFixedPoints K N ε).inertialSubgroup = N := by
  ext g
  rw [inertialSubgroup_inflateFixedPoints, hε, Subgroup.mem_comap, Subgroup.mem_bot,
    ← MonoidHom.mem_ker, QuotientGroup.ker_mk']

end FixedNormal

/-- When `e` is idempotent and `e.inertialSubgroup` is normal in `G`, `e` is inflated from an
idempotent weak `2`-cocycle `ε` on `G ⧸ e.inertialSubgroup` with trivial inertial subgroup `⊥`. -/
theorem exists_trivialInertial_inflateFixedPoints {e : WeakTwoCocycle G L}
    (he : e.IsIdempotent) [e.inertialSubgroup.Normal] :
    ∃ ε : WeakTwoCocycle (G ⧸ e.inertialSubgroup)
        (FixedPoints.subalgebra K L e.inertialSubgroup),
      ε.IsIdempotent ∧ ε.inertialSubgroup = ⊥ ∧
        inflateFixedPoints K e.inertialSubgroup ε = e := by
  obtain ⟨ε, hε_idem, hε_eq⟩ :=
    (le_inertialSubgroup_iff_exists_inflateFixedPoints K e.inertialSubgroup he).mp le_rfl
  refine ⟨ε, hε_idem, ?_, hε_eq⟩
  rw [inertialSubgroup_eq_map_of_inflateFixedPoints K e.inertialSubgroup hε_eq.symm,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

end InflationDomain

end PaperLib.Algebra.WeakTwoCocycle

/-! ### 3. Joint concrete witness on `Multiplicative (ZMod 4)` over `ℂ/ℝ` -/

namespace PaperLib

section ConcreteWitness

open PaperLib.Algebra

/-- The `{0, 1}`-valued indicator subadditive map on `Multiplicative (ZMod 4)` vanishing only at
`1` (`Multiplicative.ofAdd 0`). -/
def Group.SubadditiveMap.zmodFourIndicator : Group.SubadditiveMap (Multiplicative (ZMod 4)) where
  toFun x := if x = 1 then 0 else 1
  map_one' := rfl
  map_mul_le' x y := by
    by_cases hx : x = 1
    · subst hx; simp
    · by_cases hy : y = 1
      · subst hy; simp
      · simp only [hx, hy, ↓reduceIte]; split_ifs <;> omega

/-- Definitional formula for `PaperLib.Group.SubadditiveMap.zmodFourIndicator`. -/
theorem Group.SubadditiveMap.zmodFourIndicator_def :
    Group.SubadditiveMap.zmodFourIndicator.toFun =
      fun x : Multiplicative (ZMod 4) ↦ if x = 1 then 0 else 1 := (rfl)

@[simp, grind =]
theorem Group.SubadditiveMap.zmodFourIndicator_toFun (x : Multiplicative (ZMod 4)) :
    Group.SubadditiveMap.zmodFourIndicator.toFun x = if x = 1 then 0 else 1 := (rfl)

@[simp]
theorem Group.SubadditiveMap.inertialSubgroup_zmodFourIndicator :
    Group.SubadditiveMap.zmodFourIndicator.inertialSubgroup = ⊥ := by
  ext x; simp [Group.SubadditiveMap.mem_inertialSubgroup_iff]

private def zmodFourParityHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (x.toAdd.val : ZMod 2)
  map_one' := rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (((x.toAdd + y.toAdd).val : ℕ) : ZMod 2) =
      (x.toAdd.val : ZMod 2) + (y.toAdd.val : ZMod 2)
    rw [ZMod.val_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    omega

private noncomputable def zmodFourConjAutHom : Multiplicative (ZMod 4) →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun x := if x.toAdd.val % 2 = 0 then 1 else Complex.conjAe
  map_one' := rfl
  map_mul' x y := by
    change (if (x.toAdd + y.toAdd).val % 2 = 0 then _ else _) = _
    have hmod : (x.toAdd + y.toAdd).val % 2 = (x.toAdd.val % 2 + y.toAdd.val % 2) % 2 := by
      rw [ZMod.val_add]; omega
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one x.toAdd.val with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y.toAdd.val with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · rw [hx, hy]; simp only [show (1 + 1) % 2 = 0 from rfl, ↓reduceIte]
      ext z; exact (Complex.conj_conj z).symm

/-- Joint intended-domain witness on `G = Multiplicative (ZMod 4)` acting noncommutatively on `ℂ`
over `ℝ` via parity conjugation, uniting `jacobson_eq_nonInertialIdeal_of_field`,
`firstLayerRadicalLocus`, `doubleCosetIncOfFirstLayer`, and `inflateFixedPoints`. -/
private theorem Algebra.WeakCrossedProduct.zmodFour_firstLayer_doubleCosetInc_inflate_witness :
    ∃ (_ : MulSemiringAction (Multiplicative (ZMod 4)) ℂ)
      (_ : SMulCommClass (Multiplicative (ZMod 4)) ℝ ℂ),
      let r₁ := Group.SubadditiveMap.zmodFourIndicator
      let e₁ := r₁.idempotentCocycle ℂ
      let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
      ∃ (ha : a ∈ firstLayerRadicalLocus ℝ e₁),
        let r₂ := r₁.doubleCosetIncOfFirstLayer ha
        let e₂ := r₂.idempotentCocycle ℂ
        (∃ x y : WeakCrossedProduct ℝ ℂ (Multiplicative (ZMod 4)) e₁, x * y ≠ y * x) ∧
        r₂.inertialSubgroup = ⊥ ∧
        r₂.toFun (Multiplicative.ofAdd 2) = 2 ∧
        Multiplicative.ofAdd 1 ∈ firstLayerRadicalLocus ℝ e₂ ∧
        Multiplicative.ofAdd 2 ∉ firstLayerRadicalLocus ℝ e₂ ∧
        Ring.jacobson (WeakCrossedProduct ℝ ℂ (Multiplicative (ZMod 4)) e₂) ^ 2 ≠ ⊥ ∧
        ∃ (N : Subgroup (Multiplicative (ZMod 4))) (_ : N.Normal)
          (ε : WeakTwoCocycle (Multiplicative (ZMod 4) ⧸ N) (FixedPoints.subalgebra ℝ ℂ N)),
          N ≠ ⊥ ∧ N ≠ ⊤ ∧ ε.IsIdempotent ∧ ε.inertialSubgroup = ⊥ ∧
          (WeakTwoCocycle.inflateFixedPoints ℝ N ε).inertialSubgroup = N := by
  let act : MulSemiringAction (Multiplicative (ZMod 4)) ℂ :=
    { smul g z := zmodFourConjAutHom g z
      one_smul z := by change zmodFourConjAutHom 1 z = z; rw [map_one]; rfl
      mul_smul g h z := by change zmodFourConjAutHom (g * h) z = _; rw [map_mul]; rfl
      smul_zero g := map_zero (zmodFourConjAutHom g)
      smul_add g x y := map_add (zmodFourConjAutHom g) x y
      smul_one g := map_one (zmodFourConjAutHom g)
      smul_mul g x y := map_mul (zmodFourConjAutHom g) x y }
  let comm : SMulCommClass (Multiplicative (ZMod 4)) ℝ ℂ :=
    ⟨fun g r z ↦ by
      change zmodFourConjAutHom g (r • z) = r • zmodFourConjAutHom g z
      rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, map_mul, AlgEquiv.commutes]⟩
  refine ⟨act, comm, ?_⟩
  let r₁ := Group.SubadditiveMap.zmodFourIndicator
  let e₁ : WeakTwoCocycle (Multiplicative (ZMod 4)) ℂ := r₁.idempotentCocycle ℂ
  let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  have hfaith_of_bot (H : Subgroup (Multiplicative (ZMod 4))) (hH : H = ⊥) : FaithfulSMul H ℂ :=
    ⟨fun {h₁ h₂} _ ↦ Subtype.ext ((Subgroup.mem_bot.mp (hH ▸ h₁.2)).trans
      (Subgroup.mem_bot.mp (hH ▸ h₂.2)).symm)⟩
  have hH₁ : e₁.inertialSubgroup = ⊥ :=
    (r₁.inertialSubgroup_idempotentCocycle (L := ℂ)).trans
      Group.SubadditiveMap.inertialSubgroup_zmodFourIndicator
  have : FaithfulSMul e₁.inertialSubgroup ℂ := hfaith_of_bot _ hH₁
  have hjac₁ := jacobson_eq_nonInertialIdeal_of_field ℝ e₁
  have ha_ne1 : a ≠ 1 := by decide
  have ha : a ∈ firstLayerRadicalLocus ℝ e₁ := by
    rw [mem_firstLayerRadicalLocus_iff, hjac₁, TwoSidedIdeal.mem_asIdeal,
      basis_mem_nonInertialIdeal_iff, basis_mem_nonInertialIdeal_sq_iff
        r₁.isIdempotent_idempotentCocycle]
    refine ⟨by rw [hH₁, Subgroup.mem_bot]; exact ha_ne1, ?_⟩
    rintro ⟨σ, hσ, τ, hτ, -, he1⟩
    rw [hH₁, Subgroup.mem_bot] at hσ hτ
    rw [r₁.idempotentCocycle_toFun_eq_one_iff] at he1
    simp only [r₁, Group.SubadditiveMap.zmodFourIndicator_toFun, hσ, hτ, ↓reduceIte] at he1
    split_ifs at he1; omega
  let r₂ := r₁.doubleCosetIncOfFirstLayer ha
  let e₂ : WeakTwoCocycle (Multiplicative (ZMod 4)) ℂ := r₂.idempotentCocycle ℂ
  have hr₂_bot : r₂.inertialSubgroup = ⊥ :=
    (r₁.inertialSubgroup_doubleCosetIncOfFirstLayer ha).trans
      Group.SubadditiveMap.inertialSubgroup_zmodFourIndicator
  have hH₂ : e₂.inertialSubgroup = ⊥ :=
    (r₂.inertialSubgroup_idempotentCocycle (L := ℂ)).trans hr₂_bot
  have : FaithfulSMul e₂.inertialSubgroup ℂ := hfaith_of_bot _ hH₂
  have hjac₂ := jacobson_eq_nonInertialIdeal_of_field ℝ e₂
  have hr₂_two : r₂.toFun a = 2 := by
    rw [r₁.doubleCosetIncOfFirstLayer_toFun_of_mem ha
      (DoubleCoset.mem_doubleCoset_self r₁.inertialSubgroup r₁.inertialSubgroup a)]
    simp [r₁, a, ha_ne1]
  have hr₂_one : r₂.toFun (Multiplicative.ofAdd 1) = 1 := by
    have hnotD : Multiplicative.ofAdd (1 : ZMod 4) ∉ DoubleCoset.doubleCoset a
        (r₁.inertialSubgroup : Set _) (r₁.inertialSubgroup : Set _) := by
      intro hm
      obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hm
      rw [SetLike.mem_coe, Group.SubadditiveMap.inertialSubgroup_zmodFourIndicator,
        Subgroup.mem_bot] at hh₁ hh₂
      subst hh₁ hh₂; rw [one_mul, mul_one] at heq; exact absurd heq (by decide)
    rw [r₁.doubleCosetIncOfFirstLayer_toFun_of_notMem ha hnotD]
    simp only [r₁, Group.SubadditiveMap.zmodFourIndicator_toFun]; decide
  have he₂_11 : e₂.toFun (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 1 := by
    rw [r₂.idempotentCocycle_toFun_eq_one_iff,
      show Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 = a by decide,
      hr₂_two, hr₂_one]
  refine ⟨ha, ?_, hr₂_bot, hr₂_two, ?_, ?_, ?_, ?_⟩
  · refine ⟨inc ℝ e₁ Complex.I, basis ℝ e₁ (Multiplicative.ofAdd 1), fun hcomm ↦ ?_⟩
    rw [basis_mul_inc] at hcomm
    have hsmul : ((Multiplicative.ofAdd (1 : ZMod 4)) • Complex.I : ℂ) = -Complex.I := by
      change (if (1 : ZMod 4).val % 2 = 0 then (1 : ℂ ≃ₐ[ℝ] ℂ) else Complex.conjAe) Complex.I =
        -Complex.I
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by decide)), Complex.conjAe_coe,
        Complex.conj_I]
    rw [hsmul, ← smul_def, ← smul_def] at hcomm
    have hcoord := congrArg
      (fun z ↦ ((basis ℝ e₁).repr z (Multiplicative.ofAdd 1)).im) hcomm
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, Complex.neg_im, Complex.I_im] at hcoord
    norm_num at hcoord
  · rw [mem_firstLayerRadicalLocus_iff, hjac₂, TwoSidedIdeal.mem_asIdeal,
      basis_mem_nonInertialIdeal_iff, basis_mem_nonInertialIdeal_sq_iff
        r₂.isIdempotent_idempotentCocycle]
    refine ⟨by rw [hH₂, Subgroup.mem_bot]; decide, ?_⟩
    rintro ⟨σ, hσ, τ, hτ, hmul, he1⟩
    rw [hH₂, Subgroup.mem_bot] at hσ hτ
    rw [r₂.idempotentCocycle_toFun_eq_one_iff, hmul, hr₂_one] at he1
    have hge (g : Multiplicative (ZMod 4)) (hg : g ≠ 1) : 1 ≤ r₂.toFun g := by
      classical
      rw [Group.SubadditiveMap.doubleCosetIncOfFirstLayer_toFun]
      simp only [r₁, Group.SubadditiveMap.zmodFourIndicator_toFun, hg, ↓reduceIte]
      split_ifs <;> omega
    have := hge σ hσ; have := hge τ hτ; omega
  · intro hm
    refine (mem_firstLayerRadicalLocus_iff.mp hm).2 ?_
    rw [hjac₂, basis_mem_nonInertialIdeal_sq_iff r₂.isIdempotent_idempotentCocycle]
    exact ⟨Multiplicative.ofAdd 1, by rw [hH₂, Subgroup.mem_bot]; decide,
      Multiplicative.ofAdd 1, by rw [hH₂, Subgroup.mem_bot]; decide, by decide, he₂_11⟩
  · intro hbot
    have hb1 : basis ℝ e₂ (Multiplicative.ofAdd 1) ∈
        Ring.jacobson (WeakCrossedProduct ℝ ℂ (Multiplicative (ZMod 4)) e₂) :=
      nonInertialIdeal_le_jacobson ℝ e₂ <| TwoSidedIdeal.mem_asIdeal.mpr <|
        (basis_mem_nonInertialIdeal_iff _).mpr (by rw [hH₂, Subgroup.mem_bot]; decide)
    have hprod_mem : basis ℝ e₂ (Multiplicative.ofAdd 1) * basis ℝ e₂ (Multiplicative.ofAdd 1) ∈
        Ring.jacobson (WeakCrossedProduct ℝ ℂ (Multiplicative (ZMod 4)) e₂) ^ 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
      exact Submodule.mul_mem_mul hb1 hb1
    rw [hbot, Submodule.mem_bot, basis_mul_basis, he₂_11, map_one, one_mul] at hprod_mem
    exact (basis ℝ e₂).ne_zero _ hprod_mem
  · let N : Subgroup (Multiplicative (ZMod 4)) := zmodFourParityHom.ker
    have hN : N.Normal := zmodFourParityHom.normal_ker
    let rQ : Group.SubadditiveMap (Multiplicative (ZMod 4) ⧸ N) :=
      Group.SubadditiveMap.zmodTwoSubadditive.comap (QuotientGroup.kerLift zmodFourParityHom)
    have hrQ_bot : rQ.inertialSubgroup = ⊥ := by
      ext q; induction q using QuotientGroup.induction_on with | H g =>
      rw [Group.SubadditiveMap.mem_inertialSubgroup_iff, Subgroup.mem_bot,
        QuotientGroup.eq_one_iff, MonoidHom.mem_ker]
      simp only [rQ, Group.SubadditiveMap.comap_toFun,
        Group.SubadditiveMap.zmodTwoSubadditive_toFun, ZMod.val_eq_zero]
      exact ⟨fun h ↦ Multiplicative.toAdd.injective h, fun h ↦ congrArg Multiplicative.toAdd h⟩
    let ε := rQ.idempotentCocycle (FixedPoints.subalgebra ℝ ℂ N)
    have hε_bot : ε.inertialSubgroup = ⊥ := rQ.inertialSubgroup_idempotentCocycle.trans hrQ_bot
    refine ⟨N, hN, ε, ?_, ?_, rQ.isIdempotent_idempotentCocycle, hε_bot,
      WeakTwoCocycle.inflateFixedPoints_of_trivialInertial ℝ N hε_bot⟩
    · exact fun hbot ↦ ha_ne1 (Subgroup.mem_bot.mp (hbot ▸ (by decide : a ∈ N)))
    · exact fun htop ↦ (by decide : Multiplicative.ofAdd (1 : ZMod 4) ∉ N)
        (htop ▸ Subgroup.mem_top _)

end ConcreteWitness

end PaperLib
