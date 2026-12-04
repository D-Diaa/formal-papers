module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.SpecialFiberTwisted

/-!
# Artin-Tower Exact Sequences and Homogeneous Power-Series Lifting

Using the short exact sequences induced by `ArtinRingStep.IsFlatLift` on both affine charts and
their overlap, this module proves the Artin-tower lifting engine of Pillar 3:

- `ArtinRingStep.quotProj`, `ArtinRingStep.quotMulTop` and overlap compatibility;
- `pow_kill_ker_chartLocHom_artin`: `(X 0) ^ ((n + 1) * N)` kills `ker (chartLocHom (I_{j,n}))`;
- `twoChartTwistedH0Proj_surjective` and `twoChartTwistedH0Proj_eq_zero_iff`;
- `exists_powerSeries_lift_of_mem_ker_twoChartEval`: for any `m` where the base Čech differential
  and evaluation map are surjective, any homogeneous degree-`m` equation at order `n` lifts to a
  homogeneous degree-`m` polynomial over `k⟦t⟧` vanishing in `L.ideal₀ q` and `L.ideal₁ q` for
  every `q : ℕ`.
-/

@[expose] public section

noncomputable section

open MvPolynomial PowerSeries

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.Moduli

universe u

section ArtinTowerTwisted

/-- Projection `Q₁ / I₁ →+* Qₙ / Iₙ` induced by an `ArtinRingStep.IsFlatLift`. -/
def _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotProj
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ}
    {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) :
    (S.Q₁ ⧸ I₁) →+* (S.Qₙ ⧸ Iₙ) :=
  Ideal.quotientMap Iₙ S.proj (fun _ hg => hflat.map_proj ▸ Ideal.mem_map_of_mem S.proj hg)

@[simp]
lemma _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotProj_mk
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ}
    {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) (g : S.Q₁) :
    hflat.quotProj (Ideal.Quotient.mk I₁ g) = Ideal.Quotient.mk Iₙ (S.proj g) := rfl

lemma _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotProj_surjective
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ}
    {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) :
    Function.Surjective hflat.quotProj := fun y => by
  obtain ⟨gₙ, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g, rfl⟩ := S.proj_surj gₙ
  exact ⟨Ideal.Quotient.mk I₁ g, rfl⟩

/-- Top-degree embedding `Q₀ / I₀ →+ Q₁ / I₁` induced by an `ArtinRingStep.IsFlatLift`. -/
def _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotMulTop
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ}
    {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) :
    (S.Q₀ ⧸ I₀) →+ (S.Q₁ ⧸ I₁) :=
  QuotientAddGroup.lift I₀.toAddSubgroup
    ((Ideal.Quotient.mk I₁).toAddMonoidHom.comp S.mulTop) fun f hf => by
      change Ideal.Quotient.mk I₁ (S.mulTop f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (hflat.mulTop_mem_iff f).mpr hf

@[simp]
lemma _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotMulTop_mk
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ}
    {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) (f : S.Q₀) :
    hflat.quotMulTop (Ideal.Quotient.mk I₀ f) = Ideal.Quotient.mk I₁ (S.mulTop f) := rfl

lemma _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotMulTop_injective
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ}
    {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) :
    Function.Injective hflat.quotMulTop := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hflat.quotMulTop_mk, Ideal.Quotient.eq_zero_iff_mem, hflat.mulTop_mem_iff] at hx
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx

lemma _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotProj_quotMulTop
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀} {Iₙ : Ideal S.Qₙ}
    {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) (x : S.Q₀ ⧸ I₀) :
    hflat.quotProj (hflat.quotMulTop x) = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hflat.quotMulTop_mk, hflat.quotProj_mk, (S.proj_eq_zero_iff _).mpr ⟨f, rfl⟩, map_zero]

lemma _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.quotProj_eq_zero_iff
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁) (y : S.Q₁ ⧸ I₁) :
    hflat.quotProj y = 0 ↔ ∃ x : S.Q₀ ⧸ I₀, y = hflat.quotMulTop x := by
  constructor
  · intro hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hflat.quotProj_mk, Ideal.Quotient.eq_zero_iff_mem, ← hflat.map_proj,
      Ideal.mem_map_iff_of_surjective S.proj S.proj_surj] at hy
    obtain ⟨f, hf, hfg⟩ := hy
    obtain ⟨h, hh⟩ := (S.proj_eq_zero_iff (g - f)).mp (by rw [map_sub, hfg, sub_self])
    refine ⟨Ideal.Quotient.mk I₀ h, ?_⟩
    rw [hflat.quotMulTop_mk, Ideal.Quotient.eq, ← hh]
    simpa [sub_sub_cancel] using hf
  · rintro ⟨x, rfl⟩
    exact hflat.quotProj_quotMulTop x

lemma _root_.TauCeti.AlgebraicGeometry.ArtinRingStep.IsFlatLift.mk_mul_quotMulTop
    {S : ArtinRingStep.{u}} {I₀ : Ideal S.Q₀}
    {Iₙ : Ideal S.Qₙ} {I₁ : Ideal S.Q₁} (hflat : S.IsFlatLift I₀ Iₙ I₁)
    (a : S.Q₁) (x : S.Q₀ ⧸ I₀) :
    Ideal.Quotient.mk I₁ a * hflat.quotMulTop x =
      hflat.quotMulTop (Ideal.Quotient.mk I₀ (S.toBase a) * x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hflat.quotMulTop_mk, ← map_mul, ← map_mul, hflat.quotMulTop_mk, S.mul_mulTop]

/-- Map `Localization.Away (X 0)` over `A_{n+1}` to `Localization.Away (X 0)` over `A_n` via
`awayProj` and `polyArtinAwayProjEquiv`. -/
def polyArtinLocProj (k : Type u) [Field k] (r n : ℕ) [NeZero r] :
    Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)) →+*
      Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n) :=
  (polyArtinAwayProjEquiv k r n).toRingHom.comp
    ((polyArtinStep k r n).awayProj (MvPolynomial.X (0 : Fin r)))

@[simp]
lemma polyArtinLocProj_algebraMap (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (p : PolyArtin k r (n + 1)) :
    polyArtinLocProj k r n (algebraMap _ _ p) =
      algebraMap _ _ (polyArtinProj k r n p) := by
  change polyArtinAwayProjEquiv k r n
      ((polyArtinStep k r n).awayProj (MvPolynomial.X 0) (algebraMap _ _ p)) = _
  rw [(polyArtinStep k r n).awayProj_algebraMap, polyArtinAwayProjEquiv_algebraMap]
  rfl

/-- Top-degree embedding on `Localization.Away (X 0)` from `k` to `A_{n+1}`. -/
def polyArtinLocMulTop (k : Type u) [Field k] (r n : ℕ) [NeZero r] :
    Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k) →+
      Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)) :=
  ((polyArtinStep k r n).awayMulTop (MvPolynomial.X (0 : Fin r))).comp
    (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv.toRingHom.toAddMonoidHom

@[simp]
lemma polyArtinLocMulTop_algebraMap (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (f : MvPolynomial (Fin r) k) :
    polyArtinLocMulTop k r n (algebraMap _ _ f) =
      algebraMap _ _ (polyMulTop k r n f) := by
  let S := polyArtinStep k r n
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  change S.awayMulTop x₁ ((polyArtinAwayBaseEquiv k r n).symm (algebraMap _ _ f)) = _
  rw [polyArtinAwayBaseEquiv_symm_algebraMap]
  have hmk : algebraMap (MvPolynomial (Fin r) k) (Localization.Away (S.toBase x₁)) f =
      locMkPow (S.toBase x₁) f 0 := by
    simpa [pow_zero, map_one, mul_one] using (locMkPow_mul_algebraMap_pow (S.toBase x₁) f 0).symm
  rw [hmk, S.awayMulTop_mk]
  have hmk₁ : locMkPow x₁ (S.mulTop f) 0 =
      algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁) (S.mulTop f) := by
    simpa [pow_zero, map_one, mul_one] using locMkPow_mul_algebraMap_pow x₁ (S.mulTop f) 0
  exact hmk₁

lemma polyArtinLocMulTop_eq_mul_map (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)) :
    let hsub : Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k) ≤
        (Submonoid.powers (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))).comap
          (polyLiftBase k r (n + 1)).toRingHom := by
      rintro _ ⟨m, rfl⟩; exact ⟨m, by simp [polyLiftBase_X]⟩
    polyArtinLocMulTop k r n z =
      algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.C (artinT k (n + 1) ^ (n + 1))) *
        IsLocalization.map (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))
          (polyLiftBase k r (n + 1)).toRingHom hsub z := by
  intro hsub
  let S := polyArtinStep k r n
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  refine Localization.induction_on z fun a => ?_
  obtain ⟨d, hd⟩ := a.2.2
  have ha : Localization.mk a.1 a.2 = locMkPow x₀ a.1 d := by
    congr 1; exact Subtype.ext (by simpa using hd.symm)
  rw [ha]
  have heq : (polyArtinAwayBaseEquiv k r n).symm (locMkPow x₀ a.1 d) =
      locMkPow (S.toBase x₁) a.1 d := by
    have hu : IsUnit (algebraMap _ (Localization.Away (S.toBase x₁)) (S.toBase x₁ ^ d)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S.toBase x₁)).pow d
    apply hu.mul_right_cancel
    have h1 := congrArg (polyArtinAwayBaseEquiv k r n).symm (locMkPow_mul_algebraMap_pow x₀ a.1 d)
    rw [map_mul, polyArtinAwayBaseEquiv_symm_algebraMap,
      polyArtinAwayBaseEquiv_symm_algebraMap] at h1
    have hx : S.toBase x₁ = x₀ := polyToBase_X k r (n + 1) 0
    have h1' : (polyArtinAwayBaseEquiv k r n).symm (locMkPow x₀ a.1 d) *
        algebraMap S.Q₀ (Localization.Away (S.toBase x₁)) (S.toBase x₁ ^ d) =
        algebraMap S.Q₀ (Localization.Away (S.toBase x₁)) a.1 := by
      simpa only [hx] using h1
    rw [h1', locMkPow_mul_algebraMap_pow]
  change S.awayMulTop x₁ ((polyArtinAwayBaseEquiv k r n).symm (locMkPow x₀ a.1 d)) = _
  rw [heq, S.awayMulTop_mk]
  have hu₁ : IsUnit (algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁) (x₁ ^ d)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit x₁).pow d
  apply hu₁.mul_right_cancel
  rw [locMkPow_mul_algebraMap_pow, mul_assoc]
  have hmap :
      IsLocalization.map (Localization.Away x₁) (polyLiftBase k r (n + 1)).toRingHom hsub
          (locMkPow x₀ a.1 d) *
        algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁) (x₁ ^ d) =
      algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁) (polyLiftBase k r (n + 1) a.1) := by
    have h1 := congrArg
      (IsLocalization.map (Localization.Away x₁) (polyLiftBase k r (n + 1)).toRingHom hsub)
      (locMkPow_mul_algebraMap_pow x₀ a.1 d)
    rw [map_mul, IsLocalization.map_eq hsub, IsLocalization.map_eq hsub] at h1
    have hx : (polyLiftBase k r (n + 1)).toRingHom (x₀ ^ d) = x₁ ^ d := by
      rw [map_pow]; exact congrArg (· ^ d) (polyLiftBase_X k r (n + 1) 0)
    rwa [hx] at h1
  rw [hmap, ← map_mul]
  congr 1

/-- `projChartOverlapEquiv` commutes with `polyArtinLocProj`. -/
lemma polyArtinLocProj_overlap (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))) :
    polyArtinLocProj k r n (projChartOverlapEquiv (ArtinRing k (n + 1)) r z) =
      projChartOverlapEquiv (ArtinRing k n) r (polyArtinLocProj k r n z) := by
  change polyArtinAwayProjEquiv k r n
      ((polyArtinStep k r n).awayProj (MvPolynomial.X 0)
        (projChartOverlapEquiv (ArtinRing k (n + 1)) r z)) = _
  rw [projChartOverlapEquiv_awayProj]
  exact (polyArtinAwayProjEquiv k r n).apply_symm_apply _

/-- `projChartOverlapEquiv` commutes with `polyArtinLocMulTop`. -/
lemma polyArtinLocMulTop_overlap (k : Type u) [Field k] (r n : ℕ) [NeZero r]
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)) :
    projChartOverlapEquiv (ArtinRing k (n + 1)) r (polyArtinLocMulTop k r n z) =
      polyArtinLocMulTop k r n (projChartOverlapEquiv k r z) := by
  rw [polyArtinLocMulTop_eq_mul_map, polyArtinLocMulTop_eq_mul_map, map_mul]
  have hC :
      projChartOverlapEquiv (ArtinRing k (n + 1)) r
          (algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.C (artinT k (n + 1) ^ (n + 1)))) =
        algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.C (artinT k (n + 1) ^ (n + 1))) :=
    (projChartOverlapEquiv (ArtinRing k (n + 1)) r).commutes (artinT k (n + 1) ^ (n + 1))
  rw [hC]
  congr 1
  let f : k →+* ArtinRing k (n + 1) := algebraMap k (ArtinRing k (n + 1))
  have hlift : (polyLiftBase k r (n + 1)).toRingHom = MvPolynomial.map f := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [MvPolynomial.map_C]; exact polyLiftBase_C k r (n + 1) c
    · intro i; rw [MvPolynomial.map_X]; exact polyLiftBase_X k r (n + 1) i
  have hsub_f :
      Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k) ≤
        Submonoid.comap (MvPolynomial.map f)
          (Submonoid.powers (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))) := by
    rintro _ ⟨d, rfl⟩
    exact ⟨d, by rw [map_pow, MvPolynomial.map_X]⟩
  have hsub_lift :
      Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k) ≤
        Submonoid.comap (polyLiftBase k r (n + 1)).toRingHom
          (Submonoid.powers (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))) := by
    rintro _ ⟨d, rfl⟩
    exact ⟨d, by rw [map_pow]; exact congrArg (· ^ d) (polyLiftBase_X k r (n + 1) 0).symm⟩
  have hmap_eq_lift :
      ∀ w : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k),
        IsLocalization.map
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))
          (polyLiftBase k r (n + 1)).toRingHom hsub_lift w =
        IsLocalization.map
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))
          (MvPolynomial.map f) hsub_f w := fun w => by
    refine Localization.induction_on w fun a => ?_
    obtain ⟨d, hd⟩ := a.2.2
    have ha : Localization.mk a.1 a.2 = locMkPow (MvPolynomial.X 0) a.1 d := by
      congr 1; exact Subtype.ext (by simpa using hd.symm)
    rw [ha]
    have hu : IsUnit (algebraMap (PolyArtin k r (n + 1))
        (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))
        (MvPolynomial.X 0 ^ d)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow d
    apply hu.mul_right_cancel
    have hL := congrArg (IsLocalization.map
      (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))
      (polyLiftBase k r (n + 1)).toRingHom hsub_lift)
      (locMkPow_mul_algebraMap_pow (MvPolynomial.X 0) a.1 d)
    have hR := congrArg (IsLocalization.map
      (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))
      (MvPolynomial.map f) hsub_f) (locMkPow_mul_algebraMap_pow (MvPolynomial.X 0) a.1 d)
    rw [map_mul, IsLocalization.map_eq, IsLocalization.map_eq] at hL hR
    have hxL :
        (polyLiftBase k r (n + 1)).toRingHom (MvPolynomial.X 0 ^ d) = MvPolynomial.X 0 ^ d := by
      rw [map_pow]; exact congrArg (· ^ d) (polyLiftBase_X k r (n + 1) 0)
    have hxR : MvPolynomial.map f (MvPolynomial.X 0 ^ d) =
        (MvPolynomial.X 0 ^ d : PolyArtin k r (n + 1)) := by
      rw [map_pow, MvPolynomial.map_X]
    rw [hxL] at hL
    change _ * algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.map f (MvPolynomial.X 0 ^ d)) =
      algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.map f a.1) at hR
    rw [hxR] at hR
    rw [hL, hR, hlift]
  rw [hmap_eq_lift z, hmap_eq_lift (projChartOverlapEquiv k r z)]
  exact (RingHom.congr_fun (projChartOverlapEquiv_map r f) z).symm

/-- Direct `ArtinRingStep.IsFlatLift` witness for chart 0 of a `GluedFormalCurveLift`. -/
lemma GluedFormalCurveLift.isFlatLift₀ {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n : ℕ) :
    (polyArtinStep k r n).IsFlatLift I₀ (L.ideal₀ n) (L.ideal₀ (n + 1)) :=
  (L.chain₀ (n + 1)).isFlatLift

/-- Direct `ArtinRingStep.IsFlatLift` witness for chart 1 of a `GluedFormalCurveLift`. -/
lemma GluedFormalCurveLift.isFlatLift₁ {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n : ℕ) :
    (polyArtinStep k r n).IsFlatLift I₁ (L.ideal₁ n) (L.ideal₁ (n + 1)) :=
  (L.chain₁ (n + 1)).isFlatLift

lemma chartOverlapProj_map {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    (Jₙ : Ideal (PolyArtin k r n)) :
    (Jₙ.map (algebraMap _
      (Localization.Away ((polyArtinStep k r n).proj (MvPolynomial.X 0))))).map
      (polyArtinAwayProjEquiv k r n).toRingHom =
    Jₙ.map (algebraMap (PolyArtin k r n)
      (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r n))) := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun p => polyArtinAwayProjEquiv_algebraMap k r n p

lemma chartOverlapMulTop_map {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    (I : Ideal (MvPolynomial (Fin r) k)) :
    (I.map (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
      (polyArtinAwayBaseEquiv k r n).symm.toRingHom =
    I.map (algebraMap (MvPolynomial (Fin r) k)
      (Localization.Away ((polyArtinStep k r n).toBase (MvPolynomial.X 0)))) := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun p => polyArtinAwayBaseEquiv_symm_algebraMap k r n p

/-- Overlap quotient projection `ChartOverlapQuot J₁ →+* ChartOverlapQuot Jₙ`. -/
def chartOverlapProj {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁) :
    ChartOverlapQuot J₁ →+* ChartOverlapQuot Jₙ :=
  (Ideal.quotientEquiv _ _ (polyArtinAwayProjEquiv k r n).toRingEquiv
    (chartOverlapProj_map Jₙ).symm).toRingHom.comp
    ((polyArtinStep k r n).isFlatLift_away (MvPolynomial.X 0) hflat).quotProj

@[simp]
lemma chartOverlapProj_mk {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁)
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1))) :
    chartOverlapProj hflat (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (polyArtinLocProj k r n z) := rfl

/-- Overlap top-degree embedding `ChartOverlapQuot I →+ ChartOverlapQuot J₁`. -/
def chartOverlapMulTop {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁) :
    ChartOverlapQuot I →+ ChartOverlapQuot J₁ :=
  ((polyArtinStep k r n).isFlatLift_away (MvPolynomial.X 0) hflat).quotMulTop.comp
    (Ideal.quotientEquiv _ _ (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv
      (chartOverlapMulTop_map I).symm).toRingHom.toAddMonoidHom

@[simp]
lemma chartOverlapMulTop_mk {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁)
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)) :
    chartOverlapMulTop hflat (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (polyArtinLocMulTop k r n z) := rfl

lemma chartOverlapProj_surjective {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁) :
    Function.Surjective (chartOverlapProj hflat) :=
  (Ideal.quotientEquiv _ _ (polyArtinAwayProjEquiv k r n).toRingEquiv
    (chartOverlapProj_map Jₙ).symm).surjective.comp
    ((polyArtinStep k r n).isFlatLift_away (MvPolynomial.X 0) hflat).quotProj_surjective

lemma chartOverlapMulTop_injective {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁) :
    Function.Injective (chartOverlapMulTop hflat) :=
  ((polyArtinStep k r n).isFlatLift_away (MvPolynomial.X 0) hflat).quotMulTop_injective.comp
    (Ideal.quotientEquiv _ _ (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv
      (chartOverlapMulTop_map I).symm).injective

lemma chartOverlapProj_eq_zero_iff {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁) (y : ChartOverlapQuot J₁) :
    chartOverlapProj hflat y = 0 ↔ ∃ x : ChartOverlapQuot I, y = chartOverlapMulTop hflat x := by
  let haway := (polyArtinStep k r n).isFlatLift_away (MvPolynomial.X 0) hflat
  let eProj := Ideal.quotientEquiv _ _ (polyArtinAwayProjEquiv k r n).toRingEquiv
    (chartOverlapProj_map Jₙ).symm
  let eBase := Ideal.quotientEquiv _ _ (polyArtinAwayBaseEquiv k r n).symm.toRingEquiv
    (chartOverlapMulTop_map I).symm
  have h0 : chartOverlapProj hflat y = 0 ↔ haway.quotProj y = 0 := by
    change eProj (haway.quotProj y) = 0 ↔ _
    exact map_eq_zero_iff eProj eProj.injective
  rw [h0, haway.quotProj_eq_zero_iff]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := eBase.surjective w
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨eBase x, rfl⟩

lemma chartOverlapProj_chartLocHom {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁) (x : ChartQuot J₁) :
    chartOverlapProj hflat (chartLocHom J₁ x) = chartLocHom Jₙ (hflat.quotProj x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [chartLocHom_mk, chartOverlapProj_mk, polyArtinLocProj_algebraMap, hflat.quotProj_mk,
    chartLocHom_mk]
  rfl

lemma chartOverlapMulTop_chartLocHom {k : Type u} [Field k] {r n : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {Jₙ : Ideal (PolyArtin k r n)}
    {J₁ : Ideal (PolyArtin k r (n + 1))}
    (hflat : (polyArtinStep k r n).IsFlatLift I Jₙ J₁) (x : ChartQuot I) :
    chartOverlapMulTop hflat (chartLocHom I x) = chartLocHom J₁ (hflat.quotMulTop x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [chartLocHom_mk, chartOverlapMulTop_mk, polyArtinLocMulTop_algebraMap, hflat.quotMulTop_mk,
    chartLocHom_mk]
  rfl

lemma chartOverlapProj_twoChartCechDiff {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n m : ℕ)
    (a : ChartQuot (L.ideal₀ (n + 1))) (b : ChartQuot (L.ideal₁ (n + 1))) :
    let h₀ := L.isFlatLift₀ n
    let h₁ := (L.isFlatLift₁ n)
    chartOverlapProj h₀ (twoChartCechDiff (L.glued (n + 1)) m (a, b)) =
      twoChartCechDiff (L.glued n) m (h₀.quotProj a, h₁.quotProj b) := by
  intro h₀ h₁
  rw [twoChartCechDiff_apply, twoChartCechDiff_apply, RingHom.map_sub, RingHom.map_mul,
    RingHom.map_pow, chartOverlapProj_chartLocHom, chartOverlapProj_chartLocHom]
  have hX : h₀.quotProj (Ideal.Quotient.mk (L.ideal₀ (n + 1)) (MvPolynomial.X 0)) =
      Ideal.Quotient.mk (L.ideal₀ n) (MvPolynomial.X 0) := by
    rw [h₀.quotProj_mk]; exact congrArg _ (polyArtinProj_X k r n 0)
  rw [hX]
  congr 2
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [chartLocHom_mk, chartOverlapEquiv_symm_mk, chartOverlapProj_mk, polyArtinLocProj_overlap,
    polyArtinLocProj_algebraMap, h₁.quotProj_mk, chartLocHom_mk, chartOverlapEquiv_symm_mk]
  rfl

lemma chartOverlapMulTop_twoChartCechDiff {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue₀ :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n m : ℕ)
    (a : ChartQuot I₀) (b : ChartQuot I₁) :
    let h₀ := L.isFlatLift₀ n
    let h₁ := (L.isFlatLift₁ n)
    chartOverlapMulTop h₀ (twoChartCechDiff hglue₀ m (a, b)) =
      twoChartCechDiff (L.glued (n + 1)) m (h₀.quotMulTop a, h₁.quotMulTop b) := by
  intro h₀ h₁
  rw [twoChartCechDiff_apply, twoChartCechDiff_apply, AddMonoidHom.map_sub,
    chartOverlapMulTop_chartLocHom]
  congr 1
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [h₁.quotMulTop_mk, chartLocHom_mk, chartLocHom_mk, chartLocHom_mk, chartLocHom_mk,
    chartOverlapEquiv_symm_mk, chartOverlapEquiv_symm_mk]
  have hpow0 :
      (Ideal.Quotient.mk
        (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
        (algebraMap (MvPolynomial (Fin r) k) _ (MvPolynomial.X 0))) ^ m =
      Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin r) k) _ (MvPolynomial.X 0 ^ m)) := by
    rw [← map_pow, ← map_pow]
  have hpow1 :
      (Ideal.Quotient.mk
        ((L.ideal₀ (n + 1)).map (algebraMap (PolyArtin k r (n + 1))
          (Localization.Away (MvPolynomial.X (0 : Fin r) : PolyArtin k r (n + 1)))))
        (algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.X 0))) ^ m =
      Ideal.Quotient.mk _ (algebraMap (PolyArtin k r (n + 1)) _ (MvPolynomial.X 0 ^ m)) := by
    rw [← map_pow, ← map_pow]
  rw [hpow0, hpow1]
  have hrhs :
      Ideal.Quotient.mk _
          (projChartOverlapEquiv (ArtinRing k (n + 1)) r
            (algebraMap (PolyArtin k r (n + 1)) _ ((polyArtinStep k r n).mulTop q))) =
        chartOverlapMulTop h₀
          (Ideal.Quotient.mk _ (projChartOverlapEquiv k r (algebraMap _ _ q))) := by
    rw [chartOverlapMulTop_mk]
    change Ideal.Quotient.mk _ (projChartOverlapEquiv (ArtinRing k (n + 1)) r
        (algebraMap (PolyArtin k r (n + 1)) _ (polyMulTop k r n q))) = _
    rw [← polyArtinLocMulTop_algebraMap, polyArtinLocMulTop_overlap]
  rw [hrhs]
  let x₁ : PolyArtin k r (n + 1) := MvPolynomial.X 0
  have hmul :
      Ideal.Quotient.mk _ (algebraMap (PolyArtin k r (n + 1)) (Localization.Away x₁) (x₁ ^ m)) *
        chartOverlapMulTop h₀
          (Ideal.Quotient.mk _ (projChartOverlapEquiv k r (algebraMap _ _ q))) =
      chartOverlapMulTop h₀
        (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin r) k) _ (MvPolynomial.X 0 ^ m)) *
          Ideal.Quotient.mk _ (projChartOverlapEquiv k r (algebraMap _ _ q))) := by
    rw [chartOverlapMulTop_mk, ← map_mul, ← map_mul, chartOverlapMulTop_mk]
    congr 1
    rw [polyArtinLocMulTop_eq_mul_map, polyArtinLocMulTop_eq_mul_map, map_mul,
      IsLocalization.map_eq]
    have hX : (polyLiftBase k r (n + 1)).toRingHom (MvPolynomial.X 0 ^ m) = x₁ ^ m := by
      rw [map_pow]; exact congrArg (· ^ m) (polyLiftBase_X k r (n + 1) 0)
    rw [hX]
    ring
  exact hmul.symm

/-- **Uniform Artin-level localization kernel annihilation**: if `(X 0)^N` kills
`ker (chartLocHom I)`, then `(X 0)^((n + 1) * N)` kills `ker (chartLocHom (C.ideal (Fin.last n)))`
for every `FlatLiftChain I n`. -/
theorem pow_kill_ker_chartLocHom_artin {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I : Ideal (MvPolynomial (Fin r) k)} {N : ℕ}
    (hN : ∀ x : ChartQuot I, chartLocHom I x = 0 →
      Ideal.Quotient.mk I (MvPolynomial.X 0) ^ N * x = 0) :
    ∀ {n : ℕ} (ch : FlatLiftChain I n) (x : ChartQuot (ch.ideal (Fin.last n))),
      chartLocHom (ch.ideal (Fin.last n)) x = 0 →
      Ideal.Quotient.mk (ch.ideal (Fin.last n)) (MvPolynomial.X 0) ^ ((n + 1) * N) * x = 0
  | 0, ch, x, hx => by
    let e := polyArtinZeroEquiv k r
    let eQ : ChartQuot (ch.ideal 0) ≃+* ChartQuot I :=
      Ideal.quotientEquiv _ _ e.toRingEquiv ch.base_eq.symm
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hloc0 : chartLocHom I (eQ (Ideal.Quotient.mk (ch.ideal 0) p)) = 0 := by
      change chartLocHom I (Ideal.Quotient.mk I (e p)) = 0
      rw [chartLocHom_mk, Ideal.Quotient.eq_zero_iff_mem, mem_map_locAway_iff] at hx ⊢
      obtain ⟨d, hd⟩ := hx
      refine ⟨d, ?_⟩
      have hm : e.toRingHom (MvPolynomial.X 0 ^ d * p) ∈
          (ch.ideal 0).map e.toRingHom := Ideal.mem_map_of_mem e.toRingHom hd
      rw [ch.base_eq, map_mul, map_pow] at hm
      have hX : e (MvPolynomial.X (0 : Fin r)) = MvPolynomial.X 0 := by
        apply (polyArtinZeroEquiv k r).symm.injective
        rw [AlgEquiv.symm_apply_apply, polyArtinZeroEquiv_symm_X]
      simpa [hX] using hm
    have hk := hN _ hloc0
    apply eQ.injective
    rw [map_zero, map_mul, map_pow]
    have hX : eQ (Ideal.Quotient.mk (ch.ideal 0) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk I (MvPolynomial.X 0) := by
      change Ideal.Quotient.mk I (e (MvPolynomial.X 0)) = _
      have hX0 : e (MvPolynomial.X (0 : Fin r)) = MvPolynomial.X 0 := by
        apply (polyArtinZeroEquiv k r).symm.injective
        rw [AlgEquiv.symm_apply_apply, polyArtinZeroEquiv_symm_X]
      rw [hX0]
    simpa [hX] using hk
  | n + 1, ch, x, hx => by
    let ch' : FlatLiftChain I n :=
      { ideal := fun j => ch.ideal j.castSucc
        base_eq := ch.base_eq
        step := fun j => ch.step j.castSucc }
    let hflat := ch.isFlatLift
    have hproj0 : chartLocHom (ch'.ideal (Fin.last n)) (hflat.quotProj x) = 0 := by
      rw [← chartOverlapProj_chartLocHom hflat x, hx, map_zero]
    have hih := pow_kill_ker_chartLocHom_artin hN ch' (hflat.quotProj x) hproj0
    have hX_proj :
        hflat.quotProj (Ideal.Quotient.mk (ch.ideal (Fin.last (n + 1))) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk (ch'.ideal (Fin.last n)) (MvPolynomial.X 0) := by
      rw [hflat.quotProj_mk]; exact congrArg _ (polyArtinProj_X k r n 0)
    have hkill_proj : hflat.quotProj
        (Ideal.Quotient.mk (ch.ideal (Fin.last (n + 1))) (MvPolynomial.X 0) ^ ((n + 1) * N) *
          x) = 0 := by
      rw [map_mul, map_pow, hX_proj]
      exact hih
    obtain ⟨u, hu⟩ := (hflat.quotProj_eq_zero_iff _).mp hkill_proj
    have hu_loc0 : chartLocHom I u = 0 := by
      apply chartOverlapMulTop_injective hflat
      rw [map_zero, chartOverlapMulTop_chartLocHom hflat, ← hu, map_mul, hx, mul_zero]
    have hu_kill := hN u hu_loc0
    have hpow_eq :
        Ideal.Quotient.mk (ch.ideal (Fin.last (n + 1))) (MvPolynomial.X 0) ^ ((n + 1 + 1) * N) =
        Ideal.Quotient.mk (ch.ideal (Fin.last (n + 1))) (MvPolynomial.X 0) ^ N *
          Ideal.Quotient.mk (ch.ideal (Fin.last (n + 1))) (MvPolynomial.X 0) ^ ((n + 1) * N) := by
      rw [← pow_add, show N + (n + 1) * N = (n + 1 + 1) * N by ring]
    rw [hpow_eq, mul_assoc, hu, ← map_pow, hflat.mk_mul_quotMulTop, map_pow]
    have hX_base : (polyArtinStep k r n).toBase (MvPolynomial.X (0 : Fin r)) = MvPolynomial.X 0 :=
      polyToBase_X k r (n + 1) 0
    rw [hX_base, map_pow, hu_kill, map_zero]

/-- Projection on `TwoChartTwistedH0` from order `n + 1` to order `n`. -/
def twoChartTwistedH0Proj {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n m : ℕ) :
    TwoChartTwistedH0 (L.glued (n + 1)) m →+ TwoChartTwistedH0 (L.glued n) m where
  toFun s :=
    let h₀ := L.isFlatLift₀ n
    let h₁ := (L.isFlatLift₁ n)
    ⟨(h₀.quotProj s.1.1, h₁.quotProj s.1.2), by
      rw [LinearMap.mem_ker, ← chartOverlapProj_twoChartCechDiff L n m,
        LinearMap.mem_ker.mp s.2, map_zero]⟩
  map_zero' := by apply Subtype.ext; ext <;> simp
  map_add' _ _ := by apply Subtype.ext; ext <;> simp

@[simp]
lemma twoChartTwistedH0Proj_val {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n m : ℕ)
    (s : TwoChartTwistedH0 (L.glued (n + 1)) m) :
    (twoChartTwistedH0Proj L n m s).1 =
      ((L.isFlatLift₀ n).quotProj s.1.1,
       (L.isFlatLift₁ n).quotProj s.1.2) := rfl

/-- Top-degree embedding on `TwoChartTwistedH0` from base `k` to order `n + 1`. -/
def twoChartTwistedH0MulTop {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue₀ :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n m : ℕ) :
    TwoChartTwistedH0 hglue₀ m →+ TwoChartTwistedH0 (L.glued (n + 1)) m where
  toFun s :=
    let h₀ := L.isFlatLift₀ n
    let h₁ := (L.isFlatLift₁ n)
    ⟨(h₀.quotMulTop s.1.1, h₁.quotMulTop s.1.2), by
      rw [LinearMap.mem_ker, ← chartOverlapMulTop_twoChartCechDiff hglue₀ L n m,
        LinearMap.mem_ker.mp s.2, map_zero]⟩
  map_zero' := by apply Subtype.ext; ext <;> simp
  map_add' _ _ := by apply Subtype.ext; ext <;> simp

@[simp]
lemma twoChartTwistedH0MulTop_val {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue₀ :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n m : ℕ)
    (s : TwoChartTwistedH0 hglue₀ m) :
    (twoChartTwistedH0MulTop hglue₀ L n m s).1 =
      ((L.isFlatLift₀ n).quotMulTop s.1.1,
       (L.isFlatLift₁ n).quotMulTop s.1.2) := rfl

lemma twoChartTwistedH0Proj_eq_zero_iff {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue₀ :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁) (n m : ℕ)
    (s : TwoChartTwistedH0 (L.glued (n + 1)) m) :
    twoChartTwistedH0Proj L n m s = 0 ↔
      ∃ t : TwoChartTwistedH0 hglue₀ m, s = twoChartTwistedH0MulTop hglue₀ L n m t := by
  let h₀ := L.isFlatLift₀ n
  let h₁ := (L.isFlatLift₁ n)
  constructor
  · intro hs0
    have ha0 : h₀.quotProj s.1.1 = 0 := congrArg (fun x => x.1.1) hs0
    have hb0 : h₁.quotProj s.1.2 = 0 := congrArg (fun x => x.1.2) hs0
    obtain ⟨u, hu⟩ := (h₀.quotProj_eq_zero_iff s.1.1).mp ha0
    obtain ⟨v, hv⟩ := (h₁.quotProj_eq_zero_iff s.1.2).mp hb0
    have huv : (u, v) ∈ LinearMap.ker (twoChartCechDiff hglue₀ m) := by
      rw [LinearMap.mem_ker]
      apply chartOverlapMulTop_injective h₀
      rw [map_zero, chartOverlapMulTop_twoChartCechDiff hglue₀ L n m, ← hu, ← hv]
      exact LinearMap.mem_ker.mp s.2
    refine ⟨⟨(u, v), huv⟩, ?_⟩
    apply Subtype.ext; exact Prod.ext hu hv
  · rintro ⟨t, rfl⟩
    apply Subtype.ext
    exact Prod.ext (h₀.quotProj_quotMulTop t.1.1) (h₁.quotProj_quotMulTop t.1.2)

/-- **Homogeneous reduction map** `k⟦t⟧[Z₀, …, Zᵣ] →+* A_n[Z₀, …, Zᵣ]`. -/
def powerSeriesPolyProj (k : Type u) [Field k] (r n : ℕ) :
    MvPolynomial (Fin (r + 1)) (PowerSeries k) →+* MvPolynomial (Fin (r + 1)) (ArtinRing k n) :=
  MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}))

/-- **Chart reduction map** `k⟦t⟧[y₀, …, y_{r-1}] →+* A_n[y₀, …, y_{r-1}]`. -/
def powerSeriesChartProj (k : Type u) [Field k] (r n : ℕ) :
    MvPolynomial (Fin r) (PowerSeries k) →+* PolyArtin k r n :=
  MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}))

/-- Dehomogenization commutes with coefficient-ring homomorphisms `MvPolynomial.map f`. -/
lemma dehomogenize_map {A B : Type u} [CommRing A] [CommRing B] {r : ℕ}
    (f : A →+* B) (i : Fin (r + 1)) (P : MvPolynomial (Fin (r + 1)) A) :
    TauCeti.dehomogenize i (MvPolynomial.map f P) =
      MvPolynomial.map f (TauCeti.dehomogenize i P) := by
  have hEq : (TauCeti.dehomogenize i).toRingHom.comp (MvPolynomial.map f) =
      (MvPolynomial.map f).comp (TauCeti.dehomogenize i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C]
      change TauCeti.dehomogenize i (algebraMap _ _ (f c)) =
        MvPolynomial.map f (TauCeti.dehomogenize i (algebraMap _ _ c))
      rw [(TauCeti.dehomogenize i).commutes, (TauCeti.dehomogenize i).commutes]
      exact (MvPolynomial.map_C f c).symm
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_X,
        TauCeti.dehomogenize_X]
      by_cases hij : j = i
      · subst hij; simp [Fin.insertNth_apply_same]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
        simp [Fin.insertNth_apply_succAbove]
  exact RingHom.congr_fun hEq P

@[simp]
lemma dehomogenize_powerSeriesPolyProj (k : Type u) [Field k] {r : ℕ} (n : ℕ)
    (i : Fin (r + 1)) (G : MvPolynomial (Fin (r + 1)) (PowerSeries k)) :
    TauCeti.dehomogenize i (powerSeriesPolyProj k r n G) =
      powerSeriesChartProj k r n (TauCeti.dehomogenize i G) :=
  dehomogenize_map _ i G

lemma polyArtinProj_comp_powerSeriesPolyProj (k : Type u) [Field k] (r n : ℕ)
    (G : MvPolynomial (Fin (r + 1)) (PowerSeries k)) :
    MvPolynomial.map (artinProj k n).toRingHom (powerSeriesPolyProj k r (n + 1) G) =
      powerSeriesPolyProj k r n G := by
  simp only [powerSeriesPolyProj, MvPolynomial.map_map]
  congr 1

lemma polyArtinProj_comp_powerSeriesChartProj (k : Type u) [Field k] (r n : ℕ)
    (p : MvPolynomial (Fin r) (PowerSeries k)) :
    polyArtinProj k r n (powerSeriesChartProj k r (n + 1) p) =
      powerSeriesChartProj k r n p := by
  have hpr : (polyArtinProj k r n).toRingHom = MvPolynomial.map (artinProj k n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [MvPolynomial.map_C]; exact polyArtinProj_C k r n a
    · intro j; rw [MvPolynomial.map_X]; exact polyArtinProj_X k r n j
  change (polyArtinProj k r n).toRingHom (powerSeriesChartProj k r (n + 1) p) = _
  rw [hpr, powerSeriesChartProj, MvPolynomial.map_map]
  congr 1

/-- **Main Theorem of `FormalTwistedLift`**: if `twoChartCechDiff hglue₀ m` and
`twoChartEval hglue₀ m` are surjective on the special fiber, then every homogeneous degree-`m`
equation `Fₙ ∈ ker (twoChartEval (L.glued n) m)` at order `n` lifts to a homogeneous degree-`m`
polynomial `G ∈ k⟦t⟧[Z₀, …, Zᵣ]` whose mod-`t^{q+1}` chart dehomogenizations lie in `L.ideal₀ q`
and `L.ideal₁ q` for every `q : ℕ`. -/
theorem exists_powerSeries_lift_of_mem_ker_twoChartEval
    {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue₀ :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] MvPolynomial (Fin r) k ⧸ I₀}
    {ξ₁ : I₁.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₁] MvPolynomial (Fin r) k ⧸ I₁}
    (L : GluedFormalCurveLift I₀ I₁ ξ₀ ξ₁)
    {m : ℕ} (hcech : Function.Surjective (twoChartCechDiff hglue₀ m))
    (heval : Function.Surjective (twoChartEval hglue₀ m))
    (n : ℕ) (Fₙ : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k n) m)
    (hFₙ : twoChartEval (L.glued n) m Fₙ = 0) :
    ∃ G : MvPolynomial (Fin (r + 1)) (PowerSeries k),
      G.IsHomogeneous m ∧
      powerSeriesPolyProj k r n G = Fₙ.1 ∧
      ∀ q : ℕ,
        TauCeti.dehomogenize 0 (powerSeriesPolyProj k r q G) ∈ L.ideal₀ q ∧
        TauCeti.dehomogenize 1 (powerSeriesPolyProj k r q G) ∈ L.ideal₁ q := by
  classical
  have _ := hcech
  -- Step 1: One-step lifting in `ker (twoChartEval (L.glued q) m)`.
  have hstep : ∀ (q : ℕ)
      (F : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k q) m),
      twoChartEval (L.glued q) m F = 0 →
      ∃ F' : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k (q + 1)) m,
        MvPolynomial.map (artinProj k q).toRingHom F'.1 = F.1 ∧
        twoChartEval (L.glued (q + 1)) m F' = 0 := by
    intro q F hF
    let h₀ := L.isFlatLift₀ q
    let h₁ := L.isFlatLift₁ q
    -- Lift `F.1` coefficient-wise to a homogeneous polynomial `F₀` over `ArtinRing k (q + 1)`.
    choose lift_c hlift_c using artinProj_surjective k q
    let F₀_raw : MvPolynomial (Fin (r + 1)) (ArtinRing k (q + 1)) :=
      ∑ s ∈ F.1.support, MvPolynomial.monomial s (lift_c (F.1.coeff s))
    have hF₀_hom : F₀_raw.IsHomogeneous m := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs =>
        MvPolynomial.isHomogeneous_monomial (lift_c (F.1.coeff s)) ?_
      rw [Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.mem_homogeneousSubmodule m F.1).mp F.2
        (MvPolynomial.mem_support_iff.mp hs)
    have hF₀_proj : MvPolynomial.map (artinProj k q).toRingHom F₀_raw = F.1 := by
      simp only [F₀_raw, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hlift_c]
      exact F.1.as_sum.symm
    let F₀ : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k (q + 1)) m :=
      ⟨F₀_raw, (MvPolynomial.mem_homogeneousSubmodule m _).mpr hF₀_hom⟩
    -- Project `twoChartEval F₀` to level `q`; it equals `twoChartEval F = 0`.
    have hpr : (polyArtinStep k r q).proj = MvPolynomial.map (artinProj k q).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; rw [MvPolynomial.map_C]; exact polyArtinProj_C k r q a
      · intro j; rw [MvPolynomial.map_X]; exact polyArtinProj_X k r q j
    have hproj_eval : twoChartTwistedH0Proj L q m (twoChartEval (L.glued (q + 1)) m F₀) = 0 := by
      rw [← hF]
      apply Subtype.ext; apply Prod.ext
      · change h₀.quotProj
            (Ideal.Quotient.mk (L.ideal₀ (q + 1)) (TauCeti.dehomogenize 0 F₀_raw)) =
          Ideal.Quotient.mk (L.ideal₀ q) (TauCeti.dehomogenize 0 F.1)
        rw [h₀.quotProj_mk, ← hF₀_proj, dehomogenize_map, hpr]
      · change h₁.quotProj
            (Ideal.Quotient.mk (L.ideal₁ (q + 1)) (TauCeti.dehomogenize 1 F₀_raw)) =
          Ideal.Quotient.mk (L.ideal₁ q) (TauCeti.dehomogenize 1 F.1)
        rw [h₁.quotProj_mk, ← hF₀_proj, dehomogenize_map, hpr]
    obtain ⟨t₀, ht₀⟩ := (twoChartTwistedH0Proj_eq_zero_iff hglue₀ L q m _).mp hproj_eval
    obtain ⟨H₀, hH₀⟩ := heval t₀
    -- Subtract `C (t^(q+1)) * map (algebraMap k A_{q+1}) H₀`.
    let corr : MvPolynomial (Fin (r + 1)) (ArtinRing k (q + 1)) :=
      MvPolynomial.C (artinT k (q + 1) ^ (q + 1)) *
        MvPolynomial.map (algebraMap k (ArtinRing k (q + 1))) H₀.1
    have hcorr_hom : corr.IsHomogeneous m := by
      have h1 : (MvPolynomial.C (artinT k (q + 1) ^ (q + 1)) :
          MvPolynomial (Fin (r + 1)) (ArtinRing k (q + 1))).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C _ _
      have h2 : (MvPolynomial.map (algebraMap k (ArtinRing k (q + 1))) H₀.1).IsHomogeneous m :=
        ((MvPolynomial.mem_homogeneousSubmodule m H₀.1).mp H₀.2).map _
      have hmul : corr.IsHomogeneous (0 + m) := h1.mul h2
      rwa [zero_add] at hmul
    have hcorr_proj : MvPolynomial.map (artinProj k q).toRingHom corr = 0 := by
      rw [map_mul, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        artinProj_artinT, artinT_pow_succ_eq_zero, map_zero, zero_mul]
    have hcorr_dehom : ∀ i : Fin (r + 1),
        TauCeti.dehomogenize i corr = polyMulTop k r q (TauCeti.dehomogenize i H₀.1) := fun i => by
      have hlift : (polyLiftBase k r (q + 1)).toRingHom =
          MvPolynomial.map (algebraMap k (ArtinRing k (q + 1))) := by
        apply MvPolynomial.ringHom_ext
        · intro c; rw [MvPolynomial.map_C]; exact polyLiftBase_C k r (q + 1) c
        · intro j; rw [MvPolynomial.map_X]; exact polyLiftBase_X k r (q + 1) j
      rw [map_mul,
        show TauCeti.dehomogenize i (MvPolynomial.C (artinT k (q + 1) ^ (q + 1))) =
            MvPolynomial.C (artinT k (q + 1) ^ (q + 1)) from (TauCeti.dehomogenize i).commutes _,
        dehomogenize_map, polyMulTop_def, ← RingHom.congr_fun hlift _]
      rfl
    let F' : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k (q + 1)) m :=
      ⟨F₀_raw - corr, (MvPolynomial.mem_homogeneousSubmodule m _).mpr (hF₀_hom.sub hcorr_hom)⟩
    refine ⟨F', by rw [map_sub, hF₀_proj, hcorr_proj, sub_zero], ?_⟩
    apply Subtype.ext; apply Prod.ext
    · change Ideal.Quotient.mk (L.ideal₀ (q + 1)) (TauCeti.dehomogenize 0 (F₀_raw - corr)) = 0
      rw [map_sub, map_sub, hcorr_dehom 0]
      have h1 := congrArg (fun x => x.1.1) ht₀
      rw [← hH₀, twoChartTwistedH0MulTop_val] at h1
      change Ideal.Quotient.mk (L.ideal₀ (q + 1)) (TauCeti.dehomogenize 0 F₀_raw) =
        h₀.quotMulTop (Ideal.Quotient.mk I₀ (TauCeti.dehomogenize 0 H₀.1)) at h1
      rw [h₀.quotMulTop_mk] at h1
      rw [h1]; exact sub_self _
    · change Ideal.Quotient.mk (L.ideal₁ (q + 1)) (TauCeti.dehomogenize 1 (F₀_raw - corr)) = 0
      rw [map_sub, map_sub, hcorr_dehom 1]
      have h2 := congrArg (fun x => x.1.2) ht₀
      rw [← hH₀, twoChartTwistedH0MulTop_val] at h2
      change Ideal.Quotient.mk (L.ideal₁ (q + 1)) (TauCeti.dehomogenize 1 F₀_raw) =
        h₁.quotMulTop (Ideal.Quotient.mk I₁ (TauCeti.dehomogenize 1 H₀.1)) at h2
      rw [h₁.quotMulTop_mk] at h2
      rw [h2]; exact sub_self _
  -- Step 2: Build the full compatible tower `(seq q)_{q : ℕ}` directly by `Nat.rec`.
  let downProj : ∀ {a b : ℕ}, b ≤ a →
      MvPolynomial (Fin (r + 1)) (ArtinRing k a) →+* MvPolynomial (Fin (r + 1)) (ArtinRing k b) :=
    fun {a b} hba =>
      MvPolynomial.map (Ideal.Quotient.factor (by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow PowerSeries.X (Nat.add_le_add_right hba 1)))
  have hdown_refl : ∀ {a : ℕ} (h : a ≤ a) (P : MvPolynomial (Fin (r + 1)) (ArtinRing k a)),
      downProj h P = P := fun h P => by
    have hEq : downProj h = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro x
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [downProj]
      · intro j; simp [downProj]
    exact RingHom.congr_fun hEq P
  have hdown_comp : ∀ {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a)
      (P : MvPolynomial (Fin (r + 1)) (ArtinRing k a)),
      downProj hcb (downProj hba P) = downProj (hcb.trans hba) P := fun hcb hba P => by
    have hEq : (downProj hcb).comp (downProj hba) = downProj (hcb.trans hba) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [downProj]
      · intro j; simp [downProj]
    exact RingHom.congr_fun hEq P
  have hartinProj_eq_down : ∀ (q : ℕ) (P : MvPolynomial (Fin (r + 1)) (ArtinRing k (q + 1))),
      MvPolynomial.map (artinProj k q).toRingHom P = downProj (Nat.le_succ q) P := fun q P => by
    have hEq : MvPolynomial.map (artinProj k q).toRingHom = downProj (Nat.le_succ q) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [downProj, artinProj_mk]
      · intro j; simp [downProj]
    exact RingHom.congr_fun hEq P
  let SeqTy (q : ℕ) :=
    { F : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k q) m //
      (∀ h : q ≤ n, F.1 = downProj h Fₙ.1) ∧
      (n ≤ q → twoChartEval (L.glued q) m F = 0) }
  let seq0 : SeqTy 0 :=
    ⟨⟨downProj (Nat.zero_le n) Fₙ.1,
      (MvPolynomial.mem_homogeneousSubmodule m _).mpr
        (((MvPolynomial.mem_homogeneousSubmodule m _).mp Fₙ.2).map _)⟩,
      fun _ => rfl,
      fun h0 => by
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
        subst hn0
        have heq : (⟨downProj (Nat.zero_le 0) Fₙ.1,
            (MvPolynomial.mem_homogeneousSubmodule m _).mpr
              (((MvPolynomial.mem_homogeneousSubmodule m _).mp Fₙ.2).map _)⟩ :
            MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k 0) m) = Fₙ :=
          Subtype.ext (hdown_refl (Nat.zero_le 0) Fₙ.1)
        rw [heq]; exact hFₙ⟩
  let seqStep : ∀ q, SeqTy q → SeqTy (q + 1) := fun q cur =>
    if hnq : n ≤ q then
      let hex := hstep q cur.1 (cur.2.2 hnq)
      ⟨hex.choose, fun hle => absurd hle (by omega), fun _ => hex.choose_spec.2⟩
    else
      have hq1 : q + 1 ≤ n := by omega
      ⟨⟨downProj hq1 Fₙ.1,
        (MvPolynomial.mem_homogeneousSubmodule m _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule m _).mp Fₙ.2).map _)⟩,
        fun _ => rfl,
        fun hge => by
          have heqn : q + 1 = n := by omega
          subst heqn
          have heq : (⟨downProj hq1 Fₙ.1,
              (MvPolynomial.mem_homogeneousSubmodule m _).mpr
                (((MvPolynomial.mem_homogeneousSubmodule m _).mp Fₙ.2).map _)⟩ :
              MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (ArtinRing k (q + 1)) m) = Fₙ :=
            Subtype.ext (hdown_refl hq1 Fₙ.1)
          rw [heq]; exact hFₙ⟩
  let seq : ∀ q : ℕ, SeqTy q := fun q => Nat.rec seq0 seqStep q
  have hseq_compat : ∀ q : ℕ,
      MvPolynomial.map (artinProj k q).toRingHom (seq (q + 1)).1.1 = (seq q).1.1 := by
    intro q
    change MvPolynomial.map (artinProj k q).toRingHom (seqStep q (seq q)).1.1 = (seq q).1.1
    by_cases hnq : n ≤ q
    · dsimp only [seqStep]
      rw [dite_eq_left hnq]
      exact (hstep q (seq q).1 ((seq q).2.2 hnq)).choose_spec.1
    · dsimp only [seqStep]
      rw [dite_eq_right hnq, hartinProj_eq_down q, hdown_comp (Nat.le_succ q) (by omega)]
      exact ((seq q).2.1 (by omega)).symm
  have hseq_hom : ∀ q : ℕ, (seq q).1.1.IsHomogeneous m := fun q =>
    (MvPolynomial.mem_homogeneousSubmodule m _).mp (seq q).1.2
  have hseq_n : (seq n).1.1 = Fₙ.1 := ((seq n).2.1 le_rfl).trans (hdown_refl le_rfl Fₙ.1)
  -- Step 3: Reconstruct `G : MvPolynomial (Fin (r + 1)) (PowerSeries k)` on the finite set of
  -- degree-`m` monomials via `existsUnique_powerSeries_of_compatible_artin`.
  let degM : Finset (Fin (r + 1) →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin (r + 1) => Finset.range (m + 1)).image
      Finsupp.equivFunOnFinite.symm |>.filter fun s => s.degree = m
  have hmem_degM : ∀ {q : ℕ} {s : Fin (r + 1) →₀ ℕ}, s ∈ (seq q).1.1.support → s ∈ degM := by
    intro q s hs
    have hdeg : s.degree = m := by
      rw [Finsupp.degree_eq_weight_one]
      exact hseq_hom q (MvPolynomial.mem_support_iff.mp hs)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨fun j => s j, ?_, ?_⟩, hdeg⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      have hle : s j ≤ s.degree := by
        by_cases hj : j ∈ s.support
        · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) hj
        · rw [Finsupp.notMem_support_iff.mp hj]
          exact Nat.zero_le _
      omega
    · ext j; rfl
  have hcoeff_compat : ∀ (s : Fin (r + 1) →₀ ℕ) (q : ℕ),
      artinProj k q ((seq (q + 1)).1.1.coeff s) = (seq q).1.1.coeff s := by
    intro s q
    have h1 := congrArg (fun p => p.coeff s) (hseq_compat q)
    rwa [MvPolynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  choose coeffPS hcoeffPS _ using fun s =>
    existsUnique_powerSeries_of_compatible_artin (fun q => (seq q).1.1.coeff s) (hcoeff_compat s)
  let G : MvPolynomial (Fin (r + 1)) (PowerSeries k) :=
    ∑ s ∈ degM, MvPolynomial.monomial s (coeffPS s)
  have hG_hom : G.IsHomogeneous m := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs =>
      MvPolynomial.isHomogeneous_monomial (coeffPS s) (Finset.mem_filter.mp hs).2
  have hG_proj : ∀ q : ℕ, powerSeriesPolyProj k r q G = (seq q).1.1 := by
    intro q
    ext s
    rw [powerSeriesPolyProj, MvPolynomial.coeff_map]
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hs : s ∈ degM
    · simp only [ite_eq_left hs]
      exact hcoeffPS s q
    · simp only [ite_eq_right hs, map_zero]
      by_contra hne
      exact hs (hmem_degM (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))
  refine ⟨G, hG_hom, (hG_proj n).trans hseq_n, fun q => ?_⟩
  -- For `q ≥ n`, `(seq q).1` lies in `ker (twoChartEval (L.glued q) m)`.
  have hmem_ge : ∀ {a : ℕ}, n ≤ a →
      TauCeti.dehomogenize 0 (powerSeriesPolyProj k r a G) ∈ L.ideal₀ a ∧
      TauCeti.dehomogenize 1 (powerSeriesPolyProj k r a G) ∈ L.ideal₁ a := by
    intro a hna
    rw [hG_proj a]
    have hev := (seq a).2.2 hna
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun x => x.1.1) hev),
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun x => x.1.2) hev)⟩
  -- For any `q : ℕ`, project downward from `n + q ≥ q` using `L.step₀` and `L.step₁`.
  have hdown : ∀ {a b : ℕ} (hba : b ≤ a),
      (TauCeti.dehomogenize 0 (powerSeriesPolyProj k r a G) ∈ L.ideal₀ a ∧
       TauCeti.dehomogenize 1 (powerSeriesPolyProj k r a G) ∈ L.ideal₁ a) →
      (TauCeti.dehomogenize 0 (powerSeriesPolyProj k r b G) ∈ L.ideal₀ b ∧
       TauCeti.dehomogenize 1 (powerSeriesPolyProj k r b G) ∈ L.ideal₁ b) := by
    intro a b hba
    induction a with
    | zero =>
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero hba
      subst hb0; exact id
    | succ a ih =>
      intro ⟨h0, h1⟩
      by_cases hbeq : b = a + 1
      · subst hbeq; exact ⟨h0, h1⟩
      · refine ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hba hbeq)) ⟨?_, ?_⟩
        · rw [dehomogenize_powerSeriesPolyProj] at h0 ⊢
          rw [← polyArtinProj_comp_powerSeriesChartProj k r a]
          rw [← (L.step₀ a).map_proj]
          exact Ideal.mem_map_of_mem _ h0
        · rw [dehomogenize_powerSeriesPolyProj] at h1 ⊢
          rw [← polyArtinProj_comp_powerSeriesChartProj k r a]
          rw [← (L.step₁ a).map_proj]
          exact Ideal.mem_map_of_mem _ h1
  exact hdown (Nat.le_add_left q n) (hmem_ge (Nat.le_add_right n q))

end ArtinTowerTwisted

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
