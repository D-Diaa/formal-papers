module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierIdeal
public import PaperLib.RingTheory.Frobenius.TestIdealScheme
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Cohomology.ClosedPointReduction
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Smooth.NoetherianDescent
import TauCeti.RingTheory.RegularLocalRing.Frobenius
import TauCeti.RingTheory.Smooth.Regular

/-!
# Spreading Out Regularity and $F$-Finiteness to Closed Fibers

Let `K` be a field of characteristic zero, `A ⊆ K` a finitely generated `ℤ`-subalgebra, `X` a
smooth algebraic variety over `K`, and `M : X.ModelOver K A` an integral model of `X` over `A`.
This module proves unconditionally under standard Lean axioms that after inverting a nonzero
element `a : A`, every closed fiber `M.fiber t` (`t ∈ PrimeSpectrum.basicOpen a`) is `F`-finite
and regular of prime characteristic `specResidueChar t`, supplying the regularity-spreading
component of Hara–Yoshida (2003, §6.1 and Theorem 6.8).

## Main results

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.smooth_of_tensor_field`: descent of
  algebra smoothness along arbitrary field extensions `F ↪ K`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_nonzero_smooth_away_of_tensor_field`:
  affine spreading out of smoothness from `K ⊗[A] R` to `Localization.Away a ⊗[A] R` for a
  nonzero `a : A`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_basicOpen_isFFiniteRegular_fiber`:
  generic `F`-finiteness and regularity (`Scheme.IsFFiniteRegularOfChar`) on closed-point fibers
  of an integral model `M : X.ModelOver K A` over a nonempty basic open `D(a) ⊆ Spec (.of A)`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.spec_rat_affineLine_model_isFFiniteRegular`:
  concrete non-degenerate application to the standard integral model `Spec (.of ℤ[X])` of
  `𝔸¹_ℚ = Spec (.of ℚ[X])` over `⊥ : Subalgebra ℤ ℚ`.

## References

- Nobuo Hara and Ken-ichi Yoshida, *A generalization of tight closure and multiplier ideals*,
  Trans. Amer. Math. Soc. **355** (2003), no. 8, 3143–3174,
  DOI `10.1090/S0002-9947-03-03285-9`.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open _root_.AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry
open scoped TensorProduct Polynomial

/-! ### 1. Field Descent of Smoothness -/

/-- Descent of smoothness along an arbitrary extension of fields `F ↪ K`: if `S` is an
`F`-algebra such that `K ⊗[F] S` is smooth over `K`, then `S` is smooth over `F`. -/
theorem smooth_of_tensor_field (F K : Type*) [Field F] [Field K] [Algebra F K]
    (S : Type*) [CommRing S] [Algebra F S] (h : Algebra.Smooth K (K ⊗[F] S)) :
    Algebra.Smooth F S :=
  @Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat F S _ _ _ K _ _ _ h

/-! ### 2. Affine Spreading Out of Smoothness -/

private noncomputable def fracToField {K : Type u} [Field K] (A : Subalgebra ℤ K) :
    FractionRing A →+* K :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := algebraMap A K)
    fun y ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)

private theorem smooth_tensor_of_tower {A F K R : Type*} [CommRing A] [Field F] [Field K]
    [CommRing R] [Algebra A F] [Algebra F K] [Algebra A K] [IsScalarTower A F K]
    [Algebra A R] [Algebra.FiniteType A R] (hK : Algebra.Smooth K (K ⊗[A] R)) :
    Algebra.Smooth F (F ⊗[A] R) := by
  let eFK : K ⊗[F] (F ⊗[A] R) ≃ₐ[K] K ⊗[A] R :=
    Algebra.TensorProduct.cancelBaseChange A F K K R
  have h1 : Algebra.Smooth K (K ⊗[F] (F ⊗[A] R)) :=
    @Algebra.Smooth.of_equiv _ _ _ _ _ _ _ _ hK eFK.symm
  have _ : Algebra.FiniteType F (F ⊗[A] R) := inferInstance
  exact smooth_of_tensor_field F K (F ⊗[A] R) h1

private theorem exists_denom_prod_mem_adjoin_sub {A F : Type u} [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] (s : Finset F) :
    ∃ a : A, a ≠ 0 ∧ ∀ x ∈ s, ∃ num q : A,
      x * algebraMap A F a = algebraMap A F (num * q) := by
  have hfrac : ∀ x ∈ s, ∃ (n : A) (d : nonZeroDivisors A), IsLocalization.mk' F n d = x :=
    fun x _ ↦ let ⟨⟨n, d⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x; ⟨n, d, h⟩
  choose n d hd using hfrac
  refine ⟨s.attach.prod fun x ↦ (d x.1 x.2).1,
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ nonZeroDivisors.ne_zero (d x.1 x.2).2, ?_⟩
  intro x hx
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun z : {z // z ∈ s} ↦ (d z.1 z.2).1)
    (Finset.mem_attach s ⟨x, hx⟩)
  refine ⟨n x hx, q, ?_⟩
  have hmk : x * algebraMap A F (d x hx).1 = algebraMap A F (n x hx) := by
    conv_lhs => arg 1; rw [← hd x hx]
    rw [mul_comm]
    exact IsLocalization.mk'_spec' F (n x hx) (d x hx)
  rw [hq, map_mul, ← mul_assoc, hmk, map_mul]

private theorem smooth_away_of_baseChange_equiv {A A₀ B₀ B₁ B₂ L R : Type u}
    [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing L] [CommRing R] [CommRing B₀]
    [Algebra A L] [Algebra A R]
    [Algebra A B₁] [Algebra B₁ B₂] [Algebra B₂ L] [Algebra B₁ L]
    [IsScalarTower A B₁ L] [IsScalarTower B₁ B₂ L]
    [CommRing A₀] [Algebra A₀ B₀] [Algebra.Smooth A₀ B₀]
    [Algebra A₀ B₁] [Algebra A₀ L] [IsScalarTower A₀ B₁ L]
    (e₂ : (B₂ ⊗[B₁] (B₁ ⊗[A₀] B₀)) ≃ₐ[B₂] (B₂ ⊗[B₁] (B₁ ⊗[A] R))) :
    Algebra.Smooth L (L ⊗[A] R) := by
  let eL₁ : L ⊗[B₂] (B₂ ⊗[B₁] (B₁ ⊗[A₀] B₀)) ≃ₐ[L] L ⊗[A₀] B₀ :=
    (Algebra.TensorProduct.cancelBaseChange B₁ B₂ L L (B₁ ⊗[A₀] B₀)).trans
      (Algebra.TensorProduct.cancelBaseChange A₀ B₁ L L B₀)
  let eL₂ : L ⊗[B₂] (B₂ ⊗[B₁] (B₁ ⊗[A] R)) ≃ₐ[L] L ⊗[A] R :=
    (Algebra.TensorProduct.cancelBaseChange B₁ B₂ L L (B₁ ⊗[A] R)).trans
      (Algebra.TensorProduct.cancelBaseChange A B₁ L L R)
  let eB_ring : (L ⊗[B₂] (B₂ ⊗[B₁] (B₁ ⊗[A₀] B₀))) ≃+*
      (L ⊗[B₂] (B₂ ⊗[B₁] (B₁ ⊗[A] R))) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[B₂] L) e₂).toRingEquiv
  let eB : (L ⊗[B₂] (B₂ ⊗[B₁] (B₁ ⊗[A₀] B₀))) ≃ₐ[L]
      (L ⊗[B₂] (B₂ ⊗[B₁] (B₁ ⊗[A] R))) :=
    AlgEquiv.ofRingEquiv (f := eB_ring) fun l ↦ by
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[B₂] L) e₂) (l ⊗ₜ[B₂] 1) =
        l ⊗ₜ[B₂] 1
      simp
  have _ : Algebra.Smooth L (L ⊗[A₀] B₀) := Algebra.Smooth.baseChange A₀ B₀ L
  exact Algebra.Smooth.of_equiv ((eL₁.symm.trans eB).trans eL₂)

private theorem exists_nonzero_smooth_away_of_smooth_frac {A F R : Type u}
    [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A] [Field F] [Algebra A F]
    [IsFractionRing A F] [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
    (hF : Algebra.Smooth F (F ⊗[A] R)) :
    ∃ a : A, a ≠ 0 ∧ Algebra.Smooth (Localization.Away a) (Localization.Away a ⊗[A] R) := by
  classical
  obtain ⟨A₀, B₀, _, _, hA₀_fg, hB₀_sm, ⟨e₀⟩⟩ :=
    Algebra.Smooth.exists_subalgebra_fg A F (F ⊗[A] R)
  have hAF_inj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  let A' : Subalgebra ℤ F := (IsScalarTower.toAlgHom ℤ A F).range
  let eA : A ≃ₐ[ℤ] A' := AlgEquiv.ofInjective (IsScalarTower.toAlgHom ℤ A F) hAF_inj
  have hA'_fg : A'.FG := by
    obtain ⟨sA, hsA⟩ := ‹Algebra.FiniteType ℤ A›.out
    refine ⟨sA.image (IsScalarTower.toAlgHom ℤ A F), ?_⟩
    rw [Finset.coe_image, ← AlgHom.map_adjoin, hsA, Algebra.map_top]
  obtain ⟨s₀, hs₀⟩ := hA₀_fg
  obtain ⟨a₁, ha₁_ne, ha₁_spec⟩ := exists_denom_prod_mem_adjoin_sub (A := A) (F := F) s₀
  let f₁ : A' := eA a₁
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ ha₁_ne (eA.injective (by simpa [f₁] using h0))
  obtain ⟨B₁, _, _, _, hB₁_fg, hB₁_loc⟩ :=
    AlgebraicGeometry.exists_adjoinInv A' hA'_fg hf₁_ne
  have ha₁_inv_B₁ : (algebraMap A F a₁)⁻¹ ∈ B₁ := by
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := B₁) f₁
    have huf : ((↑u⁻¹ : B₁) : F) * algebraMap A F a₁ = 1 := by
      have h1 : (↑u⁻¹ : B₁) * algebraMap A' B₁ f₁ = 1 := hu ▸ Units.inv_mul u
      have h2 : ((↑u⁻¹ : B₁) : F) * ((algebraMap A' B₁ f₁ : B₁) : F) = 1 := by
        simpa using congrArg (algebraMap B₁ F) h1
      rw [AlgebraicGeometry.subalgebra_coe_algebraMap] at h2
      exact h2
    rw [inv_eq_of_mul_eq_one_right (mul_comm ((↑u⁻¹ : B₁) : F) _ ▸ huf)]
    exact (↑u⁻¹ : B₁).2
  have hmem_B₁ : ∀ c : A, algebraMap A F c ∈ B₁ := fun c ↦ by
    have hc : ((algebraMap A' B₁ (eA c) : B₁) : F) = algebraMap A F c := by
      rw [AlgebraicGeometry.subalgebra_coe_algebraMap]; rfl
    rw [← hc]
    exact (algebraMap A' B₁ (eA c)).2
  have hA₀_le_B₁ : (A₀ : Set F) ⊆ (B₁ : Set F) := by
    intro y hy
    change y ∈ A₀ at hy
    rw [← hs₀] at hy
    refine Algebra.adjoin_induction ?_ (fun c ↦ hmem_B₁ c)
      (fun _ _ _ _ hx hy ↦ B₁.add_mem hx hy) (fun _ _ _ _ hx hy ↦ B₁.mul_mem hx hy) hy
    intro x hx
    obtain ⟨num, q, hxq⟩ := ha₁_spec x hx
    have ha₁F_ne : algebraMap A F a₁ ≠ 0 := (map_ne_zero_iff _ hAF_inj).mpr ha₁_ne
    have hx_eq : x = algebraMap A F (num * q) * (algebraMap A F a₁)⁻¹ := by
      rw [← hxq, mul_assoc, mul_inv_cancel₀ ha₁F_ne, mul_one]
    rw [hx_eq]
    exact B₁.mul_mem (hmem_B₁ _) ha₁_inv_B₁
  let _ : Algebra A₀ B₁ :=
    (RingHom.codRestrict (algebraMap A₀ F) B₁ fun x ↦ hA₀_le_B₁ x.2).toAlgebra
  have _ : IsScalarTower A₀ B₁ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra A B₁ := ((algebraMap A' B₁).comp eA.toRingHom).toAlgebra
  have _ : IsScalarTower A B₁ F := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap A F a = ((algebraMap A' B₁ (eA a) : B₁) : F)
    rw [AlgebraicGeometry.subalgebra_coe_algebraMap]; rfl
  have _ : Algebra.FiniteType A₀ B₀ := inferInstance
  have _ : Algebra.FiniteType B₁ (B₁ ⊗[A₀] B₀) := inferInstance
  have _ : Algebra.FiniteType B₁ (B₁ ⊗[A] R) := inferInstance
  let eF_equiv : F ⊗[B₁] (B₁ ⊗[A₀] B₀) ≃ₐ[F] F ⊗[B₁] (B₁ ⊗[A] R) :=
    (Algebra.TensorProduct.cancelBaseChange A₀ B₁ F F B₀).trans
      (e₀.symm.trans (Algebra.TensorProduct.cancelBaseChange A B₁ F F R).symm)
  obtain ⟨B₂, _, _, _, hB₂_fg, ⟨e₂⟩⟩ :=
    AlgebraicGeometry.exists_algEquiv_baseChange_of_field B₁ hB₁_fg eF_equiv
  obtain ⟨s₂, hs₂⟩ := hB₂_fg
  obtain ⟨a₂, ha₂_ne, ha₂_spec⟩ := exists_denom_prod_mem_adjoin_sub (A := A) (F := F) s₂
  let a : A := a₁ * a₂
  have ha_ne : a ≠ 0 := mul_ne_zero ha₁_ne ha₂_ne
  let L : Type u := Localization.Away a
  have haF_unit : IsUnit (algebraMap A F a) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hAF_inj).mpr ha_ne)
  let ψ : L →ₐ[A] F :=
    { toRingHom := IsLocalization.Away.lift a haF_unit
      commutes' := fun r ↦ IsLocalization.Away.lift_eq a haF_unit r }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) x
    have hrs : ψ (IsLocalization.mk' L r s) * algebraMap A F s.1 = algebraMap A F r := by
      rw [← AlgHom.commutes ψ s.1, ← map_mul, mul_comm (IsLocalization.mk' L r s),
        IsLocalization.mk'_spec', AlgHom.commutes]
    rw [hx, zero_mul] at hrs
    have hr0 : r = 0 := hAF_inj (hrs.symm.trans (map_zero (algebraMap A F)).symm)
    subst hr0
    exact IsLocalization.mk'_zero s
  have ha₂_inv_range : (algebraMap A F a₂)⁻¹ ∈ ψ.toRingHom.range := by
    refine ⟨IsLocalization.Away.invSelf a * algebraMap A L a₁, ?_⟩
    have ha₂F_ne : algebraMap A F a₂ ≠ 0 := (map_ne_zero_iff _ hAF_inj).mpr ha₂_ne
    have ha₁F_ne : algebraMap A F a₁ ≠ 0 := (map_ne_zero_iff _ hAF_inj).mpr ha₁_ne
    change ψ (IsLocalization.Away.invSelf a * algebraMap A L a₁) = (algebraMap A F a₂)⁻¹
    rw [map_mul, AlgHom.commutes]
    have hinv : ψ (IsLocalization.Away.invSelf a) = (algebraMap A F a)⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← AlgHom.commutes ψ a, ← map_mul]
      have h1 : algebraMap A L a * IsLocalization.Away.invSelf a = 1 :=
        IsLocalization.Away.mul_invSelf a
      rw [h1, map_one]
    rw [hinv, show a = a₁ * a₂ from rfl, map_mul]
    field_simp [ha₂F_ne, ha₁F_ne]
  have hB₂_range : (B₂ : Set F) ⊆ ψ.toRingHom.range := by
    intro y hy
    change y ∈ B₂ at hy
    rw [← hs₂] at hy
    refine Algebra.adjoin_induction ?_ (fun z ↦ ⟨algebraMap ℤ L z, by simp⟩)
      (fun _ _ _ _ hx hy ↦ ψ.toRingHom.range.add_mem hx hy)
      (fun _ _ _ _ hx hy ↦ ψ.toRingHom.range.mul_mem hx hy) hy
    intro x hx
    obtain ⟨num, q, hxq⟩ := ha₂_spec x hx
    have ha₂F_ne : algebraMap A F a₂ ≠ 0 := (map_ne_zero_iff _ hAF_inj).mpr ha₂_ne
    have hx_eq : x = algebraMap A F (num * q) * (algebraMap A F a₂)⁻¹ := by
      rw [← hxq, mul_assoc, mul_inv_cancel₀ ha₂F_ne, mul_one]
    rw [hx_eq]
    refine ψ.toRingHom.range.mul_mem ⟨algebraMap A L (num * q), by simp⟩ ha₂_inv_range
  have hspec : ∀ b : B₂, ψ (Classical.choose (hB₂_range b.2)) = b :=
    fun b ↦ Classical.choose_spec (hB₂_range b.2)
  let ι : B₂ →+* L :=
    { toFun := fun b ↦ Classical.choose (hB₂_range b.2)
      map_one' := hψ_inj <| by rw [hspec 1, map_one]; rfl
      map_mul' := fun x y ↦ hψ_inj <| by rw [hspec (x * y), map_mul, hspec x, hspec y]; rfl
      map_zero' := hψ_inj <| by rw [hspec 0, map_zero]; rfl
      map_add' := fun x y ↦ hψ_inj <| by rw [hspec (x + y), map_add, hspec x, hspec y]; rfl }
  have hψι : ∀ b : B₂, ψ (ι b) = b := hspec
  let _ : Algebra B₂ L := ι.toAlgebra
  let _ : Algebra B₁ L := (ι.comp (algebraMap B₁ B₂)).toAlgebra
  let _ : Algebra A₀ L := ((ι.comp (algebraMap B₁ B₂)).comp (algebraMap A₀ B₁)).toAlgebra
  let _ : Algebra A B₂ := ((algebraMap B₁ B₂).comp (algebraMap A B₁)).toAlgebra
  have _ : IsScalarTower B₁ B₂ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A₀ B₁ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A B₁ B₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A B₁ L := IsScalarTower.of_algebraMap_eq fun x ↦ hψ_inj <| by
    change ψ (algebraMap A L x) = ψ (ι (algebraMap B₁ B₂ (algebraMap A B₁ x)))
    rw [AlgHom.commutes, hψι, AlgebraicGeometry.subalgebra_coe_algebraMap]
    exact IsScalarTower.algebraMap_apply A B₁ F x
  exact ⟨a, ha_ne, smooth_away_of_baseChange_equiv (A := A) (A₀ := A₀) (B₀ := B₀)
    (B₁ := B₁) (B₂ := B₂) (L := L) (R := R) e₂⟩

/-- Affine spreading out of smoothness over a finitely generated `ℤ`-subalgebra `A ⊆ K`: if `R`
is a finite-type `A`-algebra such that `K ⊗[A] R` is smooth over `K`, then there exists `a : A`
with `a ≠ 0` such that `Localization.Away a ⊗[A] R` is smooth over `Localization.Away a`. -/
theorem exists_nonzero_smooth_away_of_tensor_field (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) (R : Type u) [CommRing R] [Algebra A R]
    [Algebra.FiniteType A R] (hK : Algebra.Smooth K (K ⊗[A] R)) :
    ∃ a : A, a ≠ 0 ∧ Algebra.Smooth (Localization.Away a) (Localization.Away a ⊗[A] R) := by
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  let _ : Algebra (FractionRing A) K := (fracToField A).toAlgebra
  have _ : IsScalarTower A (FractionRing A) K := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.lift_eq (M := nonZeroDivisors A) (g := algebraMap A K) _ a).symm
  have hF : Algebra.Smooth (FractionRing A) (FractionRing A ⊗[A] R) :=
    smooth_tensor_of_tower (F := FractionRing A) hK
  exact exists_nonzero_smooth_away_of_smooth_frac (F := FractionRing A) hF

/-! ### 3. Generic $F$-Finiteness and Regularity of Closed Fibers -/

private theorem frobenius_finite_of_isFinite_spec {S : Type u} [CommRing S] (p : ℕ)
    [Fact p.Prime] [ExpChar S p] (hp0 : (p : Γ(Spec (.of S), ⊤)) = 0)
    (hfin : IsFinite ((Spec (.of S)).frobenius p hp0)) :
    (_root_.frobenius S p).Finite := by
  have h1 : RingHom.Finite (((Spec (.of S)).frobenius p hp0).appTop.hom) :=
    Scheme.Hom.finite_appTop ((Spec (.of S)).frobenius p hp0)
  let e : S ≃+* Γ(Spec (.of S), ⊤) := (Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv
  have heq : (_root_.frobenius S p) =
      e.symm.toRingHom.comp ((((Spec (.of S)).frobenius p hp0).appTop.hom).comp e.toRingHom) := by
    ext x
    simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, Function.comp_apply,
      RingEquiv.coe_toRingHom]
    rw [Scheme.frobenius_appTop_apply, ← map_pow, e.symm_apply_apply]
    rfl
  rw [heq]
  exact (RingHom.Finite.of_surjective _ e.symm.surjective).comp
    (h1.comp (RingHom.Finite.of_surjective _ e.surjective))

private theorem isFFiniteRegularOfChar_of_smooth_fiber {A : Type u} [CommRing A]
    [Algebra.FiniteType ℤ A] {t : Spec (.of A)} (ht : IsClosed ({t} : Set (Spec (.of A))))
    {Y : Scheme.{u}} (f : Y ⟶ Spec ((Spec (.of A)).residueField t))
    (hf : Smooth f) :
    Y.IsFFiniteRegularOfChar (AlgebraicGeometry.Scheme.specResidueChar t) := by
  let p := AlgebraicGeometry.Scheme.specResidueChar t
  have hp_prime : Nat.Prime p := AlgebraicGeometry.prime_ringChar_residueField_of_isClosed ht
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨hp_fact, fun V hV ↦ ?_⟩
  obtain ⟨y, hy⟩ := hV
  have _ : Nontrivial Γ(Y, V.1) := (Y.evaluation V.1 y hy).hom.domain_nontrivial
  let gV : Spec Γ(Y, V.1) ⟶ Spec ((Spec (.of A)).residueField t) := V.2.fromSpec ≫ f
  have _ : IsOpenImmersion V.2.fromSpec := by
    rw [← V.2.isoSpec_inv_ι]
    infer_instance
  have _ : Smooth f := hf
  have _ : Smooth gV := inferInstance
  have _ : LocallyOfFiniteType gV := inferInstance
  let κ := ↥((Spec (.of A)).residueField t)
  let S := ↥Γ(Y, V.1)
  let _ : Algebra κ S := (Spec.preimage gV).hom.toAlgebra
  have hsm : Algebra.Smooth κ S := by
    rw [← RingHom.smooth_algebraMap]
    change (Spec.preimage gV).hom.Smooth
    rw [← HasRingHomProperty.Spec_iff (P := @Smooth), Spec.map_preimage]
    infer_instance
  have _ : Algebra.FinitePresentation κ S := inferInstance
  have _ : Algebra.FiniteType κ S := inferInstance
  have hnoeth : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing κ S
  have hκp : CharP κ p := ringChar.charP _
  have hchar : CharP S p := (CharP.charP_iff_prime_eq_zero hp_prime).mpr <| by
    rw [← map_natCast (algebraMap κ S) p, CharP.cast_eq_zero, map_zero]
  have _ : ExpChar S p := .prime hp_prime
  have _ : IsRegularRing κ := inferInstance
  have _ : IsRegularRing S := TauCeti.IsRegularRing.of_smooth (R := κ) (S := S)
  have hflat : (_root_.frobenius S p).Flat := TauCeti.IsRegularRing.flat_frobenius p
  obtain ⟨_, hp_zero, hfin⟩ := AlgebraicGeometry.isFinite_frobenius_fiber_of_isClosed ht gV
  exact ⟨hnoeth, hchar, hflat, frobenius_finite_of_isFinite_spec p hp_zero hfin⟩

private theorem smooth_tensor_of_smooth_iso {A R K : Type u} [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K]
    (hsm : Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A K))))) :
    Algebra.Smooth K (K ⊗[A] R) := by
  let e : (K ⊗[A] R) ≃+* (R ⊗[A] K) := (Algebra.TensorProduct.comm A K R).toRingEquiv
  let eIso : Spec (.of (K ⊗[A] R)) ≅ Spec (.of (R ⊗[A] K)) :=
    Scheme.Spec.mapIso e.toCommRingCatIso.symm.op
  have hf_eq : eIso.hom ≫
      (pullbackSpecIso A R K).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
          (Spec.map (CommRingCat.ofHom (algebraMap A K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[A] R))) := by
    rw [pullbackSpecIso_inv_snd, show eIso.hom = Spec.map e.toCommRingCatIso.inv from rfl,
      ← Spec.map_comp]
    congr 1
  have _ : Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A K)))) := hsm
  have hf_sm : Smooth (eIso.hom ≫
      (pullbackSpecIso A R K).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
          (Spec.map (CommRingCat.ofHom (algebraMap A K)))) := inferInstance
  rw [hf_eq, HasRingHomProperty.Spec_iff (P := @Smooth)] at hf_sm
  exact RingHom.smooth_algebraMap.mp hf_sm

private theorem smooth_pullback_snd_of_algebra_smooth {A R L : Type u} [CommRing A] [CommRing R]
    [CommRing L] [Algebra A R] [Algebra A L] (hsm : Algebra.Smooth L (L ⊗[A] R)) :
    Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A L)))) := by
  let e : (L ⊗[A] R) ≃+* (R ⊗[A] L) := (Algebra.TensorProduct.comm A L R).toRingEquiv
  let eIso : Spec (.of (R ⊗[A] L)) ≅ Spec (.of (L ⊗[A] R)) :=
    Scheme.Spec.mapIso e.toCommRingCatIso.op
  have hg_eq : (pullbackSpecIso A R L).hom ≫ eIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[A] R))) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
        (Spec.map (CommRingCat.ofHom (algebraMap A L))) := by
    rw [show eIso.hom = Spec.map e.toCommRingCatIso.hom from rfl, ← Spec.map_comp,
      show (CommRingCat.ofHom (algebraMap L (L ⊗[A] R)) ≫ e.toCommRingCatIso.hom) =
        CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
          L →ₐ[A] R ⊗[A] L).toRingHom by
        ext x; simp [e, Algebra.TensorProduct.algebraMap_apply]]
    change (pullbackSpecIso A R L).hom ≫
        Spec.map (CommRingCat.ofHom ↑(Algebra.TensorProduct.includeRight :
          L →ₐ[A] R ⊗[A] L)) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
        (Spec.map (CommRingCat.ofHom (algebraMap A L)))
    rw [← pullbackSpecIso_inv_snd, Iso.hom_inv_id_assoc]
  have hsm' : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[A] R)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr hsm
  rw [← hg_eq]
  infer_instance

private theorem smooth_pullback_snd_of_factor {X S T B : Scheme.{u}}
    (f : X ⟶ S) (g : B ⟶ S) (k : T ⟶ S) (ψ : B ⟶ T) (hfac : ψ ≫ k = g)
    (hsm : Smooth (pullback.snd f k)) :
    Smooth (pullback.snd f g) := by
  have hpb1 := IsPullback.of_hasPullback f g
  have hpb2 := IsPullback.of_hasPullback f k
  have hcomm : pullback.fst f g ≫ f = (pullback.snd f g ≫ ψ) ≫ k := by
    rw [pullback.condition, Category.assoc, hfac]
  have hpb_top : IsPullback
      (pullback.lift (pullback.fst f g) (pullback.snd f g ≫ ψ) hcomm)
      (pullback.snd f g) (pullback.snd f k) ψ := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) hpb2
    rw [pullback.lift_fst, hfac]
    exact hpb1
  exact smooth_isStableUnderBaseChange.of_isPullback hpb_top hsm

private theorem algebraMap_residueField_ne_zero {A : Type u} [CommRing A] {a : A}
    (t : PrimeSpectrum A) (ht : t ∈ PrimeSpectrum.basicOpen a) :
    algebraMap A t.asIdeal.ResidueField a ≠ 0 := by
  intro h0
  rw [PrimeSpectrum.mem_basicOpen] at ht
  have hq0 : algebraMap A (A ⧸ t.asIdeal) a = 0 :=
    IsFractionRing.injective (A ⧸ t.asIdeal) t.asIdeal.ResidueField <| by
      simpa only [map_zero,
        IsScalarTower.algebraMap_apply A (A ⧸ t.asIdeal) t.asIdeal.ResidueField] using h0
  exact ht (Ideal.Quotient.eq_zero_iff_mem.mp hq0)

private noncomputable def awayToResidueField {A : Type u} [CommRing A] {a : A}
    (t : PrimeSpectrum A) (ht : t ∈ PrimeSpectrum.basicOpen a) :
    Localization.Away a →+* t.asIdeal.ResidueField :=
  IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr (algebraMap_residueField_ne_zero t ht))

private theorem awayToResidueField_comp {A : Type u} [CommRing A] {a : A}
    (t : PrimeSpectrum A) (ht : t ∈ PrimeSpectrum.basicOpen a) :
    (awayToResidueField t ht).comp (algebraMap A (Localization.Away a)) =
      algebraMap A t.asIdeal.ResidueField := by
  ext x
  rw [RingHom.comp_apply]
  exact IsLocalization.Away.lift_eq a
    (isUnit_iff_ne_zero.mpr (algebraMap_residueField_ne_zero t ht)) x

private theorem smooth_pullback_snd_of_smooth_away {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] {a : A} (t : Spec (.of A)) (ht : t ∈ PrimeSpectrum.basicOpen a)
    (hsm : Algebra.Smooth (Localization.Away a) (Localization.Away a ⊗[A] R)) :
    Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      ((Spec (.of A)).fromSpecResidueField t)) := by
  let t' : PrimeSpectrum A := t
  let _ : t'.asIdeal.IsPrime := t'.isPrime
  let ψ_t : Spec ((Spec (.of A)).residueField t) ⟶ Spec (.of (Localization.Away a)) :=
    Spec.map (Scheme.Spec.residueFieldIso (.of A) t).inv ≫
      Spec.map (CommRingCat.ofHom (awayToResidueField t' ht))
  have hfac : ψ_t ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) =
      (Spec (.of A)).fromSpecResidueField t := by
    dsimp [ψ_t]
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      awayToResidueField_comp t' ht, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  have hsm_L :=
    smooth_pullback_snd_of_algebra_smooth (A := A) (R := R) (L := Localization.Away a) hsm
  exact smooth_pullback_snd_of_factor
    (Spec.map (CommRingCat.ofHom (algebraMap A R)))
    ((Spec (.of A)).fromSpecResidueField t)
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
    ψ_t hfac hsm_L

private theorem smooth_pullback_snd_chart_generic {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothVarietyOver K]
    (M : X.ModelOver K A) {U : Scheme.{u}} (u : U ⟶ M.model) [IsOpenImmersion u] :
    Smooth (pullback.snd (u ≫ M.proj) (Spec.map (CommRingCat.ofHom (algebraMap A K)))) := by
  let gK := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hcomm : pullback.fst (u ≫ M.proj) gK ≫ u ≫ M.proj = pullback.snd (u ≫ M.proj) gK ≫ gK :=
    pullback.condition
  let pU : pullback (u ≫ M.proj) gK ⟶ pullback M.proj gK :=
    pullback.lift (pullback.fst (u ≫ M.proj) gK ≫ u) (pullback.snd (u ≫ M.proj) gK)
      (by simpa [Category.assoc] using hcomm)
  have hpU_pb : IsPullback pU (pullback.fst (u ≫ M.proj) gK) (pullback.fst M.proj gK) u := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback M.proj gK).flip
    exact (IsPullback.of_hasPullback (u ≫ M.proj) gK).flip.of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by simp [pU]) (by simp) (by simp) (by simp)
  have _ : IsOpenImmersion pU := MorphismProperty.of_isPullback hpU_pb.flip inferInstance
  have _ : Smooth (X ↘ Spec (.of K)) := inferInstance
  have hp_eq : pU ≫ M.genericIso.hom ≫ (X ↘ Spec (.of K)) = pullback.snd (u ≫ M.proj) gK := by
    rw [M.genericIso_over, pullback.lift_snd]
  rw [← hp_eq]
  infer_instance


/-- **Generic `F`-finiteness and regularity of closed fibers**: for an integral model
`M : X.ModelOver K A` of a smooth variety `X` over a characteristic-zero field `K` over a
finitely generated `ℤ`-subalgebra `A ⊆ K`, there exists `a : A` with `a ≠ 0` such that for every
closed point `t ∈ PrimeSpectrum.basicOpen a`, the fiber `M.fiber t` is `F`-finite and regular of
prime characteristic `specResidueChar t`. -/
theorem exists_basicOpen_isFFiniteRegular_fiber (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        (M.fiber t).IsFFiniteRegularOfChar (AlgebraicGeometry.Scheme.specResidueChar t) := by
  classical
  have _ : CompactSpace M.model := M.compactSpace_model
  have hcov_all : (Set.univ : Set M.model) ⊆
      ⋃ U : M.model.affineOpens, (U.1 : Set M.model) := fun x _ ↦ by
    have hx : x ∈ (⨆ U : M.model.affineOpens, U.1 : M.model.Opens) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    simpa [TopologicalSpace.Opens.mem_iSup] using hx
  obtain ⟨𝒰, h𝒰⟩ := isCompact_univ.elim_finite_subcover
    (fun U : M.model.affineOpens ↦ (U.1 : Set M.model)) (fun U ↦ U.1.isOpen) hcov_all
  have h𝒰_top : ⨆ U ∈ 𝒰, U.1 = ⊤ := le_antisymm le_top fun x _ ↦ by
    obtain ⟨U, hU_mem, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰 (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, TopologicalSpace.Opens.mem_iSup.mpr ⟨hU_mem, hxU⟩⟩
  have hchart : ∀ U : 𝒰, ∃ a_U : A, a_U ≠ 0 ∧
      ∀ t : Spec (.of A), t ∈ PrimeSpectrum.basicOpen a_U →
        Smooth (pullback.snd (U.1.1.ι ≫ M.proj) ((Spec (.of A)).fromSpecResidueField t)) := by
    intro U
    let R_U : Type u := ↥Γ(M.model, U.1.1)
    let e_U : U.1.1.toScheme ≅ Spec (.of R_U) := U.1.2.isoSpec
    let m_U : Spec (.of R_U) ⟶ Spec (.of A) := e_U.inv ≫ U.1.1.ι ≫ M.proj
    have _ : LocallyOfFiniteType m_U := inferInstance
    let _ : Algebra A R_U := (Spec.preimage m_U).hom.toAlgebra
    have hm_U : Spec.map (CommRingCat.ofHom (algebraMap A R_U)) = m_U := Spec.map_preimage m_U
    have hft : Algebra.FiniteType A R_U := by
      rw [← RingHom.finiteType_algebraMap]
      change (Spec.preimage m_U).hom.FiniteType
      rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
      infer_instance
    let gK := Spec.map (CommRingCat.ofHom (algebraMap A K))
    have hK_pb : Smooth (pullback.snd m_U gK) := by
      have hcov_pb := smooth_pullback_snd_chart_generic M U.1.1.ι
      let hpb_m : IsPullback (pullback.fst m_U gK ≫ e_U.inv)
          (pullback.snd m_U gK) (U.1.1.ι ≫ M.proj) gK :=
        (IsPullback.of_hasPullback m_U gK).of_iso (Iso.refl _)
          e_U.symm (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) (by simp [m_U]) (by simp)
      let iso_pb : pullback m_U gK ≅ pullback (U.1.1.ι ≫ M.proj) gK := hpb_m.isoPullback
      have heq : iso_pb.hom ≫ pullback.snd (U.1.1.ι ≫ M.proj) gK = pullback.snd m_U gK := by
        dsimp [iso_pb]
        rw [IsPullback.isoPullback_hom_snd]
      rw [← heq]
      infer_instance
    rw [← hm_U] at hK_pb
    have hK_alg : Algebra.Smooth K (K ⊗[A] R_U) := smooth_tensor_of_smooth_iso hK_pb
    obtain ⟨a_U, ha_U_ne, ha_U_sm⟩ :=
      exists_nonzero_smooth_away_of_tensor_field K hA R_U hK_alg
    refine ⟨a_U, ha_U_ne, fun t ht_mem ↦ ?_⟩
    have hm_sm := smooth_pullback_snd_of_smooth_away t ht_mem ha_U_sm
    rw [hm_U] at hm_sm
    let gt := (Spec (.of A)).fromSpecResidueField t
    let hpb_t : IsPullback (pullback.fst (U.1.1.ι ≫ M.proj) gt ≫ e_U.hom)
        (pullback.snd (U.1.1.ι ≫ M.proj) gt) m_U gt :=
      (IsPullback.of_hasPullback (U.1.1.ι ≫ M.proj) gt).of_iso (Iso.refl _) e_U (Iso.refl _)
        (Iso.refl _) (by simp) (by simp) (by simp [m_U]) (by simp)
    let iso_t : pullback (U.1.1.ι ≫ M.proj) gt ≅ pullback m_U gt := hpb_t.isoPullback
    have heq_t : iso_t.hom ≫ pullback.snd m_U gt = pullback.snd (U.1.1.ι ≫ M.proj) gt := by
      dsimp [iso_t]
      rw [IsPullback.isoPullback_hom_snd]
    rw [← heq_t]
    infer_instance
  choose a_U ha_U_ne ha_U_sm using hchart
  let a : A := Finset.univ.prod a_U
  have ha_ne : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun U _ ↦ ha_U_ne U
  refine ⟨a, ha_ne, fun t ht_closed ht_mem ↦ ?_⟩
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have hfiber_sm : Smooth (M.proj.fiberToSpecResidueField t) := by
    have _ := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
    let cov_t : 𝒰 → (M.fiber t).Opens := fun U ↦ M.proj.fiberι t ⁻¹ᵁ U.1.1
    have hcov_t_top : iSup cov_t = ⊤ := by
      change (⨆ U : 𝒰, M.proj.fiberι t ⁻¹ᵁ U.1.1) = ⊤
      rw [← Scheme.Hom.preimage_iSup, show (⨆ U : 𝒰, U.1.1) = ⊤ from by
        simpa [iSup_subtype] using h𝒰_top, Scheme.Hom.preimage_top]
    refine IsZariskiLocalAtSource.of_iSup_eq_top cov_t hcov_t_top fun U ↦ ?_
    have htU : t ∈ PrimeSpectrum.basicOpen (a_U U) := by
      let t' : PrimeSpectrum A := t
      have ht' : t' ∈ PrimeSpectrum.basicOpen a := ht_mem
      change t' ∈ PrimeSpectrum.basicOpen (a_U U)
      rw [PrimeSpectrum.mem_basicOpen] at ht' ⊢
      intro hmem
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem a_U (Finset.mem_univ U)
      rw [show a = a_U U * q from hq] at ht'
      exact ht' (t'.asIdeal.mul_mem_right q hmem)
    have hpbU : IsPullback (M.proj.fiberι t ∣_ U.1.1)
        ((cov_t U).ι ≫ M.proj.fiberToSpecResidueField t)
        (U.1.1.ι ≫ M.proj) ((Spec (.of A)).fromSpecResidueField t) := by
      have h1 := isPullback_morphismRestrict (M.proj.fiberι t) U.1.1
      have h2 := IsPullback.of_hasPullback M.proj ((Spec (.of A)).fromSpecResidueField t)
      exact h1.paste_vert h2
    have hcomp_iso : (cov_t U).ι ≫ M.proj.fiberToSpecResidueField t =
        (hpbU.isoPullback).hom ≫
          pullback.snd (U.1.1.ι ≫ M.proj) ((Spec (.of A)).fromSpecResidueField t) := by
      rw [IsPullback.isoPullback_hom_snd]
    rw [hcomp_iso]
    have _ : IsIso (hpbU.isoPullback).hom := inferInstance
    have _ := ha_U_sm U t htU
    infer_instance
  exact isFFiniteRegularOfChar_of_smooth_fiber ht_closed (M.proj.fiberToSpecResidueField t)
    hfiber_sm

/-! ### 4. Concrete Application on the Affine Line over `ℚ` -/

private noncomputable def polyTensorBaseChangeEquiv (A K : Type*) [CommRing A] [CommRing K]
    [Algebra A K] :
    (K ⊗[A] A[X]) ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (Algebra.ofId K K[X])
      (Polynomial.mapAlgHom (Algebra.ofId A K))
      fun _ _ ↦ Commute.all _ _)
    (Polynomial.aeval ((1 : K) ⊗ₜ[A] (Polynomial.X : A[X])))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, AlgHom.id_apply,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change (Polynomial.map (algebraMap A K) Polynomial.X : K[X]) = Polynomial.X
      simp)
    (by
      apply Algebra.TensorProduct.ext'
      intro k p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        change (Polynomial.aeval ((1 : K) ⊗ₜ[A] (Polynomial.X : A[X]))) _ = _ at hp hq ⊢
        rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
        rfl
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply]
        rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        change (Polynomial.aeval ((1 : K) ⊗ₜ[A] (Polynomial.X : A[X])))
          (Polynomial.C k * Polynomial.map (algebraMap A K) (Polynomial.C a * Polynomial.X ^ n)) = _
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
          one_mul, map_smul, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_pow, one_pow]
        simp only [Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm k, ← Algebra.smul_def,
          TensorProduct.smul_tmul, Algebra.smul_def, Polynomial.algebraMap_eq])

private lemma polyTensorBaseChangeEquiv_symm_C (A K : Type*) [CommRing A] [CommRing K]
    [Algebra A K] (k : K) :
    (polyTensorBaseChangeEquiv A K).symm (Polynomial.C k) = k ⊗ₜ[A] 1 := by
  change Polynomial.aeval ((1 : K) ⊗ₜ[A] (Polynomial.X : A[X])) (Polynomial.C k) = k ⊗ₜ[A] 1
  rw [Polynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

private noncomputable def affineLineModelOverSpec (A K : Type u) [CommRing A] [CommRing K]
    [Algebra A K] :
    let X : Scheme := Spec (.of K[X])
    let _ : X.Over (Spec (.of K)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap K K[X]))⟩
    let proj : Spec (.of A[X]) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A A[X]))
    { genericIso : pullback proj (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≅ X //
      genericIso.hom ≫ (X ↘ Spec (.of K)) = pullback.snd _ _ } := by
  intro X _ proj
  let eRing : (A[X] ⊗[A] K) ≃+* K[X] :=
    ((Algebra.TensorProduct.comm A A[X] K).toRingEquiv).trans
      (polyTensorBaseChangeEquiv A K).toRingEquiv
  let eSpec : Spec (.of (A[X] ⊗[A] K)) ≅ X :=
    Scheme.Spec.mapIso eRing.toCommRingCatIso.symm.op
  let genericIso : pullback proj (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≅ X :=
    (pullbackSpecIso A A[X] K).trans eSpec
  refine ⟨genericIso, ?_⟩
  rw [show genericIso.hom = (pullbackSpecIso A A[X] K).hom ≫ eSpec.hom from rfl, Category.assoc]
  have heq : eSpec.hom ≫ (X ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom ↑(Algebra.TensorProduct.includeRight :
        K →ₐ[A] A[X] ⊗[A] K)) := by
    have hcomp : (CommRingCat.ofHom (algebraMap K K[X])) ≫ eRing.toCommRingCatIso.inv =
        CommRingCat.ofHom ↑(Algebra.TensorProduct.includeRight : K →ₐ[A] A[X] ⊗[A] K) := by
      ext k
      change eRing.symm (Polynomial.C k) = (1 : A[X]) ⊗ₜ[A] k
      change (Algebra.TensorProduct.comm A A[X] K).symm
        ((polyTensorBaseChangeEquiv A K).symm (Polynomial.C k)) = (1 : A[X]) ⊗ₜ[A] k
      rw [polyTensorBaseChangeEquiv_symm_C, Algebra.TensorProduct.comm_symm_tmul]
    calc eSpec.hom ≫ (X ↘ Spec (.of K))
        = Spec.map eRing.toCommRingCatIso.inv ≫
            Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := rfl
      _ = Spec.map (CommRingCat.ofHom (algebraMap K K[X]) ≫ eRing.toCommRingCatIso.inv) := by
            rw [← Spec.map_comp]
      _ = Spec.map (CommRingCat.ofHom ↑(Algebra.TensorProduct.includeRight :
            K →ₐ[A] A[X] ⊗[A] K)) := by rw [hcomp]
  rw [heq, ← pullbackSpecIso_inv_snd, Iso.hom_inv_id_assoc]

/-- Concrete positive theorem on `𝔸¹_ℚ = Spec (.of ℚ[X])` modeled over `⊥ : Subalgebra ℤ ℚ`
(`≅ ℤ`): the standard affine line model `Spec (.of ℤ[X])` has `F`-finite regular closed fibers
of prime characteristic `specResidueChar t` at every closed point `t ∈ D(1) ⊆ Spec (.of ℤ)`. -/
theorem spec_rat_affineLine_model_isFFiniteRegular :
    let A : Subalgebra ℤ ℚ := ⊥
    let X : Scheme.{0} := Spec (.of ℚ[X])
    let _ : X.Over (Spec (.of ℚ)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))⟩
    ∃ M : X.ModelOver ℚ A,
      M.model = Spec (.of A[X]) ∧
      ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
        t ∈ PrimeSpectrum.basicOpen (1 : A) →
        (M.fiber t).IsFFiniteRegularOfChar (AlgebraicGeometry.Scheme.specResidueChar t) := by
  let A : Subalgebra ℤ ℚ := ⊥
  let X : Scheme.{0} := Spec (.of ℚ[X])
  let _ : X.Over (Spec (.of ℚ)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))⟩
  let proj : Spec (.of A[X]) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A A[X]))
  have _ : LocallyOfFiniteType proj := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change (algebraMap A A[X]).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  have _ : QuasiCompact proj := inferInstance
  obtain ⟨genericIso, h_over⟩ := affineLineModelOverSpec A ℚ
  let M : X.ModelOver ℚ A :=
    { model := Spec (.of A[X])
      proj := proj
      genericIso := genericIso
      genericIso_over := h_over }
  refine ⟨M, rfl, fun t ht _ ↦ ?_⟩
  have _ : Algebra.FiniteType ℤ A := ⟨∅, by simp [A]⟩
  have hsm_A : Algebra.Smooth A A[X] := ⟨Algebra.FormallySmooth.polynomial A, inferInstance⟩
  have hsm_proj : Smooth proj := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    change (algebraMap A A[X]).Smooth
    rw [RingHom.smooth_algebraMap]
    exact hsm_A
  have hfiber_sm : Smooth (M.proj.fiberToSpecResidueField t) := by
    change Smooth (pullback.snd proj ((Spec (.of A)).fromSpecResidueField t))
    exact smooth_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback proj ((Spec (.of A)).fromSpecResidueField t)) hsm_proj
  exact isFFiniteRegularOfChar_of_smooth_fiber ht (M.proj.fiberToSpecResidueField t) hfiber_sm

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
