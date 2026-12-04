/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Module.LeftPerfect
public import PaperLib.RingTheory.Coherent.Semihereditary
public import PaperLib.RingTheory.Idempotents.Baer
public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import PaperLib.RingTheory.Semisimple.Homological
public import TauCeti.Algebra.Module.CharacterModule.MulOpposite

import TauCeti.Algebra.Module.CharacterModule.Range
import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Projective Characterizations of Baer and Rickart (p.p.) Rings, Lambek's Criterion, and Small's
Theorem

Building on the canonical Baer and p.p. (Rickart) ring classes `Ring.IsBaer`, `Ring.IsLeftPP`,
and `Ring.IsRightPP` from `PaperLib.RingTheory.Idempotents.Baer`, this module establishes
projective ideal characterizations, idempotent intersection closure, Lambek's character-module
criterion for flatness, quotient injectivity over hereditary rings, and Lance Small's theorems on
semilocal p.p. rings and one-sided perfect hereditary rings:

1. **Idempotent annihilators, complements, and opposite p.p. duality**:
   `Ring.leftAnnihilator_singleton_idempotent`, `Ring.rightAnnihilator_singleton_idempotent`,
   `IsIdempotentElem.isCompl_span_one_sub`, `IsIdempotentElem.isCompl_span_mulOpposite_one_sub`,
   and `Ring.isRightPP_iff_isLeftPP_mulOpposite`.
2. **Projective principal ideals, semihereditariness, and idempotent intersections**: projective
   principal-ideal characterizations of left and right p.p. (Rickart) rings
   (`Ring.isLeftPP_iff_forall_projective_principal`,
   `Ring.isRightPP_iff_forall_projective_principal`), implications from semihereditariness
   (`Ring.IsSemihereditary.toIsLeftPP`, `Ring.IsSemihereditary.isRightPP_of_mulOpposite`), and
   closure of idempotent-generated right ideals under binary intersection in right p.p. rings
   (`Ring.IsRightPP.exists_isIdempotentElem_inf`).
3. **Semilocal collapse (Small's theorem)**: absence of infinite orthogonal idempotent sequences
   in semilocal rings (`IsSemilocalRing.not_exists_isOrthogonalIdempotentSeq`), construction of
   orthogonal idempotents from strictly descending idempotent right-ideal chains
   (`Ring.exists_isOrthogonalIdempotentSeq_of_strictAnti_idempotent_right_chain`), and Small's
   theorem that every semilocal right p.p. ring is Baer and left p.p.
   (`IsSemilocalRing.isBaer_of_isRightPP`, `IsSemilocalRing.isLeftPP_of_isRightPP`).
4. **Lambek's criterion, hereditary quotients, and Small's Corollary 2**: sufficiency of
   `Module.Injective Rᵐᵒᵖ (CharacterModule M)` for `Module.IsFlat R M`
   (`Module.isFlat_of_injective_characterModule`), preservation of injectivity under quotients
   over left hereditary rings (`Module.Injective.of_surjective_of_isHereditary`), and Small's
   theorem that a right perfect right p.p. ring is semiprimary and left p.p.
   (`Ring.IsLeftPerfect.isSemiprimaryRing_of_isRightPP`), whence every right perfect, right
   hereditary ring is left hereditary
   (`Ring.IsLeftPerfect.isHereditary_of_isHereditary_mulOpposite`).
5. **Non-vacuity and sharpness witnesses**: every ring without zero divisors is Baer
   (`Ring.isBaer_of_noZeroDivisors`), `ℤ` is both left and right p.p. (`Ring.isRightPP_int`,
   `Ring.isLeftPP_int`), whereas `ZMod 4` is neither right p.p., nor left p.p., nor Baer
   (`Ring.not_isRightPP_zmod_four`, `Ring.not_isLeftPP_zmod_four`, `Ring.not_isBaer_zmod_four`).

All declarations are proved under standard Lean axioms.

## Main results

* Idempotent annihilators & complements: `Ring.leftAnnihilator_singleton_idempotent`,
  `Ring.rightAnnihilator_singleton_idempotent`, `IsIdempotentElem.isCompl_span_one_sub`,
  `IsIdempotentElem.isCompl_span_mulOpposite_one_sub`, `Ring.isRightPP_iff_isLeftPP_mulOpposite`.
* Projective characterization & semilocal collapse:
  `Ring.isLeftPP_iff_forall_projective_principal`,
  `Ring.isRightPP_iff_forall_projective_principal`, `Ring.IsSemihereditary.toIsLeftPP`,
  `Ring.IsSemihereditary.isRightPP_of_mulOpposite`, `Ring.IsRightPP.exists_isIdempotentElem_inf`,
  `IsSemilocalRing.not_exists_isOrthogonalIdempotentSeq`,
  `Ring.exists_isOrthogonalIdempotentSeq_of_strictAnti_idempotent_right_chain`,
  `IsSemilocalRing.isBaer_of_isRightPP`, `IsSemilocalRing.isLeftPP_of_isRightPP`.
* Flatness, injectivity, Small's Corollary 2, & witnesses:
  `Module.isFlat_of_injective_characterModule`, `Module.Injective.of_surjective_of_isHereditary`,
  `Ring.IsLeftPerfect.isSemiprimaryRing_of_isRightPP`,
  `Ring.IsLeftPerfect.isHereditary_of_isHereditary_mulOpposite`,
  `Ring.isBaer_of_noZeroDivisors`, `Ring.isRightPP_int`, `Ring.isLeftPP_int`,
  `Ring.not_isRightPP_zmod_four`, `Ring.not_isLeftPP_zmod_four`, `Ring.not_isBaer_zmod_four`.

## References

* I. Kaplansky, *Rings of Operators*, University of Chicago lecture notes (1956); W. A. Benjamin,
  1968.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  ISBN 978-1-4612-6802-4, doi:10.1007/978-1-4612-0525-8.
* J. Lambek, *A Module is Flat if and Only if its Character Module is Injective*, Canadian
  Mathematical Bulletin 7 (1964), 237–243, doi:10.4153/CMB-1964-021-9.
* L. W. Small, *Orders in Artinian rings*, Journal of Algebra 4(1) (1966), 13–41,
  doi:10.1016/0021-8693(66)90047-0.
-/

public section

universe u

/-! ### 1. Idempotent annihilators, complements, and opposite p.p. duality -/

namespace Ring

section IdempotentAnnihilators

variable {R : Type u} [Ring R]

/-- The left annihilator of an idempotent `e` is the principal left ideal `R (1 - e)`. -/
theorem leftAnnihilator_singleton_idempotent {e : R} (he : IsIdempotentElem e) :
    leftAnnihilator ({e} : Set R) = Ideal.span ({1 - e} : Set R) := by
  ext x
  rw [mem_leftAnnihilator, TauCeti.mem_span_singleton_iff_mul_eq_self he.one_sub]
  simp only [Set.mem_singleton_iff, forall_eq, mul_sub, mul_one]
  exact ⟨fun h ↦ by rw [h, sub_zero], fun h ↦ sub_eq_self.mp h⟩

/-- The right annihilator of an idempotent `e` is the principal right ideal `(1 - e) R`. -/
theorem rightAnnihilator_singleton_idempotent {e : R} (he : IsIdempotentElem e) :
    rightAnnihilator ({e} : Set R) = Submodule.span Rᵐᵒᵖ ({1 - e} : Set R) := by
  ext x
  rw [mem_rightAnnihilator, mem_span_singleton_op_iff_mul_eq_self he.one_sub]
  simp only [Set.mem_singleton_iff, forall_eq, sub_mul, one_mul]
  exact ⟨fun h ↦ by rw [h, sub_zero], fun h ↦ sub_eq_self.mp h⟩

/-- Opposite-ring duality for p.p. rings: `R` is right p.p. (right Rickart) if and only if
`Rᵐᵒᵖ` is left p.p. (left Rickart). -/
theorem isRightPP_iff_isLeftPP_mulOpposite : IsRightPP R ↔ IsLeftPP Rᵐᵒᵖ :=
  (RingEquiv.opOp R).isRightPP_iff.trans isLeftPP_iff_isRightPP_mulOpposite.symm

end IdempotentAnnihilators

end Ring

namespace IsIdempotentElem

variable {R : Type u} [Ring R]

/-- The principal left ideals `R e` and `R (1 - e)` generated by an idempotent `e` are
complementary in `R`. -/
theorem isCompl_span_one_sub {e : R} (he : IsIdempotentElem e) :
    IsCompl (Ideal.span ({e} : Set R)) (Ideal.span ({1 - e} : Set R)) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · have hxe := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx₁
    have hx1 := (TauCeti.mem_span_singleton_iff_mul_eq_self he.one_sub).mp hx₂
    rw [Ideal.mem_bot, ← hx1, ← hxe, mul_assoc, he.mul_one_sub_self, mul_zero]
  · rw [Submodule.mem_sup]
    exact ⟨x * e, Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩,
      x * (1 - e), Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩, by noncomm_ring⟩

/-- The principal right ideals `e R` and `(1 - e) R` generated by an idempotent `e` are
complementary in `R`. -/
theorem isCompl_span_mulOpposite_one_sub {e : R} (he : IsIdempotentElem e) :
    IsCompl (Submodule.span Rᵐᵒᵖ ({e} : Set R)) (Submodule.span Rᵐᵒᵖ ({1 - e} : Set R)) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · have hxe := (Ring.mem_span_singleton_op_iff_mul_eq_self he).mp hx₁
    have hx1 := (Ring.mem_span_singleton_op_iff_mul_eq_self he.one_sub).mp hx₂
    rw [Submodule.mem_bot, ← hx1, ← hxe, ← mul_assoc, he.one_sub_mul_self, zero_mul]
  · rw [Submodule.mem_sup]
    exact ⟨e * x, Submodule.mem_span_singleton.mpr ⟨MulOpposite.op x, rfl⟩,
      (1 - e) * x, Submodule.mem_span_singleton.mpr ⟨MulOpposite.op x, rfl⟩, by noncomm_ring⟩

end IsIdempotentElem

/-! ### 2. Projective principal-ideal characterizations and idempotent intersections -/

namespace Ring

section CoreBaerRickart

variable {R : Type u} [Ring R]

private lemma toSpanSingleton_surjective (a : R) :
    Function.Surjective
      (LinearMap.toSpanSingleton R (Ideal.span ({a} : Set R))
        ⟨a, Ideal.mem_span_singleton_self a⟩) := fun ⟨_, hx⟩ ↦ by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  exact ⟨r, Subtype.ext rfl⟩

/-- A ring `R` is left p.p. (left Rickart) if and only if every principal left ideal
`Ideal.span {a}` is a projective left `R`-module. -/
theorem isLeftPP_iff_forall_projective_principal :
    IsLeftPP R ↔ ∀ a : R, Module.Projective R (Ideal.span ({a} : Set R)) := by
  rw [isLeftPP_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨e, he, hspan⟩ := h a
    let φ : R →ₗ[R] (Ideal.span ({a} : Set R) : Ideal R) :=
      LinearMap.toSpanSingleton R (Ideal.span ({a} : Set R)) ⟨a, Ideal.mem_span_singleton_self a⟩
    have hφ_surj : Function.Surjective φ := toSpanSingleton_surjective a
    have hker : LinearMap.ker φ = Ideal.span ({e} : Set R) := by
      rw [← hspan]; ext r
      rw [LinearMap.mem_ker, mem_leftAnnihilator]
      simp only [Set.mem_singleton_iff, forall_eq]
      exact ⟨fun hr ↦ congrArg Subtype.val hr, fun hr ↦ Subtype.ext hr⟩
    let ψ : (Ideal.span ({1 - e} : Set R) : Ideal R) →ₗ[R]
        (Ideal.span ({a} : Set R) : Ideal R) :=
      φ.comp (Ideal.span ({1 - e} : Set R) : Ideal R).subtype
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, hx⟩ hfx
      have hx_ker : x ∈ LinearMap.ker φ := LinearMap.mem_ker.mp hfx
      rw [hker] at hx_ker
      exact Subtype.ext (Ideal.mem_bot.mp (he.isCompl_span_one_sub.disjoint.le_bot ⟨hx_ker, hx⟩))
    have hψ_surj : Function.Surjective ψ := fun y ↦ by
      obtain ⟨r, rfl⟩ := hφ_surj y
      have hre : r * e ∈ LinearMap.ker φ := hker ▸ Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
      refine ⟨⟨r * (1 - e), Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩, ?_⟩
      change φ (r * (1 - e)) = φ r
      rw [show r * (1 - e) = r - r * e by noncomm_ring, map_sub, LinearMap.mem_ker.mp hre,
        sub_zero]
    have : Module.Projective R (Ideal.span ({1 - e} : Set R) : Ideal R) :=
      he.one_sub.projective_span_singleton
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  · have : Module.Projective R (Ideal.span ({a} : Set R) : Ideal R) := h a
    let φ : R →ₗ[R] (Ideal.span ({a} : Set R) : Ideal R) :=
      LinearMap.toSpanSingleton R (Ideal.span ({a} : Set R)) ⟨a, Ideal.mem_span_singleton_self a⟩
    have hφ_surj : Function.Surjective φ := toSpanSingleton_surjective a
    obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id hφ_surj
    let u : R →ₗ[R] R := LinearMap.id - s.comp φ
    let e : R := u 1
    have hu_apply (r : R) : u r = r * e := by simpa [e, smul_eq_mul] using u.map_smul r (1 : R)
    have hu_idem : u.comp u = u := LinearMap.ext fun r ↦ by
      have hφs : φ (s (φ r)) = φ r := DFunLike.congr_fun hs (φ r)
      simp only [u, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
        hφs, sub_self, sub_zero]
    have he_idem : IsIdempotentElem e := by
      change e * e = e; rw [← hu_apply e]; exact DFunLike.congr_fun hu_idem 1
    have hφe : φ e = 0 := by
      have h1 : φ (s (φ 1)) = φ 1 := DFunLike.congr_fun hs (φ 1)
      change φ (1 - s (φ 1)) = 0; rw [map_sub, h1, sub_self]
    refine ⟨e, he_idem, ?_⟩
    ext r
    rw [mem_leftAnnihilator, TauCeti.mem_span_singleton_iff_mul_eq_self he_idem]
    simp only [Set.mem_singleton_iff, forall_eq]
    refine ⟨fun hra ↦ ?_, fun hre ↦ ?_⟩
    · have hφr : φ r = 0 := Subtype.ext (by simpa [φ, smul_eq_mul] using hra)
      rw [← hu_apply r]; simp [u, hφr]
    · have hφ_re : φ (r * e) = 0 := by change φ (r • e) = 0; rw [map_smul, hφe, smul_zero]
      rw [hre] at hφ_re; exact congrArg Subtype.val hφ_re

/-- A ring `R` is right p.p. (right Rickart) if and only if every principal right ideal
`Submodule.span Rᵐᵒᵖ {a}` is a projective `Rᵐᵒᵖ`-module. -/
theorem isRightPP_iff_forall_projective_principal :
    IsRightPP R ↔ ∀ a : R, Module.Projective Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ ({a} : Set R)) := by
  rw [isRightPP_iff_isLeftPP_mulOpposite, isLeftPP_iff_forall_projective_principal]
  let equivOp : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
  refine ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩
  · have := h (MulOpposite.op a)
    have hmap : (Submodule.span Rᵐᵒᵖ ({a} : Set R)).map equivOp.toLinearMap =
        (Ideal.span ({MulOpposite.op a} : Set Rᵐᵒᵖ) : Ideal Rᵐᵒᵖ) := by
      rw [Submodule.map_span, Set.image_singleton]; rfl
    exact Module.Projective.of_equiv ((Submodule.equivMapOfInjective equivOp.toLinearMap
      equivOp.injective (Submodule.span Rᵐᵒᵖ ({a} : Set R))).trans
        (LinearEquiv.ofEq _ _ hmap)).symm
  · have := h b.unop
    have hmap : (Submodule.span Rᵐᵒᵖ ({b.unop} : Set R)).map equivOp.toLinearMap =
        (Ideal.span ({b} : Set Rᵐᵒᵖ) : Ideal Rᵐᵒᵖ) := by
      rw [Submodule.map_span, Set.image_singleton]
      change Submodule.span Rᵐᵒᵖ ({MulOpposite.op b.unop} : Set Rᵐᵒᵖ) = _
      rw [MulOpposite.op_unop]
    exact Module.Projective.of_equiv ((Submodule.equivMapOfInjective equivOp.toLinearMap
      equivOp.injective (Submodule.span Rᵐᵒᵖ ({b.unop} : Set R))).trans
        (LinearEquiv.ofEq _ _ hmap))

/-- Every left semihereditary ring is left p.p. (left Rickart). -/
instance (priority := 100) IsSemihereditary.toIsLeftPP [h : IsSemihereditary R] :
    IsLeftPP R :=
  isLeftPP_iff_forall_projective_principal.mpr fun a ↦
    (isSemihereditary_iff_forall_fg_ideal_projective.mp h) (Submodule.fg_span_singleton a)

/-- If `Rᵐᵒᵖ` is left semihereditary (that is, `R` is right semihereditary), then `R` is right
p.p. (right Rickart). -/
theorem IsSemihereditary.isRightPP_of_mulOpposite [IsSemihereditary Rᵐᵒᵖ] :
    IsRightPP R :=
  isRightPP_iff_isLeftPP_mulOpposite.mpr inferInstance

/-- In a right p.p. (right Rickart) ring `R`, the intersection of any two idempotent-generated
principal right ideals is again generated by an idempotent. -/
theorem IsRightPP.exists_isIdempotentElem_inf [hR : IsRightPP R] {e₁ e₂ : R}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) :
    ∃ h : R, IsIdempotentElem h ∧
      Submodule.span Rᵐᵒᵖ ({e₁} : Set R) ⊓ Submodule.span Rᵐᵒᵖ ({e₂} : Set R) =
        Submodule.span Rᵐᵒᵖ ({h} : Set R) := by
  let J₁ : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ ({e₁} : Set R)
  let J₂ : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ ({e₂} : Set R)
  let J₃ : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ ({(1 - e₂) * e₁} : Set R)
  let f : J₁ →ₗ[Rᵐᵒᵖ] J₃ :=
    { toFun := fun x ↦ ⟨(1 - e₂) * x.1, by
        have hx := (mem_span_singleton_op_iff_mul_eq_self he₁).mp x.2
        refine Submodule.mem_span_singleton.mpr ⟨MulOpposite.op x.1, ?_⟩
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc, hx]⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add (1 - e₂) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (by
        change (1 - e₂) * (x.1 * r.unop) = ((1 - e₂) * x.1) * r.unop
        rw [mul_assoc]) }
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨⟨e₁ * q.unop, Submodule.mem_span_singleton.mpr ⟨q, rfl⟩⟩, Subtype.ext ?_⟩
    change (1 - e₂) * (e₁ * q.unop) = y
    rw [← mul_assoc]; exact hq
  have : Module.Projective Rᵐᵒᵖ J₃ :=
    (isRightPP_iff_forall_projective_principal.mp hR) ((1 - e₂) * e₁)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf_surj
  let p : J₁ →ₗ[Rᵐᵒᵖ] J₁ := LinearMap.id - s.comp f
  let e₁' : J₁ := ⟨e₁, Submodule.mem_span_singleton_self e₁⟩
  let h : R := (p e₁' : R)
  have hp_apply (x : J₁) : (p x : R) = h * x.1 := by
    have hx_smul : (MulOpposite.op x.1) • e₁' = x := Subtype.ext <|
      (mem_span_singleton_op_iff_mul_eq_self he₁).mp x.2
    conv_lhs => rw [← hx_smul, p.map_smul]
    rw [Submodule.coe_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hfp (x : J₁) : f (p x) = 0 := by
    have hfx : f (s (f x)) = f x := DFunLike.congr_fun hs (f x)
    change f (x - s (f x)) = 0; rw [map_sub, hfx, sub_self]
  have hh_idem : IsIdempotentElem h := by
    change h * h = h; rw [← hp_apply (p e₁')]
    have hpp : p (p e₁') = p e₁' := by
      dsimp only [p]
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hfp e₁', map_zero,
        sub_zero]
    exact congrArg Subtype.val hpp
  have hh_mem1 : h ∈ J₁ := (p e₁').2
  have hh_mem2 : h ∈ J₂ := by
    rw [mem_span_singleton_op_iff_mul_eq_self he₂]
    have h0 : (1 - e₂) * h = 0 := congrArg Subtype.val (hfp e₁')
    rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm
  refine ⟨h, hh_idem, le_antisymm ?_
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hh_mem1, hh_mem2⟩))⟩
  intro y ⟨hy₁, hy₂⟩
  rw [mem_span_singleton_op_iff_mul_eq_self hh_idem]
  have hy2_mul := (mem_span_singleton_op_iff_mul_eq_self he₂).mp hy₂
  let y' : J₁ := ⟨y, hy₁⟩
  have hfy : f y' = 0 := Subtype.ext <| by
    change (1 - e₂) * y = 0; rw [sub_mul, one_mul, hy2_mul, sub_self]
  have hpy : p y' = y' := by
    dsimp only [p]
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hfy, map_zero, sub_zero]
  exact (hp_apply y').symm.trans (congrArg Subtype.val hpy)

end CoreBaerRickart

end Ring

/-! ### 3. Small's theorem for semilocal right p.p. rings -/

section SemilocalBaerRickart

variable {R : Type u} [Ring R]

/-- A semilocal ring `R` admits no infinite pairwise-orthogonal sequence of nonzero
idempotents. -/
theorem IsSemilocalRing.not_exists_isOrthogonalIdempotentSeq [PaperLib.IsSemilocalRing R] :
    ¬ ∃ e : ℕ → R, Ring.IsOrthogonalIdempotentSeq e := by
  rintro ⟨e, he⟩
  let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
  have hne0 (n : ℕ) : π (e n) ≠ 0 := by
    intro h0
    have heJ : e n ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp heJ (-1)
    have hu_eq : (u : R) = 1 - e n := by
      calc (u : R) = 1 + (-1) * e n := hu
        _ = 1 - e n := by noncomm_ring
    have he0 : e n = 0 := by
      calc e n = (↑u⁻¹ : R) * ((u : R) * e n) := by rw [← mul_assoc, u.inv_mul, one_mul]
        _ = 0 := by rw [hu_eq, (he.isIdempotentElem n).one_sub_mul_self, mul_zero]
    exact he.ne_zero n he0
  have hseq : Ring.IsOrthogonalIdempotentSeq (fun n ↦ π (e n)) := by
    refine ⟨hne0, fun n ↦ (he.isIdempotentElem n).map π, fun m n hmn ↦ ?_⟩
    dsimp only
    rw [← map_mul, he.mul_eq_zero hmn, map_zero]
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    PaperLib.IsSemilocalRing.isSemisimpleRing_quotient_jacobson
  exact Ring.not_exists_isOrthogonalIdempotentSeq_of_isNoetherianRing
    (R ⧸ Ring.jacobson R) ⟨_, hseq⟩

namespace Ring

/-- Given a strictly descending chain `e 0 R > e 1 R > e 2 R > ...` of principal right ideals
generated by idempotents `e n : R`, the inductively refined elements `g 0 = e 0` and
`g (n + 1) = e (n + 1) * g n` yield an infinite pairwise-orthogonal sequence of nonzero
idempotents `fun n ↦ g n - g (n + 1)`. -/
theorem exists_isOrthogonalIdempotentSeq_of_strictAnti_idempotent_right_chain (e : ℕ → R)
    (he : ∀ n, IsIdempotentElem (e n))
    (hstrict : ∀ n, Submodule.span Rᵐᵒᵖ ({e (n + 1)} : Set R) <
      Submodule.span Rᵐᵒᵖ ({e n} : Set R)) :
    ∃ f : ℕ → R, Ring.IsOrthogonalIdempotentSeq f := by
  let g : ℕ → R := Nat.rec (e 0) fun n prev ↦ e (n + 1) * prev
  have hg_prop (n : ℕ) :
      IsIdempotentElem (g n) ∧
        Submodule.span Rᵐᵒᵖ ({g n} : Set R) = Submodule.span Rᵐᵒᵖ ({e n} : Set R) := by
    induction n with
    | zero => exact ⟨he 0, rfl⟩
    | succ n ih =>
      obtain ⟨hgn_idem, hgn_span⟩ := ih
      have he_mem : e (n + 1) ∈ Submodule.span Rᵐᵒᵖ ({g n} : Set R) :=
        hgn_span ▸ (hstrict n).le (Submodule.mem_span_singleton_self (e (n + 1)))
      have hgn_mul_e := (mem_span_singleton_op_iff_mul_eq_self hgn_idem).mp he_mem
      have hsucc_idem : IsIdempotentElem (g (n + 1)) := by
        change (e (n + 1) * g n) * (e (n + 1) * g n) = e (n + 1) * g n
        calc (e (n + 1) * g n) * (e (n + 1) * g n)
            = e (n + 1) * (g n * e (n + 1)) * g n := by noncomm_ring
          _ = (e (n + 1) * e (n + 1)) * g n := by rw [hgn_mul_e]
          _ = e (n + 1) * g n := by rw [(he (n + 1)).eq]
      have hsucc_e : g (n + 1) * e (n + 1) = e (n + 1) := by
        change (e (n + 1) * g n) * e (n + 1) = e (n + 1)
        rw [mul_assoc, hgn_mul_e, (he (n + 1)).eq]
      have he_succ : e (n + 1) * g (n + 1) = g (n + 1) := by
        change e (n + 1) * (e (n + 1) * g n) = e (n + 1) * g n
        rw [← mul_assoc, (he (n + 1)).eq]
      refine ⟨hsucc_idem, le_antisymm
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((mem_span_singleton_op_iff_mul_eq_self (he (n + 1))).mpr he_succ)))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((mem_span_singleton_op_iff_mul_eq_self hsucc_idem).mpr hsucc_e)))⟩
  have hg_idem (n : ℕ) : IsIdempotentElem (g n) := (hg_prop n).1
  have hg_span (n : ℕ) :
      Submodule.span Rᵐᵒᵖ ({g n} : Set R) = Submodule.span Rᵐᵒᵖ ({e n} : Set R) := (hg_prop n).2
  have hg_succ_left (n : ℕ) : g n * g (n + 1) = g (n + 1) := by
    have he_mem : e (n + 1) ∈ Submodule.span Rᵐᵒᵖ ({g n} : Set R) :=
      (hg_span n) ▸ (hstrict n).le (Submodule.mem_span_singleton_self (e (n + 1)))
    have hgn_mul_e := (mem_span_singleton_op_iff_mul_eq_self (hg_idem n)).mp he_mem
    change g n * (e (n + 1) * g n) = e (n + 1) * g n
    rw [← mul_assoc, hgn_mul_e]
  have hg_succ_right (n : ℕ) : g (n + 1) * g n = g (n + 1) := by
    change (e (n + 1) * g n) * g n = e (n + 1) * g n; rw [mul_assoc, (hg_idem n).eq]
  have hg_le {m n : ℕ} (hmn : m ≤ n) : g m * g n = g n ∧ g n * g m = g n := by
    induction hmn with
    | refl => exact ⟨(hg_idem m).eq, (hg_idem m).eq⟩
    | @step k _ ih =>
      refine ⟨?_, ?_⟩
      · calc g m * g (k + 1) = g m * (g k * g (k + 1)) := by rw [hg_succ_left k]
          _ = (g m * g k) * g (k + 1) := (mul_assoc _ _ _).symm
          _ = g (k + 1) := by rw [ih.1, hg_succ_left k]
      · calc g (k + 1) * g m = (g (k + 1) * g k) * g m := by rw [hg_succ_right k]
          _ = g (k + 1) * (g k * g m) := mul_assoc _ _ _
          _ = g (k + 1) := by rw [ih.2, hg_succ_right k]
  let q : ℕ → R := fun n ↦ 1 - g n
  have hq_mul (m n : ℕ) : q m * q n = q (min m n) := by
    rcases le_total m n with hmn | hnm
    · rw [Nat.min_eq_left hmn]
      calc (1 - g m) * (1 - g n) = 1 - g m - g n + g m * g n := by noncomm_ring
        _ = 1 - g m := by rw [(hg_le hmn).1]; noncomm_ring
    · rw [Nat.min_eq_right hnm]
      calc (1 - g m) * (1 - g n) = 1 - g m - g n + g m * g n := by noncomm_ring
        _ = 1 - g n := by rw [(hg_le hnm).2]; noncomm_ring
  have hq_ne (n : ℕ) : q n ≠ q (n + 1) := fun h ↦ by
    have heq : g n = g (n + 1) := by
      have h' := congrArg (1 - ·) h
      dsimp only [q] at h'
      rwa [sub_sub_cancel, sub_sub_cancel] at h'
    exact (hstrict n).ne (by rw [← hg_span (n + 1), ← hg_span n, heq])
  exact ⟨_, isOrthogonalIdempotentSeq_sub_of_mul_eq_min hq_mul hq_ne⟩

end Ring

/-- **Small's Theorem (semilocal collapse)**: every semilocal right p.p. (right Rickart) ring is
Baer. -/
theorem IsSemilocalRing.isBaer_of_isRightPP [PaperLib.IsSemilocalRing R]
    [hPP : Ring.IsRightPP R] : Ring.IsBaer R := by
  classical
  refine Ring.isBaer_iff.mpr fun S _ ↦ ?_
  let E : Set (Submodule Rᵐᵒᵖ R) :=
    {J | ∃ e : R, IsIdempotentElem e ∧ J = Submodule.span Rᵐᵒᵖ ({e} : Set R) ∧
      Ring.rightAnnihilator S ≤ J}
  have htop_mem : (Submodule.span Rᵐᵒᵖ ({(1 : R)} : Set R)) ∈ E :=
    ⟨1, IsIdempotentElem.one, rfl, fun x _ ↦
      Submodule.mem_span_singleton.mpr ⟨MulOpposite.op x, by simp⟩⟩
  have hex_min : ∃ J ∈ E, ∀ J' ∈ E, ¬ (J' < J) := by
    by_contra hno
    push Not at hno
    let step : {J : Submodule Rᵐᵒᵖ R // J ∈ E} → {J : Submodule Rᵐᵒᵖ R // J ∈ E} := fun p ↦
      ⟨(hno p.1 p.2).choose, (hno p.1 p.2).choose_spec.1⟩
    let seq : ℕ → {J : Submodule Rᵐᵒᵖ R // J ∈ E} := fun n ↦
      step^[n] ⟨Submodule.span Rᵐᵒᵖ ({(1 : R)} : Set R), htop_mem⟩
    have hlt (n : ℕ) : (seq (n + 1)).1 < (seq n).1 := by
      dsimp only [seq]
      rw [Function.iterate_succ_apply' step n]
      exact (hno (seq n).1 (seq n).2).choose_spec.2
    choose e he_idem he_span _ using fun n ↦ (seq n).2
    have hstrict (n : ℕ) :
        Submodule.span Rᵐᵒᵖ ({e (n + 1)} : Set R) < Submodule.span Rᵐᵒᵖ ({e n} : Set R) := by
      rw [← he_span (n + 1), ← he_span n]; exact hlt n
    exact IsSemilocalRing.not_exists_isOrthogonalIdempotentSeq
      (Ring.exists_isOrthogonalIdempotentSeq_of_strictAnti_idempotent_right_chain
        e he_idem hstrict)
  obtain ⟨Jmin, ⟨e, he_idem, he_span, hS_le⟩, hmin⟩ := hex_min
  refine ⟨e, he_idem, le_antisymm (he_span ▸ hS_le) ?_⟩
  rw [← he_span]
  intro x hx s hs
  obtain ⟨f, hf_idem, hf_span⟩ := hPP.exists_isIdempotentElem_rightAnnihilator_singleton s
  have hfs_le : Ring.rightAnnihilator S ≤ Ring.rightAnnihilator {s} :=
    Ring.rightAnnihilator_anti (Set.singleton_subset_iff.mpr hs)
  have hinf_mem : Jmin ⊓ Ring.rightAnnihilator {s} ∈ E := by
    obtain ⟨h, hh_idem, hh_span⟩ :=
      Ring.IsRightPP.exists_isIdempotentElem_inf he_idem hf_idem
    refine ⟨h, hh_idem, ?_, le_inf hS_le hfs_le⟩
    rw [he_span, hf_span, hh_span]
  have hle_s : Jmin ≤ Ring.rightAnnihilator {s} := by
    by_contra hnot
    exact hmin (Jmin ⊓ Ring.rightAnnihilator {s}) hinf_mem
      (lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right))
  exact hle_s hx s rfl

/-- Every semilocal right p.p. (right Rickart) ring is left p.p. (left Rickart). -/
theorem IsSemilocalRing.isLeftPP_of_isRightPP [PaperLib.IsSemilocalRing R]
    [Ring.IsRightPP R] : Ring.IsLeftPP R :=
  let _ : Ring.IsBaer R := IsSemilocalRing.isBaer_of_isRightPP
  inferInstance

end SemilocalBaerRickart

/-! ### 4. Lambek's flatness criterion, hereditary quotients, and Small's Corollary 2 -/

section LambekAndSmall

open scoped CharacterModule

/-- **Lambek's flatness criterion**: if the right `R`-character module `CharacterModule M` of a
left `R`-module `M : Type u` is an injective `Rᵐᵒᵖ`-module, then `M` is flat
(`Module.IsFlat R M`). -/
theorem Module.isFlat_of_injective_characterModule {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] [Module.Injective Rᵐᵒᵖ (CharacterModule M)] :
    Module.IsFlat R M := by
  classical
  intro P _ _ _ f
  -- Step 1: Present `P` and split the character-dual exact sequence of `0 → L → F → M → 0`.
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R P
  obtain ⟨m, r, hr⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  let f' : ((Fin n → R) ⧸ K) →ₗ[R] M := f.comp e.symm.toLinearMap
  let f₀ : (Fin n → R) →ₗ[R] M := f'.comp K.mkQ
  let F : Type u := M →₀ R
  let πM : F →ₗ[R] M := Finsupp.linearCombination R id
  have hπ_surj : Function.Surjective πM := fun x ↦ ⟨Finsupp.single x 1, by
    dsimp only [πM]; rw [Finsupp.linearCombination_single, one_smul, id_eq]⟩
  let L : Submodule R F := LinearMap.ker πM
  have hex : Function.Exact L.subtype πM := LinearMap.exact_subtype_ker_map πM
  obtain ⟨ρ, hρ⟩ := Module.Injective.out (CharacterModule.opDual πM)
    (CharacterModule.opDual_injective_of_surjective πM hπ_surj) LinearMap.id
  have hdual := (Function.Exact.split_tfae' (CharacterModule.exact_opDual hex)).out 2 1
  obtain ⟨-, σ, hσ⟩ := hdual.mp
    ⟨CharacterModule.opDual_surjective_of_injective _ (Submodule.injective_subtype _),
      ρ, LinearMap.ext hρ⟩
  have hσ_apply (χ : CharacterModule L) (v : L) : σ χ v = χ v := by
    change (σ χ) (L.subtype v) = χ v
    rw [← CharacterModule.opDual_apply L.subtype (σ χ) v]
    exact DFunLike.congr_fun (LinearMap.congr_fun hσ χ) v
  -- Step 2: Lift basis images along `πM` and use character detection to solve `Φ z = b` in `L`.
  choose lift hlift using fun j : Fin n ↦ hπ_surj (f₀ (Pi.single j 1))
  let y₀ : (Fin n → R) →ₗ[R] F := Fintype.linearCombination R lift
  have hπ_y₀ (v : Fin n → R) : πM (y₀ v) = f₀ v := by
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : R) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [y₀, Fintype.linearCombination_apply, map_sum, map_smul, hlift]
  let b : Fin m → L := fun i ↦ ⟨y₀ (r i), by
    rw [LinearMap.mem_ker, hπ_y₀]
    have hri : r i ∈ K := hr ▸ Submodule.subset_span ⟨i, rfl⟩
    simp [f₀, (Submodule.Quotient.mk_eq_zero K).mpr hri]⟩
  let Φ : (Fin n → L) →+ (Fin m → L) :=
    AddMonoidHom.mk' (fun z i ↦ ∑ j : Fin n, r i j • z j) fun z z' ↦ by
      funext i; simp [Finset.sum_add_distrib]
  have hb_range : b ∈ Φ.range := (Φ.mem_range_iff_forall_characterModule b).mpr fun χ hχ ↦ by
    let c : Fin m → CharacterModule L :=
      fun i ↦ AddMonoidHom.comp χ (AddMonoidHom.single (fun _ ↦ L) i)
    have hc (j : Fin n) : ∑ i : Fin m, MulOpposite.op (r i j) • c i = 0 :=
      DFunLike.ext _ _ fun y ↦ by
        have hΦ : ∑ i : Fin m, Pi.single i (r i j • y) = Φ (Pi.single j y) := by
          rw [Finset.univ_sum_single]; funext i; simp [Φ, Pi.single_apply, smul_ite]
        refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
        calc ∑ i : Fin m, (MulOpposite.op (r i j) • c i) y
            = ∑ i : Fin m, c i (r i j • y) := rfl
          _ = χ (∑ i : Fin m, Pi.single i (r i j • y)) := (map_sum χ _ _).symm
          _ = 0 := (congrArg χ hΦ).trans (hχ _)
    have hsum (i : Fin m) :
        c i (b i) = ∑ j : Fin n, σ (MulOpposite.op (r i j) • c i) (lift j) := by
      rw [← hσ_apply]; change σ (c i) (y₀ (r i)) = _
      simp only [y₀, Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [σ.map_smul, CharacterModule.mulOpposite_smul_apply, MulOpposite.unop_op]
    calc χ b = ∑ i : Fin m, c i (b i) := by
          conv_lhs => rw [← Finset.univ_sum_single b, map_sum]
          rfl
      _ = ∑ j : Fin n, σ (∑ i : Fin m, MulOpposite.op (r i j) • c i) (lift j) := by
          simp_rw [hsum, map_sum]
          exact Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ ↦ (AddMonoidHom.finsetSum_apply _ _ _).symm)
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hc j, map_zero]; rfl
  -- Step 3: Correct `lift` by `z` so `g₀` vanishes on `K`, then factor through finite support `S`.
  obtain ⟨z, hz⟩ := hb_range
  let x : Fin n → F := fun j ↦ lift j - (z j : F)
  let g₀ : (Fin n → R) →ₗ[R] F := Fintype.linearCombination R x
  have hπ_g₀ : πM.comp g₀ = f₀ := LinearMap.ext fun v ↦ by
    have hz_ker (j : Fin n) : πM (z j : F) = 0 := LinearMap.mem_ker.mp (z j).2
    have hgx : πM (g₀ v) = πM (y₀ v) := by
      simp only [g₀, y₀, x, Fintype.linearCombination_apply, map_sum, map_smul, map_sub,
        hz_ker, sub_zero]
    exact hgx.trans (hπ_y₀ v)
  have hK_ker : K ≤ LinearMap.ker g₀ := by
    rw [← hr, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change g₀ (r i) = 0
    have hzi : (∑ j : Fin n, r i j • (z j : F)) = (b i : F) := by
      simpa [Φ] using congrArg Subtype.val (congrFun hz i)
    calc g₀ (r i) = ∑ j : Fin n, r i j • (lift j - (z j : F)) := rfl
      _ = (∑ j : Fin n, r i j • lift j) - ∑ j : Fin n, r i j • (z j : F) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
      _ = (b i : F) - (b i : F) := by rw [hzi]; rfl
      _ = 0 := sub_self _
  let g₁ : ((Fin n → R) ⧸ K) →ₗ[R] F := K.liftQ g₀ hK_ker
  let S : Finset M := Finset.univ.biUnion fun j : Fin n ↦ (x j).support
  have hsupp_g₀ (v : Fin n → R) : g₀ v ∈ Finsupp.supported R R (S : Set M) := by
    change ∑ j : Fin n, v j • x j ∈ Finsupp.supported R R (S : Set M)
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
    rw [Finsupp.mem_supported]
    exact fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩)
  have hsupp_g₁ (w : (Fin n → R) ⧸ K) : g₁ w ∈ Finsupp.supported R R (S : Set M) := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K w; exact hsupp_g₀ v
  let eS : ↥(Finsupp.supported R R (S : Set M)) ≃ₗ[R] (Fin S.card →₀ R) :=
    (Finsupp.supportedEquivFinsupp (S : Set M)).trans (Finsupp.domLCongr S.equivFin)
  let g : P →ₗ[R] (Fin S.card →₀ R) :=
    eS.toLinearMap.comp ((g₁.comp e.toLinearMap).codRestrict _ fun p ↦ hsupp_g₁ (e p))
  let h : (Fin S.card →₀ R) →ₗ[R] M :=
    πM.comp ((Finsupp.supported R R (S : Set M)).subtype.comp eS.symm.toLinearMap)
  refine ⟨S.card, g, h, LinearMap.ext fun p ↦ ?_⟩
  change f p = πM (eS.symm (eS ⟨g₁ (e p), hsupp_g₁ (e p)⟩))
  rw [eS.symm_apply_apply]
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective K (e p)
  have h1 : πM (g₁ (e p)) = f' (e p) := by rw [← hv]; exact LinearMap.congr_fun hπ_g₀ v
  rw [h1]; simp [f']

/-- **Quotients of injective modules over left hereditary rings are injective**: if `R` is left
hereditary, `E` is injective, and `p : E →ₗ[R] Q` is surjective, then `Q` is injective. -/
theorem Module.Injective.of_surjective_of_isHereditary {R : Type u} [Ring R]
    [Ring.IsHereditary R] {E Q : Type u} [AddCommGroup E] [Module R E] [AddCommGroup Q]
    [Module R Q] [Module.Injective R E] (p : E →ₗ[R] Q) (hp : Function.Surjective p) :
    Module.Injective R Q :=
  Module.Baer.injective fun I g ↦ by
    have : Module.Projective R I := Ring.IsHereditary.projective_of_submodule I
    obtain ⟨g₀, hg₀⟩ := Module.projective_lifting_property p g hp
    obtain ⟨h, hh⟩ := Module.Injective.out I.subtype I.injective_subtype g₀
    exact ⟨p.comp h, fun x hx ↦ by
      change p (h (I.subtype ⟨x, hx⟩)) = g ⟨x, hx⟩
      rw [hh ⟨x, hx⟩, ← LinearMap.comp_apply, hg₀]⟩

/-- **Small's Theorem (Part 1)**: every right perfect, right p.p. (right Rickart) ring `R` is
semiprimary and left p.p. (left Rickart). -/
theorem Ring.IsLeftPerfect.isSemiprimaryRing_of_isRightPP {R : Type u} [Ring R]
    [Ring.IsLeftPerfect Rᵐᵒᵖ] [Ring.IsRightPP R] :
    IsSemiprimaryRing R ∧ Ring.IsLeftPP R := by
  -- Step 1: Deduce that `R` is semilocal, hence Baer and left p.p.
  have hss_op : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    Ring.IsLeftPerfect.isSemisimpleRing_quotient_jacobson
  have hsemi : PaperLib.IsSemilocalRing R :=
    PaperLib.isSemilocalRing_mulOpposite_iff.mp (PaperLib.isSemilocalRing_iff.mpr hss_op)
  have hBaer : Ring.IsBaer R := IsSemilocalRing.isBaer_of_isRightPP
  have hLPP : Ring.IsLeftPP R := IsSemilocalRing.isLeftPP_of_isRightPP
  -- Step 2: Stabilize the right annihilator chain `r_R(J^k)` via DCC in `Rᵐᵒᵖ`.
  let J : Ideal R := Ring.jacobson R
  have hA_idem (k : ℕ) :=
    Ring.IsBaer.exists_isIdempotentElem_rightAnnihilator_all ((J ^ k : Ideal R) : Set R)
  choose e he_idem he_span using hA_idem
  have hdcc_op : Ring.HasDCCPrincipalRightIdeals Rᵐᵒᵖ :=
    Ring.IsLeftPerfect.hasDCCPrincipalRightIdeals
  let b : ℕ → Rᵐᵒᵖ := fun k ↦ MulOpposite.op (1 - e k)
  have hchain (k : ℕ) : ∃ c : Rᵐᵒᵖ, b (k + 1) = b k * c := by
    have hA_le :
        Submodule.span Rᵐᵒᵖ ({e k} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({e (k + 1)} : Set R) := by
      rw [← he_span k, ← he_span (k + 1)]
      exact Ring.rightAnnihilator_anti (by rw [Submodule.pow_succ]; exact Ideal.mul_le_left)
    have hek_mul : e (k + 1) * e k = e k :=
      (Ring.mem_span_singleton_op_iff_mul_eq_self (he_idem (k + 1))).mp
        (hA_le (Submodule.mem_span_singleton_self (e k)))
    refine ⟨MulOpposite.op (1 - e (k + 1)), MulOpposite.unop_injective ?_⟩
    simp only [b, MulOpposite.unop_mul, MulOpposite.unop_op]
    calc 1 - e (k + 1) = 1 - e k - e (k + 1) + e (k + 1) * e k := by rw [hek_mul]; noncomm_ring
      _ = (1 - e (k + 1)) * (1 - e k) := by noncomm_ring
  obtain ⟨N, d, hd⟩ := hdcc_op b hchain
  have hstab :
      Ring.rightAnnihilator ((J ^ N : Ideal R) : Set R) =
        Ring.rightAnnihilator ((J ^ (N + 1) : Ideal R) : Set R) := by
    rw [he_span N, he_span (N + 1)]
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rw [← he_span N, ← he_span (N + 1)]
      exact Ring.rightAnnihilator_anti (by rw [Submodule.pow_succ]; exact Ideal.mul_le_left)
    · rw [SetLike.mem_coe, Ring.mem_span_singleton_op_iff_mul_eq_self (he_idem N)]
      have hd_unop : 1 - e N = d.unop * (1 - e (N + 1)) := by
        simpa [b] using congrArg MulOpposite.unop hd
      have hkill : (1 - e N) * e (N + 1) = 0 := by
        rw [hd_unop, mul_assoc, (he_idem (N + 1)).one_sub_mul_self, mul_zero]
      rw [sub_mul, one_mul, sub_eq_zero] at hkill; exact hkill.symm
  -- Step 3: Conclude `J ^ N = ⊥` using left T-nilpotency of `J(Rᵐᵒᵖ)`.
  have hJN_bot : J ^ N = ⊥ := by
    by_contra hne
    have hnot_top : (1 : R) ∉ Ring.rightAnnihilator ((J ^ N : Ideal R) : Set R) := fun h1 ↦
      hne (eq_bot_iff.mpr fun u hu ↦
        Ideal.mem_bot.mpr (by simpa using Ring.mem_rightAnnihilator.mp h1 u hu))
    have hstep (x : R) (hx : x ∉ Ring.rightAnnihilator ((J ^ N : Ideal R) : Set R)) :
        ∃ a ∈ J, a * x ∉ Ring.rightAnnihilator ((J ^ N : Ideal R) : Set R) := by
      have hx1 : x ∉ Ring.rightAnnihilator ((J ^ (N + 1) : Ideal R) : Set R) := by rwa [← hstab]
      rw [Ring.mem_rightAnnihilator] at hx1; push Not at hx1
      obtain ⟨z, hz, hzx⟩ := hx1; rw [Submodule.pow_succ] at hz
      by_contra hall; push Not at hall
      refine hzx (Submodule.mul_induction_on hz (fun u hu a ha ↦ ?_)
        (fun u v hu hv ↦ by rw [add_mul, hu, hv, add_zero]))
      have hax := Ring.mem_rightAnnihilator.mp (hall a ha) u hu; rwa [mul_assoc]
    let seq : ℕ → {x : R // x ∉ Ring.rightAnnihilator ((J ^ N : Ideal R) : Set R)} :=
      Nat.rec ⟨1, hnot_top⟩ fun _ p ↦
        let h := hstep p.1 p.2; ⟨h.choose * p.1, h.choose_spec.2⟩
    let a : ℕ → R := fun n ↦ (hstep (seq n).1 (seq n).2).choose
    have haJ (n : ℕ) : MulOpposite.op (a n) ∈ Ring.jacobson Rᵐᵒᵖ :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hstep (seq n).1 (seq n).2).choose_spec.1
    have hprod (n : ℕ) :
        MulOpposite.op (seq n).1 = Ideal.leftSeqProd (fun k ↦ MulOpposite.op (a k)) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Ideal.leftSeqProd_succ, ← ih]
        change MulOpposite.op (a n * (seq n).1) = MulOpposite.op (seq n).1 * MulOpposite.op (a n)
        rw [MulOpposite.op_mul]
    obtain ⟨K, hK⟩ := Ring.IsLeftPerfect.isLeftTNilpotent_jacobson (R := Rᵐᵒᵖ) _ haJ
    have hseqK : (seq K).1 = 0 := MulOpposite.op_injective ((hprod K).trans hK)
    exact (seq K).2 (hseqK ▸ (Ring.rightAnnihilator ((J ^ N : Ideal R) : Set R)).zero_mem)
  exact ⟨⟨hsemi.isSemisimpleRing_quotient_jacobson, ⟨N, hJN_bot⟩⟩, hLPP⟩

/-- **Small's Theorem (Part 2)**: every right perfect, right hereditary ring is left hereditary.
-/
theorem Ring.IsLeftPerfect.isHereditary_of_isHereditary_mulOpposite {R : Type u} [Ring R]
    [Ring.IsLeftPerfect Rᵐᵒᵖ] [Ring.IsHereditary Rᵐᵒᵖ] : Ring.IsHereditary R := by
  have hsemi_op : Ring.IsSemihereditary Rᵐᵒᵖ := inferInstance
  have hRPP : Ring.IsRightPP R := Ring.IsSemihereditary.isRightPP_of_mulOpposite
  have hsemi : IsSemiprimaryRing R :=
    (Ring.IsLeftPerfect.isSemiprimaryRing_of_isRightPP (R := R)).1
  have : Ring.IsLeftPerfect R := Ring.IsLeftPerfect.of_isSemiprimaryRing
  refine Ring.isHereditary_iff_forall_ideal_projective.mpr fun I ↦ ?_
  have hsurj : Function.Surjective (CharacterModule.opDual I.subtype) :=
    CharacterModule.opDual_surjective_of_injective I.subtype I.injective_subtype
  have : Module.Injective Rᵐᵒᵖ (CharacterModule R) := CharacterModule.injective_of_projective
  have : Module.Injective Rᵐᵒᵖ (CharacterModule I) :=
    Module.Injective.of_surjective_of_isHereditary (CharacterModule.opDual I.subtype) hsurj
  exact Ring.IsLeftPerfect.projective_of_isFlat Module.isFlat_of_injective_characterModule

end LambekAndSmall

/-! ### 5. Non-vacuity and sharpness witnesses -/

namespace Ring

section Witnesses

/-- Every ring without zero divisors (including possibly trivial rings) is Baer. -/
theorem isBaer_of_noZeroDivisors {R : Type u} [Ring R] [NoZeroDivisors R] : IsBaer R := by
  classical
  refine isBaer_iff.mpr fun S _ ↦ ?_
  by_cases h0 : ∀ s ∈ S, s = 0
  · refine ⟨1, IsIdempotentElem.one, ?_⟩
    ext x
    rw [mem_rightAnnihilator, mem_span_singleton_op_iff_mul_eq_self IsIdempotentElem.one,
      one_mul, eq_self_iff_true, iff_true]
    exact fun s hs ↦ by rw [h0 s hs, zero_mul]
  · push Not at h0
    obtain ⟨s₀, hs₀, hs₀_ne⟩ := h0
    refine ⟨0, IsIdempotentElem.zero, ?_⟩
    rw [Submodule.span_singleton_eq_bot.mpr rfl]
    ext x
    rw [mem_rightAnnihilator, Submodule.mem_bot]
    exact ⟨fun h ↦ (mul_eq_zero.mp (h s₀ hs₀)).resolve_left hs₀_ne,
      fun hx s _ ↦ by rw [hx, mul_zero]⟩

/-- The ring of integers `ℤ` is right p.p. (right Rickart). -/
theorem isRightPP_int : IsRightPP ℤ := inferInstance

/-- The ring of integers `ℤ` is left p.p. (left Rickart). -/
theorem isLeftPP_int : IsLeftPP ℤ := inferInstance

/-- The finite ring `ZMod 4` is not right p.p. (`rightAnnihilator {2}` is not generated by an
idempotent). -/
theorem not_isRightPP_zmod_four : ¬ IsRightPP (ZMod 4) := by
  intro h
  obtain ⟨e, he, hspan⟩ := h.exists_isIdempotentElem_rightAnnihilator_singleton (2 : ZMod 4)
  have he01 : e = 0 ∨ e = 1 :=
    (by decide : ∀ x : ZMod 4, x * x = x → x = 0 ∨ x = 1) e he.eq
  rcases he01 with rfl | rfl
  · have h2 : (2 : ZMod 4) ∈ rightAnnihilator ({(2 : ZMod 4)} : Set (ZMod 4)) :=
      mem_rightAnnihilator.mpr fun _ hs ↦ by rw [Set.mem_singleton_iff.mp hs]; decide
    rw [hspan, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · have h1 : (1 : ZMod 4) ∈ rightAnnihilator ({(2 : ZMod 4)} : Set (ZMod 4)) := by
      rw [hspan]; exact Submodule.mem_span_singleton_self (1 : ZMod 4)
    have hmul : (2 : ZMod 4) * 1 = 0 := mem_rightAnnihilator.mp h1 2 (Set.mem_singleton 2)
    exact absurd hmul (by decide)

/-- The finite ring `ZMod 4` is not left p.p. (left Rickart). -/
theorem not_isLeftPP_zmod_four : ¬ IsLeftPP (ZMod 4) := fun h ↦
  not_isRightPP_zmod_four
    ((RingEquiv.toOpposite (ZMod 4)).isRightPP_iff.mpr
      (isLeftPP_iff_isRightPP_mulOpposite.mp h))

/-- The finite ring `ZMod 4` is not Baer. -/
theorem not_isBaer_zmod_four : ¬ IsBaer (ZMod 4) :=
  fun _ ↦ not_isRightPP_zmod_four inferInstance

end Witnesses

end Ring
