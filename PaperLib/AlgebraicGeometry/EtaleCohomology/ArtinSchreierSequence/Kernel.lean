module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.LocallyConstant

import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Algebra
import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Cover
import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Dichotomy
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The Artin–Schreier Morphism and Kernel Exactness of `(ℤ/pℤ)_S`

For a scheme `S` and a prime `p` with `(p : Γ(S, ⊤)) = 0` (with no `CharP` or `IsReduced`
hypothesis), this module constructs the constant-subring gluing inclusion `ι_{S, p} : (ℤ/pℤ)_S ⟶
𝔾_a` and the Artin–Schreier endomorphism `℘_S : 𝔾_a ⟶ 𝔾_a` (`x ↦ x ^ p - x`) on
`(Over S, fpqcTopology.over S)`, `S_ét`, and `S_Nis`, and proves that `(ℤ/pℤ)_S` is the
categorical kernel of `℘_S` on each site.

## Main declarations

- `AlgebraicGeometry.Scheme.zmodToGa`, `AlgebraicGeometry.Scheme.smallEtaleZModToGa`,
  `AlgebraicGeometry.Scheme.smallEtaleZModToGa_app_res_fiber`,
  `AlgebraicGeometry.Scheme.smallEtaleZModToGa_app_const`,
  `AlgebraicGeometry.Scheme.smallNisnevichZModToGa`,
  `AlgebraicGeometry.Scheme.smallNisnevichZModToGa_app_const`
- `AlgebraicGeometry.Scheme.artinSchreierHom`,
  `AlgebraicGeometry.Scheme.smallEtaleArtinSchreierHom`,
  `AlgebraicGeometry.Scheme.smallNisnevichArtinSchreierHom`
- `AlgebraicGeometry.Scheme.zmodToGa_comp_artinSchreierHom`,
  `AlgebraicGeometry.Scheme.isLimitZModKernelFork`,
  `AlgebraicGeometry.Scheme.smallEtaleZModToGa_comp_artinSchreierHom`,
  `AlgebraicGeometry.Scheme.smallNisnevichZModToGa_comp_artinSchreierHom`,
  `AlgebraicGeometry.Scheme.isLimitSmallEtaleZModKernelFork`,
  `AlgebraicGeometry.Scheme.isLimitSmallNisnevichZModKernelFork`,
  `AlgebraicGeometry.Scheme.instMonoSmallEtaleZModToGa`,
  `AlgebraicGeometry.Scheme.instMonoSmallNisnevichZModToGa`
-/

public noncomputable section

open CategoryTheory Limits Opposite Polynomial AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

section ArtinSchreierAlgebraHelpers

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

private lemma charP_of_prime_natCast_eq_zero [Nontrivial R] (hR : (p : R) = 0) : CharP R p := by
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (ringChar.dvd hR) with h1 | hp
  · exact False.elim ((CharP.char_ne_one R (ringChar R)) h1)
  · exact hp ▸ ringChar.charP R

private lemma add_pow_of_natCast_eq_zero (hR : (p : R) = 0) (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p := by
  nontriviality R
  have := charP_of_prime_natCast_eq_zero hR; have : ExpChar R p := .prime Fact.out
  exact add_pow_expChar x y p

private lemma sub_pow_of_natCast_eq_zero (hR : (p : R) = 0) (x y : R) :
    (x - y) ^ p = x ^ p - y ^ p := by
  nontriviality R
  have := charP_of_prime_natCast_eq_zero hR; have : ExpChar R p := .prime Fact.out
  exact sub_pow_expChar x y

private def ringArtinSchreierAddMonoidHom (hR : (p : R) = 0) : R →+ R where
  toFun x := x ^ p - x
  map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
  map_add' x y := by rw [add_pow_of_natCast_eq_zero hR]; abel

private def zmodCastHomOfNatCastEqZero {p : ℕ} (hR : (p : R) = 0) : ZMod p →+* R :=
  ZMod.castHom (ringChar.dvd hR) R

private lemma zmodCastHom_comm {p : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (h₁ : (p : R₁) = 0) (h₂ : (p : R₂) = 0) (f : R₁ →+* R₂) (k : ZMod p) :
    f (zmodCastHomOfNatCastEqZero h₁ k) = zmodCastHomOfNatCastEqZero h₂ k :=
  RingHom.congr_fun (Subsingleton.elim (f.comp (zmodCastHomOfNatCastEqZero h₁))
    (zmodCastHomOfNatCastEqZero h₂)) k

private lemma zmodCast_pow_eq_self_of_natCast_eq_zero (hR : (p : R) = 0) (k : ZMod p) :
    (zmodCastHomOfNatCastEqZero hR k) ^ p = zmodCastHomOfNatCastEqZero hR k := by
  rw [← map_pow, ZMod.pow_card]

private lemma sub_zmodCast_mul_idem_eq_neg_pow_sub (hR : (p : R) = 0) (r : R) (k : ZMod p) :
    let c := zmodCastHomOfNatCastEqZero hR k
    (r - c) * (1 - (r - c) ^ (p - 1)) = -(r ^ p - r) := by
  intro c
  have hmul : (r - c) * (r - c) ^ (p - 1) = (r - c) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  calc (r - c) * (1 - (r - c) ^ (p - 1))
    _ = (r - c) - (r - c) * (r - c) ^ (p - 1) := by ring
    _ = (r - c) - (r - c) ^ p := by rw [hmul]
    _ = (r - c) - (r ^ p - c ^ p) := by rw [sub_pow_of_natCast_eq_zero hR]
    _ = (r - c) - (r ^ p - c) := by rw [zmodCast_pow_eq_self_of_natCast_eq_zero hR k]
    _ = -(r ^ p - r) := by ring

private lemma zmod_X_pow_sub_X_eq_prod : (X ^ p - X : (ZMod p)[X]) = ∏ k : ZMod p, (X - C k) := by
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    have h := monic_artinSchreierPoly p (0 : ZMod p); rwa [artinSchreierPoly_zero] at h
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa [ZMod.card p] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  exact ((Polynomial.splits_X_pow_char_sub_X (ZMod p) p).eq_prod_roots_of_monic hmon).trans
    (by rw [hroots]; simp)

private lemma pow_sub_self_eq_prod_sub_zmodCast (hR : (p : R) = 0) (r : R) :
    r ^ p - r = ∏ k : ZMod p, (r - zmodCastHomOfNatCastEqZero hR k) := by
  let φ : (ZMod p)[X] →+* R := Polynomial.eval₂RingHom (zmodCastHomOfNatCastEqZero hR) r
  simpa [φ, map_sub, map_pow, map_prod, eval₂_X, eval₂_C] using
    congrArg φ (zmod_X_pow_sub_X_eq_prod (p := p))

private lemma exists_unique_zmod_of_pow_sub_self_eq_zero {K : Type*} [Field K]
    (hK : (p : K) = 0) {a : K} (ha : a ^ p - a = 0) :
    ∃! k : ZMod p, a = zmodCastHomOfNatCastEqZero hK k := by
  have : CharP K p := charP_of_prime_natCast_eq_zero hK
  have hprod : ∏ k : ZMod p, (a - zmodCastHomOfNatCastEqZero hK k) = 0 := by
    rw [← pow_sub_self_eq_prod_sub_zmodCast hK a, ha]
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact ⟨k, sub_eq_zero.mp hk, fun l hl ↦
    RingHom.injective (zmodCastHomOfNatCastEqZero hK) (hl.symm.trans (sub_eq_zero.mp hk))⟩

end ArtinSchreierAlgebraHelpers

section SchemeZModGluing

private def lcFiberOpen (Y : Scheme.{u}) (p : ℕ) (c : LocallyConstant Y (ZMod p)) (k : ZMod p) :
    Y.Opens :=
  ⟨c ⁻¹' {k}, c.isLocallyConstant.isOpen_fiber k⟩

private lemma lcFiberOpen_iSup (Y : Scheme.{u}) (p : ℕ) (c : LocallyConstant Y (ZMod p)) :
    ⊤ ≤ ⨆ k : ZMod p, lcFiberOpen Y p c k := fun x _ ↦
  TopologicalSpace.Opens.mem_iSup.mpr ⟨c x, rfl⟩

private lemma lcFiberOpen_inf_eq_bot (Y : Scheme.{u}) (p : ℕ) (c : LocallyConstant Y (ZMod p))
    {k l : ZMod p} (hkl : k ≠ l) : lcFiberOpen Y p c k ⊓ lcFiberOpen Y p c l = ⊥ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, TopologicalSpace.Opens.coe_bot,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨rfl, h⟩; exact hkl h

private lemma natCast_eq_zero_app (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0)
    (V : Y.Opens) : (p : Γ(Y, V)) = 0 := by
  rw [← map_natCast (Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom, hY, map_zero]

private lemma subsingleton_sections_of_eq_bot (Y : Scheme.{u}) {V : Y.Opens} (hV : V = ⊥) :
    Subsingleton Γ(Y, V) :=
  ⟨fun a b ↦ TopCat.Presheaf.section_ext Y.sheaf V a b fun _ hx ↦
    False.elim (by rw [hV] at hx; exact hx)⟩

private def lcFiberSection (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0)
    (c : LocallyConstant Y (ZMod p)) (k : ZMod p) : Γ(Y, lcFiberOpen Y p c k) :=
  zmodCastHomOfNatCastEqZero (natCast_eq_zero_app Y p hY (lcFiberOpen Y p c k)) k

private lemma lcFiberSection_compatible (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0)
    (c : LocallyConstant Y (ZMod p)) :
    TopCat.Presheaf.IsCompatible Y.presheaf (lcFiberOpen Y p c) (lcFiberSection Y p hY c) := by
  intro k l; by_cases hkl : k = l
  · subst hkl; rfl
  · have := subsingleton_sections_of_eq_bot Y (lcFiberOpen_inf_eq_bot Y p c hkl)
    exact Subsingleton.elim _ _

private def zmodSectionOfLCFun (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0)
    (c : LocallyConstant Y (ZMod p)) : Γ(Y, ⊤) :=
  (Y.sheaf.existsUnique_gluing' (lcFiberOpen Y p c) ⊤ (fun _ ↦ homOfLE le_top)
    (lcFiberOpen_iSup Y p c) (lcFiberSection Y p hY c) (lcFiberSection_compatible Y p hY c)).choose

private lemma zmodSectionOfLCFun_res_fiber (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0)
    (c : LocallyConstant Y (ZMod p)) (k : ZMod p) :
    Y.presheaf.map (homOfLE (le_top : lcFiberOpen Y p c k ≤ ⊤)).op
      (zmodSectionOfLCFun Y p hY c) = lcFiberSection Y p hY c k :=
  (Y.sheaf.existsUnique_gluing' (lcFiberOpen Y p c) ⊤ (fun _ ↦ homOfLE le_top)
    (lcFiberOpen_iSup Y p c) (lcFiberSection Y p hY c)
    (lcFiberSection_compatible Y p hY c)).choose_spec.1 k

private lemma zmodSectionOfLCFun_unique (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0)
    (c : LocallyConstant Y (ZMod p)) {s : Γ(Y, ⊤)}
    (hs : ∀ k : ZMod p, Y.presheaf.map (homOfLE (le_top : lcFiberOpen Y p c k ≤ ⊤)).op s =
      lcFiberSection Y p hY c k) : s = zmodSectionOfLCFun Y p hY c :=
  (Y.sheaf.existsUnique_gluing' (lcFiberOpen Y p c) ⊤ (fun _ ↦ homOfLE le_top)
    (lcFiberOpen_iSup Y p c) (lcFiberSection Y p hY c)
    (lcFiberSection_compatible Y p hY c)).choose_spec.2 s hs

private lemma germ_eq_of_res_eq (Y : Scheme.{u}) {U V : Y.Opens} (hVU : V ≤ U) {x : Y}
    (hxU : x ∈ U) (hxV : x ∈ V) {s t : Γ(Y, U)}
    (h : Y.presheaf.map (homOfLE hVU).op s = Y.presheaf.map (homOfLE hVU).op t) :
    Y.presheaf.germ U x hxU s = Y.presheaf.germ U x hxU t := by
  rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hVU) x hxV, h,
    TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hVU) x hxV]

private lemma evaluation_zmodSectionOfLCFun (Y : Scheme.{u}) (p : ℕ)
    (hY : (p : Γ(Y, ⊤)) = 0) (c : LocallyConstant Y (ZMod p)) (x : Y) :
    have hkx : (p : Y.residueField x) = 0 := by
      rw [← map_natCast (Y.Γevaluation x).hom, hY, map_zero]
    Y.Γevaluation x (zmodSectionOfLCFun Y p hY c) = zmodCastHomOfNatCastEqZero hkx (c x) := by
  intro hkx
  have hx : x ∈ lcFiberOpen Y p c (c x) := rfl
  have heval : Y.Γevaluation x (zmodSectionOfLCFun Y p hY c) =
      Y.evaluation (lcFiberOpen Y p c (c x)) x hx
        (Y.presheaf.map (homOfLE le_top).op (zmodSectionOfLCFun Y p hY c)) := by
    change (Y.presheaf.germ ⊤ x trivial ≫ Y.residue x) _ =
      (Y.presheaf.map (homOfLE le_top).op ≫
        Y.presheaf.germ (lcFiberOpen Y p c (c x)) x hx ≫ Y.residue x) _
    rw [TopCat.Presheaf.germ_res_assoc]
  rw [heval, zmodSectionOfLCFun_res_fiber]
  exact zmodCastHom_comm _ hkx (Y.evaluation (lcFiberOpen Y p c (c x)) x hx).hom (c x)

private lemma zmodSectionOfLCFun_res_of_le (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0)
    (c : LocallyConstant Y (ZMod p)) {V : Y.Opens} {k : ZMod p} (hV : V ≤ lcFiberOpen Y p c k) :
    Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (zmodSectionOfLCFun Y p hY c) =
      zmodCastHomOfNatCastEqZero (natCast_eq_zero_app Y p hY V) k := by
  have hcomp : (homOfLE (le_top : lcFiberOpen Y p c k ≤ ⊤)).op ≫ (homOfLE hV).op =
      (homOfLE (le_top : V ≤ ⊤)).op := rfl
  rw [← hcomp, Y.presheaf.map_comp, ConcreteCategory.comp_apply, zmodSectionOfLCFun_res_fiber]
  exact zmodCastHom_comm _ _ (Y.presheaf.map (homOfLE hV).op).hom k

private lemma lcFiberOpen_const_eq_bot (Y : Scheme.{u}) (p : ℕ) {k l : ZMod p} (hkl : l ≠ k) :
    lcFiberOpen Y p (LocallyConstant.const Y k) l = ⊥ := by
  ext x; simp [lcFiberOpen, Ne.symm hkl]

private def zmodSectionAddMonoidHom (Y : Scheme.{u}) (p : ℕ) (hY : (p : Γ(Y, ⊤)) = 0) :
    LocallyConstant Y (ZMod p) →+ Γ(Y, ⊤) where
  toFun := zmodSectionOfLCFun Y p hY
  map_zero' := (zmodSectionOfLCFun_unique Y p hY 0 fun k ↦ by
    rw [map_zero]; by_cases hk : k = 0
    · subst hk; exact (map_zero _).symm
    · have := subsingleton_sections_of_eq_bot Y (lcFiberOpen_const_eq_bot Y p hk)
      exact Subsingleton.elim _ _).symm
  map_add' c₁ c₂ := (zmodSectionOfLCFun_unique Y p hY (c₁ + c₂) fun k ↦ by
    apply TopCat.Presheaf.section_ext Y.sheaf (lcFiberOpen Y p (c₁ + c₂) k); intro x hx
    let W : Y.Opens := lcFiberOpen Y p c₁ (c₁ x) ⊓ lcFiberOpen Y p c₂ (c₂ x) ⊓
      lcFiberOpen Y p (c₁ + c₂) k
    have hxW : x ∈ W := ⟨⟨rfl, rfl⟩, hx⟩
    refine germ_eq_of_res_eq Y inf_le_right hx hxW ?_
    have hcomp : (homOfLE (le_top : lcFiberOpen Y p (c₁ + c₂) k ≤ ⊤)).op ≫
        (homOfLE (inf_le_right : W ≤ _)).op = (homOfLE (le_top : W ≤ ⊤)).op := rfl
    rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp, hcomp, map_add,
      zmodSectionOfLCFun_res_of_le Y p hY c₁ (inf_le_left.trans inf_le_left),
      zmodSectionOfLCFun_res_of_le Y p hY c₂ (inf_le_left.trans inf_le_right), ← map_add]
    have hck : c₁ x + c₂ x = k := hx
    rw [hck]
    exact (zmodCastHom_comm _ _ (Y.presheaf.map (homOfLE inf_le_right).op).hom k).symm).symm

@[simp] private lemma zmodSectionAddMonoidHom_apply (Y : Scheme.{u}) (p : ℕ)
    (hY : (p : Γ(Y, ⊤)) = 0) (c : LocallyConstant Y (ZMod p)) :
    zmodSectionAddMonoidHom Y p hY c = zmodSectionOfLCFun Y p hY c := rfl

private lemma zmodSectionAddMonoidHom_naturality {Y Z : Scheme.{u}} (f : Y ⟶ Z) (p : ℕ)
    (hY : (p : Γ(Y, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0) (c : LocallyConstant Z (ZMod p)) :
    f.appTop (zmodSectionAddMonoidHom Z p hZ c) =
      zmodSectionAddMonoidHom Y p hY (c.comap f.base.hom) := by
  refine zmodSectionOfLCFun_unique Y p hY (c.comap f.base.hom) fun k ↦ ?_
  let VZ : Z.Opens := lcFiberOpen Z p c k
  have hnat : Z.presheaf.map (homOfLE (le_top : VZ ≤ ⊤)).op ≫ f.app VZ =
      f.app ⊤ ≫ Y.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ VZ ≤ f ⁻¹ᵁ ⊤)).op :=
    f.naturality (homOfLE (le_top : VZ ≤ ⊤)).op
  have heval := congr($(hnat.symm) (zmodSectionOfLCFun Z p hZ c))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, zmodSectionOfLCFun_res_fiber]
    at heval
  exact heval.trans (zmodCastHom_comm _ _ (f.app VZ).hom k)

private lemma zmodSectionAddMonoidHom_pow_sub_self (Y : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hY : (p : Γ(Y, ⊤)) = 0) (c : LocallyConstant Y (ZMod p)) :
    (zmodSectionAddMonoidHom Y p hY c) ^ p - zmodSectionAddMonoidHom Y p hY c = 0 := by
  apply TopCat.Presheaf.section_ext Y.sheaf ⊤; intro x hx
  refine germ_eq_of_res_eq Y (le_top : lcFiberOpen Y p c (c x) ≤ ⊤) hx rfl ?_
  rw [map_sub, map_pow, map_zero, zmodSectionAddMonoidHom_apply, zmodSectionOfLCFun_res_fiber]
  change (zmodCastHomOfNatCastEqZero _ (c x)) ^ p - zmodCastHomOfNatCastEqZero _ (c x) = 0
  rw [zmodCast_pow_eq_self_of_natCast_eq_zero, sub_self]

private lemma zmodSectionAddMonoidHom_injective (Y : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hY : (p : Γ(Y, ⊤)) = 0) : Function.Injective (zmodSectionAddMonoidHom Y p hY) := by
  intro c₁ c₂ heq; ext x
  have hkx : (p : Y.residueField x) = 0 := by
    rw [← map_natCast (Y.Γevaluation x).hom, hY, map_zero]
  have := charP_of_prime_natCast_eq_zero hkx
  apply RingHom.injective (zmodCastHomOfNatCastEqZero hkx)
  rw [← evaluation_zmodSectionOfLCFun Y p hY c₁ x, ← evaluation_zmodSectionOfLCFun Y p hY c₂ x]
  exact congrArg (Y.Γevaluation x) heq

private lemma res_basicOpen_eq_zero_of_mul_eq_zero (Y : Scheme.{u}) {W : Y.Opens}
    (hW : IsAffineOpen W) {a e : Γ(Y, W)} (hae : a * e = 0) :
    Y.presheaf.map (homOfLE (Y.basicOpen_le e)).op a = 0 := by
  let _ : Algebra Γ(Y, W) Γ(Y, Y.basicOpen e) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le e)).op).hom.toAlgebra
  have hloc : IsLocalization.Away e Γ(Y, Y.basicOpen e) := hW.isLocalization_basicOpen e
  exact (IsLocalization.map_eq_zero_iff (Submonoid.powers e) Γ(Y, Y.basicOpen e) a).mpr
    ⟨⟨e, 1, pow_one e⟩, by simpa [mul_comm] using hae⟩

private lemma mem_basicOpen_idem_iff (Y : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hY : (p : Γ(Y, ⊤)) = 0) (s : Γ(Y, ⊤)) (f : Y → ZMod p)
    (hf_spec : ∀ x : Y, Y.Γevaluation x s =
      zmodCastHomOfNatCastEqZero (by rw [← map_natCast (Y.Γevaluation x).hom, hY, map_zero]) (f x))
    (W : Y.Opens) (y : Y) (hy : y ∈ W) (k : ZMod p) :
    let sW : Γ(Y, W) := Y.presheaf.map (homOfLE le_top).op s
    let cWk : Γ(Y, W) := zmodCastHomOfNatCastEqZero (natCast_eq_zero_app Y p hY W) k
    y ∈ Y.basicOpen (1 - (sW - cWk) ^ (p - 1)) ↔ f y = k := by
  intro sW cWk
  have hky : (p : Y.residueField y) = 0 := by
    rw [← map_natCast (Y.Γevaluation y).hom, hY, map_zero]
  have : CharP (Y.residueField y) p := charP_of_prime_natCast_eq_zero hky
  rw [← Y.evaluation_ne_zero_iff_mem_basicOpen y hy]
  have heval_W : Y.evaluation W y hy sW = Y.Γevaluation y s := by
    change (Y.presheaf.map (homOfLE le_top).op ≫ Y.presheaf.germ W y hy ≫ Y.residue y) s =
      (Y.presheaf.germ ⊤ y trivial ≫ Y.residue y) s
    rw [TopCat.Presheaf.germ_res_assoc]
  have heval_e : Y.evaluation W y hy (1 - (sW - cWk) ^ (p - 1)) =
      1 - (zmodCastHomOfNatCastEqZero hky (f y - k)) ^ (p - 1) := by
    simp only [cWk, map_sub, map_one, map_pow, heval_W, hf_spec y]
    rw [zmodCastHom_comm _ hky (Y.evaluation W y hy).hom k, ← map_sub]
  rw [heval_e]
  by_cases hfk : f y = k
  · subst hfk
    rw [sub_self, map_zero, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), sub_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  · rw [← map_pow, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hfk), map_one, sub_self]
    exact ⟨fun h0 ↦ False.elim (h0 rfl), fun h ↦ False.elim (hfk h)⟩

private lemma exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero (Y : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hY : (p : Γ(Y, ⊤)) = 0) {s : Γ(Y, ⊤)} (hs : s ^ p - s = 0) :
    ∃ c : LocallyConstant Y (ZMod p), zmodSectionAddMonoidHom Y p hY c = s := by
  have hkx : ∀ x : Y, (p : Y.residueField x) = 0 := fun x ↦ by
    rw [← map_natCast (Y.Γevaluation x).hom, hY, map_zero]
  have hsx : ∀ x : Y, (Y.Γevaluation x s) ^ p - Y.Γevaluation x s = 0 := fun x ↦ by
    rw [← map_pow, ← map_sub, hs, map_zero]
  let f : Y → ZMod p := fun x ↦
    (exists_unique_zmod_of_pow_sub_self_eq_zero (hkx x) (hsx x)).choose
  have hf_spec : ∀ x : Y, Y.Γevaluation x s = zmodCastHomOfNatCastEqZero (hkx x) (f x) :=
    fun x ↦ (exists_unique_zmod_of_pow_sub_self_eq_zero (hkx x) (hsx x)).choose_spec.1
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]; intro x
    obtain ⟨W, _, hxW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (U := ⊤) (show x ∈ (⊤ : Y.Opens) from trivial)
    let eWx : Γ(Y, W) := 1 - (Y.presheaf.map (homOfLE le_top).op s -
      zmodCastHomOfNatCastEqZero (natCast_eq_zero_app Y p hY W) (f x)) ^ (p - 1)
    refine ⟨(Y.basicOpen eWx : Set Y), (Y.basicOpen eWx).isOpen,
      (mem_basicOpen_idem_iff Y p hY s f hf_spec W x hxW (f x)).mpr rfl, fun y hy ↦ ?_⟩
    exact (mem_basicOpen_idem_iff Y p hY s f hf_spec W y (Y.basicOpen_le eWx hy) (f x)).mp hy
  let c : LocallyConstant Y (ZMod p) := ⟨f, hlc⟩
  refine ⟨c, (zmodSectionOfLCFun_unique Y p hY c fun k ↦ ?_).symm⟩
  let Vk : Y.Opens := lcFiberOpen Y p c k
  apply TopCat.Presheaf.section_ext Y.sheaf Vk; intro x hx
  obtain ⟨W, hW, hxW, hW_le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
  have hW_p : (p : Γ(Y, W)) = 0 := natCast_eq_zero_app Y p hY W
  let sW : Γ(Y, W) := Y.presheaf.map (homOfLE le_top).op s
  let cWk : Γ(Y, W) := zmodCastHomOfNatCastEqZero hW_p k
  let eWk : Γ(Y, W) := 1 - (sW - cWk) ^ (p - 1)
  have hsW_as : sW ^ p - sW = 0 := by rw [← map_pow, ← map_sub, hs, map_zero]
  have hres_basic : Y.presheaf.map (homOfLE (Y.basicOpen_le eWk)).op (sW - cWk) = 0 :=
    res_basicOpen_eq_zero_of_mul_eq_zero Y hW
      (by simpa [cWk, eWk, hsW_as] using sub_zmodCast_mul_idem_eq_neg_pow_sub hW_p sW k)
  refine germ_eq_of_res_eq Y ((Y.basicOpen_le eWk).trans hW_le) hx
    ((mem_basicOpen_idem_iff Y p hY s f hf_spec W x hxW k).mpr hx) ?_
  have h1 : Y.presheaf.map (homOfLE ((Y.basicOpen_le eWk).trans hW_le)).op
        (Y.presheaf.map (homOfLE le_top).op s) =
      Y.presheaf.map (homOfLE (Y.basicOpen_le eWk)).op sW := by
    have htop1 : (homOfLE (le_top : Vk ≤ ⊤)).op ≫
        (homOfLE ((Y.basicOpen_le eWk).trans hW_le)).op =
        (homOfLE (le_top : Y.basicOpen eWk ≤ ⊤)).op := rfl
    have htop2 : (homOfLE (le_top : W ≤ ⊤)).op ≫ (homOfLE (Y.basicOpen_le eWk)).op =
        (homOfLE (le_top : Y.basicOpen eWk ≤ ⊤)).op := rfl
    rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp, htop1, ← htop2,
      Y.presheaf.map_comp, ConcreteCategory.comp_apply]
  have h2 : Y.presheaf.map (homOfLE ((Y.basicOpen_le eWk).trans hW_le)).op
        (lcFiberSection Y p hY c k) =
      Y.presheaf.map (homOfLE (Y.basicOpen_le eWk)).op cWk :=
    (zmodCastHom_comm _ (natCast_eq_zero_app Y p hY (Y.basicOpen eWk))
      (Y.presheaf.map (homOfLE ((Y.basicOpen_le eWk).trans hW_le)).op).hom k).trans
      (zmodCastHom_comm hW_p (natCast_eq_zero_app Y p hY (Y.basicOpen eWk))
        (Y.presheaf.map (homOfLE (Y.basicOpen_le eWk)).op).hom k).symm
  rw [h1, h2, ← sub_eq_zero, ← map_sub]; exact hres_basic

end SchemeZModGluing

section ArtinSchreierSheafMorphisms

private lemma natCast_eq_zero_over (S : Scheme.{u}) (p : ℕ) (hS : (p : Γ(S, ⊤)) = 0)
    (T : Over S) : (p : Γ(T.left, ⊤)) = 0 := by
  rw [← map_natCast T.hom.appTop.hom, hS, map_zero]

private def gaEndoAppHom {S : Scheme.{u}} {T : Over S} (φ : Γ(T.left, ⊤) →+ Γ(T.left, ⊤)) :
    S.Ga.obj.obj (op T) ⟶ S.Ga.obj.obj (op T) :=
  @AddCommGrpCat.ofHom Γ(T.left, ⊤) Γ(T.left, ⊤) _ _ φ

private def toGaAppHom {S : Scheme.{u}} {T : Over S} {G : Type u} [AddCommGroup G]
    (φ : G →+ Γ(T.left, ⊤)) : AddCommGrpCat.of G ⟶ S.Ga.obj.obj (op T) :=
  @AddCommGrpCat.ofHom G Γ(T.left, ⊤) _ _ φ

private def gaEvalAddHom {S : Scheme.{u}} {T : (Over S)ᵒᵖ} {A : AddCommGrpCat.{u}}
    (g : A ⟶ ((CategoryTheory.evaluation (Over S)ᵒᵖ AddCommGrpCat.{u}).obj T).obj S.Ga.obj) :
    A →+ Γ(T.unop.left, ⊤) :=
  g.hom

variable (S : Scheme.{u}) (p : ℕ)

private def zmodToGaPresheafHom (hS : (p : Γ(S, ⊤)) = 0) :
    (S.zmodSheaf p).obj ⟶ S.Ga.obj where
  app T := toGaAppHom (zmodSectionAddMonoidHom T.unop.left p (natCast_eq_zero_over S p hS T.unop))
  naturality T T' f := by
    ext c
    exact (zmodSectionAddMonoidHom_naturality f.unop.left p
      (natCast_eq_zero_over S p hS T'.unop) (natCast_eq_zero_over S p hS T.unop) c).symm

/-- The constant-subring inclusion `ι_{S, p} : (ℤ/pℤ) ⟶ 𝔾_a` on `(Over S, fpqcTopology.over S)`
when `(p : Γ(S, ⊤)) = 0`. -/
def zmodToGa (hS : (p : Γ(S, ⊤)) = 0) : S.zmodSheaf p ⟶ S.Ga where
  hom := zmodToGaPresheafHom S p hS

/-- The constant-subring inclusion `ι_{S, p} : (ℤ/pℤ)_{S_ét} ⟶ 𝔾_a` on `S_ét` when
`(p : Γ(S, ⊤)) = 0`, gluing `c : LocallyConstant U.left (ZMod p)` along open fibers `c ⁻¹' {k}`. -/
@[expose] def smallEtaleZModToGa (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallEtaleZMod p ⟶ S.smallEtaleGa :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).map (S.zmodToGa p hS)

/-- Definitional unfolding of `S.smallEtaleZModToGa p hS` as the pushforward of `S.zmodToGa p hS`
to `S_ét`. -/
theorem smallEtaleZModToGa_def (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallEtaleZModToGa p hS =
      ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology (fpqcTopology.over S)).map (S.zmodToGa p hS) := rfl

/-- Restriction of `(S.smallEtaleZModToGa p hS).hom.app (op U) c` to the open fiber
`c ⁻¹' {k}` equals the canonical cast of `k : ZMod p`. -/
lemma smallEtaleZModToGa_app_res_fiber (hS : (p : Γ(S, ⊤)) = 0) (U : S.Etale)
    (c : LocallyConstant U.left (ZMod p)) (k : ZMod p)
    (hk : (p : Γ(U.left, ⟨c ⁻¹' {k}, c.isLocallyConstant.isOpen_fiber k⟩)) = 0 := by
      rw [← map_natCast
        ((U.left.presheaf.map (homOfLE le_top).op).hom.comp U.hom.appTop.hom), hS, map_zero]) :
    U.left.presheaf.map
      (homOfLE (le_top : (⟨c ⁻¹' {k}, c.isLocallyConstant.isOpen_fiber k⟩ : U.left.Opens) ≤ ⊤)).op
      ((S.smallEtaleZModToGa p hS).hom.app (op U) c) = ZMod.castHom (ringChar.dvd hk) _ k :=
  zmodSectionOfLCFun_res_fiber U.left p (natCast_eq_zero_over S p hS ((Etale.forget S).obj U)) c k

/-- Evaluating `(S.smallEtaleZModToGa p hS).hom.app (op U)` on `const _ k` yields the canonical
image of `k : ZMod p` in `Γ(U.left, ⊤)`. -/
@[simp, grind =] lemma smallEtaleZModToGa_app_const (hS : (p : Γ(S, ⊤)) = 0) (U : S.Etale)
    (k : ZMod p)
    (hU : (p : Γ(U.left, ⊤)) = 0 := by rw [← map_natCast U.hom.appTop.hom, hS, map_zero]) :
    ((S.smallEtaleZModToGa p hS).hom.app (op U) (LocallyConstant.const U.left k) : Γ(U.left, ⊤)) =
      ZMod.castHom (ringChar.dvd hU) Γ(U.left, ⊤) k := by
  symm
  exact zmodSectionOfLCFun_unique U.left p
    (natCast_eq_zero_over S p hS ((Etale.forget S).obj U)) (LocallyConstant.const U.left k)
    fun l ↦ by
      by_cases hkl : l = k
      · subst hkl; exact zmodCastHom_comm hU _ (U.left.presheaf.map (homOfLE le_top).op).hom l
      · have := subsingleton_sections_of_eq_bot U.left (lcFiberOpen_const_eq_bot U.left p hkl)
        exact Subsingleton.elim _ _

/-- The constant-subring inclusion `ι_{S, p} : (ℤ/pℤ)_{S_Nis} ⟶ 𝔾_a` on `S_Nis` when
`(p : Γ(S, ⊤)) = 0`. -/
@[expose] def smallNisnevichZModToGa (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallNisnevichZMod p ⟶ S.smallNisnevichGa :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).map (S.zmodToGa p hS)

/-- Definitional unfolding of `S.smallNisnevichZModToGa p hS` as the pushforward of
`S.zmodToGa p hS` to `S_Nis`. -/
theorem smallNisnevichZModToGa_def (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallNisnevichZModToGa p hS =
      ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallNisnevichTopology (fpqcTopology.over S)).map (S.zmodToGa p hS) := rfl

/-- Evaluating `(S.smallNisnevichZModToGa p hS).hom.app (op U)` on `const _ k` yields the
canonical image of `k : ZMod p` in `Γ(U.left, ⊤)`. -/
@[simp, grind =] lemma smallNisnevichZModToGa_app_const (hS : (p : Γ(S, ⊤)) = 0) (U : S.Etale)
    (k : ZMod p)
    (hU : (p : Γ(U.left, ⊤)) = 0 := by rw [← map_natCast U.hom.appTop.hom, hS, map_zero]) :
    ((S.smallNisnevichZModToGa p hS).hom.app (op U) (LocallyConstant.const U.left k) :
      Γ(U.left, ⊤)) = ZMod.castHom (ringChar.dvd hU) Γ(U.left, ⊤) k :=
  smallEtaleZModToGa_app_const S p hS U k hU

variable [Fact p.Prime]

/-- The Artin–Schreier sheaf endomorphism `℘_S : 𝔾_a ⟶ 𝔾_a` on `(Over S, fpqcTopology.over S)`
when `(p : Γ(S, ⊤)) = 0`, sending `x ↦ x ^ p - x`. -/
def artinSchreierHom (hS : (p : Γ(S, ⊤)) = 0) : S.Ga ⟶ S.Ga where
  hom :=
    { app T := gaEndoAppHom (ringArtinSchreierAddMonoidHom (natCast_eq_zero_over S p hS T.unop))
      naturality T _ f := by
        ext (x : Γ(T.unop.left, ⊤))
        let φ := f.unop.left.appTop.hom
        exact ((map_sub φ (x ^ p) x).trans (congrArg (· - φ x) (map_pow φ x p))).symm }

/-- On sections over `T : Over S`, `S.artinSchreierHom p hS` sends `x` to `x ^ p - x`. -/
@[simp, grind =] lemma artinSchreierHom_app_apply (hS : (p : Γ(S, ⊤)) = 0) (T : Over S)
    (x : Γ(T.left, ⊤)) : (S.artinSchreierHom p hS).hom.app (op T) x = x ^ p - x := by exact rfl

/-- The Artin–Schreier sheaf endomorphism `℘_S : 𝔾_a ⟶ 𝔾_a` on `S_ét` when `(p : Γ(S, ⊤)) = 0`,
sending `x ↦ x ^ p - x` on sections over every `U ∈ S_ét`. -/
@[expose] def smallEtaleArtinSchreierHom (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallEtaleGa ⟶ S.smallEtaleGa :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).map (S.artinSchreierHom p hS)

/-- Definitional unfolding of `S.smallEtaleArtinSchreierHom p hS` as the pushforward of
`S.artinSchreierHom p hS` to `S_ét`. -/
theorem smallEtaleArtinSchreierHom_def (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallEtaleArtinSchreierHom p hS =
      ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology (fpqcTopology.over S)).map (S.artinSchreierHom p hS) := rfl

/-- On sections over `U : S.Etale`, `S.smallEtaleArtinSchreierHom p hS` sends `x` to
`x ^ p - x`. -/
@[simp, grind =] lemma smallEtaleArtinSchreierHom_app_apply (hS : (p : Γ(S, ⊤)) = 0) (U : S.Etale)
    (x : Γ(U.left, ⊤)) : (S.smallEtaleArtinSchreierHom p hS).hom.app (op U) x = x ^ p - x :=
  S.artinSchreierHom_app_apply p hS ((Etale.forget S).obj U) x

/-- The Artin–Schreier sheaf endomorphism `℘_S : 𝔾_a ⟶ 𝔾_a` on `S_Nis` when `(p : Γ(S, ⊤)) = 0`. -/
@[expose] def smallNisnevichArtinSchreierHom (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallNisnevichGa ⟶ S.smallNisnevichGa :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).map (S.artinSchreierHom p hS)

/-- Definitional unfolding of `S.smallNisnevichArtinSchreierHom p hS` as the pushforward of
`S.artinSchreierHom p hS` to `S_Nis`. -/
theorem smallNisnevichArtinSchreierHom_def (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallNisnevichArtinSchreierHom p hS =
      ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallNisnevichTopology (fpqcTopology.over S)).map (S.artinSchreierHom p hS) := rfl

/-- On sections over `U : S.Etale`, `S.smallNisnevichArtinSchreierHom p hS` sends `x` to
`x ^ p - x`. -/
@[simp, grind =] lemma smallNisnevichArtinSchreierHom_app_apply (hS : (p : Γ(S, ⊤)) = 0)
    (U : S.Etale) (x : Γ(U.left, ⊤)) :
    (S.smallNisnevichArtinSchreierHom p hS).hom.app (op U) x = x ^ p - x :=
  S.artinSchreierHom_app_apply p hS ((Etale.forget S).obj U) x

private lemma zmodToGaPresheafHom_comp_artinSchreierHom (hS : (p : Γ(S, ⊤)) = 0) :
    zmodToGaPresheafHom S p hS ≫ (S.artinSchreierHom p hS).hom = 0 := by
  ext T c
  change (zmodSectionAddMonoidHom T.unop.left p (natCast_eq_zero_over S p hS T.unop) c) ^ p -
    zmodSectionAddMonoidHom T.unop.left p (natCast_eq_zero_over S p hS T.unop) c = 0
  exact zmodSectionAddMonoidHom_pow_sub_self T.unop.left p
    (natCast_eq_zero_over S p hS T.unop) c

/-- On `(Over S, fpqcTopology.over S)`, `zmodToGa ≫ artinSchreierHom = 0`. -/
@[reassoc (attr := simp), grind =]
theorem zmodToGa_comp_artinSchreierHom (hS : (p : Γ(S, ⊤)) = 0) :
    S.zmodToGa p hS ≫ S.artinSchreierHom p hS = 0 :=
  Sheaf.hom_ext (zmodToGaPresheafHom_comp_artinSchreierHom S p hS)

private lemma eval_artinSchreier_eq_zero {T : (Over S)ᵒᵖ} (hS : (p : Γ(S, ⊤)) = 0)
    {A : AddCommGrpCat.{u}}
    (g : A ⟶ ((CategoryTheory.evaluation (Over S)ᵒᵖ AddCommGrpCat.{u}).obj T).obj S.Ga.obj)
    (hg : g ≫ ((CategoryTheory.evaluation (Over S)ᵒᵖ AddCommGrpCat.{u}).obj T).map
      (S.artinSchreierHom p hS).hom = 0) (a : A) :
    (gaEvalAddHom g a) ^ p - gaEvalAddHom g a = 0 :=
  ConcreteCategory.congr_hom hg a

private def isLimitZModPresheafKernelFork (hS : (p : Γ(S, ⊤)) = 0) :
    IsLimit (KernelFork.ofι (zmodToGaPresheafHom S p hS)
      (zmodToGaPresheafHom_comp_artinSchreierHom S p hS)) :=
  evaluationJointlyReflectsLimits _ fun T ↦
    (KernelFork.isLimitMapConeEquiv _ _).symm <|
      KernelFork.IsLimit.ofι _ (KernelFork.map_condition _ _)
        (fun {A} g hg ↦ AddCommGrpCat.ofHom
          { toFun a := (exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero T.unop.left p
              (natCast_eq_zero_over S p hS T.unop)
              (eval_artinSchreier_eq_zero S p hS g hg a)).choose
            map_zero' := zmodSectionAddMonoidHom_injective T.unop.left p
              (natCast_eq_zero_over S p hS T.unop) <|
              ((exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero T.unop.left p
                (natCast_eq_zero_over S p hS T.unop)
                (eval_artinSchreier_eq_zero S p hS g hg 0)).choose_spec.trans
                (map_zero (gaEvalAddHom g))).trans (map_zero _).symm
            map_add' a b := zmodSectionAddMonoidHom_injective T.unop.left p
              (natCast_eq_zero_over S p hS T.unop) <| by
              have hab := (exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero T.unop.left p
                (natCast_eq_zero_over S p hS T.unop)
                (eval_artinSchreier_eq_zero S p hS g hg (a + b))).choose_spec
              have ha := (exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero T.unop.left p
                (natCast_eq_zero_over S p hS T.unop)
                (eval_artinSchreier_eq_zero S p hS g hg a)).choose_spec
              have hb := (exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero T.unop.left p
                (natCast_eq_zero_over S p hS T.unop)
                (eval_artinSchreier_eq_zero S p hS g hg b)).choose_spec
              exact (hab.trans (map_add (gaEvalAddHom g) a b)).trans
                ((congrArg₂ (· + ·) ha.symm hb.symm).trans (map_add _ _ _).symm) })
        (fun g hg ↦ by
          ext a
          exact (exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero T.unop.left p
            (natCast_eq_zero_over S p hS T.unop)
            (eval_artinSchreier_eq_zero S p hS g hg a)).choose_spec)
        (fun g hg _ hm ↦ by
          ext a
          exact zmodSectionAddMonoidHom_injective T.unop.left p
            (natCast_eq_zero_over S p hS T.unop) <|
            (ConcreteCategory.congr_hom hm a).trans
              (exists_lc_zmodSection_eq_of_pow_sub_self_eq_zero T.unop.left p
                (natCast_eq_zero_over S p hS T.unop)
                (eval_artinSchreier_eq_zero S p hS g hg a)).choose_spec.symm)

/-- On `(Over S, fpqcTopology.over S)` with `(p : Γ(S, ⊤)) = 0`, `S.zmodToGa p hS` exhibits
`S.zmodSheaf p` as the categorical kernel of `℘_S : 𝔾_a ⟶ 𝔾_a`. -/
def isLimitZModKernelFork (hS : (p : Γ(S, ⊤)) = 0) :
    IsLimit (KernelFork.ofι (S.zmodToGa p hS) (S.zmodToGa_comp_artinSchreierHom p hS)) :=
  isLimitOfReflects (sheafToPresheaf (fpqcTopology.over S) AddCommGrpCat.{u}) <|
    (KernelFork.isLimitMapConeEquiv _ _).symm (isLimitZModPresheafKernelFork S p hS)

/-- The composite `(ℤ/pℤ)_{S_ét} ⟶ 𝔾_a ⟶ 𝔾_a` with `℘_S` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem smallEtaleZModToGa_comp_artinSchreierHom (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallEtaleZModToGa p hS ≫ S.smallEtaleArtinSchreierHom p hS = 0 := by
  let F := (Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)
  exact (F.map_comp (S.zmodToGa p hS) (S.artinSchreierHom p hS)).symm.trans
    ((congrArg F.map (S.zmodToGa_comp_artinSchreierHom p hS)).trans (F.map_zero _ _))

/-- The composite `(ℤ/pℤ)_{S_Nis} ⟶ 𝔾_a ⟶ 𝔾_a` with `℘_S` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem smallNisnevichZModToGa_comp_artinSchreierHom (hS : (p : Γ(S, ⊤)) = 0) :
    S.smallNisnevichZModToGa p hS ≫ S.smallNisnevichArtinSchreierHom p hS = 0 := by
  let F := (Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)
  exact (F.map_comp (S.zmodToGa p hS) (S.artinSchreierHom p hS)).symm.trans
    ((congrArg F.map (S.zmodToGa_comp_artinSchreierHom p hS)).trans (F.map_zero _ _))

/-- On `S_ét` with `(p : Γ(S, ⊤)) = 0`, `S.smallEtaleZModToGa p hS` exhibits `(ℤ/pℤ)_{S_ét}` as
the categorical kernel of `℘_S : 𝔾_a ⟶ 𝔾_a` (with no reducedness assumption on `S`). -/
def isLimitSmallEtaleZModKernelFork (hS : (p : Γ(S, ⊤)) = 0) :
    IsLimit (KernelFork.ofι (S.smallEtaleZModToGa p hS)
      (S.smallEtaleZModToGa_comp_artinSchreierHom p hS)) :=
  isLimitForkMapOfIsLimit'
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S))
    (S.zmodToGa_comp_artinSchreierHom p hS) (S.isLimitZModKernelFork p hS)

/-- On `S_Nis` with `(p : Γ(S, ⊤)) = 0`, `S.smallNisnevichZModToGa p hS` exhibits `(ℤ/pℤ)_{S_Nis}`
as the categorical kernel of `℘_S : 𝔾_a ⟶ 𝔾_a` (with no reducedness assumption on `S`). -/
def isLimitSmallNisnevichZModKernelFork (hS : (p : Γ(S, ⊤)) = 0) :
    IsLimit (KernelFork.ofι (S.smallNisnevichZModToGa p hS)
      (S.smallNisnevichZModToGa_comp_artinSchreierHom p hS)) :=
  isLimitForkMapOfIsLimit'
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S))
    (S.zmodToGa_comp_artinSchreierHom p hS) (S.isLimitZModKernelFork p hS)

/-- The constant-subring inclusion `(ℤ/pℤ)_{S_ét} ⟶ 𝔾_a` is a monomorphism on `S_ét`. -/
instance instMonoSmallEtaleZModToGa (hS : (p : Γ(S, ⊤)) = 0) :
    Mono (S.smallEtaleZModToGa p hS) :=
  Fork.IsLimit.mono (S.isLimitSmallEtaleZModKernelFork p hS)

/-- The constant-subring inclusion `(ℤ/pℤ)_{S_Nis} ⟶ 𝔾_a` is a monomorphism on `S_Nis`. -/
instance instMonoSmallNisnevichZModToGa (hS : (p : Γ(S, ⊤)) = 0) :
    Mono (S.smallNisnevichZModToGa p hS) :=
  Fork.IsLimit.mono (S.isLimitSmallNisnevichZModKernelFork p hS)

end ArtinSchreierSheafMorphisms

end AlgebraicGeometry.Scheme
