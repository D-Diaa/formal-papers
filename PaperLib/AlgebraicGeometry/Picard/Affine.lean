module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# The Affine Picard Isomorphism $\mathrm{Pic}(R) \cong \mathrm{Pic}(\mathrm{Spec}\,R)$

For a commutative ring $R$, the associated quasi-coherent sheaf functor $M \mapsto \widetilde{M}$
identifies invertible $R$-modules with invertible $\mathcal{O}_{\mathrm{Spec}\,R}$-modules, with
quasi-inverse given by global sections $\mathcal{L} \mapsto \Gamma(\mathrm{Spec}\,R, \mathcal{L})$.
Passing to isomorphism classes yields a canonical multiplicative group isomorphism
$\mathrm{Pic}(R) \xrightarrow{\sim} \mathrm{Pic}(\mathrm{Spec}\,R)$ that commutes with extension of
scalars along ring homomorphisms $\varphi \colon R \to S$ and scheme pullback along
$\mathrm{Spec}\,\varphi$.

Composing with the canonical isomorphism $X \xrightarrow{\sim} \mathrm{Spec}\,\Gamma(X, \top)$ on
an arbitrary affine scheme $X$ identifies $\mathrm{Pic}(X)$ with $\mathrm{Pic}(\Gamma(X, \top))$.
Consequently, $\mathrm{Pic}(X)$ vanishes whenever $\Gamma(X, \top)$ is a local ring, a semilocal
ring, or an integral domain with normalizable greatest common divisors (such as $\mathbb{Z}$), while
for any integral domain $R$ the class group $\mathrm{Cl}(R)$ maps isomorphically onto
$\mathrm{Pic}(\mathrm{Spec}\,R)$, and $\mathrm{Pic}(\mathrm{Spec}\,\mathbb{Z}[\sqrt{-5}])$ is
nontrivial.

## Main declarations

* `TauCeti.AlgebraicGeometry.isInvertible_tilde_iff` and
  `TauCeti.AlgebraicGeometry.isInvertible_tilde`: the associated sheaf $\widetilde{M}$ on
  $\mathrm{Spec}\,R$ is invertible if and only if $M$ is an invertible $R$-module.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tilde` and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.tildeCongr`: the invertible sheaf $\widetilde{M}$ on
  $\mathrm{Spec}\,R$ attached to an invertible $R$-module $M$, functorial in linear equivalences.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.invertible_moduleSpecΓ`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.fromTildeΓIso`, and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.fromTildeΓIso_def`: global sections of an invertible
  sheaf $\mathcal{L}$ on $\mathrm{Spec}\,R$ form an invertible $R$-module whose associated
  invertible sheaf is canonically isomorphic to $\mathcal{L}$.
* `TauCeti.AlgebraicGeometry.specPicHom` and `TauCeti.AlgebraicGeometry.specPicMulEquiv`: the
  affine Picard comparison homomorphism and group isomorphism
  $\mathrm{Pic}(R) \simeq^* \mathrm{Pic}(\mathrm{Spec}\,R)$.
* `TauCeti.AlgebraicGeometry.pullback_specPicMulEquiv`,
  `TauCeti.AlgebraicGeometry.pullbackHom_comp_specPicMulEquiv`, and
  `TauCeti.AlgebraicGeometry.pullback_mk_tilde_algebraMap`: naturality of the affine Picard
  isomorphism under ring homomorphisms and scheme pullback.
* `TauCeti.AlgebraicGeometry.affinePicMulEquiv`: the canonical group isomorphism
  $\mathrm{Pic}(X) \simeq^* \mathrm{Pic}(\Gamma(X, \top))$ for any affine scheme $X$.
* `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_isAffine_of_isLocalRing`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_isAffine_of_finite_maximalSpectrum`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_isAffine_of_isGCDMonoid`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_finite_maximalSpectrum`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isGCDMonoid`, and
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_int`: vanishing of $\mathrm{Pic}(X)$
  over local, semilocal, and GCD affine coordinate rings, including $\mathrm{Spec}\,\mathbb{Z}$.
* `TauCeti.AlgebraicGeometry.classGroupMulEquivSpecPic`: the canonical isomorphism
  $\mathrm{Cl}(R) \simeq^* \mathrm{Pic}(\mathrm{Spec}\,R)$ for an integral domain $R$.
* `CommRing.Pic.nontrivial_zsqrtd_neg_five` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.nontrivial_spec_zsqrtd_neg_five`: nontriviality of
  $\mathrm{Pic}(\mathbb{Z}[\sqrt{-5}])$ and $\mathrm{Pic}(\mathrm{Spec}\,\mathbb{Z}[\sqrt{-5}])$.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CommRing.Pic

-- Kept global: synthesized downstream by `AffineSpace.PolynomialPicard.Picard`.
/-- Domain-authentic non-vacuity witness: the Picard group `Pic(ℤ[√-5])` is nontrivial, witnessed
by the non-principal invertible ideal `(2, 1 + √-5)` in `ℤ[√-5]`. -/
noncomputable instance nontrivial_zsqrtd_neg_five :
    Nontrivial (CommRing.Pic (Zsqrtd (-5))) := by
  have hdom : NoZeroDivisors (Zsqrtd (-5)) :=
    ⟨fun {a b} hab ↦ by
      have h := congr_arg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero,
        Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0),
        Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] at h
      exact h⟩
  have : IsDomain (Zsqrtd (-5)) := NoZeroDivisors.to_isDomain (Zsqrtd (-5))
  let K := FractionRing (Zsqrtd (-5))
  let α : Zsqrtd (-5) := ⟨1, 1⟩
  let β : Zsqrtd (-5) := ⟨1, -1⟩
  have hαβ : α * β = (2 : Zsqrtd (-5)) * 3 := by decide
  have h2_ne : (2 : Zsqrtd (-5)) ≠ 0 := by decide
  have ha2_ne : algebraMap (Zsqrtd (-5)) K 2 ≠ 0 :=
    fun h ↦ h2_ne (IsFractionRing.injective (Zsqrtd (-5)) K (h.trans (map_zero _).symm))
  let a2 : K := algebraMap (Zsqrtd (-5)) K 2
  let aα : K := algebraMap (Zsqrtd (-5)) K α
  let aβ : K := algebraMap (Zsqrtd (-5)) K β
  let I : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {a2, aα}
  let J : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {1, a2⁻¹ * aβ}
  have hmul3 : aα * (a2⁻¹ * aβ) = algebraMap (Zsqrtd (-5)) K 3 := by
    have h1 : aα * aβ = a2 * algebraMap (Zsqrtd (-5)) K 3 := by
      change algebraMap (Zsqrtd (-5)) K α * algebraMap (Zsqrtd (-5)) K β = _
      rw [← map_mul, hαβ, map_mul]
    calc aα * (a2⁻¹ * aβ) = a2⁻¹ * (aα * aβ) := by ring
      _ = a2⁻¹ * (a2 * algebraMap (Zsqrtd (-5)) K 3) := by rw [h1]
      _ = algebraMap (Zsqrtd (-5)) K 3 := by rw [← mul_assoc, inv_mul_cancel₀ ha2_ne, one_mul]
  have hIJ : I * J = 1 := by
    apply le_antisymm
    · rw [Submodule.span_mul_span, Submodule.span_le, Submodule.one_eq_range]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ⟨2, (mul_one a2).symm⟩
        · rw [Set.mem_singleton_iff.mp hy']
          refine ⟨β, ?_⟩
          change algebraMap (Zsqrtd (-5)) K β = a2 * (a2⁻¹ * aβ)
          rw [← mul_assoc, mul_inv_cancel₀ ha2_ne, one_mul]
      · rw [Set.mem_singleton_iff.mp hx']
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ⟨α, (mul_one aα).symm⟩
        · rw [Set.mem_singleton_iff.mp hy']
          exact ⟨3, hmul3.symm⟩
    · rw [Submodule.one_le]
      have h3 : algebraMap (Zsqrtd (-5)) K 3 ∈ I * J := by
        rw [← hmul3]
        exact Submodule.mul_mem_mul (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      have h2 : algebraMap (Zsqrtd (-5)) K 2 ∈ I * J := by
        simpa using Submodule.mul_mem_mul
          (Submodule.subset_span (Set.mem_insert a2 {aα}))
          (Submodule.subset_span (Set.mem_insert (1 : K) {a2⁻¹ * aβ}))
      have h1 : (1 : K) = algebraMap (Zsqrtd (-5)) K 3 - algebraMap (Zsqrtd (-5)) K 2 := by
        rw [← map_sub]
        norm_num
      rw [h1]
      exact (I * J).sub_mem h3 h2
  let u : (Submodule (Zsqrtd (-5)) K)ˣ := Units.mkOfMulEqOne I J hIJ
  refine ⟨⟨Submodule.unitsToPic (Zsqrtd (-5)) K u, 1, ?_⟩⟩
  intro hu
  have hker : u ∈ (Submodule.unitsToPic (Zsqrtd (-5)) K).ker := hu
  rw [Submodule.ker_unitsToPic] at hker
  obtain ⟨x, hx⟩ := hker
  have hspan : Submodule.span (Zsqrtd (-5)) {(x : K)} = I := congr_arg Units.val hx
  have hxI : (x : K) ∈ I := by
    rw [← hspan]
    exact Submodule.subset_span rfl
  obtain ⟨u1, u2, hγ⟩ := Submodule.mem_span_pair.mp hxI
  let γ : Zsqrtd (-5) := u1 * 2 + u2 * α
  have hxγ : (x : K) = algebraMap (Zsqrtd (-5)) K γ := by
    simpa [γ, a2, aα, Algebra.smul_def, mul_comm] using hγ.symm
  have ha2_mem : a2 ∈ Submodule.span (Zsqrtd (-5)) {(x : K)} := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  have haα_mem : aα ∈ Submodule.span (Zsqrtd (-5)) {(x : K)} := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha2_mem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp haα_mem
  have hr' : r * γ = 2 := IsFractionRing.injective (Zsqrtd (-5)) K <| by
    simpa [hxγ, a2, Algebra.smul_def] using hr
  have hs' : s * γ = α := IsFractionRing.injective (Zsqrtd (-5)) K <| by
    simpa [hxγ, aα, Algebra.smul_def] using hs
  have hnr_nonneg : 0 ≤ r.norm := Zsqrtd.norm_nonneg (by decide) r
  have hnγ : γ.norm = γ.re * γ.re + 5 * (γ.im * γ.im) := by
    simp only [Zsqrtd.norm_def]
    ring
  have h4 : r.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 4 := by
    have h := congr_arg Zsqrtd.norm hr'
    rw [Zsqrtd.norm_mul, hnγ, show (2 : Zsqrtd (-5)).norm = 4 by decide] at h
    exact h
  have h6 : s.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 6 := by
    have h := congr_arg Zsqrtd.norm hs'
    rw [Zsqrtd.norm_mul, hnγ, show α.norm = 6 by decide] at h
    exact h
  have him0 : γ.im = 0 := by
    by_contra him
    have him2 : 1 ≤ γ.im * γ.im := by
      rcases lt_or_gt_of_ne him with hlt | hgt <;> nlinarith
    have hre2 : 0 ≤ γ.re * γ.re := mul_self_nonneg γ.re
    rcases eq_or_lt_of_le hnr_nonneg with hnr0 | hnr_pos
    · linarith [show r.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 0 by rw [← hnr0, zero_mul]]
    · nlinarith
  have hsub : (s.norm - r.norm) * (γ.re * γ.re) = 2 := by
    rw [him0] at h4 h6
    linarith
  have hre1 : γ.re = 1 ∨ γ.re = -1 := by
    by_contra hne
    push Not at hne
    have hge2 : 2 ≤ γ.re ∨ γ.re ≤ -2 ∨ γ.re = 0 := by omega
    rcases hge2 with h2' | h2' | h0'
    · have hsq : 4 ≤ γ.re * γ.re := by nlinarith
      have hpos : 0 < s.norm - r.norm := by nlinarith
      nlinarith
    · have hsq : 4 ≤ γ.re * γ.re := by nlinarith
      have hpos : 0 < s.norm - r.norm := by nlinarith
      nlinarith
    · rw [h0'] at hsub
      norm_num at hsub
  have hγ_re : γ.re = 2 * u1.re + u2.re - 5 * u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).re = _
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul]
    ring
  have hγ_im : γ.im = 2 * u1.im + u2.re + u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).im = _
    simp only [Zsqrtd.im_add, Zsqrtd.im_mul]
    ring
  omega

end CommRing.Pic

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section TildeInvertible

variable {R : CommRingCat.{u}}

/-- For any `R`-module `M`, the associated quasi-coherent sheaf `M~` on `Spec R` is an invertible
sheaf if and only if `M` is an invertible `R`-module. -/
theorem isInvertible_tilde_iff (M : ModuleCat.{u} R) :
    SheafOfModules.isInvertible (Spec R) (tilde M) ↔ Module.Invertible R M := by
  constructor
  · intro h
    let L : InvertibleSheaf (Spec R) := ⟨tilde M, h⟩
    let E : FiniteLocallyFreeSheaf (Spec R) := (InvertibleSheaf.toFiniteLocallyFree (Spec R)).obj L
    obtain ⟨hfin, hproj⟩ := (isFiniteLocallyFree_tilde_iff M).mp E.property
    let Mfp : (finiteProjectiveModules R).FullSubcategory :=
      ⟨M, finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩⟩
    refine Module.invertible_iff_rankAtStalk_eq_one.mpr ⟨hfin, hproj, fun p ↦ ?_⟩
    have hrank := FiniteLocallyFreeSheaf.rank_finiteProjectiveEquiv_functor_obj_apply Mfp p
    have hiso : ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv R).functor.obj Mfp).rank = E.rank :=
      FiniteLocallyFreeSheaf.rank_eq_of_iso (Iso.refl (tilde M))
    exact hrank.symm.trans ((DFunLike.congr_fun hiso p).trans
      (InvertibleSheaf.rank_toFiniteLocallyFree_apply L p))
  · intro h
    obtain ⟨hfin, hproj, hrank⟩ := Module.invertible_iff_rankAtStalk_eq_one.mp h
    let Mfp : (finiteProjectiveModules R).FullSubcategory :=
      ⟨M, finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩⟩
    let E : FiniteLocallyFreeSheaf (Spec R) :=
      (FiniteLocallyFreeSheaf.finiteProjectiveEquiv R).functor.obj Mfp
    exact (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).mpr fun p ↦
      (FiniteLocallyFreeSheaf.rank_finiteProjectiveEquiv_functor_obj_apply Mfp p).trans (hrank p)

/-- The associated sheaf `M~` on `Spec R` of an invertible `R`-module `M` is invertible. -/
instance isInvertible_tilde (M : ModuleCat.{u} R) [Module.Invertible R M] :
    SheafOfModules.isInvertible (Spec R) (tilde M) :=
  (isInvertible_tilde_iff M).mpr ‹_›

namespace InvertibleSheaf

-- Exposed so that `(tilde R M).obj` reduces definitionally to `AlgebraicGeometry.tilde` in
-- morphism types of the full subcategory `InvertibleSheaf (Spec R)`.
/-- The invertible sheaf `M~` on `Spec R` associated with an invertible `R`-module `M`. -/
@[expose]
def tilde (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] : InvertibleSheaf (Spec R) :=
  ⟨_root_.AlgebraicGeometry.tilde (ModuleCat.of R M), isInvertible_tilde (ModuleCat.of R M)⟩

/-- Unfolding lemma for `InvertibleSheaf.tilde`. -/
lemma tilde_def (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    tilde R M = ⟨_root_.AlgebraicGeometry.tilde (ModuleCat.of R M),
      isInvertible_tilde (ModuleCat.of R M)⟩ := rfl

/-- The underlying `𝒪_{Spec R}`-module of `InvertibleSheaf.tilde R M` is the associated
quasi-coherent sheaf of `M`. -/
@[simp, grind =]
lemma tilde_obj (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    (tilde R M).obj = _root_.AlgebraicGeometry.tilde (ModuleCat.of R M) := rfl

/-- An `R`-linear equivalence between invertible `R`-modules induces an isomorphism of their
associated invertible sheaves on `Spec R`. -/
def tildeCongr {M N : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    [AddCommGroup N] [Module R N] [Module.Invertible R N] (e : M ≃ₗ[R] N) :
    tilde R M ≅ tilde R N :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible (Spec R))
    ((_root_.AlgebraicGeometry.tilde.functor R).mapIso e.toModuleIso)

/-- Unfolding lemma for `InvertibleSheaf.tildeCongr`. -/
lemma tildeCongr_def {M N : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    [AddCommGroup N] [Module R N] [Module.Invertible R N] (e : M ≃ₗ[R] N) :
    tildeCongr e = ObjectProperty.isoMk (SheafOfModules.isInvertible (Spec R))
      ((_root_.AlgebraicGeometry.tilde.functor R).mapIso e.toModuleIso) := by rfl

/-- The underlying sheaf morphism of `(tildeCongr e).hom` is the image of `e` under
`AlgebraicGeometry.tilde.functor R`. -/
@[simp, grind =]
lemma tildeCongr_hom_hom {M N : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    [AddCommGroup N] [Module R N] [Module.Invertible R N] (e : M ≃ₗ[R] N) :
    (tildeCongr e).hom.hom =
      (_root_.AlgebraicGeometry.tilde.functor R).map e.toModuleIso.hom := by rfl

/-- The underlying sheaf morphism of `(tildeCongr e).inv` is the image of `e.symm` under
`AlgebraicGeometry.tilde.functor R`. -/
@[simp, grind =]
lemma tildeCongr_inv_hom {M N : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    [AddCommGroup N] [Module R N] [Module.Invertible R N] (e : M ≃ₗ[R] N) :
    (tildeCongr e).inv.hom =
      (_root_.AlgebraicGeometry.tilde.functor R).map e.toModuleIso.inv := by rfl

/-- `tildeCongr` sends the identity linear equivalence to the identity sheaf isomorphism. -/
@[simp, grind =]
lemma tildeCongr_refl (M : Type u) [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    tildeCongr (LinearEquiv.refl R M) = Iso.refl (tilde R M) := by
  ext : 1
  apply ObjectProperty.hom_ext
  exact (_root_.AlgebraicGeometry.tilde.functor R).map_id (ModuleCat.of R M)

/-- `tildeCongr` preserves composition of `R`-linear equivalences. -/
@[simp, grind =]
lemma tildeCongr_trans {M N P : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    [AddCommGroup N] [Module R N] [Module.Invertible R N]
    [AddCommGroup P] [Module R P] [Module.Invertible R P]
    (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    tildeCongr (e₁ ≪≫ₗ e₂) = tildeCongr e₁ ≪≫ tildeCongr e₂ := by
  ext : 1
  apply ObjectProperty.hom_ext
  exact (_root_.AlgebraicGeometry.tilde.functor R).map_comp
    e₁.toModuleIso.hom e₂.toModuleIso.hom

/-- `tildeCongr` sends the inverse linear equivalence `e.symm` to `(tildeCongr e).symm`. -/
@[simp, grind =]
lemma tildeCongr_symm {M N : Type u} [AddCommGroup M] [Module R M] [Module.Invertible R M]
    [AddCommGroup N] [Module R N] [Module.Invertible R N] (e : M ≃ₗ[R] N) :
    tildeCongr e.symm = (tildeCongr e).symm := by
  ext : 1
  rfl

/-- The global sections `Γ(Spec R, L)` of an invertible sheaf `L` on `Spec R` form an invertible
`R`-module. -/
instance invertible_moduleSpecΓ (L : InvertibleSheaf (Spec R)) :
    Module.Invertible R (moduleSpecΓFunctor.obj L.obj) := by
  let e : _root_.AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj L.obj) ≅ L.obj :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ L.obj)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L.obj)
  exact (isInvertible_tilde_iff (moduleSpecΓFunctor.obj L.obj)).mp
    ((SheafOfModules.isInvertible (Spec R)).prop_of_iso e.symm L.property)

/-- For any invertible sheaf `L` on `Spec R`, the counit `Γ(Spec R, L)~ ⟶ L` is an isomorphism of
invertible sheaves. -/
def fromTildeΓIso (L : InvertibleSheaf (Spec R)) :
    tilde R (moduleSpecΓFunctor.obj L.obj) ≅ L :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible (Spec R))
    (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ L.obj)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L.obj))

/-- Unfolding lemma for `InvertibleSheaf.fromTildeΓIso`. -/
lemma fromTildeΓIso_def (L : InvertibleSheaf (Spec R)) :
    fromTildeΓIso L = ObjectProperty.isoMk (SheafOfModules.isInvertible (Spec R))
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ L.obj)
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L.obj)) := by rfl

/-- The underlying sheaf morphism of `(fromTildeΓIso L).hom` is the counit
`Scheme.Modules.fromTildeΓ L.obj`. -/
@[simp, grind =]
lemma fromTildeΓIso_hom_hom (L : InvertibleSheaf (Spec R)) :
    (fromTildeΓIso L).hom.hom = Scheme.Modules.fromTildeΓ L.obj := by rfl

end InvertibleSheaf

end TildeInvertible

section SpecPic

private lemma tilde_mk_eq (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    LineBundleClass.mk (InvertibleSheaf.tilde R (CommRing.Pic.mk R M)) =
      LineBundleClass.mk (InvertibleSheaf.tilde R M) :=
  LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(_root_.AlgebraicGeometry.tilde.functor R).mapIso
      (CommRing.Pic.mk.linearEquiv R M).toModuleIso⟩

/-- The affine Picard comparison homomorphism `Pic(R) →* Pic(Spec R)` sending the isomorphism class
of an invertible `R`-module `M` to the isomorphism class of its associated invertible sheaf `M~`. -/
def specPicHom (R : CommRingCat.{u}) : CommRing.Pic R →* LineBundleClass (Spec R) where
  toFun c := LineBundleClass.mk (InvertibleSheaf.tilde R c)
  map_one' := by
    rw [← CommRing.Pic.mk_self, tilde_mk_eq, LineBundleClass.mk_eq_one_iff]
    exact ⟨(Functor.Monoidal.εIso (_root_.AlgebraicGeometry.tilde.functor R)).symm⟩
  map_mul' c₁ c₂ := by
    rw [CommRing.Pic.mul_eq_tensor, tilde_mk_eq, ← LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨(Functor.Monoidal.μIso (_root_.AlgebraicGeometry.tilde.functor R)
      (ModuleCat.of R c₁) (ModuleCat.of R c₂)).symm ≪≫
        (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tilde R c₁)
          (InvertibleSheaf.tilde R c₂)).symm⟩

/-- Unfolding lemma for `specPicHom` evaluated on a class `c : CommRing.Pic R`. -/
lemma specPicHom_def (R : CommRingCat.{u}) (c : CommRing.Pic R) :
    specPicHom R c = LineBundleClass.mk (InvertibleSheaf.tilde R c) := by rfl

/-- Evaluating `specPicHom R` on the class `[M]` of an invertible `R`-module `M` yields `[M~]`. -/
@[simp, grind =]
lemma specPicHom_mk (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    specPicHom R (CommRing.Pic.mk R M) = LineBundleClass.mk (InvertibleSheaf.tilde R M) :=
  tilde_mk_eq R M

/-- The canonical group isomorphism `Pic(R) ≃* Pic(Spec R)` sending `[M]` to `[M~]`, with inverse
sending `[L]` to `[Γ(Spec R, L)]`. -/
def specPicMulEquiv (R : CommRingCat.{u}) : CommRing.Pic R ≃* LineBundleClass (Spec R) where
  toFun := specPicHom R
  invFun := LineBundleClass.lift (fun L ↦ CommRing.Pic.mk R (moduleSpecΓFunctor.obj L.obj))
    fun L K ⟨e⟩ ↦ CommRing.Pic.mk_eq_mk_iff.mpr
      ⟨((moduleSpecΓFunctor (R := R)).mapIso e).toLinearEquiv⟩
  left_inv c := by
    rw [specPicHom_def, LineBundleClass.lift_mk, CommRing.Pic.mk_eq_iff]
    exact ⟨(_root_.AlgebraicGeometry.tilde.toTildeΓNatIso.app
      (ModuleCat.of R c)).symm.toLinearEquiv⟩
  right_inv a := by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
    rw [LineBundleClass.lift_mk, specPicHom_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible (Spec R)).ι.mapIso (InvertibleSheaf.fromTildeΓIso L)⟩
  map_mul' := map_mul (specPicHom R)

/-- Unfolding lemma for `specPicMulEquiv` evaluated on a class `c : CommRing.Pic R`. -/
lemma specPicMulEquiv_def (R : CommRingCat.{u}) (c : CommRing.Pic R) :
    specPicMulEquiv R c = LineBundleClass.mk (InvertibleSheaf.tilde R c) := by rfl

-- Intentionally `@[grind =]` rather than `@[simp]`: `simpNF` rejects `@[simp]` because
-- `MulEquiv.toMonoidHom_eq_coe` rewrites the LHS to `↑(specPicMulEquiv R)`, and tagging the
-- coerced form `@[simp]` would compete with `MulEquiv.coe_toMonoidHom` on applied terms.
/-- The underlying monoid homomorphism of `specPicMulEquiv` is the affine Picard comparison map
`specPicHom`. -/
@[grind =]
lemma toMonoidHom_specPicMulEquiv (R : CommRingCat.{u}) :
    (specPicMulEquiv R).toMonoidHom = specPicHom R := by
  ext c
  rfl

/-- Evaluating `specPicMulEquiv R` on `[M]` yields the line bundle class `[M~]`. -/
@[simp, grind =]
lemma specPicMulEquiv_mk (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    specPicMulEquiv R (CommRing.Pic.mk R M) = LineBundleClass.mk (InvertibleSheaf.tilde R M) :=
  tilde_mk_eq R M

/-- Evaluating `(specPicMulEquiv R).symm` on `[L]` yields `[Γ(Spec R, L)]`. -/
@[simp, grind =]
lemma specPicMulEquiv_symm_mk (R : CommRingCat.{u}) (L : InvertibleSheaf (Spec R)) :
    (specPicMulEquiv R).symm (LineBundleClass.mk L) =
      CommRing.Pic.mk R (moduleSpecΓFunctor.obj L.obj) :=
  LineBundleClass.lift_mk L

-- Harmless overlap with `specPicMulEquiv_mk`: under default bottom-up `simp`, an explicit
-- `CommRing.Pic.mk` inside `specPicMulEquiv R _` reduces first via `specPicMulEquiv_mk`, while
-- this lemma handles general `c : CommRing.Pic R` and pushes `Spec.map φ` pullback inside.
/-- Base-change naturality of the affine Picard isomorphism: pulling back along `Spec.map φ`
corresponds to extension of scalars `S ⊗_R -` on `CommRing.Pic`. -/
@[simp, grind =]
theorem pullback_specPicMulEquiv {R S : CommRingCat.{u}} (φ : R ⟶ S) (c : CommRing.Pic R) :
    LineBundleClass.pullback (Spec.map φ) (specPicMulEquiv R c) =
      specPicMulEquiv S (CommRing.Pic.mapRingHom φ.hom c) := by
  let _ : Algebra R S := φ.hom.toAlgebra
  have hmap : CommRing.Pic.mapRingHom φ.hom c = CommRing.Pic.mk S (S ⊗[R] c) := by
    rw [show φ.hom = algebraMap R S from rfl, CommRing.Pic.mapRingHom_algebraMap,
      CommRing.Pic.mapAlgebra_apply]
  rw [hmap, specPicMulEquiv_mk, specPicMulEquiv_def, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj (Spec.map φ) (InvertibleSheaf.tilde R c)) ≪≫
    (tildeFunctorCompPullbackIso φ).app (ModuleCat.of R c) ≪≫
    (_root_.AlgebraicGeometry.tilde.functor S).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R c))⟩

/-- Bundled homomorphism form of base-change naturality for `specPicMulEquiv`. -/
theorem pullbackHom_comp_specPicMulEquiv {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (LineBundleClass.pullbackHom (Spec.map φ)).comp (specPicMulEquiv R).toMonoidHom =
      (specPicMulEquiv S).toMonoidHom.comp (CommRing.Pic.mapRingHom φ.hom) := by
  ext c
  simp only [MonoidHom.comp_apply, LineBundleClass.pullbackHom_apply, MulEquiv.coe_toMonoidHom,
    pullback_specPicMulEquiv]

/-- Pulling back the class `[M~]` of an invertible `R`-module `M` along `Spec(algebraMap R S)`
yields the class `[(S ⊗_R M)~]` on `Spec S`. -/
theorem pullback_mk_tilde_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    LineBundleClass.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (LineBundleClass.mk (InvertibleSheaf.tilde (.of R) M)) =
      LineBundleClass.mk (InvertibleSheaf.tilde (.of S) (S ⊗[R] M)) := by
  rw [← specPicMulEquiv_mk, pullback_specPicMulEquiv, CommRingCat.hom_ofHom,
    CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapAlgebra_apply, specPicMulEquiv_mk,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨(_root_.AlgebraicGeometry.tilde.functor (.of S)).mapIso
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (CommRing.Pic.mk.linearEquiv R M)).toModuleIso⟩

end SpecPic

section AffineScheme

/-- For any affine scheme `X`, pullback along the canonical isomorphism `X ≅ Spec Γ(X, ⊤)` followed
by the inverse of `specPicMulEquiv` gives a canonical group isomorphism
`Pic(X) ≃* Pic(Γ(X, ⊤))`. -/
def affinePicMulEquiv (X : Scheme.{u}) [IsAffine X] :
    LineBundleClass X ≃* CommRing.Pic Γ(X, ⊤) where
  toFun a := (specPicMulEquiv Γ(X, ⊤)).symm (LineBundleClass.pullback X.isoSpec.inv a)
  invFun c := LineBundleClass.pullback X.isoSpec.hom (specPicMulEquiv Γ(X, ⊤) c)
  left_inv a := by
    dsimp only
    rw [MulEquiv.apply_symm_apply, LineBundleClass.pullback_comp, X.isoSpec.hom_inv_id,
      LineBundleClass.pullback_id]
  right_inv c := by
    dsimp only
    rw [LineBundleClass.pullback_comp, X.isoSpec.inv_hom_id, LineBundleClass.pullback_id,
      MulEquiv.symm_apply_apply]
  map_mul' a b := by
    rw [LineBundleClass.pullback_mul, map_mul]

/-- The underlying monoid homomorphism of `affinePicMulEquiv X` factors as pullback along
`X.isoSpec.inv` followed by `(specPicMulEquiv Γ(X, ⊤)).symm`. -/
lemma affinePicMulEquiv_def (X : Scheme.{u}) [IsAffine X] :
    (affinePicMulEquiv X).toMonoidHom =
      (specPicMulEquiv Γ(X, ⊤)).symm.toMonoidHom.comp
        (LineBundleClass.pullbackHom X.isoSpec.inv) := by
  ext a
  simp only [MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply, LineBundleClass.pullbackHom_apply]
  rfl

/-- Evaluating `affinePicMulEquiv X` pulls back along `X.isoSpec.inv` and applies
`(specPicMulEquiv Γ(X, ⊤)).symm`. -/
@[simp, grind =]
lemma affinePicMulEquiv_apply (X : Scheme.{u}) [IsAffine X] (a : LineBundleClass X) :
    affinePicMulEquiv X a =
      (specPicMulEquiv Γ(X, ⊤)).symm (LineBundleClass.pullback X.isoSpec.inv a) := by rfl

/-- Evaluating `(affinePicMulEquiv X).symm` applies `specPicMulEquiv Γ(X, ⊤)` and pulls back
along `X.isoSpec.hom`. -/
@[simp, grind =]
lemma affinePicMulEquiv_symm_apply (X : Scheme.{u}) [IsAffine X] (c : CommRing.Pic Γ(X, ⊤)) :
    (affinePicMulEquiv X).symm c =
      LineBundleClass.pullback X.isoSpec.hom (specPicMulEquiv Γ(X, ⊤) c) := by rfl

namespace LineBundleClass

-- Scoped because it is subsumed globally by `subsingleton_of_isAffine_of_finite_maximalSpectrum`
-- (via `IsLocalRing → Unique MaximalSpectrum → Finite MaximalSpectrum`).
/-- The Picard group of an affine scheme whose ring of global sections is a local ring is
trivial. -/
scoped instance subsingleton_of_isAffine_of_isLocalRing (X : Scheme.{u}) [IsAffine X]
    [IsLocalRing Γ(X, ⊤)] : Subsingleton (LineBundleClass X) :=
  (affinePicMulEquiv X).toEquiv.subsingleton

/-- The Picard group of an affine scheme whose ring of global sections is semilocal (finitely many
maximal ideals) is trivial. -/
instance subsingleton_of_isAffine_of_finite_maximalSpectrum (X : Scheme.{u}) [IsAffine X]
    [Finite (MaximalSpectrum Γ(X, ⊤))] : Subsingleton (LineBundleClass X) :=
  (affinePicMulEquiv X).toEquiv.subsingleton

/-- The Picard group of an affine scheme whose ring of global sections is an integral domain with
normalizable greatest common divisors (in particular, a unique factorization domain) is trivial. -/
instance subsingleton_of_isAffine_of_isGCDMonoid (X : Scheme.{u}) [IsAffine X]
    [IsDomain Γ(X, ⊤)] [IsGCDMonoid Γ(X, ⊤)] : Subsingleton (LineBundleClass X) :=
  (affinePicMulEquiv X).toEquiv.subsingleton

/-- The Picard group of the spectrum of a semilocal ring is trivial. -/
instance subsingleton_spec_of_finite_maximalSpectrum (R : Type u) [CommRing R]
    [Finite (MaximalSpectrum R)] : Subsingleton (LineBundleClass (Spec (.of R))) :=
  (specPicMulEquiv (.of R)).symm.toEquiv.subsingleton

/-- The Picard group of the spectrum of an integral domain with normalizable greatest common
divisors is trivial. -/
instance subsingleton_spec_of_isGCDMonoid (R : Type u) [CommRing R] [IsDomain R]
    [IsGCDMonoid R] : Subsingleton (LineBundleClass (Spec (.of R))) :=
  (specPicMulEquiv (.of R)).symm.toEquiv.subsingleton

-- Scoped because it is subsumed globally by `subsingleton_spec_of_isGCDMonoid`.
/-- Concrete triviality witness: the Picard group of `Spec ℤ` is trivial. -/
scoped instance subsingleton_spec_int : Subsingleton (LineBundleClass (Spec (.of ℤ))) :=
  inferInstance

-- Scoped as a concrete witness to keep global typeclass search clean.
/-- Domain-authentic non-vacuity witness: the Picard group `Pic(Spec ℤ[√-5])` is nontrivial,
witnessed by the non-principal invertible ideal `(2, 1 + √-5)` in `ℤ[√-5]`. -/
scoped instance nontrivial_spec_zsqrtd_neg_five :
    Nontrivial (LineBundleClass (Spec (.of (Zsqrtd (-5))))) :=
  (specPicMulEquiv (.of (Zsqrtd (-5)))).symm.toEquiv.nontrivial

end LineBundleClass

/-- For any integral domain `R`, composing `ClassGroup.equivPic R` with `specPicMulEquiv` yields a
canonical group isomorphism `Cl(R) ≃* Pic(Spec R)`. -/
def classGroupMulEquivSpecPic (R : Type u) [CommRing R] [IsDomain R] :
    ClassGroup R ≃* LineBundleClass (Spec (.of R)) :=
  (ClassGroup.equivPic R).trans (specPicMulEquiv (.of R))

/-- Unfolding lemma for `classGroupMulEquivSpecPic`. -/
lemma classGroupMulEquivSpecPic_def (R : Type u) [CommRing R] [IsDomain R] :
    classGroupMulEquivSpecPic R = (ClassGroup.equivPic R).trans (specPicMulEquiv (.of R)) := by rfl

/-- Evaluating `classGroupMulEquivSpecPic R` maps `ClassGroup R` through `ClassGroup.equivPic R`
and `specPicMulEquiv (.of R)`. -/
@[simp, grind =]
lemma classGroupMulEquivSpecPic_apply (R : Type u) [CommRing R] [IsDomain R] (c : ClassGroup R) :
    classGroupMulEquivSpecPic R c = specPicMulEquiv (.of R) (ClassGroup.equivPic R c) := by rfl

/-- Evaluating `(classGroupMulEquivSpecPic R).symm` maps through `(specPicMulEquiv (.of R)).symm`
and `(ClassGroup.equivPic R).symm`. -/
@[simp, grind =]
lemma classGroupMulEquivSpecPic_symm_apply (R : Type u) [CommRing R] [IsDomain R]
    (a : LineBundleClass (Spec (.of R))) :
    (classGroupMulEquivSpecPic R).symm a =
      (ClassGroup.equivPic R).symm ((specPicMulEquiv (.of R)).symm a) := by rfl

end AffineScheme

end

end TauCeti.AlgebraicGeometry
