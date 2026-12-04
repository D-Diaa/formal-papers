module

public import PaperLib.RingTheory.GradedResolution.BettiSplitting
public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import PaperLib.RingTheory.MvPolynomial.Polarization

import PaperLib.RingTheory.GradedResolution.DisjointSum
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Homological Invariance under Monomial Polarization

Over a field `k` and finite variable type `V`, this module proves **Herzog–Hibi Corollary 1.6.3**:
monomial polarization preserves all graded Betti numbers `TauCeti.polyBetti`, bigraded Betti
series `TauCeti.polyBettiSeries`, Castelnuovo–Mumford regularity `TauCeti.polyReg`, and projective
dimension `TauCeti.polyPd`, for both `quotientIdealObj` and `ofIdealObj`.

The proof proceeds in four steps without invoking a general Künneth theorem:
1. **Regular degree-1 variable step (`polyBetti_quotientIdealObj_sup_X_of_colon_eq_self`)**:
   when `A.colon {X w} = A`, `precomp_smul_eq_zero_on_ext` splits the `Ext` long exact sequence of
   `colonShortComplex` into `β_{i,j}(S/(A ⊔ (X w))) = β_{i,j}(S/A) + β_{i-1,j-1}(S/A)`.
2. **Flat extension by one variable (`colon_map_rename_some_X_none`)**:
   adjoining a fresh variable `none : Option V` gives `E.colon {X none} = E`, and
   `polyBetti_quotientIdealObj_rename_some` (from `DisjointSum`) gives
   `β_{i,j}(S'/E) = β_{i,j}(S/I)`.
3. **One-step peeling invariance (`polyBetti_quotientIdealObj_peelIdeal`)**:
   shearing `peelIdeal k x I` via `MvPolynomial.peelShearEquiv k x` turns `X none - X (some x)`
   into `X none` and identifies `L ⊔ (X none)` with `E ⊔ (X none)`, cancelling in Step 1 by
   induction on `i`.
4. **Full polarization invariance**:
   strong induction on `∑ v, (max 1 (b v) - 1)` reduces `polarizeIdeal k b I` to iterated peeling
   (`polarVarPeelEquiv`) and the unit-bound renaming base case (`polarVarUnitEquiv`).

## Main declarations

* `TauCeti.polyBetti_quotientIdealObj_sup_X_of_colon_eq_self`,
  `TauCeti.colon_map_rename_some_X_none`.
* `TauCeti.polyBetti_quotientIdealObj_peelIdeal`, `TauCeti.polyBetti_ofIdealObj_peelIdeal`.
* `TauCeti.isHomogeneous_polarizeIdeal`, `TauCeti.polyBetti_quotientIdealObj_polarizeIdeal`,
  `TauCeti.polyBetti_ofIdealObj_polarizeIdeal`,
  `TauCeti.polyBettiSeries_quotientIdealObj_polarizeIdeal`,
  `TauCeti.polyBettiSeries_ofIdealObj_polarizeIdeal`,
  `TauCeti.polyReg_quotientIdealObj_polarizeIdeal`, `TauCeti.polyReg_ofIdealObj_polarizeIdeal`,
  `TauCeti.polyPd_quotientIdealObj_polarizeIdeal`, `TauCeti.polyPd_ofIdealObj_polarizeIdeal`
  (plus `*_span_monomial` convenience variants).
* `TauCeti.witness_polarizeIdeal_polyReg_polyPd_finTwo_rat`: concrete `[Nontrivial]` witness on
  `I = Ideal.span {X 0 ^ 2 * X 1, X 1 ^ 3}` in `MvPolynomial (Fin 2) ℚ`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Regular degree-1 variable Betti step -/

section RegularVarStep

universe u

variable {W k : Type u} [Field k] [Finite W]

attribute [local instance] mvPolynomialGradedAlgebra

/-- **Regular degree-1 variable Betti formula**: if `A` is a homogeneous ideal of
`MvPolynomial W k` and `w : W` satisfies `A.colon {MvPolynomial.X w} = A`, then
`polyBetti (S / (A ⊔ (X w))) i j = polyBetti (S / A) i j + polyBetti (S / A) (i - 1) (j - 1)`
(with `0` in place of the second term when `i = 0`). -/
theorem polyBetti_quotientIdealObj_sup_X_of_colon_eq_self
    {A : Ideal (MvPolynomial W k)} (hA : A.IsHomogeneous (mvPolynomialGrade W k))
    (w : W) (hcol : A.colon ({MvPolynomial.X w} : Set (MvPolynomial W k)) = A)
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj W k (A ⊔ Ideal.span {MvPolynomial.X w})
        (hA.sup (Ideal.homogeneous_span _ _
          (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one W k w⟩)))) i j =
      polyBetti (quotientIdealObj W k A hA) i j +
        if i = 0 then 0 else polyBetti (quotientIdealObj W k A hA) (i - 1) (j - 1) := by
  let xw : MvPolynomial W k := MvPolynomial.X w
  have hxw : xw ∈ mvPolynomialGrade W k 1 := X_mem_mvPolynomialGrade_one W k w
  let S := colonShortComplex hxw hA
  have hS : S.ShortExact := colonShortComplex_shortExact hxw hA
  have : Module.Finite (MvPolynomial W k) S.X₁ :=
    inferInstanceAs (Module.Finite (MvPolynomial W k)
      (MvPolynomial W k ⧸ A.colon ({xw} : Set (MvPolynomial W k))))
  have : Module.Finite (MvPolynomial W k) S.X₂ :=
    inferInstanceAs (Module.Finite (MvPolynomial W k) (MvPolynomial W k ⧸ A))
  have : Module.Finite (MvPolynomial W k) S.X₃ :=
    inferInstanceAs (Module.Finite (MvPolynomial W k)
      (MvPolynomial W k ⧸ (A ⊔ Ideal.span {xw})))
  let Q := quotientIdealObj W k A hA
  let Qcol := quotientIdealObj W k (A.colon {xw}) (hA.colon_singleton ⟨1, hxw⟩)
  let eShift : S.X₁ ≅ Q.shiftObj 1 := GradedModuleCat.isoMk (M := S.X₁) (N := Q.shiftObj 1)
    { toFun := Submodule.factor (le_of_eq hcol)
      invFun := Submodule.factor (le_of_eq hcol.symm)
      left_inv := fun y ↦ by induction y using Submodule.Quotient.induction_on with | H _ => rfl
      right_inv := fun y ↦ by induction y using Submodule.Quotient.induction_on with | H _ => rfl
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
    fun p y ↦ by
      induction y using Submodule.Quotient.induction_on with | H a =>
        rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_shiftObj_piece_iff]
        change Ideal.Quotient.mk (A.colon {xw}) a ∈ Qcol.grading.piece (p - 1) ↔
          Ideal.Quotient.mk A a ∈ Q.grading.piece (p - 1)
        rw [mem_quotientIdealGrading_piece_iff, mem_quotientIdealGrading_piece_iff]
        exact ⟨fun ⟨b, hb, hmk⟩ ↦ ⟨b, hb, Ideal.Quotient.eq.mpr (hcol ▸ Ideal.Quotient.eq.mp hmk)⟩,
          fun ⟨b, hb, hmk⟩ ↦ ⟨b, hb, Ideal.Quotient.eq.mpr (hcol.symm ▸ Ideal.Quotient.eq.mp hmk)⟩⟩
  let mulXw : Q.shiftObj 1 ⟶ Q := GradedModuleCat.ofHom (M := Q.shiftObj 1) (N := Q)
    (LinearMap.lsmul (MvPolynomial W k) Q xw)
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]
      rw [GradedModuleCat.mem_shiftObj_piece_iff] at hy
      simpa [add_sub_cancel] using SetLike.GradedSMul.smul_mem hxw hy)
  have hfac : S.f = eShift.hom ≫ mulXw := GradedModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
    induction y using Submodule.Quotient.induction_on with | H _ => rfl
  have hf0 : ∀ (n : ℕ) (m : ℤ)
      (α : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade W k)) S.X₂
        (mvPolynomialResidueObj W k) n m),
      (Ext.mk₀ S.f).comp α (zero_add n) = 0 := fun n m α ↦ by
    rw [hfac, ← Ext.mk₀_comp_mk₀ eShift.hom mulXw,
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
      precomp_smul_eq_zero_on_ext zero_lt_one hxw n m, Ext.comp_zero]
  rw [polyBetti_eq_of_shortExact_precomp_eq_zero hS hf0 i j]
  congr 1
  split_ifs with hi
  · rfl
  · rw [polyBetti_of_iso eShift, polyBetti_shiftObj]

end RegularVarStep

/-! ### 2. Flat extension by one variable -/

section FlatExtension

universe u

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

private lemma optionEquivLeft_comp_rename_some (g : MvPolynomial V k) :
    MvPolynomial.optionEquivLeft k V (MvPolynomial.rename Option.some g) =
      Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.C_mul]

private lemma optionEquivLeft_mem_ideal_map_rename_some_iff
    {I : Ideal (MvPolynomial V k)} {f : MvPolynomial (Option V) k} :
    f ∈ Ideal.map (MvPolynomial.rename Option.some).toRingHom I ↔
      ∀ m : ℕ, (MvPolynomial.optionEquivLeft k V f).coeff m ∈ I := by
  let e := MvPolynomial.optionEquivLeft k V
  let J : Ideal (Polynomial (MvPolynomial V k)) :=
    Ideal.map (Polynomial.C : MvPolynomial V k →+* Polynomial (MvPolynomial V k)) I
  have heJ : Ideal.map e.toRingHom (Ideal.map (MvPolynomial.rename Option.some).toRingHom I) =
      J := by
    rw [Ideal.map_map]; congr 1
    exact RingHom.ext optionEquivLeft_comp_rename_some
  have hmemJ : ∀ p : Polynomial (MvPolynomial V k), p ∈ J ↔ ∀ m : ℕ, p.coeff m ∈ I := fun p ↦
    ⟨fun hp ↦ Submodule.span_induction
      (fun _ ⟨_, hg, hEq⟩ m ↦ hEq ▸ by rw [Polynomial.coeff_C]; split_ifs; exacts [hg, I.zero_mem])
      (by simp) (fun _ _ _ _ ha hb m ↦ by simpa using I.add_mem (ha m) (hb m))
      (fun _ _ _ ha m ↦ by
        rw [smul_eq_mul, Polynomial.coeff_mul]
        exact I.sum_mem fun uv _ ↦ I.mul_mem_left _ (ha uv.2)) hp,
    fun hp ↦ by
      rw [← p.sum_C_mul_X_pow_eq]
      exact J.sum_mem fun m _ ↦ by
        dsimp only; rw [mul_comm]; exact J.mul_mem_left _ (Ideal.mem_map_of_mem _ (hp m))⟩
  refine ⟨fun hf m ↦ (hmemJ (e f)).mp (heJ ▸ Ideal.mem_map_of_mem e.toRingHom hf) m, fun hf ↦ ?_⟩
  have hmap : e f ∈ Ideal.map e.toRingHom
      (Ideal.map (MvPolynomial.rename Option.some).toRingHom I) := heJ.symm ▸ (hmemJ (e f)).mpr hf
  obtain ⟨g, hg, hge⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmap
  exact (e.injective hge) ▸ hg

/-- Adjoining a fresh variable `none : Option V` makes `X none` a regular element modulo
`Ideal.map (MvPolynomial.rename Option.some).toRingHom I`. -/
theorem colon_map_rename_some_X_none (I : Ideal (MvPolynomial V k)) :
    (Ideal.map (MvPolynomial.rename Option.some).toRingHom I).colon
        ({MvPolynomial.X (none : Option V)} : Set (MvPolynomial (Option V) k)) =
      Ideal.map (MvPolynomial.rename Option.some).toRingHom I := by
  refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦ by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact (Ideal.map _ I).mul_mem_right _ hf
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
    optionEquivLeft_mem_ideal_map_rename_some_iff] at hf
  rw [optionEquivLeft_mem_ideal_map_rename_some_iff]
  intro m
  have h := hf (m + 1)
  rwa [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.coeff_X_mul] at h

end FlatExtension

/-! ### 3. One-step peeling invariance -/

section OneStepPeelingInvariance

universe u

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

private lemma peelShearEquiv_mem_mvPolynomialGrade_iff (x : V) {p : ℤ}
    {g : MvPolynomial (Option V) k} :
    MvPolynomial.peelShearEquiv k x g ∈ mvPolynomialGrade (Option V) k p ↔
      g ∈ mvPolynomialGrade (Option V) k p := by
  rcases lt_or_ge p 0 with hneg | hnonneg
  · rw [mvPolynomialGrade_of_neg (Option V) k hneg, Submodule.mem_bot, Submodule.mem_bot]
    exact (MvPolynomial.peelShearEquiv k x).map_eq_zero_iff
  · lift p to ℕ using hnonneg
    rw [mvPolynomialGrade_natCast]
    exact MvPolynomial.peelShearEquiv_mem_homogeneousSubmodule_iff k x p g

private lemma peelIdeal_top_eq_top (x : V) :
    MvPolynomial.peelIdeal k x (⊤ : Ideal (MvPolynomial V k)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (by
    rw [MvPolynomial.one_def, ← MvPolynomial.peelExponent_zero x]
    exact Ideal.subset_span ⟨0, by simp, rfl⟩) isUnit_one

private lemma peelIdeal_eq_top_iff (x : V) (I : Ideal (MvPolynomial V k)) :
    MvPolynomial.peelIdeal k x I = ⊤ ↔ I = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun h ↦ h ▸ peelIdeal_top_eq_top x⟩
  have h1 : (MvPolynomial.monomial (0 : Option V →₀ ℕ) (1 : k)) ∈ MvPolynomial.peelIdeal k x I :=
    htop.symm ▸ Submodule.mem_top
  obtain ⟨α, hα, hle⟩ := (MvPolynomial.monomial_one_mem_peelIdeal_iff k).mp h1
  have hα0 : α = 0 := by
    ext v
    have hv_none := Nat.le_zero.mp (hle none)
    by_cases hv : v = x
    · subst hv
      have hx := Nat.le_zero.mp (hle (some v))
      rw [MvPolynomial.peelExponent_none] at hv_none
      rw [MvPolynomial.peelExponent_some_self] at hx
      split_ifs at hv_none hx; exact hx
    · have hv' := Nat.le_zero.mp (hle (some v))
      rwa [MvPolynomial.peelExponent_some_ne x α hv] at hv'
  rw [hα0, MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.one_def] at hα
  exact Ideal.eq_top_of_isUnit_mem _ hα isUnit_one

private lemma ofIdealObj_eq_top_polyBetti {W : Type u}
    {J : Ideal (MvPolynomial W k)} (hJ : J.IsHomogeneous (mvPolynomialGrade W k))
    (hJtop : J = ⊤) (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj W k J hJ) i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  let g : ofIdealObj W k J hJ ⟶ GradedModuleCat.regular (𝒜 := mvPolynomialGrade W k) :=
    GradedModuleCat.ofHom J.subtype (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero, InternalGrading.ofDecomposition_piece]
      exact (GradedModuleCat.mem_ofIdeal_piece_iff _).mp hx)
  have : IsIso g := (GradedModuleCat.isIso_iff_bijective g).mpr
    ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, hJtop.symm ▸ Submodule.mem_top⟩, rfl⟩⟩
  rw [polyBetti_of_iso (asIso g), polyBetti_regular]

/-- **One-step peeling preserves graded Betti numbers of `quotientIdealObj`**: for any monomial
ideal `I` of `MvPolynomial V k` (`[Field k]`, `[Finite V]`) and `x : V`,
`polyBetti (S' / peelIdeal k x I) i j = polyBetti (S / I) i j`. -/
theorem polyBetti_quotientIdealObj_peelIdeal [Finite V]
    (x : V) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj (Option V) k (MvPolynomial.peelIdeal k x I)
        (isHomogeneous_ideal_of_isMonomialIdeal (Option V) k
          (MvPolynomial.isMonomialIdeal_peelIdeal k x I))) i j =
      polyBetti (quotientIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) i j := by
  let J := MvPolynomial.peelIdeal k x I
  have hJ : J.IsHomogeneous (mvPolynomialGrade (Option V) k) :=
    isHomogeneous_ideal_of_isMonomialIdeal (Option V) k
      (MvPolynomial.isMonomialIdeal_peelIdeal k x I)
  let σ := MvPolynomial.peelShearEquiv k x
  let L := Ideal.map σ.toRingHom J
  have hL : L.IsHomogeneous (mvPolynomialGrade (Option V) k) :=
    isHomogeneous_map_of_gradedAlgEquiv σ (fun _ _ ↦ peelShearEquiv_mem_mvPolynomialGrade_iff x) hJ
  have hLJ (n : ℕ) (m : ℤ) :
      polyBetti (quotientIdealObj (Option V) k L hL) n m =
        polyBetti (quotientIdealObj (Option V) k J hJ) n m :=
    polyBetti_quotientIdealObj_of_gradedAlgEquiv σ
      (fun _ _ ↦ peelShearEquiv_mem_mvPolynomialGrade_iff x) J hJ n m
  have hLcol : L.colon ({MvPolynomial.X (none : Option V)} : Set (MvPolynomial (Option V) k)) =
      L := by
    refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦ by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]; exact L.mul_mem_right _ hf
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
    obtain ⟨g, rfl⟩ := σ.surjective f
    have hmap : σ (g * (MvPolynomial.X (none : Option V) - MvPolynomial.X (some x))) ∈ L := by
      rwa [map_mul, MvPolynomial.peelShearEquiv_sub_X]
    obtain ⟨y, hy, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective).mp hmap
    have hgJ : g ∈ J := by
      rw [show J = MvPolynomial.peelIdeal k x I from rfl,
        ← MvPolynomial.colon_peelIdeal_sub_X_eq_self (R := k) x I,
        Submodule.mem_colon_singleton, smul_eq_mul]
      exact (σ.injective hy_eq) ▸ hy
    exact Ideal.mem_map_of_mem σ.toRingHom hgJ
  let E := Ideal.map (MvPolynomial.rename Option.some).toRingHom I
  have hIhom : I.IsHomogeneous (mvPolynomialGrade V k) :=
    isHomogeneous_ideal_of_isMonomialIdeal V k hI
  have hE : E.IsHomogeneous (mvPolynomialGrade (Option V) k) :=
    isHomogeneous_map_rename Option.some hIhom
  have hsup := MvPolynomial.map_peelShearEquiv_peelIdeal_sup_X_none k x hI
  have hXnone : (Ideal.span ({MvPolynomial.X (none : Option V)} :
      Set (MvPolynomial (Option V) k))).IsHomogeneous (mvPolynomialGrade (Option V) k) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one _ _ _⟩)
  have hsup_betti (n : ℕ) (m : ℤ) :
      polyBetti (quotientIdealObj (Option V) k (L ⊔ Ideal.span {MvPolynomial.X none})
        (hL.sup hXnone)) n m =
      polyBetti (quotientIdealObj (Option V) k (E ⊔ Ideal.span {MvPolynomial.X none})
        (hE.sup hXnone)) n m := by congr 2
  have hmain : ∀ n : ℕ, ∀ m : ℤ,
      polyBetti (quotientIdealObj (Option V) k L hL) n m =
        polyBetti (quotientIdealObj (Option V) k E hE) n m := fun n ↦ by
    induction n with
    | zero =>
      intro m
      have h1 := polyBetti_quotientIdealObj_sup_X_of_colon_eq_self hL none hLcol 0 m
      have h2 := polyBetti_quotientIdealObj_sup_X_of_colon_eq_self hE none
        (colon_map_rename_some_X_none I) 0 m
      have h3 := hsup_betti 0 m
      simp only [↓reduceIte, add_zero] at h1 h2; linarith
    | succ n ih =>
      intro m
      have h1 := polyBetti_quotientIdealObj_sup_X_of_colon_eq_self hL none hLcol (n + 1) m
      have h2 := polyBetti_quotientIdealObj_sup_X_of_colon_eq_self hE none
        (colon_map_rename_some_X_none I) (n + 1) m
      have h3 := hsup_betti (n + 1) m
      have hprev := ih (m - 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at h1 h2
      linarith
  rw [← hLJ i j, hmain i j]
  exact polyBetti_quotientIdealObj_rename_some I hIhom i j

/-- **One-step peeling preserves graded Betti numbers of `ofIdealObj`**: for any monomial ideal
`I` of `MvPolynomial V k` (`[Field k]`, `[Finite V]`) and `x : V`,
`polyBetti (ofIdealObj (Option V) k (peelIdeal k x I) _) i j = polyBetti (ofIdealObj V k I _) i j`.
-/
theorem polyBetti_ofIdealObj_peelIdeal [Finite V]
    (x : V) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj (Option V) k (MvPolynomial.peelIdeal k x I)
        (isHomogeneous_ideal_of_isMonomialIdeal (Option V) k
          (MvPolynomial.isMonomialIdeal_peelIdeal k x I))) i j =
      polyBetti (ofIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) i j := by
  by_cases hItop : I = ⊤
  · exact (ofIdealObj_eq_top_polyBetti _ (hItop.symm ▸ peelIdeal_top_eq_top x) i j).trans
      (ofIdealObj_eq_top_polyBetti _ hItop i j).symm
  · have hPtop : MvPolynomial.peelIdeal k x I ≠ ⊤ := fun h ↦ hItop ((peelIdeal_eq_top_iff x I).mp h)
    rw [polyBetti_ofIdealObj_eq_succ_quotient _ hPtop,
      polyBetti_ofIdealObj_eq_succ_quotient _ hItop]
    exact polyBetti_quotientIdealObj_peelIdeal x hI (i + 1) j

end OneStepPeelingInvariance

/-! ### 4. Full polarization invariance -/

section FullPolarizationInvariance

universe u

variable {V k : Type u}

attribute [local instance] mvPolynomialGradedAlgebra

/-- Every polarized monomial ideal `MvPolynomial.polarizeIdeal k b I` is homogeneous with respect
to `mvPolynomialGrade (MvPolynomial.PolarVar b) k`. -/
theorem isHomogeneous_polarizeIdeal [CommRing k] (b : V → ℕ) (I : Ideal (MvPolynomial V k)) :
    (MvPolynomial.polarizeIdeal k b I).IsHomogeneous
      (mvPolynomialGrade (MvPolynomial.PolarVar b) k) :=
  isHomogeneous_ideal_of_isMonomialIdeal (MvPolynomial.PolarVar b) k
    (MvPolynomial.isMonomialIdeal_polarizeIdeal k b I)

private lemma minimalMonomialExponents_peelIdeal_le [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    {b : V → ℕ} (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v))
    (x : V) [DecidableEq V] {γ : Option V →₀ ℕ}
    (hγ : γ ∈ MvPolynomial.minimalMonomialExponents (MvPolynomial.peelIdeal k x I))
    (o : Option V) :
    γ o ≤ max 1 (MvPolynomial.peelBound b x o) := by
  have hpeel : MvPolynomial.peelIdeal k x I =
      Ideal.span ((fun δ : Option V →₀ ℕ ↦ MvPolynomial.monomial δ (1 : k)) ''
        (MvPolynomial.peelExponent x '' MvPolynomial.minimalMonomialExponents I)) := by
    conv_lhs => rw [hI.eq_span_minimalMonomialExponents]
    rw [MvPolynomial.peelIdeal_span_monomial, Set.image_image]
  obtain ⟨α, hα, rfl⟩ :=
    MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hpeel hγ
  have hαx : α x ≤ max 1 (b x) := hb α hα x
  cases o with
  | none =>
    rw [MvPolynomial.peelBound_none]
    exact (MvPolynomial.peelExponent_none_le_one x α).trans (by simp)
  | some v =>
    by_cases hv : v = x
    · subst hv
      rw [MvPolynomial.peelBound_some_self, MvPolynomial.peelExponent_some_self]
      split_ifs <;> omega
    · rw [MvPolynomial.peelBound_some_ne b x hv, MvPolynomial.peelExponent_some_ne x α hv]
      exact hb α hα v

/-- **Monomial polarization preserves graded Betti numbers of quotients**:
if `I` is a monomial ideal of `MvPolynomial V k` (`[Field k]`, `[Finite V]`) and `b : V → ℕ` bounds
every minimal monomial generator `α ∈ MvPolynomial.minimalMonomialExponents I` coordinatewise
(`∀ v, α v ≤ max 1 (b v)`), then polarization preserves all graded Betti numbers of `S / I`:
`polyBetti (S^pol / I^pol) i j = polyBetti (S / I) i j`. -/
theorem polyBetti_quotientIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v))
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj (MvPolynomial.PolarVar b) k (MvPolynomial.polarizeIdeal k b I)
        (isHomogeneous_polarizeIdeal b I)) i j =
      polyBetti (quotientIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) i j := by
  classical
  have hstrong : ∀ m : ℕ, ∀ (W : Type u) (_ : Fintype W) (c : W → ℕ)
      (J : Ideal (MvPolynomial W k)) (hJ : MvPolynomial.IsMonomialIdeal J),
      (∀ α ∈ MvPolynomial.minimalMonomialExponents J, ∀ w, α w ≤ max 1 (c w)) →
      (∑ w : W, (max 1 (c w) - 1)) = m →
      polyBetti (quotientIdealObj (MvPolynomial.PolarVar c) k
          (MvPolynomial.polarizeIdeal k c J) (isHomogeneous_polarizeIdeal c J)) i j =
        polyBetti (quotientIdealObj W k J
          (isHomogeneous_ideal_of_isMonomialIdeal W k hJ)) i j := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro W _ c J hJ hcb hm
      by_cases hm0 : m = 0
      · subst hm0
        have hc1 : ∀ w : W, c w ≤ 1 := fun w ↦ by
          have := Finset.sum_eq_zero_iff.mp hm w (Finset.mem_univ w); omega
        have hsqf : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, ∀ w, α w ≤ 1 :=
          fun α hα w ↦ (hcb α hα w).trans (by have := hc1 w; omega)
        have hmap := MvPolynomial.map_rename_polarVarUnitEquiv_eq_polarizeIdeal k hc1 hJ hsqf
        have hpol_eq : polyBetti (quotientIdealObj (MvPolynomial.PolarVar c) k
            (MvPolynomial.polarizeIdeal k c J) (isHomogeneous_polarizeIdeal c J)) i j =
            polyBetti (quotientIdealObj (MvPolynomial.PolarVar c) k
              (Ideal.map (MvPolynomial.rename (MvPolynomial.polarVarUnitEquiv c hc1)).toRingHom J)
              (isHomogeneous_map_rename (MvPolynomial.polarVarUnitEquiv c hc1)
                (isHomogeneous_ideal_of_isMonomialIdeal W k hJ))) i j := by
          congr 2; exact hmap.symm
        exact hpol_eq.trans (polyBetti_quotientIdealObj_renameEquiv
          (MvPolynomial.polarVarUnitEquiv c hc1) J
          (isHomogeneous_ideal_of_isMonomialIdeal W k hJ) i j)
      · obtain ⟨x, _, hx_pos⟩ := Finset.sum_pos_iff.mp (hm.symm ▸ Nat.pos_of_ne_zero hm0)
        have hx2 : 2 ≤ c x := by omega
        let c' := MvPolynomial.peelBound c x
        let J' := MvPolynomial.peelIdeal k x J
        have hJ' : MvPolynomial.IsMonomialIdeal J' := MvPolynomial.isMonomialIdeal_peelIdeal k x J
        have hm' : ∑ o : Option W, (max 1 (c' o) - 1) = m - 1 := by
          rw [Fintype.sum_option]; dsimp only [c']; rw [MvPolynomial.peelBound_none]
          have h1 := Finset.add_sum_erase Finset.univ
            (fun w : W ↦ max 1 (MvPolynomial.peelBound c x (some w)) - 1) (Finset.mem_univ x)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun w : W ↦ max 1 (c w) - 1) (Finset.mem_univ x)
          have herase :
              ∑ w ∈ Finset.univ.erase x, (max 1 (MvPolynomial.peelBound c x (some w)) - 1) =
                ∑ w ∈ Finset.univ.erase x, (max 1 (c w) - 1) :=
            Finset.sum_congr rfl fun w hw ↦ by
              rw [MvPolynomial.peelBound_some_ne c x (Finset.ne_of_mem_erase hw)]
          have hcx' : max 1 (MvPolynomial.peelBound c x (some x)) - 1 = max 1 (c x) - 2 := by
            rw [MvPolynomial.peelBound_some_self]; omega
          omega
        have hih := ih (m - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
          (Option W) inferInstance c' J' hJ'
          (fun _ hγ o ↦ minimalMonomialExponents_peelIdeal_le hJ hcb x hγ o) hm'
        have hmap := MvPolynomial.map_rename_polarVarPeelEquiv_polarizeIdeal_peelIdeal k c x hx2 J
        have heq : polyBetti (quotientIdealObj (MvPolynomial.PolarVar c) k
            (MvPolynomial.polarizeIdeal k c J) (isHomogeneous_polarizeIdeal c J)) i j =
            polyBetti (quotientIdealObj (MvPolynomial.PolarVar c) k
              (Ideal.map (MvPolynomial.rename (MvPolynomial.polarVarPeelEquiv c x hx2)).toRingHom
                (MvPolynomial.polarizeIdeal k c' J'))
              (isHomogeneous_map_rename (MvPolynomial.polarVarPeelEquiv c x hx2)
                (isHomogeneous_polarizeIdeal c' J'))) i j := by
          congr 2; exact hmap.symm
        exact heq.trans ((polyBetti_quotientIdealObj_renameEquiv
          (MvPolynomial.polarVarPeelEquiv c x hx2) (MvPolynomial.polarizeIdeal k c' J')
          (isHomogeneous_polarizeIdeal c' J') i j).trans
          (hih.trans (polyBetti_quotientIdealObj_peelIdeal (k := k) x hJ i j)))
  let _ : Fintype V := Fintype.ofFinite V
  exact hstrong (∑ v : V, (max 1 (b v) - 1)) V (Fintype.ofFinite V) b I hI hb rfl

/-- Convenience variant of `polyBetti_quotientIdealObj_polarizeIdeal` for an ideal explicitly
spanned by monic monomials `Ideal.span ((fun α ↦ monomial α 1) '' S)`. -/
theorem polyBetti_quotientIdealObj_polarizeIdeal_span_monomial [Field k] [Finite V]
    (b : V → ℕ) (S : Set (V →₀ ℕ)) (hS : ∀ α ∈ S, ∀ v, α v ≤ max 1 (b v))
    (i : ℕ) (j : ℤ) :
    let I : Ideal (MvPolynomial V k) :=
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' S)
    polyBetti (quotientIdealObj (MvPolynomial.PolarVar b) k (MvPolynomial.polarizeIdeal k b I)
        (isHomogeneous_polarizeIdeal b I)) i j =
      polyBetti (quotientIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_span_monomial_image S))) i j :=
  polyBetti_quotientIdealObj_polarizeIdeal b (MvPolynomial.isMonomialIdeal_span_monomial_image S)
    (fun α hα ↦ hS α (MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      rfl hα)) i j

private lemma polarizeIdeal_eq_top_iff [Field k] (b : V → ℕ) (I : Ideal (MvPolynomial V k)) :
    MvPolynomial.polarizeIdeal k b I = ⊤ ↔ I = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun h ↦ h ▸ MvPolynomial.polarizeIdeal_top k b⟩
  have h1 : MvPolynomial.monomial (0 : MvPolynomial.PolarVar b →₀ ℕ) (1 : k) ∈
      MvPolynomial.polarizeIdeal k b I := htop.symm ▸ Submodule.mem_top
  rw [MvPolynomial.polarizeIdeal_def,
    ← Set.image_image (g := fun δ : MvPolynomial.PolarVar b →₀ ℕ ↦
      MvPolynomial.monomial δ (1 : k)) (f := MvPolynomial.polarizeExponent b),
    MvPolynomial.mem_ideal_span_monomial_image] at h1
  have hsupp : (MvPolynomial.monomial (0 : MvPolynomial.PolarVar b →₀ ℕ) (1 : k)).support =
      {0} := by
    classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp] at h1
  obtain ⟨_, ⟨α, hα, rfl⟩, hle⟩ := h1 0 (Finset.mem_singleton_self 0)
  have hα0 : α = 0 := by
    ext v
    have h0 : MvPolynomial.polarizeExponent b α ⟨v, ⟨0, by omega⟩⟩ = 0 := Nat.le_zero.mp (hle _)
    rw [MvPolynomial.polarizeExponent_apply] at h0; dsimp only at h0
    by_cases hlt : 0 < α v
    · rw [ite_eq_left hlt] at h0; exact absurd h0 one_ne_zero
    · exact Nat.eq_zero_of_not_pos hlt
  rw [hα0, SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.one_def] at hα
  exact Ideal.eq_top_of_isUnit_mem _ hα isUnit_one

/-- **Monomial polarization preserves graded Betti numbers of ideals**:
polarization preserves all graded Betti numbers of a monomial ideal `I` bounded by `b`. -/
theorem polyBetti_ofIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v))
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj (MvPolynomial.PolarVar b) k (MvPolynomial.polarizeIdeal k b I)
        (isHomogeneous_polarizeIdeal b I)) i j =
      polyBetti (ofIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) i j := by
  by_cases hItop : I = ⊤
  · exact (ofIdealObj_eq_top_polyBetti _
        (hItop.symm ▸ MvPolynomial.polarizeIdeal_top k b) i j).trans
      (ofIdealObj_eq_top_polyBetti _ hItop i j).symm
  · have hPtop : MvPolynomial.polarizeIdeal k b I ≠ ⊤ :=
      fun h ↦ hItop ((polarizeIdeal_eq_top_iff b I).mp h)
    rw [polyBetti_ofIdealObj_eq_succ_quotient _ hPtop,
      polyBetti_ofIdealObj_eq_succ_quotient _ hItop]
    exact polyBetti_quotientIdealObj_polarizeIdeal b hI hb (i + 1) j

/-- Convenience variant of `polyBetti_ofIdealObj_polarizeIdeal` for an ideal explicitly spanned by
monic monomials. -/
theorem polyBetti_ofIdealObj_polarizeIdeal_span_monomial [Field k] [Finite V]
    (b : V → ℕ) (S : Set (V →₀ ℕ)) (hS : ∀ α ∈ S, ∀ v, α v ≤ max 1 (b v))
    (i : ℕ) (j : ℤ) :
    let I : Ideal (MvPolynomial V k) :=
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' S)
    polyBetti (ofIdealObj (MvPolynomial.PolarVar b) k (MvPolynomial.polarizeIdeal k b I)
        (isHomogeneous_polarizeIdeal b I)) i j =
      polyBetti (ofIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_span_monomial_image S))) i j :=
  polyBetti_ofIdealObj_polarizeIdeal b (MvPolynomial.isMonomialIdeal_span_monomial_image S)
    (fun α hα ↦ hS α (MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      rfl hα)) i j

/-- Polarization preserves the bigraded Betti series `polyBettiSeries` of `quotientIdealObj`. -/
theorem polyBettiSeries_quotientIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    polyBettiSeries (quotientIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (isHomogeneous_polarizeIdeal b I)) =
      polyBettiSeries (quotientIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) := by
  ext ⟨m, j⟩; simp only [coeff_polyBettiSeries, polyBetti_quotientIdealObj_polarizeIdeal b hI hb]

/-- Polarization preserves the bigraded Betti series `polyBettiSeries` of `ofIdealObj`. -/
theorem polyBettiSeries_ofIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    polyBettiSeries (ofIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (isHomogeneous_polarizeIdeal b I)) =
      polyBettiSeries (ofIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) := by
  ext ⟨m, j⟩; simp only [coeff_polyBettiSeries, polyBetti_ofIdealObj_polarizeIdeal b hI hb]

/-- **Monomial polarization preserves Castelnuovo–Mumford regularity of quotients**:
`polyReg (S^pol / I^pol) = polyReg (S / I)`. -/
theorem polyReg_quotientIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    polyReg (quotientIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (isHomogeneous_polarizeIdeal b I)) =
      polyReg (quotientIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_quotientIdealObj_polarizeIdeal b hI hb]

/-- **Monomial polarization preserves Castelnuovo–Mumford regularity of ideals**:
`polyReg I^pol = polyReg I`. -/
theorem polyReg_ofIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    polyReg (ofIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (isHomogeneous_polarizeIdeal b I)) =
      polyReg (ofIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_ofIdealObj_polarizeIdeal b hI hb]

private lemma polyPd_eq_of_subsingleton_iff_of_polyBetti_eq [Field k] {W₁ W₂ : Type u}
    [Finite W₁] [Finite W₂]
    {M : GradedModuleCat.{u} (mvPolynomialGrade W₁ k)}
    {N : GradedModuleCat.{u} (mvPolynomialGrade W₂ k)}
    [Module.Finite (MvPolynomial W₁ k) M] [Module.Finite (MvPolynomial W₂ k) N]
    (hsub : Subsingleton M ↔ Subsingleton N)
    (hbetti : ∀ (i : ℕ) (j : ℤ), polyBetti M i j = polyBetti N i j) :
    polyPd M = polyPd N := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  cases d with
  | bot => rw [le_bot_iff, le_bot_iff, polyPd_eq_bot_iff, polyPd_eq_bot_iff, hsub]
  | coe n =>
    exact (polyPd_le_iff M n).trans <|
      (forall₂_congr fun i _ ↦ forall_congr' fun j ↦ by rw [hbetti i j]).trans
        (polyPd_le_iff N n).symm

private lemma subsingleton_ofIdealObj_iff [Field k] {W : Type u}
    {J : Ideal (MvPolynomial W k)} (hJ : J.IsHomogeneous (mvPolynomialGrade W k)) :
    Subsingleton (ofIdealObj W k J hJ) ↔ J = ⊥ := by
  rw [subsingleton_iff]
  exact ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩ 0),
    fun h ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (by
      have hx0 : x = 0 := by rwa [h, Submodule.mem_bot] at hx
      have hy0 : y = 0 := by rwa [h, Submodule.mem_bot] at hy
      exact hx0.trans hy0.symm)⟩

/-- **Monomial polarization preserves projective dimension of quotients**:
`polyPd (S^pol / I^pol) = polyPd (S / I)`. -/
theorem polyPd_quotientIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    polyPd (quotientIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (isHomogeneous_polarizeIdeal b I)) =
      polyPd (quotientIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) := by
  refine polyPd_eq_of_subsingleton_iff_of_polyBetti_eq ?_
    (polyBetti_quotientIdealObj_polarizeIdeal b hI hb)
  rw [Ideal.Quotient.subsingleton_iff, Ideal.Quotient.subsingleton_iff, polarizeIdeal_eq_top_iff]

/-- **Monomial polarization preserves projective dimension of ideals**:
`polyPd I^pol = polyPd I`. -/
theorem polyPd_ofIdealObj_polarizeIdeal [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    polyPd (ofIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (isHomogeneous_polarizeIdeal b I)) =
      polyPd (ofIdealObj V k I (isHomogeneous_ideal_of_isMonomialIdeal V k hI)) := by
  refine polyPd_eq_of_subsingleton_iff_of_polyBetti_eq ?_
    (polyBetti_ofIdealObj_polarizeIdeal b hI hb)
  rw [subsingleton_ofIdealObj_iff, subsingleton_ofIdealObj_iff]
  refine ⟨fun hbot ↦ ?_, fun h ↦ h ▸ MvPolynomial.polarizeIdeal_bot k b⟩
  by_contra hne
  obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by_contra fun h ↦ by
    push Not at h; exact hne ((Submodule.eq_bot_iff _).mpr h)
  obtain ⟨α, hαsupp⟩ := MvPolynomial.support_nonempty.mpr hf0
  have hmem : MvPolynomial.monomial (MvPolynomial.polarizeExponent b α) (1 : k) ∈
      MvPolynomial.polarizeIdeal k b I :=
    Ideal.subset_span ⟨α, MvPolynomial.mem_monomialUpperSet_iff.mpr (hI.mem_iff.mp hfI α hαsupp),
      rfl⟩
  rw [hbot, Submodule.mem_bot, MvPolynomial.monomial_eq_zero] at hmem
  exact one_ne_zero hmem

end FullPolarizationInvariance

/-! ### 5. Concrete `[Nontrivial]` witness on `MvPolynomial (Fin 2) ℚ` -/

section ConcreteWitness

attribute [local instance] mvPolynomialGradedAlgebra

/-- Concrete `[Nontrivial]` witness over `ℚ`: polarizing
`I = Ideal.span {X 0 ^ 2 * X 1, X 1 ^ 3}` with bound `![2, 3]` in `MvPolynomial (Fin 2) ℚ`
preserves `polyBetti`, `polyReg`, and `polyPd` for both the quotient and ideal objects. -/
theorem witness_polarizeIdeal_polyReg_polyPd_finTwo_rat :
    ∃ (I : Ideal (MvPolynomial (Fin 2) ℚ)) (hI : MvPolynomial.IsMonomialIdeal I),
      I = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1,
          MvPolynomial.X (1 : Fin 2) ^ 3} ∧
      let b : Fin 2 → ℕ := ![2, 3]
      polyReg (quotientIdealObj (MvPolynomial.PolarVar b) ℚ (MvPolynomial.polarizeIdeal ℚ b I)
          (isHomogeneous_polarizeIdeal b I)) =
        polyReg (quotientIdealObj (Fin 2) ℚ I
          (isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) ℚ hI)) ∧
      polyPd (quotientIdealObj (MvPolynomial.PolarVar b) ℚ (MvPolynomial.polarizeIdeal ℚ b I)
          (isHomogeneous_polarizeIdeal b I)) =
        polyPd (quotientIdealObj (Fin 2) ℚ I
          (isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) ℚ hI)) ∧
      polyReg (ofIdealObj (MvPolynomial.PolarVar b) ℚ (MvPolynomial.polarizeIdeal ℚ b I)
          (isHomogeneous_polarizeIdeal b I)) =
        polyReg (ofIdealObj (Fin 2) ℚ I
          (isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) ℚ hI)) ∧
      polyPd (ofIdealObj (MvPolynomial.PolarVar b) ℚ (MvPolynomial.polarizeIdeal ℚ b I)
          (isHomogeneous_polarizeIdeal b I)) =
        polyPd (ofIdealObj (Fin 2) ℚ I
          (isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) ℚ hI)) ∧
      ∀ (i : ℕ) (j : ℤ),
        polyBetti (quotientIdealObj (MvPolynomial.PolarVar b) ℚ (MvPolynomial.polarizeIdeal ℚ b I)
            (isHomogeneous_polarizeIdeal b I)) i j =
          polyBetti (quotientIdealObj (Fin 2) ℚ I
            (isHomogeneous_ideal_of_isMonomialIdeal (Fin 2) ℚ hI)) i j := by
  let S : Set (Fin 2 →₀ ℕ) :=
    {Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1, Finsupp.single (1 : Fin 2) 3}
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) '' S)
  let hI : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_span_monomial_image S
  let b : Fin 2 → ℕ := ![2, 3]
  have hIeq : I = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1,
      MvPolynomial.X (1 : Fin 2) ^ 3} := by
    dsimp only [I]; congr 1; ext p
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    have h1 : MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1) (1 : ℚ) =
        MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        mul_one]
    have h2 : MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 3) (1 : ℚ) =
        MvPolynomial.X (1 : Fin 2) ^ 3 := by rw [MvPolynomial.X_pow_eq_monomial]
    exact ⟨by rintro ⟨_, (rfl | rfl), rfl⟩; exacts [Or.inl h1, Or.inr h2],
      by rintro (rfl | rfl); exacts [⟨_, Or.inl rfl, h1⟩, ⟨_, Or.inr rfl, h2⟩]⟩
  have hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v) := fun α hα v ↦ by
    rcases MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span rfl hα with
      rfl | rfl <;> fin_cases v <;> simp [b]
  exact ⟨I, hI, hIeq, polyReg_quotientIdealObj_polarizeIdeal b hI hb,
    polyPd_quotientIdealObj_polarizeIdeal b hI hb,
    polyReg_ofIdealObj_polarizeIdeal b hI hb,
    polyPd_ofIdealObj_polarizeIdeal b hI hb,
    fun i j ↦ polyBetti_quotientIdealObj_polarizeIdeal b hI hb i j⟩

end ConcreteWitness

end TauCeti

