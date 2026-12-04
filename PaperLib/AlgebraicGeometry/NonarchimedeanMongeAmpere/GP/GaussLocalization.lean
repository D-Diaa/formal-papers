module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GaussValuation
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.HenselianDegree
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Gauss Localization Bridge for Ramification–Inertia Degree Scaling

This module transports `HenselianDegree.sum_ramificationIdx_mul_inertiaDeg_over_prime` from
finite extensions of the Gauss valuation ring `A₀ = Localization.AtPrime (gaussPrimeIdeal O d)` back
to finite integral-domain extensions `A_U → B₁ → B₂` over a principal localization
`A_U = Localization.Away g` (`g ∉ gaussPrimeIdeal O d`) of `MvPolynomial (Fin d) O`.

## Main results

- `length_quotient_eq_of_ringEquiv`: module length of `A ⧸ I` is invariant under ring
  isomorphisms `A ≃+* B`.
- `finrank_field_eq_of_ringEquiv_compat`: field extension degree (`Module.finrank`) is invariant
  under compatible field isomorphisms.
- `injective_mvPolynomial_of_liesOver_gaussPrimeIdeal`: for a valuation ring `O` and an integral
  domain `B` faithful over `O` admitting a prime ideal lying over `gaussPrimeIdeal O d`, the
  structure map `MvPolynomial (Fin d) O →+* B` is injective.
- `sum_length_mul_inertiaDeg_away_gauss`: finite-extension scaling formula relating the local
  fiber lengths and residue degrees over `p₁ ∈ Spec B₁` (lying over `gaussPrimeIdeal O d`) to
  `Module.finrank K₁ K₂` times the fiber length at `p₁`.
-/

public section

universe u

open scoped BigOperators

namespace AlgebraicGeometry.GaussLocalization

open AlgebraicGeometry.GaussValuation AlgebraicGeometry.HenselianDegree

/-! ### Part 1: Length and Finrank Transport -/

/-- Ring isomorphisms induce order isomorphisms on ideals and hence preserve the module length of
quotients `A ⧸ I`. -/
theorem length_quotient_eq_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) :
    Module.length A (A ⧸ I) = Module.length B (B ⧸ I.map e.toRingHom) := by
  have hmem_map : ∀ (J : Ideal A) (y : B),
      y ∈ J.map e.toRingHom ↔ e.symm y ∈ J := fun J y ↦ by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
      have : x = e.symm y := by rw [← hxy]; exact (e.symm_apply_apply x).symm
      exact this ▸ hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  let iso : Set.Ici I ≃o Set.Ici (I.map e.toRingHom) :=
    { toFun := fun J ↦ ⟨J.1.map e.toRingHom, Ideal.map_mono J.2⟩
      invFun := fun K ↦ ⟨K.1.comap e.toRingHom, fun a ha ↦ by
        change e a ∈ K.1
        exact K.2 (Ideal.mem_map_of_mem e.toRingHom ha)⟩
      left_inv := fun J ↦ Subtype.ext (by
        ext x
        change e x ∈ J.1.map e.toRingHom ↔ x ∈ J.1
        rw [hmem_map, e.symm_apply_apply])
      right_inv := fun K ↦ Subtype.ext (by
        ext y
        rw [hmem_map]
        change e (e.symm y) ∈ K.1 ↔ y ∈ K.1
        rw [e.apply_symm_apply])
      map_rel_iff' := fun {J₁ J₂} ↦ by
        change J₁.1.map e.toRingHom ≤ J₂.1.map e.toRingHom ↔ J₁.1 ≤ J₂.1
        refine ⟨fun h x hx ↦ ?_, fun h ↦ Ideal.map_mono h⟩
        have hmem : e x ∈ J₂.1.map e.toRingHom := h (Ideal.mem_map_of_mem e.toRingHom hx)
        rwa [hmem_map, e.symm_apply_apply] at hmem }
  apply WithBot.coe_injective
  rw [Module.length_quotient, Module.length_quotient,
    Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_eq_of_orderIso iso

private lemma card_finrank_eq_of_semilinearEquiv {F₁ F₂ M₁ M₂ : Type u}
    [Field F₁] [Field F₂] [AddCommGroup M₁] [Module F₁ M₁] [AddCommGroup M₂] [Module F₂ M₂]
    (e : F₁ ≃+* F₂) (f : M₁ ≃+ M₂) (hsmul : ∀ (c : F₁) (m : M₁), f (c • m) = e c • f m) :
    Module.rank F₁ M₁ = Module.rank F₂ M₂ := by
  let b := Module.Free.chooseBasis F₁ M₁
  let ι := Module.Free.ChooseBasisIndex F₁ M₁
  have hsymm_smul :
      ∀ (c : F₂) (m : M₂), f.symm (c • m) = e.symm c • f.symm m := fun c m ↦ by
    apply f.injective
    rw [f.apply_symm_apply, hsmul, e.apply_symm_apply, f.apply_symm_apply]
  let repr₂ : M₂ ≃ₗ[F₂] (ι →₀ F₂) :=
    { toFun := fun m ↦ (b.repr (f.symm m)).mapRange e (map_zero e)
      invFun := fun g ↦ f (b.repr.symm (g.mapRange e.symm (map_zero e.symm)))
      map_add' := fun x y ↦ by
        ext i
        simp [map_add]
      map_smul' := fun c x ↦ by
        ext i
        simp only [RingHom.id_apply, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [hsymm_smul c x, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, e.apply_symm_apply]
      left_inv := fun m ↦ by
        dsimp only
        have hm : ((b.repr (f.symm m)).mapRange e (map_zero e)).mapRange e.symm
            (map_zero e.symm) = b.repr (f.symm m) := by
          ext i; simp
        rw [hm, b.repr.symm_apply_apply, f.apply_symm_apply]
      right_inv := fun g ↦ by
        dsimp only
        ext i
        simp [f.symm_apply_apply, e.apply_symm_apply] }
  let b₂ : Module.Basis ι F₂ M₂ := ⟨repr₂⟩
  exact b.mk_eq_rank''.symm.trans b₂.mk_eq_rank''

/-- `Module.finrank F₁ F₂` agrees with `Module.finrank (algebraMap F₁ F₂).fieldRange F₂` for any
field extension `F₁ / F₂`. -/
theorem finrank_eq_fieldRange_of_algebra {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra F₁ F₂] :
    Module.finrank F₁ F₂ = Module.finrank (algebraMap F₁ F₂).fieldRange F₂ := by
  let f : F₁ →+* F₂ := algebraMap F₁ F₂
  let e : F₁ ≃+* f.fieldRange :=
    RingEquiv.ofBijective f.rangeRestrictField
      ⟨fun a b h ↦ f.injective (congrArg Subtype.val h),
        fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hrank : Module.rank F₁ F₂ = Module.rank f.fieldRange F₂ :=
    card_finrank_eq_of_semilinearEquiv e (AddEquiv.refl F₂) fun c x ↦ by
      change c • x = e c • x
      rw [Algebra.smul_def]
      rfl
  exact congrArg Cardinal.toNat hrank

/-- Compatible field isomorphisms preserve the degree `[F₂ : f(F₁)]` of field homomorphisms. -/
theorem finrank_field_eq_of_ringEquiv_compat {F₁ F₂ F₁' F₂' : Type u}
    [Field F₁] [Field F₂] [Field F₁'] [Field F₂']
    (e₁ : F₁ ≃+* F₁') (e₂ : F₂ ≃+* F₂') (f : F₁ →+* F₂) (f' : F₁' →+* F₂')
    (hcompat : ∀ x, e₂ (f x) = f' (e₁ x)) :
    Module.finrank f.fieldRange F₂ = Module.finrank f'.fieldRange F₂' := by
  let eR : f.fieldRange ≃+* f'.fieldRange :=
    { toFun := fun ⟨y, hy⟩ ↦
        ⟨e₂ y, by
          obtain ⟨x, rfl⟩ := hy
          exact ⟨e₁ x, (hcompat x).symm⟩⟩
      invFun := fun ⟨y', hy'⟩ ↦
        ⟨e₂.symm y', by
          obtain ⟨x', rfl⟩ := hy'
          refine ⟨e₁.symm x', ?_⟩
          apply e₂.injective
          rw [hcompat, e₁.apply_symm_apply, e₂.apply_symm_apply]⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e₂.symm_apply_apply y)
      right_inv := fun ⟨y', _⟩ ↦ Subtype.ext (e₂.apply_symm_apply y')
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e₂ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e₂ _ _) }
  have hrank : Module.rank f.fieldRange F₂ = Module.rank f'.fieldRange F₂' :=
    card_finrank_eq_of_semilinearEquiv eR e₂.toAddEquiv fun c x ↦ by
      change e₂ (c.1 * x) = (eR c).1 * e₂ x
      exact map_mul e₂ c.1 x
  exact congrArg Cardinal.toNat hrank

/-! ### Part 2: Injectivity over `MvPolynomial (Fin d) O` -/

/-- If `O` is a valuation ring, `B` is an integral domain faithful over `O`, and `B` admits a prime
ideal lying over `gaussPrimeIdeal O d`, then `algebraMap (MvPolynomial (Fin d) O) B` is
injective. -/
theorem injective_mvPolynomial_of_liesOver_gaussPrimeIdeal {O B : Type u}
    [CommRing O] [IsDomain O] [ValuationRing O] {d : ℕ}
    [CommRing B] [IsDomain B] [Algebra O B] [Algebra (MvPolynomial (Fin d) O) B]
    [IsScalarTower O (MvPolynomial (Fin d) O) B] [FaithfulSMul O B]
    (p : Ideal B) [p.LiesOver (gaussPrimeIdeal O d)] :
    Function.Injective (algebraMap (MvPolynomial (Fin d) O) B) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  obtain ⟨a, f₀, rfl, hf₀⟩ := exists_content_mul_primitive O d f hf0
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf0 (by simp)
  have hmul : algebraMap O B a * algebraMap (MvPolynomial (Fin d) O) B f₀ = 0 := by
    have hC : algebraMap (MvPolynomial (Fin d) O) B (MvPolynomial.C a) = algebraMap O B a :=
      (IsScalarTower.algebraMap_apply O (MvPolynomial (Fin d) O) B a).symm
    rw [map_mul, hC] at hf
    exact hf
  have ha_ne : algebraMap O B a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O B)).mpr ha0
  have hf₀_zero : algebraMap (MvPolynomial (Fin d) O) B f₀ = 0 :=
    (mul_eq_zero.mp hmul).resolve_left ha_ne
  have hf₀_mem : f₀ ∈ gaussPrimeIdeal O d := by
    rw [Ideal.over_def p (gaussPrimeIdeal O d)]
    change algebraMap (MvPolynomial (Fin d) O) B f₀ ∈ p
    rw [hf₀_zero]
    exact p.zero_mem
  exact hf₀ hf₀_mem

/-! ### Part 3: Localization Helpers -/

private lemma module_finite_localization_away {A A_U B : Type u}
    [CommRing A] [CommRing A_U] [Algebra A A_U]
    {P : Ideal A} [P.IsPrime] {g : A} (hg : g ∉ P) [IsLocalization.Away g A_U]
    [CommRing B] [Algebra A B] [Algebra A_U B] [IsScalarTower A A_U B]
    [Module.Finite A_U B] :
    let M : Submonoid B := Algebra.algebraMapSubmonoid B P.primeCompl
    let hM : P.primeCompl ≤ M.comap (algebraMap A B) := fun s hs ↦ ⟨s, hs, rfl⟩
    let hMap : Localization.AtPrime P →+* Localization M :=
      IsLocalization.map (Localization M) (algebraMap A B) hM
    let _ : Algebra (Localization.AtPrime P) (Localization M) := hMap.toAlgebra
    Module.Finite (Localization.AtPrime P) (Localization M) := by
  classical
  intro M hM hMap _
  let A₀ := Localization.AtPrime P
  let R := Localization M
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := A_U) (M := B)
  refine Module.Finite.of_fg_top ⟨T.image (algebraMap B R), ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨b, ⟨_, s, hs, rfl⟩⟩, hx_mk⟩ := IsLocalization.mk'_surjective M x
  dsimp only at hx_mk
  rw [← hx_mk]
  have hb : b ∈ Submodule.span A_U (T : Set B) := by rw [hT]; trivial
  rw [Submodule.mem_span_finset] at hb
  obtain ⟨c, _, hcb⟩ := hb
  have hcoeff : ∀ t : B, ∃ (a : A) (k : ℕ),
      algebraMap A A_U (g ^ k) * c t = algebraMap A A_U a := fun t ↦ by
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hct⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) (c t)
    dsimp only at hct
    refine ⟨a, k, ?_⟩
    rw [← hct]
    exact IsLocalization.mk'_spec' A_U a (⟨g ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers g)
  choose a k hak using hcoeff
  have hmem_pow : ∀ t : B, g ^ k t ∈ P.primeCompl := fun t ↦ P.primeCompl.pow_mem hg (k t)
  have hcoef_eq : ∀ t : B,
      algebraMap B R (algebraMap A_U B (c t)) =
        hMap (IsLocalization.mk' A₀ (a t) ⟨g ^ k t, hmem_pow t⟩) := fun t ↦ by
    let u : M := ⟨algebraMap A B (g ^ k t), g ^ k t, hmem_pow t, rfl⟩
    have hu : IsUnit (algebraMap B R u.1) := IsLocalization.map_units R u
    apply hu.mul_left_cancel
    have h1 : algebraMap B R u.1 * algebraMap B R (algebraMap A_U B (c t)) =
        algebraMap B R (algebraMap A B (a t)) := by
      rw [← map_mul]
      congr 1
      change algebraMap A B (g ^ k t) * algebraMap A_U B (c t) = algebraMap A B (a t)
      rw [IsScalarTower.algebraMap_apply A A_U B (g ^ k t), ← map_mul, hak t,
        ← IsScalarTower.algebraMap_apply A A_U B (a t)]
    have h2 : algebraMap B R u.1 *
        hMap (IsLocalization.mk' A₀ (a t) ⟨g ^ k t, hmem_pow t⟩) =
        algebraMap B R (algebraMap A B (a t)) := by
      have hm : hMap (algebraMap A A₀ (g ^ k t)) = algebraMap B R u.1 :=
        IsLocalization.map_eq hM (g ^ k t)
      rw [← hm, ← map_mul,
        IsLocalization.mk'_spec' A₀ (a t) (⟨g ^ k t, hmem_pow t⟩ : P.primeCompl)]
      exact IsLocalization.map_eq hM (a t)
    exact h1.trans h2.symm
  have hsum_b : algebraMap B R b =
      ∑ t ∈ T, hMap (IsLocalization.mk' A₀ (a t) ⟨g ^ k t, hmem_pow t⟩) * algebraMap B R t := by
    rw [← hcb, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hcoef_eq t]
  let us : M := ⟨algebraMap A B s, ⟨s, hs, rfl⟩⟩
  have hx_eq : IsLocalization.mk' R b us =
      ∑ t ∈ T, (IsLocalization.mk' A₀ (1 : A) ⟨s, hs⟩ *
        IsLocalization.mk' A₀ (a t) ⟨g ^ k t, hmem_pow t⟩) • algebraMap B R t := by
    have hus : IsUnit (algebraMap B R us.1) := IsLocalization.map_units R us
    apply hus.mul_left_cancel
    have hlhs : algebraMap B R us.1 * IsLocalization.mk' R b us = algebraMap B R b :=
      IsLocalization.mk'_spec' R b us
    have hs_eq : hMap (algebraMap A A₀ s) = algebraMap B R us.1 :=
      IsLocalization.map_eq hM s
    rw [hlhs, hsum_b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change _ = algebraMap B R us.1 *
      (hMap (IsLocalization.mk' A₀ (1 : A) ⟨s, hs⟩ *
        IsLocalization.mk' A₀ (a t) ⟨g ^ k t, hmem_pow t⟩) * algebraMap B R t)
    rw [map_mul, ← mul_assoc, ← mul_assoc, ← hs_eq, ← map_mul,
      IsLocalization.mk'_spec' A₀ (1 : A) (⟨s, hs⟩ : P.primeCompl), map_one, map_one, one_mul]
  rw [hx_eq]
  refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))

private lemma isFractionRing_localization_of_le_nonZeroDivisors {B K : Type u}
    [CommRing B] [IsDomain B] (M : Submonoid B) (hM : M ≤ nonZeroDivisors B)
    [Field K] [Algebra B K] [IsFractionRing B K] :
    ∃ (hK : Localization M →+* K),
      hK.comp (algebraMap B (Localization M)) = algebraMap B K ∧
      let _ : Algebra (Localization M) K := hK.toAlgebra
      IsFractionRing (Localization M) K := by
  have hunit : ∀ m : M, IsUnit (algebraMap B K m.1) := fun m ↦
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
      (nonZeroDivisors.ne_zero (hM m.2)))
  let hK : Localization M →+* K := IsLocalization.lift hunit
  have hcomp : hK.comp (algebraMap B (Localization M)) = algebraMap B K := by
    ext b; exact IsLocalization.lift_eq hunit b
  have hinj_BR : Function.Injective (algebraMap B (Localization M)) :=
    IsLocalization.injective (Localization M) hM
  have hinj_K : Function.Injective hK := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨b, m⟩, hx_mk⟩ := IsLocalization.mk'_surjective M x
    dsimp only at hx_mk
    rw [← hx_mk] at hx ⊢
    have hmul : algebraMap B K b = 0 := by
      have := congrArg (fun z ↦ algebraMap B K m.1 * z) hx
      simp only [mul_zero] at this
      have hm_eq : hK (algebraMap B (Localization M) m.1) = algebraMap B K m.1 :=
        IsLocalization.lift_eq hunit m.1
      rw [← hm_eq, ← map_mul, IsLocalization.mk'_spec', IsLocalization.lift_eq hunit b] at this
      exact this
    have hb0 : b = 0 := (map_eq_zero_iff _ (IsFractionRing.injective B K)).mp hmul
    rw [hb0, IsLocalization.mk'_zero]
  have _ : IsDomain (Localization M) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization M) hM
  let _ : Algebra (Localization M) K := hK.toAlgebra
  have hfrac : IsFractionRing (Localization M) K :=
    { map_units := fun y ↦
        isUnit_iff_ne_zero.mpr ((map_ne_zero_iff hK hinj_K).mpr (nonZeroDivisors.ne_zero y.2))
      surj := fun k ↦ by
        obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (nonZeroDivisors B) k
        have hs_nzd : algebraMap B (Localization M) s.1 ∈ nonZeroDivisors (Localization M) := by
          rw [mem_nonZeroDivisors_iff_ne_zero]
          exact (map_ne_zero_iff _ hinj_BR).mpr (nonZeroDivisors.ne_zero s.2)
        refine ⟨(algebraMap B (Localization M) b,
          ⟨algebraMap B (Localization M) s.1, hs_nzd⟩), ?_⟩
        change k * hK (algebraMap B (Localization M) s.1) = hK (algebraMap B (Localization M) b)
        rw [IsLocalization.lift_eq hunit s.1, IsLocalization.lift_eq hunit b]
        exact hbs
      exists_of_eq := fun h ↦ ⟨1, by
        change (1 : Localization M) * _ = (1 : Localization M) * _
        rw [one_mul, one_mul]
        exact hinj_K h⟩ }
  exact ⟨hK, hcomp, hfrac⟩

private noncomputable def localizationAtPrimeEquiv {B : Type u} [CommRing B]
    (M : Submonoid B) (p : Ideal B) [p.IsPrime] (hpM : Disjoint (M : Set B) (p : Set B)) :
    let R := Localization M
    let q : Ideal R := p.map (algebraMap B R)
    let _ : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M R p inferInstance hpM
    Localization.AtPrime q ≃+* Localization.AtPrime p := by
  intro R q _
  have hq_comap : q.comap (algebraMap B R) = p :=
    IsLocalization.under_map_of_isPrime_disjoint M R inferInstance hpM
  have hM_unit : ∀ m : M, IsUnit (algebraMap B (Localization.AtPrime p) m.1) := fun m ↦ by
    have hm : m.1 ∈ p.primeCompl := fun hmp ↦ Set.disjoint_left.mp hpM m.2 hmp
    exact IsLocalization.map_units (Localization.AtPrime p) ⟨m.1, hm⟩
  let φ : R →+* Localization.AtPrime p := IsLocalization.lift hM_unit
  have hφ_comp : ∀ b : B, φ (algebraMap B R b) = algebraMap B (Localization.AtPrime p) b :=
    fun b ↦ IsLocalization.lift_eq hM_unit b
  have hq_unit : ∀ s : q.primeCompl, IsUnit (φ s.1) := fun s ↦ by
    obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.mk'_surjective M s.1
    dsimp only at hbm
    have hbp : b ∈ p.primeCompl := fun hbp ↦ by
      apply s.2
      rw [← hbm, IsLocalization.mk'_eq_mul_mk'_one]
      exact q.mul_mem_right _ (Ideal.mem_map_of_mem _ hbp)
    have hb_unit : IsUnit (algebraMap B (Localization.AtPrime p) b) :=
      IsLocalization.map_units (Localization.AtPrime p) ⟨b, hbp⟩
    have hspec : algebraMap B (Localization.AtPrime p) m.1 * φ s.1 =
        algebraMap B (Localization.AtPrime p) b := by
      rw [← hφ_comp m.1, ← map_mul, ← hbm, IsLocalization.mk'_spec', hφ_comp b]
    have hinv : IsUnit (algebraMap B (Localization.AtPrime p) m.1 * φ s.1) := by
      rw [hspec]; exact hb_unit
    exact isUnit_of_mul_isUnit_right hinv
  let fwd : Localization.AtPrime q →+* Localization.AtPrime p := IsLocalization.lift hq_unit
  let ψ : B →+* Localization.AtPrime q :=
    (algebraMap R (Localization.AtPrime q)).comp (algebraMap B R)
  have hp_unit : ∀ s : p.primeCompl, IsUnit (ψ s.1) := fun s ↦ by
    have hsq : algebraMap B R s.1 ∈ q.primeCompl := fun hmem ↦ by
      have : s.1 ∈ q.comap (algebraMap B R) := hmem
      rw [hq_comap] at this
      exact s.2 this
    exact IsLocalization.map_units (Localization.AtPrime q) ⟨algebraMap B R s.1, hsq⟩
  let bwd : Localization.AtPrime p →+* Localization.AtPrime q := IsLocalization.lift hp_unit
  have hfb : fwd.comp bwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext; intro b
    change fwd (bwd (algebraMap B (Localization.AtPrime p) b)) =
      algebraMap B (Localization.AtPrime p) b
    rw [IsLocalization.lift_eq hp_unit b]
    change fwd (algebraMap R (Localization.AtPrime q) (algebraMap B R b)) = _
    rw [IsLocalization.lift_eq hq_unit (algebraMap B R b), hφ_comp b]
  have hbf : bwd.comp fwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext q.primeCompl
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext; intro b
    change bwd (fwd (algebraMap R (Localization.AtPrime q) (algebraMap B R b))) =
      algebraMap R (Localization.AtPrime q) (algebraMap B R b)
    rw [IsLocalization.lift_eq hq_unit (algebraMap B R b), hφ_comp b,
      IsLocalization.lift_eq hp_unit b]
    rfl
  exact RingEquiv.ofRingHom fwd bwd hfb hbf

private lemma localizationAtPrimeEquiv_apply {B : Type u} [CommRing B]
    (M : Submonoid B) (p : Ideal B) [p.IsPrime] (hpM : Disjoint (M : Set B) (p : Set B)) (b : B) :
    let R := Localization M
    let q : Ideal R := p.map (algebraMap B R)
    let _ : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M R p inferInstance hpM
    localizationAtPrimeEquiv M p hpM (algebraMap R (Localization.AtPrime q) (algebraMap B R b)) =
      algebraMap B (Localization.AtPrime p) b := by
  intro R q _
  change IsLocalization.lift _ (algebraMap R (Localization.AtPrime q) (algebraMap B R b)) = _
  rw [IsLocalization.lift_eq, IsLocalization.lift_eq]

/-! ### Part 4: Main Away-Localization Degree Scaling Theorem -/

/-- **Gauss Away-Localization Degree Formula**: for finite extensions `A_U → B₁ → B₂` of integral
domains over a principal localization `A_U = Localization.Away g` (`g ∉ gaussPrimeIdeal O d`) of
`MvPolynomial (Fin d) O` over a valuation ring `O`, and a prime `p₁` of `B₁` lying over
`gaussPrimeIdeal O d`:
1. `p₁.primesOver B₂` is finite;
2. `∑_{p₂ | p₁} length(B₂_{p₂} / 𝔪_O B₂_{p₂}) · [κ(p₂) : κ(p₁)]`
   `= [K₂ : K₁] · length(B₁_{p₁} / 𝔪_O B₁_{p₁})`. -/
theorem sum_length_mul_inertiaDeg_away_gauss {O A_U B₁ B₂ K₁ K₂ : Type u}
    [CommRing O] [IsDomain O] [ValuationRing O] {d : ℕ}
    (g : MvPolynomial (Fin d) O) (hg : g ∉ gaussPrimeIdeal O d)
    [CommRing A_U] [Algebra (MvPolynomial (Fin d) O) A_U] [IsLocalization.Away g A_U]
    [CommRing B₁] [IsDomain B₁] [Algebra O B₁] [Algebra (MvPolynomial (Fin d) O) B₁]
    [Algebra A_U B₁] [IsScalarTower O (MvPolynomial (Fin d) O) B₁]
    [IsScalarTower (MvPolynomial (Fin d) O) A_U B₁]
    [Module.Finite A_U B₁] [FaithfulSMul O B₁]
    [CommRing B₂] [IsDomain B₂] [Algebra O B₂] [Algebra (MvPolynomial (Fin d) O) B₂]
    [Algebra A_U B₂] [Algebra B₁ B₂]
    [IsScalarTower O (MvPolynomial (Fin d) O) B₂]
    [IsScalarTower (MvPolynomial (Fin d) O) A_U B₂]
    [IsScalarTower (MvPolynomial (Fin d) O) B₁ B₂]
    [Module.Finite A_U B₂] [FaithfulSMul B₁ B₂]
    [Field K₁] [Algebra B₁ K₁] [IsFractionRing B₁ K₁]
    [Field K₂] [Algebra B₂ K₂] [IsFractionRing B₂ K₂]
    [Algebra B₁ K₂] [Algebra K₁ K₂]
    [IsScalarTower B₁ K₁ K₂] [IsScalarTower B₁ B₂ K₂]
    (p₁ : Ideal B₁) [p₁.IsPrime] [p₁.LiesOver (gaussPrimeIdeal O d)] :
    (p₁.primesOver B₂).Finite ∧
    ∀ [Fintype (p₁.primesOver B₂)],
      ∑ p₂ : p₁.primesOver B₂,
        (Module.length (Localization.AtPrime p₂.1)
          (Localization.AtPrime p₂.1 ⧸
            (IsLocalRing.maximalIdeal O).map (algebraMap O (Localization.AtPrime p₂.1)))).toNat *
          p₂.1.inertiaDeg B₁ =
        Module.finrank K₁ K₂ *
          (Module.length (Localization.AtPrime p₁)
            (Localization.AtPrime p₁ ⧸
              (IsLocalRing.maximalIdeal O).map
                (algebraMap O (Localization.AtPrime p₁)))).toNat := by
  classical
  let A := MvPolynomial (Fin d) O
  let P₀ : Ideal A := gaussPrimeIdeal O d
  let S₀ : Submonoid A := P₀.primeCompl
  let A₀ := Localization.AtPrime P₀
  let _ : ValuationRing A₀ := valuationRing_localization_gaussPrimeIdeal O d
  have hAB₁_inj : Function.Injective (algebraMap A B₁) :=
    injective_mvPolynomial_of_liesOver_gaussPrimeIdeal p₁
  have hAB₂_inj : Function.Injective (algebraMap A B₂) := by
    rw [IsScalarTower.algebraMap_eq A B₁ B₂]
    exact (FaithfulSMul.algebraMap_injective B₁ B₂).comp hAB₁_inj
  let M₁ : Submonoid B₁ := Algebra.algebraMapSubmonoid B₁ S₀
  let M₂ : Submonoid B₂ := Algebra.algebraMapSubmonoid B₂ S₀
  have hM₁_nzd : M₁ ≤ nonZeroDivisors B₁ := by
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff _ hAB₁_inj).mpr fun hs0 ↦ hs (hs0 ▸ P₀.zero_mem)
  have hM₂_nzd : M₂ ≤ nonZeroDivisors B₂ := by
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff _ hAB₂_inj).mpr fun hs0 ↦ hs (hs0 ▸ P₀.zero_mem)
  let R₁ := Localization M₁
  let R₂ := Localization M₂
  have _ : IsDomain R₁ := IsLocalization.isDomain_of_le_nonZeroDivisors R₁ hM₁_nzd
  have _ : IsDomain R₂ := IsLocalization.isDomain_of_le_nonZeroDivisors R₂ hM₂_nzd
  have hM₁_le : S₀ ≤ M₁.comap (algebraMap A B₁) := fun s hs ↦ ⟨s, hs, rfl⟩
  have hM₂_le : S₀ ≤ M₂.comap (algebraMap A B₂) := fun s hs ↦ ⟨s, hs, rfl⟩
  have hM₁₂_le : M₁ ≤ M₂.comap (algebraMap B₁ B₂) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, IsScalarTower.algebraMap_apply A B₁ B₂ s⟩
  let f₀₁ : A₀ →+* R₁ := IsLocalization.map R₁ (algebraMap A B₁) hM₁_le
  let f₁₂ : R₁ →+* R₂ := IsLocalization.map R₂ (algebraMap B₁ B₂) hM₁₂_le
  let f₀₂ : A₀ →+* R₂ := IsLocalization.map R₂ (algebraMap A B₂) hM₂_le
  have hf₀₂_eq : f₁₂.comp f₀₁ = f₀₂ := by
    apply IsLocalization.ringHom_ext S₀
    apply RingHom.ext; intro a
    change f₁₂ (f₀₁ (algebraMap A A₀ a)) = f₀₂ (algebraMap A A₀ a)
    rw [IsLocalization.map_eq hM₁_le a, IsLocalization.map_eq hM₁₂_le (algebraMap A B₁ a),
      IsLocalization.map_eq hM₂_le a, ← IsScalarTower.algebraMap_apply A B₁ B₂ a]
  let _ : Algebra A₀ R₁ := f₀₁.toAlgebra
  let _ : Algebra R₁ R₂ := f₁₂.toAlgebra
  let _ : Algebra A₀ R₂ := f₀₂.toAlgebra
  have _ : IsScalarTower A₀ R₁ R₂ := IsScalarTower.of_algebraMap_eq fun x ↦ by
    exact (RingHom.congr_fun hf₀₂_eq x).symm
  have _ : Module.Finite A₀ R₁ := module_finite_localization_away (A_U := A_U) (B := B₁) hg
  have _ : Module.Finite A₀ R₂ := module_finite_localization_away (A_U := A_U) (B := B₂) hg
  have hf₀₁_inj : Function.Injective f₀₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, hx_mk⟩ := IsLocalization.mk'_surjective S₀ x
    dsimp only at hx_mk
    rw [← hx_mk] at hx ⊢
    have hmul : algebraMap B₁ R₁ (algebraMap A B₁ a) = 0 := by
      have := congrArg (fun z ↦ algebraMap B₁ R₁ (algebraMap A B₁ s.1) * z) hx
      simp only [mul_zero] at this
      have hs_eq : f₀₁ (algebraMap A A₀ s.1) = algebraMap B₁ R₁ (algebraMap A B₁ s.1) :=
        IsLocalization.map_eq hM₁_le s.1
      rw [← hs_eq, ← map_mul, IsLocalization.mk'_spec', IsLocalization.map_eq hM₁_le a] at this
      exact this
    have ha0 : a = 0 :=
      (map_eq_zero_iff _ hAB₁_inj).mp
        ((map_eq_zero_iff _ (IsLocalization.injective R₁ hM₁_nzd)).mp hmul)
    rw [ha0, IsLocalization.mk'_zero]
  have _ : FaithfulSMul A₀ R₁ := (faithfulSMul_iff_algebraMap_injective A₀ R₁).mpr hf₀₁_inj
  have hf₁₂_inj : Function.Injective f₁₂ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨b, m⟩, hx_mk⟩ := IsLocalization.mk'_surjective M₁ x
    dsimp only at hx_mk
    rw [← hx_mk] at hx ⊢
    have hmul : algebraMap B₂ R₂ (algebraMap B₁ B₂ b) = 0 := by
      have := congrArg (fun z ↦ algebraMap B₂ R₂ (algebraMap B₁ B₂ m.1) * z) hx
      simp only [mul_zero] at this
      have hm_eq : f₁₂ (algebraMap B₁ R₁ m.1) = algebraMap B₂ R₂ (algebraMap B₁ B₂ m.1) :=
        IsLocalization.map_eq hM₁₂_le m.1
      rw [← hm_eq, ← map_mul, IsLocalization.mk'_spec', IsLocalization.map_eq hM₁₂_le b] at this
      exact this
    have hb0 : b = 0 :=
      (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective B₁ B₂)).mp
        ((map_eq_zero_iff _ (IsLocalization.injective R₂ hM₂_nzd)).mp hmul)
    rw [hb0, IsLocalization.mk'_zero]
  have _ : FaithfulSMul R₁ R₂ := (faithfulSMul_iff_algebraMap_injective R₁ R₂).mpr hf₁₂_inj
  -- Fraction rings `K₁` of `R₁` and `K₂` of `R₂`
  obtain ⟨hK₁, hK₁_comp, hfrac₁⟩ :=
    isFractionRing_localization_of_le_nonZeroDivisors (K := K₁) M₁ hM₁_nzd
  obtain ⟨hK₂, hK₂_comp, hfrac₂⟩ :=
    isFractionRing_localization_of_le_nonZeroDivisors (K := K₂) M₂ hM₂_nzd
  let _ : Algebra R₁ K₁ := hK₁.toAlgebra
  let _ : Algebra R₂ K₂ := hK₂.toAlgebra
  let _ : Algebra R₁ K₂ := (hK₂.comp f₁₂).toAlgebra
  have _ : IsScalarTower R₁ R₂ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R₁ K₁ K₂ := IsScalarTower.of_algebraMap_eq fun x ↦ by
    have hfun : (algebraMap K₁ K₂).comp hK₁ = hK₂.comp f₁₂ := by
      apply IsLocalization.ringHom_ext M₁
      apply RingHom.ext; intro b
      change algebraMap K₁ K₂ (hK₁ (algebraMap B₁ R₁ b)) = hK₂ (f₁₂ (algebraMap B₁ R₁ b))
      rw [IsLocalization.map_eq hM₁₂_le b]
      have hb1 : hK₁ (algebraMap B₁ R₁ b) = algebraMap B₁ K₁ b :=
        RingHom.congr_fun hK₁_comp b
      have hb2 : hK₂ (algebraMap B₂ R₂ (algebraMap B₁ B₂ b)) =
          algebraMap B₂ K₂ (algebraMap B₁ B₂ b) :=
        RingHom.congr_fun hK₂_comp (algebraMap B₁ B₂ b)
      rw [hb1, hb2, ← IsScalarTower.algebraMap_apply B₁ K₁ K₂ b,
        ← IsScalarTower.algebraMap_apply B₁ B₂ K₂ b]
    exact (RingHom.congr_fun hfun x).symm
  -- Disjointness of `p₁` from `M₁` and definition of `q₁`
  have hp₁_disj : Disjoint (M₁ : Set B₁) (p₁ : Set B₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hmem
    have : s ∈ P₀ := by
      rw [Ideal.over_def p₁ P₀]
      exact hmem
    exact hs this
  let q₁ : Ideal R₁ := p₁.map (algebraMap B₁ R₁)
  have _ : q₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M₁ R₁ p₁ inferInstance hp₁_disj
  have hq₁_comap : q₁.comap (algebraMap B₁ R₁) = p₁ :=
    IsLocalization.under_map_of_isPrime_disjoint M₁ R₁ inferInstance hp₁_disj
  have hq₁_over : q₁.LiesOver (IsLocalRing.maximalIdeal A₀) := by
    refine ⟨?_⟩
    have hcomapA : (q₁.comap f₀₁).comap (algebraMap A A₀) = P₀ := by
      ext a
      change f₀₁ (algebraMap A A₀ a) ∈ q₁ ↔ a ∈ P₀
      rw [IsLocalization.map_eq hM₁_le a]
      change algebraMap A B₁ a ∈ q₁.comap (algebraMap B₁ R₁) ↔ a ∈ P₀
      rw [hq₁_comap]
      exact (SetLike.ext_iff.mp (Ideal.over_def p₁ P₀) a).symm
    have h1 : IsLocalRing.maximalIdeal A₀ = P₀.map (algebraMap A A₀) :=
      (Localization.AtPrime.map_eq_maximalIdeal (I := P₀)).symm
    have h2 : ((q₁.comap f₀₁).comap (algebraMap A A₀)).map (algebraMap A A₀) = q₁.comap f₀₁ :=
      IsLocalization.map_under S₀ A₀ (q₁.comap f₀₁)
    change IsLocalRing.maximalIdeal A₀ = q₁.comap f₀₁
    rw [h1, ← congrArg (Ideal.map (algebraMap A A₀)) hcomapA, h2]
  -- Bijection `p₁.primesOver B₂ ≃ q₁.primesOver R₂`
  have hdisj₂ : ∀ p₂ : p₁.primesOver B₂, Disjoint (M₂ : Set B₂) (p₂.1 : Set B₂) := fun p₂ ↦ by
    have _ : p₂.1.IsPrime := p₂.2.1
    have _ : p₂.1.LiesOver p₁ := p₂.2.2
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hmem
    have hs1 : algebraMap A B₁ s ∈ p₁ := by
      rw [Ideal.over_def p₂.1 p₁]
      change algebraMap B₁ B₂ (algebraMap A B₁ s) ∈ p₂.1
      rwa [← IsScalarTower.algebraMap_apply A B₁ B₂ s]
    have hs0 : s ∈ P₀ := by
      rw [Ideal.over_def p₁ P₀]
      exact hs1
    exact hs hs0
  let ePrimes : p₁.primesOver B₂ ≃ q₁.primesOver R₂ :=
    { toFun := fun p₂ ↦ by
        have _ : p₂.1.IsPrime := p₂.2.1
        have _ : p₂.1.LiesOver p₁ := p₂.2.2
        have hdj := hdisj₂ p₂
        let q₂ : Ideal R₂ := p₂.1.map (algebraMap B₂ R₂)
        have hq₂p : q₂.IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint M₂ R₂ p₂.1 inferInstance hdj
        have hq₂c : q₂.comap (algebraMap B₂ R₂) = p₂.1 :=
          IsLocalization.under_map_of_isPrime_disjoint M₂ R₂ inferInstance hdj
        have hq₂_over : q₂.LiesOver q₁ := by
          refine ⟨?_⟩
          have hcb : (q₂.comap f₁₂).comap (algebraMap B₁ R₁) = p₁ := by
            ext b
            change f₁₂ (algebraMap B₁ R₁ b) ∈ q₂ ↔ b ∈ p₁
            rw [IsLocalization.map_eq hM₁₂_le b]
            change algebraMap B₁ B₂ b ∈ q₂.comap (algebraMap B₂ R₂) ↔ b ∈ p₁
            rw [hq₂c]
            exact (SetLike.ext_iff.mp (Ideal.over_def p₂.1 p₁) b).symm
          have hmap : ((q₂.comap f₁₂).comap (algebraMap B₁ R₁)).map (algebraMap B₁ R₁) =
              q₂.comap f₁₂ :=
            IsLocalization.map_under M₁ R₁ (q₂.comap f₁₂)
          change p₁.map (algebraMap B₁ R₁) = q₂.comap f₁₂
          rw [← hcb, hmap]
        exact ⟨q₂, hq₂p, hq₂_over⟩
      invFun := fun q₂ ↦ by
        have _ : q₂.1.IsPrime := q₂.2.1
        have _ : q₂.1.LiesOver q₁ := q₂.2.2
        let p₂ : Ideal B₂ := q₂.1.comap (algebraMap B₂ R₂)
        have hp₂p : p₂.IsPrime := Ideal.IsPrime.comap _
        have hp₂_over : p₂.LiesOver p₁ := by
          refine ⟨?_⟩
          ext b
          change b ∈ p₁ ↔ algebraMap B₂ R₂ (algebraMap B₁ B₂ b) ∈ q₂.1
          have hmap_b : f₁₂ (algebraMap B₁ R₁ b) = algebraMap B₂ R₂ (algebraMap B₁ B₂ b) :=
            IsLocalization.map_eq hM₁₂_le b
          rw [← hmap_b]
          change b ∈ p₁ ↔ algebraMap B₁ R₁ b ∈ q₂.1.under R₁
          rw [← Ideal.over_def q₂.1 q₁]
          exact (SetLike.ext_iff.mp hq₁_comap b).symm
        exact ⟨p₂, hp₂p, hp₂_over⟩
      left_inv := fun p₂ ↦ by
        have _ : p₂.1.IsPrime := p₂.2.1
        exact Subtype.ext (IsLocalization.under_map_of_isPrime_disjoint M₂ R₂
          inferInstance (hdisj₂ p₂))
      right_inv := fun q₂ ↦ Subtype.ext (IsLocalization.map_under M₂ R₂ q₂.1) }
  have hfin_q : (q₁.primesOver R₂).Finite :=
    finite_primesOver_of_finite (A₀ := A₀) (R₁ := R₁) (R₂ := R₂) q₁
  have hfin_p : (p₁.primesOver B₂).Finite := by
    have _ : Finite (q₁.primesOver R₂) := hfin_q.to_subtype
    have _ : Finite (p₁.primesOver B₂) := Finite.of_equiv _ ePrimes.symm
    exact Set.toFinite _
  refine ⟨hfin_p, ?_⟩
  intro _
  let _ : Fintype (q₁.primesOver R₂) := Fintype.ofEquiv (p₁.primesOver B₂) ePrimes
  -- Compare `q₁.ramificationIdx A₀` with length at `p₁`
  have hram₁ : q₁.ramificationIdx A₀ =
      (Module.length (Localization.AtPrime p₁)
        (Localization.AtPrime p₁ ⧸
          (IsLocalRing.maximalIdeal O).map (algebraMap O (Localization.AtPrime p₁)))).toNat := by
    let e₁ : Localization.AtPrime q₁ ≃+* Localization.AtPrime p₁ :=
      localizationAtPrimeEquiv M₁ p₁ hp₁_disj
    rw [Ideal.ramificationIdx_def, ← Ideal.over_def q₁ (IsLocalRing.maximalIdeal A₀),
      maximalIdeal_localization_gaussPrimeIdeal O d, Ideal.map_map]
    have hcompO : (e₁.toRingHom.comp
        ((algebraMap A₀ (Localization.AtPrime q₁)).comp (algebraMap O A₀))) =
        algebraMap O (Localization.AtPrime p₁) := by
      apply RingHom.ext; intro c
      change e₁ (algebraMap R₁ (Localization.AtPrime q₁)
          (f₀₁ (algebraMap A A₀ (MvPolynomial.C c)))) =
        algebraMap O (Localization.AtPrime p₁) c
      rw [IsLocalization.map_eq hM₁_le (MvPolynomial.C c)]
      exact (localizationAtPrimeEquiv_apply M₁ p₁ hp₁_disj
          (algebraMap A B₁ (MvPolynomial.C c))).trans
        (by
          change algebraMap B₁ (Localization.AtPrime p₁) (algebraMap A B₁ (algebraMap O A c)) = _
          rw [← IsScalarTower.algebraMap_apply O A B₁ c,
            ← IsScalarTower.algebraMap_apply O B₁ (Localization.AtPrime p₁) c])
    have hlen := length_quotient_eq_of_ringEquiv e₁
      ((IsLocalRing.maximalIdeal O).map
        ((algebraMap A₀ (Localization.AtPrime q₁)).comp (algebraMap O A₀)))
    rw [Ideal.map_map, hcompO] at hlen
    exact congrArg ENat.toNat hlen
  -- Compare each term for `p₂ : p₁.primesOver B₂`
  have hterm : ∀ p₂ : p₁.primesOver B₂,
      (ePrimes p₂).1.ramificationIdx A₀ * (ePrimes p₂).1.inertiaDeg R₁ =
        (Module.length (Localization.AtPrime p₂.1)
          (Localization.AtPrime p₂.1 ⧸
            (IsLocalRing.maximalIdeal O).map (algebraMap O (Localization.AtPrime p₂.1)))).toNat *
          p₂.1.inertiaDeg B₁ := fun p₂ ↦ by
    have _ : p₂.1.IsPrime := p₂.2.1
    have _ : p₂.1.LiesOver p₁ := p₂.2.2
    let q₂ : Ideal R₂ := (ePrimes p₂).1
    have _ : q₂.IsPrime := (ePrimes p₂).2.1
    have _ : q₂.LiesOver q₁ := (ePrimes p₂).2.2
    have _ : q₂.LiesOver (IsLocalRing.maximalIdeal A₀) :=
      Ideal.LiesOver.trans q₂ q₁ (IsLocalRing.maximalIdeal A₀)
    let e₁ : Localization.AtPrime q₁ ≃+* Localization.AtPrime p₁ :=
      localizationAtPrimeEquiv M₁ p₁ hp₁_disj
    let e₂ : Localization.AtPrime q₂ ≃+* Localization.AtPrime p₂.1 :=
      localizationAtPrimeEquiv M₂ p₂.1 (hdisj₂ p₂)
    have hram₂ : q₂.ramificationIdx A₀ =
        (Module.length (Localization.AtPrime p₂.1)
          (Localization.AtPrime p₂.1 ⧸
            (IsLocalRing.maximalIdeal O).map
              (algebraMap O (Localization.AtPrime p₂.1)))).toNat := by
      rw [Ideal.ramificationIdx_def, ← Ideal.over_def q₂ (IsLocalRing.maximalIdeal A₀),
        maximalIdeal_localization_gaussPrimeIdeal O d, Ideal.map_map]
      have hcompO : (e₂.toRingHom.comp
          ((algebraMap A₀ (Localization.AtPrime q₂)).comp (algebraMap O A₀))) =
          algebraMap O (Localization.AtPrime p₂.1) := by
        apply RingHom.ext; intro c
        change e₂ (algebraMap R₂ (Localization.AtPrime q₂)
            (f₀₂ (algebraMap A A₀ (MvPolynomial.C c)))) =
          algebraMap O (Localization.AtPrime p₂.1) c
        rw [IsLocalization.map_eq hM₂_le (MvPolynomial.C c)]
        exact (localizationAtPrimeEquiv_apply M₂ p₂.1 (hdisj₂ p₂)
            (algebraMap A B₂ (MvPolynomial.C c))).trans
          (by
            change algebraMap B₂ (Localization.AtPrime p₂.1)
                (algebraMap A B₂ (algebraMap O A c)) = _
            rw [← IsScalarTower.algebraMap_apply O A B₂ c,
              ← IsScalarTower.algebraMap_apply O B₂ (Localization.AtPrime p₂.1) c])
      have hlen := length_quotient_eq_of_ringEquiv e₂
        ((IsLocalRing.maximalIdeal O).map
          ((algebraMap A₀ (Localization.AtPrime q₂)).comp (algebraMap O A₀)))
      rw [Ideal.map_map, hcompO] at hlen
      exact congrArg ENat.toNat hlen
    have hinert : q₂.inertiaDeg R₁ = p₂.1.inertiaDeg B₁ := by
      let _ := Localization.AtPrime.algebraOfLiesOver q₁ q₂
      let _ := Localization.AtPrime.algebraOfLiesOver p₁ p₂.1
      rw [Ideal.inertiaDeg_eq q₁ q₂, Ideal.inertiaDeg_eq p₁ p₂.1,
        finrank_eq_fieldRange_of_algebra (F₁ := q₁.ResidueField) (F₂ := q₂.ResidueField),
        finrank_eq_fieldRange_of_algebra (F₁ := p₁.ResidueField) (F₂ := p₂.1.ResidueField)]
      have hloc_comm : ∀ x : Localization.AtPrime q₁,
          e₂ (algebraMap (Localization.AtPrime q₁) (Localization.AtPrime q₂) x) =
            algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂.1) (e₁ x) := by
        have hhom : e₂.toRingHom.comp
              (algebraMap (Localization.AtPrime q₁) (Localization.AtPrime q₂)) =
            (algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂.1)).comp
              e₁.toRingHom := by
          apply IsLocalization.ringHom_ext q₁.primeCompl
          apply IsLocalization.ringHom_ext M₁
          apply RingHom.ext; intro b
          change e₂ (algebraMap (Localization.AtPrime q₁) (Localization.AtPrime q₂)
              (algebraMap R₁ (Localization.AtPrime q₁) (algebraMap B₁ R₁ b))) =
            algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂.1)
              (e₁ (algebraMap R₁ (Localization.AtPrime q₁) (algebraMap B₁ R₁ b)))
          rw [localizationAtPrimeEquiv_apply M₁ p₁ hp₁_disj,
            ← IsScalarTower.algebraMap_apply B₁ (Localization.AtPrime p₁)
              (Localization.AtPrime p₂.1),
            IsScalarTower.algebraMap_apply B₁ B₂ (Localization.AtPrime p₂.1),
            ← IsScalarTower.algebraMap_apply R₁ (Localization.AtPrime q₁)
              (Localization.AtPrime q₂),
            IsScalarTower.algebraMap_apply R₁ R₂ (Localization.AtPrime q₂)]
          change e₂ (algebraMap R₂ (Localization.AtPrime q₂) (f₁₂ (algebraMap B₁ R₁ b))) = _
          rw [IsLocalization.map_eq hM₁₂_le b]
          exact localizationAtPrimeEquiv_apply M₂ p₂.1 (hdisj₂ p₂) (algebraMap B₁ B₂ b)
        exact RingHom.congr_fun hhom
      have _ : IsLocalHom e₁.toRingHom :=
        ⟨fun a ha ↦ e₁.symm_apply_apply a ▸ ha.map e₁.symm.toRingHom⟩
      have _ : IsLocalHom e₂.toRingHom :=
        ⟨fun a ha ↦ e₂.symm_apply_apply a ▸ ha.map e₂.symm.toRingHom⟩
      let er₁ : q₁.ResidueField ≃+* p₁.ResidueField := IsLocalRing.ResidueField.mapEquiv e₁
      let er₂ : q₂.ResidueField ≃+* p₂.1.ResidueField := IsLocalRing.ResidueField.mapEquiv e₂
      have hres_comm : ∀ y : q₁.ResidueField,
          er₂ (algebraMap q₁.ResidueField q₂.ResidueField y) =
            algebraMap p₁.ResidueField p₂.1.ResidueField (er₁ y) := fun y ↦ by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        change IsLocalRing.ResidueField.map e₂.toRingHom
            (IsLocalRing.ResidueField.map
              (algebraMap (Localization.AtPrime q₁) (Localization.AtPrime q₂))
              (IsLocalRing.residue _ x)) =
          IsLocalRing.ResidueField.map
            (algebraMap (Localization.AtPrime p₁) (Localization.AtPrime p₂.1))
            (IsLocalRing.ResidueField.map e₁.toRingHom (IsLocalRing.residue _ x))
        rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue,
          IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
        exact congrArg (IsLocalRing.residue _) (hloc_comm x)
      exact finrank_field_eq_of_ringEquiv_compat er₁ er₂
        (algebraMap q₁.ResidueField q₂.ResidueField)
        (algebraMap p₁.ResidueField p₂.1.ResidueField) hres_comm
    exact congrArg₂ (· * ·) hram₂ hinert
  have hmain := sum_ramificationIdx_mul_inertiaDeg_over_prime (A₀ := A₀) (R₁ := R₁) (R₂ := R₂)
    (K₁ := K₁) (K₂ := K₂) q₁
  rw [hram₁] at hmain
  rw [← hmain]
  exact ((Equiv.sum_comp ePrimes
    (fun q₂ : q₁.primesOver R₂ ↦ q₂.1.ramificationIdx A₀ * q₂.1.inertiaDeg R₁)).symm.trans
    (Finset.sum_congr rfl fun p₂ _ ↦ hterm p₂)).symm

end AlgebraicGeometry.GaussLocalization
