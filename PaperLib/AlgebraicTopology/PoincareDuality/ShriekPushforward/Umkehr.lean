module

public import PaperLib.AlgebraicTopology.Duality.PoincareDuality
public import PaperLib.AlgebraicTopology.Duality.ThomIsomorphism

import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Cohomological Shriek Pushforward, Projection Formulas, and Thom–Excision Bridge

This module develops the cohomological Poincaré–Gysin shriek (Umkehr) pushforward
`TopologicalSpace.poincareShriek` and Poincaré dual cohomology class
`TopologicalSpace.poincareDualClass` along a continuous map $f : C(Y, M)$ between $R$-oriented
Poincaré duality spaces, together with functoriality, homotopy invariance, kernel/range/bijectivity
characterizations, right and Koszul-signed left cup-product projection formulas, Kronecker
integration, and tubular Thom–excision and zero-section Euler pullback bridges.

## Main declarations

- `TopologicalSpace.poincareShriek`, `TopologicalSpace.poincareShriek_def`,
  `TopologicalSpace.poincareShriek_apply`, `TopologicalSpace.poincareCapEquiv_poincareShriek`:
  cohomological Umkehr pushforward $f_! : H^k(Y; R) \to_R H^m(M; R)$ and cap intertwining.
- `TopologicalSpace.ker_poincareShriek`,
  `TopologicalSpace.map_poincareCapEquiv_range_poincareShriek`,
  `TopologicalSpace.injective_poincareShriek_iff`,
  `TopologicalSpace.surjective_poincareShriek_iff`,
  `TopologicalSpace.bijective_poincareShriek_iff`: kernel, range, and bijectivity laws.
- `TopologicalSpace.poincareShriek_id`, `TopologicalSpace.poincareShriek_comp`,
  `TopologicalSpace.poincareShriek_comp_apply`,
  `TopologicalSpace.poincareShriek_eq_of_homotopic`: functoriality and homotopy invariance.
- `TopologicalSpace.poincareShriek_singularCup_pullback_right`,
  `TopologicalSpace.poincareShriek_singularCup_pullback_left`,
  `TopologicalSpace.poincareShriek_singularCup_pullback_left_of_even`,
  `TopologicalSpace.poincareShriek_singularCup_pullback_left_same_dim`: right and Koszul-signed
  left cup-product projection formulas.
- `TopologicalSpace.poincareDualClass`, `TopologicalSpace.poincareDualClass_def`,
  `TopologicalSpace.poincareCapEquiv_poincareDualClass`, `TopologicalSpace.poincareDualClass_id`,
  `TopologicalSpace.singularKronecker_poincareDualClass_cup`,
  `TopologicalSpace.singularKronecker_cup_poincareDualClass`: Poincaré dual cohomology class and
  Kronecker integration laws.
- `TopologicalSpace.poincareShriek_eq_of_thomIso_excision`,
  `TopologicalSpace.pullback_poincareShriek_eq_gysinCupEuler_of_thomIso_excision`,
  `TopologicalSpace.pullback_poincareShriek_eq_singularCup_eulerClass_of_thomIso_excision`:
  tubular Thom–excision and zero-section Euler pullback bridges.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe w

section PrivateCupHelpers

private abbrev rUnit (R : Type w) [CommRing R] : ModuleCat.{w} R := ModuleCat.of R R

variable {R : Type w} [CommRing R]

private lemma singularCup_comm_unit (X : TopCat.{w}) {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (α : X.singularCohomology (rUnit R) R (rUnit R) p)
    (β : X.singularCohomology (rUnit R) R (rUnit R) q) :
    X.singularCup R (λ_ (rUnit R)).inv (λ_ (rUnit R)).hom q p n h' β α =
      ((-1 : ℤ) ^ (p * q)) • X.singularCup R (λ_ (rUnit R)).inv (λ_ (rUnit R)).hom p q n h α β :=
  X.singularCup_gradedComm_tensorUnit R (M := 𝟙_ (ModuleCat.{w} R))
    (μ := (λ_ (𝟙_ (ModuleCat.{w} R))).hom)
    (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id]) h α β

private lemma neg_one_pow_mul_eq_natAbs_sub (p k m : ℕ) :
    (-1 : ℤ) ^ (p * k) * (-1 : ℤ) ^ (p * m) = (-1 : ℤ) ^ (p * ((m : ℤ) - (k : ℤ))).natAbs := by
  rw [← Int.coe_negOnePow_natCast, ← Int.coe_negOnePow_natCast, ← Units.val_mul, mul_comm,
    ← Int.negOnePow_sub, ← Int.coe_negOnePow ℤ]
  simp only [Int.cast_id]
  congr 2
  push_cast
  ring

end PrivateCupHelpers

namespace TopologicalSpace

/-! ### 1. Cohomological shriek pushforward and cup-product projection formulas -/

section PoincareShriek

variable (R : Type w) [CommRing R] (d n : ℕ)
  {Y M : Type w} [TopologicalSpace Y] [TopologicalSpace M]
  [IsPoincareDualitySpace R d Y] [IsPoincareDualitySpace R n M]

/-- **Cohomological Poincaré–Gysin shriek (Umkehr) pushforward** $f_! : H^k(Y; R) \to_R H^m(M; R)$
along $f : C(Y, M)$ ($k + q = d$, $m + q = n$), conjugating $f_* : H_q(Y; R) \to_R H_q(M; R)$
across `TopologicalSpace.poincareCapEquiv`. -/
def poincareShriek (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n) :
    (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k →ₗ[R]
      (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m :=
  (poincareCapEquiv R n M hmq).symm.toLinearMap.comp
    ((((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f)).hom.comp (poincareCapEquiv R d Y hkq).toLinearMap)

/-- Definitional unfolding of `TopologicalSpace.poincareShriek`. -/
theorem poincareShriek_def (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n) :
    poincareShriek R d n f hkq hmq =
      (poincareCapEquiv R n M hmq).symm.toLinearMap.comp
        ((((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
            (TopCat.ofHom f)).hom.comp (poincareCapEquiv R d Y hkq).toLinearMap) := rfl

/-- Pointwise evaluation of `TopologicalSpace.poincareShriek` via `poincareCapEquiv` and $f_*$. -/
@[simp, grind =]
theorem poincareShriek_apply (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n)
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :
    poincareShriek R d n f hkq hmq α =
      (poincareCapEquiv R n M hmq).symm
        (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
          (TopCat.ofHom f) (poincareCapEquiv R d Y hkq α)) := rfl

/-- **Cap-product intertwining**: `poincareCapEquiv` carries `poincareShriek` to $f_*$. -/
@[grind =]
theorem poincareCapEquiv_poincareShriek (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d)
    (hmq : m + q = n)
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :
    poincareCapEquiv R n M hmq (poincareShriek R d n f hkq hmq α) =
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f) (poincareCapEquiv R d Y hkq α) :=
  (poincareCapEquiv R n M hmq).apply_symm_apply _

/-- **Kernel characterization of `poincareShriek`** as the preimage of $\ker(f_*)$. -/
theorem ker_poincareShriek (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n) :
    LinearMap.ker (poincareShriek R d n f hkq hmq) =
      (LinearMap.ker (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f)).hom).comap (poincareCapEquiv R d Y hkq).toLinearMap := by
  ext α
  simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe, poincareShriek_apply,
    AddEquivClass.map_eq_zero_iff]

/-- **Range characterization of `poincareShriek`**: `poincareCapEquiv` maps $\mathrm{im}(f_!)$ onto
$\mathrm{im}(f_*)$. -/
theorem map_poincareCapEquiv_range_poincareShriek (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d)
    (hmq : m + q = n) :
    (LinearMap.range (poincareShriek R d n f hkq hmq)).map
        (poincareCapEquiv R n M hmq).toLinearMap =
      LinearMap.range (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f)).hom := by
  ext z; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
    exact ⟨poincareCapEquiv R d Y hkq α, (poincareCapEquiv_poincareShriek R d n f hkq hmq α).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨poincareShriek R d n f hkq hmq ((poincareCapEquiv R d Y hkq).symm w),
      ⟨(poincareCapEquiv R d Y hkq).symm w, rfl⟩, ?_⟩
    exact (poincareCapEquiv_poincareShriek R d n f hkq hmq _).trans
      (congrArg (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f)) (LinearEquiv.apply_symm_apply _ w))

/-- `poincareShriek` is injective iff $f_* : H_q(Y; R) \to H_q(M; R)$ is injective. -/
@[simp, grind =]
theorem injective_poincareShriek_iff (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d)
    (hmq : m + q = n) :
    Function.Injective (poincareShriek R d n f hkq hmq) ↔
      Function.Injective (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f)) := by
  refine ⟨fun hinj y₁ y₂ hy ↦ (poincareCapEquiv R d Y hkq).symm.injective (hinj ?_),
    fun hinj α₁ α₂ hα ↦ (poincareCapEquiv R d Y hkq).injective (hinj ?_)⟩
  · simp only [poincareShriek_apply, LinearEquiv.apply_symm_apply, hy]
  · simpa only [poincareCapEquiv_poincareShriek] using congrArg (poincareCapEquiv R n M hmq) hα

/-- `poincareShriek` is surjective iff $f_* : H_q(Y; R) \to H_q(M; R)$ is surjective. -/
@[simp, grind =]
theorem surjective_poincareShriek_iff (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d)
    (hmq : m + q = n) :
    Function.Surjective (poincareShriek R d n f hkq hmq) ↔
      Function.Surjective
        (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
          (TopCat.ofHom f)) := by
  refine ⟨fun hsurj z ↦ ?_, fun hsurj β ↦ ?_⟩
  · obtain ⟨α, hα⟩ := hsurj ((poincareCapEquiv R n M hmq).symm z)
    exact ⟨poincareCapEquiv R d Y hkq α,
      (poincareCapEquiv_poincareShriek R d n f hkq hmq α).symm.trans
        ((congrArg _ hα).trans (LinearEquiv.apply_symm_apply _ z))⟩
  · obtain ⟨w, hw⟩ := hsurj (poincareCapEquiv R n M hmq β)
    refine ⟨(poincareCapEquiv R d Y hkq).symm w, ?_⟩
    rw [poincareShriek_apply, LinearEquiv.apply_symm_apply, hw, LinearEquiv.symm_apply_apply]

/-- `poincareShriek` is bijective iff $f_* : H_q(Y; R) \to H_q(M; R)$ is bijective. -/
@[simp, grind =]
theorem bijective_poincareShriek_iff (f : C(Y, M)) {k m q : ℕ} (hkq : k + q = d)
    (hmq : m + q = n) :
    Function.Bijective (poincareShriek R d n f hkq hmq) ↔
      Function.Bijective (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f)) := by
  rw [Function.Bijective, Function.Bijective, injective_poincareShriek_iff,
    surjective_poincareShriek_iff]

/-- **Right cup-product projection formula**: $f_!(\alpha \smile f^* \beta) = f_!(\alpha) \smile
\beta$ with zero Koszul sign in all degrees, proved directly from `TopCat.singularCapWith_assoc`
and `TopCat.singularHomologyMap_singularCapWith`. -/
theorem poincareShriek_singularCup_pullback_right (f : C(Y, M))
    {k p kp m mp r q : ℕ} (hkp : k + p = kp) (hkq : k + q = d) (hpr : p + r = q)
    (hkpr : kp + r = d) (hmq : m + q = n) (hmp : m + p = mp) (hmpr : mp + r = n)
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k)
    (β : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    poincareShriek R d n f hkpr hmpr
        ((TopCat.of Y).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          k p kp hkp α (TopCat.singularCohomologyMap (TopCat.ofHom f) p β)) =
      (TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
        m p mp hmp (poincareShriek R d n f hkq hmq α) β := by
  apply (poincareCapEquiv R n M hmpr).injective
  rw [poincareCapEquiv_poincareShriek, poincareCapEquiv_apply, poincareCapEquiv_apply]
  subst hkp hmp
  rw [← (TopCat.of Y).singularCapWith_assoc R hkq hpr hkpr (fundamentalClass R d Y) α
        (TopCat.singularCohomologyMap (TopCat.ofHom f) p β),
    TopCat.singularHomologyMap_singularCapWith R (TopCat.ofHom f) p r q hpr _ β,
    ← poincareCapEquiv_apply R d Y hkq α, ← poincareCapEquiv_poincareShriek R d n f hkq hmq α,
    poincareCapEquiv_apply R n M hmq,
    (TopCat.of M).singularCapWith_assoc R hmq hpr hmpr (fundamentalClass R n M)]

/-- **Left cup-product projection formula**: for $\alpha \in H^k(Y; R)$ and $\beta \in H^p(M; R)$
with $k + q = d$ and $m + q = n$,
$f_!(f^* \beta \smile \alpha) = (-1)^{|p(m - k)|} (\beta \smile f_!(\alpha))$. -/
theorem poincareShriek_singularCup_pullback_left (f : C(Y, M))
    {k p pk m pm r q : ℕ} (hpk : p + k = pk) (hkq : k + q = d) (hpr : p + r = q)
    (hpkr : pk + r = d) (hmq : m + q = n) (hpm : p + m = pm) (hpmr : pm + r = n)
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k)
    (β : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    poincareShriek R d n f hpkr hpmr
        ((TopCat.of Y).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p k pk hpk (TopCat.singularCohomologyMap (TopCat.ofHom f) p β) α) =
      ((-1 : ℤ) ^ (p * ((m : ℤ) - (k : ℤ))).natAbs) •
        (TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p m pm hpm β (poincareShriek R d n f hkq hmq α) := by
  have hkp : k + p = pk := (Nat.add_comm k p).trans hpk
  have hmp : m + p = pm := (Nat.add_comm m p).trans hpm
  let fβ : (TopCat.of Y).singularCohomology (rUnit R) R (rUnit R) p :=
    TopCat.singularCohomologyMap (TopCat.ofHom f) p β
  change poincareShriek R d n f hpkr hpmr
    ((TopCat.of Y).singularCup R (λ_ (rUnit R)).inv (λ_ (rUnit R)).hom p k pk hpk fβ α) = _
  rw [singularCup_comm_unit (TopCat.of Y) hkp hpk α fβ, map_zsmul,
    poincareShriek_singularCup_pullback_right R d n f hkp hkq hpr hpkr hmq hmp hpmr α β,
    singularCup_comm_unit (TopCat.of M) hpm hmp β (poincareShriek R d n f hkq hmq α),
    smul_smul, Nat.mul_comm k p, neg_one_pow_mul_eq_natAbs_sub p k m]

/-- Sign-free left projection formula when $p \cdot (m - k)$ is even. -/
theorem poincareShriek_singularCup_pullback_left_of_even (f : C(Y, M))
    {k p pk m pm r q : ℕ} (hpk : p + k = pk) (hkq : k + q = d) (hpr : p + r = q)
    (hpkr : pk + r = d) (hmq : m + q = n) (hpm : p + m = pm) (hpmr : pm + r = n)
    (hev : Even (p * ((m : ℤ) - (k : ℤ))))
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k)
    (β : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    poincareShriek R d n f hpkr hpmr
        ((TopCat.of Y).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p k pk hpk (TopCat.singularCohomologyMap (TopCat.ofHom f) p β) α) =
      (TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
        p m pm hpm β (poincareShriek R d n f hkq hmq α) := by
  rw [poincareShriek_singularCup_pullback_left R d n f hpk hkq hpr hpkr hmq hpm hpmr α β,
    (Int.natAbs_even.mpr hev).neg_one_pow, one_zsmul]

end PoincareShriek

/-! ### 2. Functoriality and homotopy invariance -/

section PoincareShriekFunctoriality

variable (R : Type w) [CommRing R]

/-- **Identity functoriality**: $(\mathrm{id}_Y)_! = \mathrm{id}$. -/
@[simp, grind =]
theorem poincareShriek_id {d : ℕ} (Y : Type w) [TopologicalSpace Y] [IsPoincareDualitySpace R d Y]
    {k q : ℕ} (hkq : k + q = d) :
    poincareShriek R d d (ContinuousMap.id Y) hkq hkq = LinearMap.id := by
  ext α
  rw [poincareShriek_apply, show TopCat.ofHom (ContinuousMap.id Y) = 𝟙 (TopCat.of Y) from rfl,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, LinearEquiv.symm_apply_apply,
    LinearMap.id_apply]

/-- **Composition functoriality**: $(g \circ f)_! = g_! \circ f_!$. -/
theorem poincareShriek_comp {d₁ d₂ d₃ : ℕ} {Y₁ Y₂ Y₃ : Type w}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y₃]
    [IsPoincareDualitySpace R d₁ Y₁] [IsPoincareDualitySpace R d₂ Y₂]
    [IsPoincareDualitySpace R d₃ Y₃] (g : C(Y₂, Y₃)) (f : C(Y₁, Y₂))
    {k₁ k₂ k₃ q : ℕ} (hk₁ : k₁ + q = d₁) (hk₂ : k₂ + q = d₂) (hk₃ : k₃ + q = d₃) :
    poincareShriek R d₁ d₃ (g.comp f) hk₁ hk₃ =
      (poincareShriek R d₂ d₃ g hk₂ hk₃).comp (poincareShriek R d₁ d₂ f hk₁ hk₂) := by
  ext α
  rw [LinearMap.comp_apply, poincareShriek_apply, poincareShriek_apply,
    poincareCapEquiv_poincareShriek,
    show TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g from rfl,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

/-- Pointwise form of `TopologicalSpace.poincareShriek_comp`. -/
theorem poincareShriek_comp_apply {d₁ d₂ d₃ : ℕ} {Y₁ Y₂ Y₃ : Type w}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y₃]
    [IsPoincareDualitySpace R d₁ Y₁] [IsPoincareDualitySpace R d₂ Y₂]
    [IsPoincareDualitySpace R d₃ Y₃] (g : C(Y₂, Y₃)) (f : C(Y₁, Y₂))
    {k₁ k₂ k₃ q : ℕ} (hk₁ : k₁ + q = d₁) (hk₂ : k₂ + q = d₂) (hk₃ : k₃ + q = d₃)
    (α : (TopCat.of Y₁).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k₁) :
    poincareShriek R d₁ d₃ (g.comp f) hk₁ hk₃ α =
      poincareShriek R d₂ d₃ g hk₂ hk₃ (poincareShriek R d₁ d₂ f hk₁ hk₂ α) := by
  rw [poincareShriek_comp R g f hk₁ hk₂ hk₃, LinearMap.comp_apply]

/-- **Homotopy invariance**: if $f \simeq g$, then $f_! = g_!$. -/
theorem poincareShriek_eq_of_homotopic {d n : ℕ} {Y M : Type w}
    [TopologicalSpace Y] [TopologicalSpace M]
    [IsPoincareDualitySpace R d Y] [IsPoincareDualitySpace R n M]
    {f g : C(Y, M)} (h : f.Homotopic g) {k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n) :
    poincareShriek R d n f hkq hmq = poincareShriek R d n g hkq hmq := by
  obtain ⟨H⟩ := h
  have hmap : ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
      (TopCat.ofHom f) =
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom g) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H (ModuleCat.of R R) q
  ext α; rw [poincareShriek_apply, poincareShriek_apply, hmap]

/-- Equal-dimension ($d = n$, $k = m$) specialization of the left projection formula. -/
theorem poincareShriek_singularCup_pullback_left_same_dim {n : ℕ}
    {Y' M' : Type w} [TopologicalSpace Y'] [TopologicalSpace M']
    [IsPoincareDualitySpace R n Y'] [IsPoincareDualitySpace R n M']
    (f : C(Y', M')) {k p pk r q : ℕ} (hpk : p + k = pk) (hkq : k + q = n) (hpr : p + r = q)
    (hpkr : pk + r = n)
    (α : (TopCat.of Y').singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k)
    (β : (TopCat.of M').singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    poincareShriek R n n f hpkr hpkr
        ((TopCat.of Y').singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p k pk hpk (TopCat.singularCohomologyMap (TopCat.ofHom f) p β) α) =
      (TopCat.of M').singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
        p k pk hpk β (poincareShriek R n n f hkq hkq α) :=
  poincareShriek_singularCup_pullback_left_of_even R n n f hpk hkq hpr hpkr hkq hpk hpkr
    (by simp) α β

end PoincareShriekFunctoriality

/-! ### 3. Poincaré dual cohomology classes, Kronecker integration, and Thom–excision bridge -/

section DualClassAndThomBridge

variable (R : Type w) [CommRing R] (d n : ℕ)
  {Y M : Type w} [TopologicalSpace Y] [TopologicalSpace M]
  [IsPoincareDualitySpace R d Y] [IsPoincareDualitySpace R n M]

/-- **Poincaré dual cohomology class** $\mathrm{PD}_M(f) := f_!(1_Y) \in H^m(M; R)$ of $f : C(Y, M)$
($0 + d = d$, $m + d = n$). -/
def poincareDualClass (f : C(Y, M)) {m : ℕ} (h0d : 0 + d = d) (hmd : m + d = n) :
    (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m :=
  poincareShriek R d n f h0d hmd
    (((TopCat.of Y).singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
      ((TopCat.of Y).constSingularCocycle R (𝟙 (ModuleCat.of R R))))

/-- Definitional unfolding of `TopologicalSpace.poincareDualClass`. -/
theorem poincareDualClass_def (f : C(Y, M)) {m : ℕ} (h0d : 0 + d = d) (hmd : m + d = n) :
    poincareDualClass R d n f h0d hmd =
      poincareShriek R d n f h0d hmd
        (((TopCat.of Y).singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
          ((TopCat.of Y).constSingularCocycle R (𝟙 (ModuleCat.of R R)))) := rfl

/-- Capping `poincareDualClass` with $[M]$ recovers $f_*[Y] \in H_d(M; R)$. -/
@[grind =]
theorem poincareCapEquiv_poincareDualClass (f : C(Y, M)) {m : ℕ} (h0d : 0 + d = d)
    (hmd : m + d = n) :
    poincareCapEquiv R n M hmd (poincareDualClass R d n f h0d hmd) =
      ((singularHomologyFunctor (ModuleCat.{w} R) d).obj (ModuleCat.of R R)).map
        (TopCat.ofHom f) (fundamentalClass R d Y) := by
  rw [poincareDualClass_def, poincareCapEquiv_poincareShriek, poincareCapEquiv_apply,
    (TopCat.of Y).singularCapWith_constSingularCocycle_one R d h0d]

/-- The Poincaré dual class of $\mathrm{id}_M$ is the unit cohomology class $1_M \in H^0(M; R)$. -/
@[simp, grind =]
theorem poincareDualClass_id (h0n : 0 + n = n) :
    poincareDualClass R n n (ContinuousMap.id M) h0n h0n =
      ((TopCat.of M).singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
        ((TopCat.of M).constSingularCocycle R (𝟙 (ModuleCat.of R R))) := by
  rw [poincareDualClass_def, poincareShriek_id, LinearMap.id_apply]

/-- **Sign-free Kronecker pairing with `poincareDualClass` on the left**:
$\langle \mathrm{PD}_M(f) \smile \alpha, [M] \rangle = \langle f^* \alpha, [Y] \rangle$. -/
theorem singularKronecker_poincareDualClass_cup (f : C(Y, M)) {m : ℕ} (h0d : 0 + d = d)
    (hmd : m + d = n)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) d) :
    (TopCat.of M).singularKronecker R n
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          m d n hmd (poincareDualClass R d n f h0d hmd) α) (fundamentalClass R n M) =
      (TopCat.of Y).singularKronecker R d
        (TopCat.singularCohomologyMap (TopCat.ofHom f) d α) (fundamentalClass R d Y) := by
  rw [← (TopCat.of M).singularKronecker_singularCapWith R m d n hmd (fundamentalClass R n M)
        (poincareDualClass R d n f h0d hmd) α,
    ← poincareCapEquiv_apply R n M hmd, poincareCapEquiv_poincareDualClass R d n f h0d hmd]
  exact (ConcreteCategory.congr_hom
    (TopCat.singularKronecker_naturality (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
      (TopCat.ofHom f) d α) (fundamentalClass R d Y)).symm

/-- **Kronecker pairing with `poincareDualClass` on the right**:
$\langle \alpha \smile \mathrm{PD}_M(f), [M] \rangle =
(-1)^{md} \langle f^* \alpha, [Y] \rangle$. -/
theorem singularKronecker_cup_poincareDualClass (f : C(Y, M)) {m : ℕ} (h0d : 0 + d = d)
    (hmd : m + d = n) (hdm : d + m = n)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) d) :
    (TopCat.of M).singularKronecker R n
        ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          d m n hdm α (poincareDualClass R d n f h0d hmd)) (fundamentalClass R n M) =
      ((-1 : ℤ) ^ (m * d)) • (TopCat.of Y).singularKronecker R d
        (TopCat.singularCohomologyMap (TopCat.ofHom f) d α) (fundamentalClass R d Y) := by
  rw [singularCup_comm_unit (TopCat.of M) hmd hdm (poincareDualClass R d n f h0d hmd) α, map_zsmul]
  change ((-1 : ℤ) ^ (m * d)) • (TopCat.of M).singularKronecker R n
      ((TopCat.of M).singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
        m d n hmd (poincareDualClass R d n f h0d hmd) α) (fundamentalClass R n M) = _
  rw [singularKronecker_poincareDualClass_cup]

/-- **Tubular Thom–Excision Bridge**: for a bundle $E \to Y$ with Thom isomorphism class
`hu : TauCeti.IsThomIsoClass F E (ModuleCat.of R R) u` ($k + r = m$, $k + q = d$, $m + q = n$), an
ambient subspace $U \subseteq M$, and $e : \mathrm{thomPair}\ F\ E \longrightarrow
\mathrm{TopPair.ofSubset}\ U$ inducing a relative cohomology equivalence `eEquiv` compatible with
tubular and ambient Poincaré duality, $j^*(e^{*-1}(\Phi_u(\alpha))) = f_!(\alpha)$. -/
theorem poincareShriek_eq_of_thomIso_excision (f : C(Y, M)) {F : Type*} [TopologicalSpace F]
    {E : Y → Type w} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ y, Zero (E y)]
    [∀ y, TopologicalSpace (E y)] [FiberBundle F E]
    {r k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n) (hkr : k + r = m)
    {u : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r}
    (hu : TauCeti.IsThomIsoClass F E (ModuleCat.of R R) u)
    {U : Set (TopCat.of M)} (e : TauCeti.thomPair F E ⟶ TopPair.ofSubset U)
    (eEquiv :
      (TopPair.ofSubset U).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m ≃ₗ[R]
        (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m)
    (heEquiv : ∀ z, eEquiv z = TopPair.singularCohomologyMap e m z)
    (poincareTub : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) m →ₗ[R]
        ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj (TopCat.of Y))
    (hTub : ∀ x, poincareTub (hu.thomLinearEquiv hkr x) = poincareCapEquiv R d Y hkq x)
    (hRel : ∀ z, poincareCapEquiv R n M hmq
        ((TopPair.ofSubset U).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) m z) =
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map (TopCat.ofHom f)
        (poincareTub (TopPair.singularCohomologyMap e m z)))
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :
    (TopPair.ofSubset U).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) m
        (eEquiv.symm (hu.thomLinearEquiv hkr α)) = poincareShriek R d n f hkq hmq α := by
  apply (poincareCapEquiv R n M hmq).injective
  rw [hRel, ← heEquiv, eEquiv.apply_symm_apply, hTub, poincareCapEquiv_poincareShriek]

/-- **Zero-section Euler pullback formula** (`f^* (f_! α) = gysinCupEuler`): under the hypotheses of
`poincareShriek_eq_of_thomIso_excision` on a real vector bundle $E \to Y$, if $f$ factors as the
zero section followed by `TopPair.Hom.fst e`, then $f^*(f_!(\alpha)) = \alpha \smile e(u)$. -/
theorem pullback_poincareShriek_eq_gysinCupEuler_of_thomIso_excision (f : C(Y, M))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Y → Type w} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ y, AddCommMonoid (E y)]
    [∀ y, Module ℝ (E y)] [∀ y, TopologicalSpace (E y)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n) (hkr : k + r = m)
    {u : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r}
    (hu : TauCeti.IsThomIsoClass F E (ModuleCat.of R R) u)
    {U : Set (TopCat.of M)} (e : TauCeti.thomPair F E ⟶ TopPair.ofSubset U)
    (hf : TopCat.ofHom f =
      TauCeti.zeroSectionHom F E ≫ (TopPair.Hom.fst e : (TauCeti.thomPair F E).fst ⟶ TopCat.of M))
    (eEquiv :
      (TopPair.ofSubset U).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m ≃ₗ[R]
        (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m)
    (heEquiv : ∀ z, eEquiv z = TopPair.singularCohomologyMap e m z)
    (poincareTub : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) m →ₗ[R]
        ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj (TopCat.of Y))
    (hTub : ∀ x, poincareTub (hu.thomLinearEquiv hkr x) = poincareCapEquiv R d Y hkq x)
    (hRel : ∀ z, poincareCapEquiv R n M hmq
        ((TopPair.ofSubset U).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) m z) =
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map (TopCat.ofHom f)
        (poincareTub (TopPair.singularCohomologyMap e m z)))
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) m (poincareShriek R d n f hkq hmq α) =
      TauCeti.gysinCupEuler F E (ModuleCat.of R R) k m hkr u α := by
  let z := eEquiv.symm (hu.thomLinearEquiv hkr α)
  let eFst : (TauCeti.thomPair F E).fst ⟶ TopCat.of M := TopPair.Hom.fst e
  have h1 : TopCat.singularCohomologyMap (TopCat.ofHom f) m
      ((TopPair.ofSubset U).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) m z) =
      TopCat.singularCohomologyMap (TauCeti.zeroSectionHom F E) m
        (TopCat.singularCohomologyMap eFst m
          ((TopPair.ofSubset U).singularCohomologyπ
            (ModuleCat.of R R) R (ModuleCat.of R R) m z)) := by
    change TopCat.singularCohomologyMap (TopCat.ofHom f) m _ =
      (TopCat.singularCohomologyMap eFst m ≫
        TopCat.singularCohomologyMap (TauCeti.zeroSectionHom F E) m) _
    exact ConcreteCategory.congr_hom ((congrArg (TopCat.singularCohomologyMap · m) hf).trans
      (TopCat.singularCohomologyMap_comp (TauCeti.zeroSectionHom F E) eFst m)) _
  have hnat : TopCat.singularCohomologyMap eFst m
      ((TopPair.ofSubset U).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) m z) =
      (TauCeti.thomPair F E).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) m
        (TopPair.singularCohomologyMap e m z) :=
    ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
      (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R) e m) z
  rw [← poincareShriek_eq_of_thomIso_excision R d n f hkq hmq hkr hu e eEquiv heEquiv poincareTub
      hTub hRel α, h1, hnat, (heEquiv z).symm.trans (eEquiv.apply_symm_apply _),
    hu.thomLinearEquiv_apply, TauCeti.gysinCupEuler_apply_eq_eulerClass_thomMap,
    TauCeti.eulerClass_def, ConcreteCategory.comp_apply]

/-- Explicit cup-with-Euler-class form $f^*(f_!(\alpha)) = \alpha \smile e(u)$ via
`TauCeti.eulerClass_thomMap_eq_singularCup`. -/
theorem pullback_poincareShriek_eq_singularCup_eulerClass_of_thomIso_excision (f : C(Y, M))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Y → Type w} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ y, AddCommMonoid (E y)]
    [∀ y, Module ℝ (E y)] [∀ y, TopologicalSpace (E y)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r k m q : ℕ} (hkq : k + q = d) (hmq : m + q = n) (hkr : k + r = m)
    {u : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r}
    (hu : TauCeti.IsThomIsoClass F E (ModuleCat.of R R) u)
    {U : Set (TopCat.of M)} (e : TauCeti.thomPair F E ⟶ TopPair.ofSubset U)
    (hf : TopCat.ofHom f =
      TauCeti.zeroSectionHom F E ≫ (TopPair.Hom.fst e : (TauCeti.thomPair F E).fst ⟶ TopCat.of M))
    (eEquiv :
      (TopPair.ofSubset U).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m ≃ₗ[R]
        (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m)
    (heEquiv : ∀ z, eEquiv z = TopPair.singularCohomologyMap e m z)
    (poincareTub : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) m →ₗ[R]
        ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj (TopCat.of Y))
    (hTub : ∀ x, poincareTub (hu.thomLinearEquiv hkr x) = poincareCapEquiv R d Y hkq x)
    (hRel : ∀ z, poincareCapEquiv R n M hmq
        ((TopPair.ofSubset U).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) m z) =
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map (TopCat.ofHom f)
        (poincareTub (TopPair.singularCohomologyMap e m z)))
    (α : (TopCat.of Y).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) m (poincareShriek R d n f hkq hmq α) =
      (TopCat.of Y).singularCup R (λ_ (𝟙_ (ModuleCat.{w} R))).inv
        (ρ_ (ModuleCat.of R R)).hom k r m hkr α
        (TauCeti.eulerClass (ModuleCat.of R R) R (ModuleCat.of R R) F E r u) := by
  rw [pullback_poincareShriek_eq_gysinCupEuler_of_thomIso_excision R d n f hkq hmq hkr hu e hf
        eEquiv heEquiv poincareTub hTub hRel α, TauCeti.gysinCupEuler_apply]

end DualClassAndThomBridge

end TopologicalSpace

end

end
