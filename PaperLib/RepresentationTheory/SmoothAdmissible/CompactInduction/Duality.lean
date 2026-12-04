module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.OpenSubgroup

/-!
# Transitivity and Smooth Contragredient Duality of Open Compact Induction

This module establishes transitivity of compact smooth induction along nested open subgroups,
constructs the canonical smooth contragredient duality isomorphism between smooth induction of a
smooth dual and the smooth dual of compact smooth induction, and exhibits a nontrivial example
separating compact smooth induction from full smooth induction.

Given nested open subgroups `V₀ ≤ U ≤ G` and a smooth `V₀`-representation `τ`,
`Representation.compactSmoothIndTransEquiv` identifies
`c-Ind_U^G (c-Ind_{V₀}^U (τ))` with `c-Ind_{V₀}^G (τ)`. For an open subgroup `U ≤ G` and a smooth
`U`-representation `σ`, summing `F(g)(f(g))` over right cosets in `U \ G` defines the canonical
`G`-equivariant linear isomorphism `Representation.smoothIndDualEquivCompactSmoothIndDual` from
`Ind_U^G(σ̃)` onto `(c-Ind_U^G(σ))˜`.

## Main declarations

* `Representation.resSubgroupOf`, `Representation.IsSmooth.resSubgroupOf`: restriction of a
  representation along `V₀.toSubgroup.subgroupOf U.toSubgroup` and preservation of smoothness.
* `Representation.compactSmoothIndTransEquiv`: transitivity isomorphism
  `c-Ind_U^G (c-Ind_{V₀}^U (τ)) ≃ c-Ind_{V₀}^G (τ)` for nested open subgroups `V₀ ≤ U ≤ G`.
* `Representation.smoothIndDualPairingLinear`,
  `Representation.smoothIndDualToCompactSmoothIndDual`,
  `Representation.smoothIndDualEquivCompactSmoothIndDual`: right-coset duality pairing and
  canonical smooth contragredient isomorphism `Ind_U^G(σ̃) ≃ (c-Ind_U^G(σ))˜`.
* `Representation.exists_nontrivial_compactSmoothInd_ne_smoothInd`: nontrivial example separating
  `compactSmoothIndSubmodule` from `smoothIndSubmodule` on `Multiplicative ℤ`.
-/

public section

open scoped Pointwise

namespace Representation

/-! ### Transitivity and smooth contragredient duality of open compact induction -/

section ResSubgroupOf

variable {k G W : Type*} [CommRing k] [Group G] [TopologicalSpace G] [AddCommGroup W] [Module k W]

/-- Restriction of a representation of `V₀` to `V₀.subgroupOf U` along the canonical group
equivalence `Subgroup.subgroupOfEquivOfLe hVU`. -/
@[expose] def resSubgroupOf {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    (τ : Representation k V₀.toSubgroup W) :
    Representation k (V₀.toSubgroup.subgroupOf U.toSubgroup) W :=
  τ.comp (Subgroup.subgroupOfEquivOfLe (H := V₀.toSubgroup) (K := U.toSubgroup) hVU).toMonoidHom

/-- Unfolding `resSubgroupOf hVU τ` as restriction along `Subgroup.subgroupOfEquivOfLe hVU`. -/
theorem resSubgroupOf_def {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    (τ : Representation k V₀.toSubgroup W) :
    resSubgroupOf hVU τ = τ.comp (Subgroup.subgroupOfEquivOfLe
      (H := V₀.toSubgroup) (K := U.toSubgroup) hVU).toMonoidHom := rfl

/-- Pointwise action of `resSubgroupOf hVU τ` on a vector `w : W`. -/
@[simp, grind =]
theorem resSubgroupOf_apply {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    (τ : Representation k V₀.toSubgroup W)
    (v : V₀.toSubgroup.subgroupOf U.toSubgroup) (w : W) :
    resSubgroupOf hVU τ v w = τ ⟨v.1.1, v.2⟩ w := rfl

/-- For nested open subgroups `V₀ ≤ U ≤ G`, `resSubgroupOf hVU τ` is smooth whenever `τ` is
smooth. -/
theorem IsSmooth.resSubgroupOf {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth) :
    (Representation.resSubgroupOf hVU τ).IsSmooth := by
  rw [isSmooth_iff]; intro w
  obtain ⟨K, hK⟩ := isSmooth_iff.mp hτ w
  let φ := (Subgroup.subgroupOfEquivOfLe (H := V₀.toSubgroup) (K := U.toSubgroup) hVU).toMonoidHom
  exact ⟨K.comap φ ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ x.2),
    fun x hx ↦ hK (φ x) hx⟩

end ResSubgroupOf

private def dualRightCosetShift {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H) :=
  Quotient.map' (fun g ↦ g * x) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    rwa [show b * x * (a * x)⁻¹ = b * a⁻¹ by group]

private theorem dualRightCosetShift_bijective {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    Function.Bijective (dualRightCosetShift H x) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨dualRightCosetShift H x⁻¹, fun q ↦ ?_, fun q ↦ ?_⟩
  · induction q using Quotient.inductionOn with | h _ => exact Quotient.sound (by simp)
  · induction q using Quotient.inductionOn with | h _ => exact Quotient.sound (by simp)

section TransitivityAndDuality

variable {k G W : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module k W]

private theorem transForward_mem_compactSmoothIndSubmodule {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth)
    (F : compactSmoothIndSubmodule U.toSubgroup
      (compactSmoothInd (V₀.toSubgroup.subgroupOf U.toSubgroup) (resSubgroupOf hVU τ))) :
    (fun g : G ↦
      (((F : G → compactSmoothIndSubmodule _ (resSubgroupOf hVU τ)) g : U.toSubgroup → W) 1)) ∈
      compactSmoothIndSubmodule V₀.toSubgroup τ := by
  classical
  let V₀U : OpenSubgroup U.toSubgroup := V₀.comap U.toSubgroup.subtype continuous_subtype_val
  let τU : Representation k V₀U.toSubgroup W := resSubgroupOf hVU τ
  let Fg : G → compactSmoothIndSubmodule V₀U.toSubgroup τU := F.1
  have hF_left : ∀ (u : U.toSubgroup) (g : G), Fg ((u : G) * g) =
      compactSmoothInd V₀U.toSubgroup τU u (Fg g) := compactSmoothIndSubmodule_apply_mul_left F
  have hL : ∀ (v₀ : V₀.toSubgroup) (g : G),
      ((Fg ((v₀ : G) * g) : U.toSubgroup → W) 1) = τ v₀ ((Fg g : U.toSubgroup → W) 1) := by
    intro v₀ g; let u₀ : U.toSubgroup := ⟨v₀.1, hVU v₀.2⟩
    rw [show ((v₀ : G) * g) = (u₀ : G) * g from rfl, hF_left u₀ g, coe_compactSmoothInd_apply,
      one_mul]
    have hinner := compactSmoothIndSubmodule_apply_mul_left (Fg g) ⟨u₀, v₀.2⟩ 1
    rwa [mul_one] at hinner
  obtain ⟨s, hs⟩ := (mem_compactSmoothIndSubmodule_open_iff_exists_finset U
    (isSmooth_compactSmoothInd V₀U.toSubgroup τU) hF_left).mp F.2
  choose t ht using fun b : s ↦ (mem_compactSmoothIndSubmodule_open_iff_exists_finset V₀U
    (hτ.resSubgroupOf hVU) (compactSmoothIndSubmodule_apply_mul_left (Fg b.1))).mp (Fg b.1).2
  let S : Finset G := s.attach.biUnion fun b ↦ (t b).image fun u : U.toSubgroup ↦ (u : G) * b.1
  refine (mem_compactSmoothIndSubmodule_open_iff_exists_finset V₀ hτ hL).mpr ⟨S, fun g hg ↦ ?_⟩
  have hFg_ne : Fg g ≠ 0 := fun h0 ↦ hg (by change (Fg g : U.toSubgroup → W) 1 = 0; rw [h0]; rfl)
  rcases Set.mem_iUnion₂.mp (hs hFg_ne) with ⟨b, hbs, u, huU, rfl⟩
  let u' : U.toSubgroup := ⟨u, huU⟩
  have hu'_supp : u' ∈ Function.support (Fg b : U.toSubgroup → W) := by
    rwa [Function.mem_support, ← one_mul u', ← coe_compactSmoothInd_apply, ← hF_left u' b]
  rcases Set.mem_iUnion₂.mp (ht ⟨b, hbs⟩ hu'_supp) with ⟨x, hxt, v, hvV₀, hv_eq⟩
  have hu'_coe : u = (v : G) * (x : G) := by
    simpa only [Subgroup.coe_mul] using congrArg (Subtype.val : U.toSubgroup → G) hv_eq.symm
  exact Set.mem_iUnion₂.mpr ⟨(x : G) * b,
    Finset.mem_biUnion.mpr ⟨⟨b, hbs⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hxt⟩,
    (v : G), hvV₀, by dsimp only; rw [hu'_coe, mul_assoc]⟩

private theorem transBackward_inner_mem {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth)
    (f : compactSmoothIndSubmodule V₀.toSubgroup τ) (g : G) :
    (fun u : U.toSubgroup ↦ (f : G → W) ((u : G) * g)) ∈
      compactSmoothIndSubmodule (V₀.toSubgroup.subgroupOf U.toSubgroup) (resSubgroupOf hVU τ) := by
  classical
  let V₀U : OpenSubgroup U.toSubgroup := V₀.comap U.toSubgroup.subtype continuous_subtype_val
  have hL : ∀ (v₀ : V₀U.toSubgroup) (u : U.toSubgroup),
      (f : G → W) (((v₀ : U.toSubgroup) * u : U.toSubgroup) * g) =
        resSubgroupOf hVU τ v₀ ((f : G → W) ((u : G) * g)) := fun v₀ u ↦ by
    change (f : G → W) (((v₀ : G) * (u : G)) * g) = τ ⟨v₀.1.1, v₀.2⟩ ((f : G → W) ((u : G) * g))
    rw [mul_assoc]; exact compactSmoothIndSubmodule_apply_mul_left f ⟨v₀.1.1, v₀.2⟩ ((u : G) * g)
  obtain ⟨s, hs⟩ := (mem_compactSmoothIndSubmodule_open_iff_exists_finset V₀ hτ
    (compactSmoothIndSubmodule_apply_mul_left f)).mp f.2
  let phi : G → U.toSubgroup := fun h ↦ if hh : h * g⁻¹ ∈ U then ⟨h * g⁻¹, hh⟩ else 1
  refine (mem_compactSmoothIndSubmodule_open_iff_exists_finset V₀U
    (hτ.resSubgroupOf hVU) hL).mpr ⟨s.image phi, fun u hu ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hs hu) with ⟨h, hhs, v, hvV₀, hv_eq⟩
  have hveq : v * h = (u : G) * g := hv_eq
  have hhg_mem : h * g⁻¹ ∈ U := by
    rw [show h * g⁻¹ = v⁻¹ * (v * h) * g⁻¹ by group, hveq,
      show v⁻¹ * ((u : G) * g) * g⁻¹ = v⁻¹ * (u : G) by group]
    exact U.mul_mem (U.inv_mem (hVU hvV₀)) u.2
  refine Set.mem_iUnion₂.mpr ⟨phi h, Finset.mem_image_of_mem phi hhs,
    ⟨v, hVU hvV₀⟩, hvV₀, Subtype.ext ?_⟩
  rw [show phi h = ⟨h * g⁻¹, hhg_mem⟩ from dite_eq_left hhg_mem]
  change v * (h * g⁻¹) = (u : G); rw [← mul_assoc, hveq, mul_inv_cancel_right]

private theorem transBackward_mem {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth)
    (f : compactSmoothIndSubmodule V₀.toSubgroup τ) :
    (fun g : G ↦ (⟨fun u : U.toSubgroup ↦ (f : G → W) ((u : G) * g),
      transBackward_inner_mem hVU hτ f g⟩ :
        compactSmoothIndSubmodule (V₀.toSubgroup.subgroupOf U.toSubgroup) (resSubgroupOf hVU τ))) ∈
      compactSmoothIndSubmodule U.toSubgroup
        (compactSmoothInd (V₀.toSubgroup.subgroupOf U.toSubgroup) (resSubgroupOf hVU τ)) := by
  let V₀U : OpenSubgroup U.toSubgroup := V₀.comap U.toSubgroup.subtype continuous_subtype_val
  let τU : Representation k V₀U.toSubgroup W := resSubgroupOf hVU τ
  have hL : ∀ (u₀ : U.toSubgroup) (g : G),
      (⟨fun u : U.toSubgroup ↦ (f : G → W) ((u : G) * ((u₀ : G) * g)),
        transBackward_inner_mem hVU hτ f ((u₀ : G) * g)⟩ :
          compactSmoothIndSubmodule V₀U.toSubgroup τU) =
      compactSmoothInd V₀U.toSubgroup τU u₀
        ⟨fun u : U.toSubgroup ↦ (f : G → W) ((u : G) * g),
          transBackward_inner_mem hVU hτ f g⟩ := fun u₀ g ↦
    Subtype.ext (funext fun u ↦ congrArg (f : G → W) (mul_assoc (u : G) (u₀ : G) g).symm)
  obtain ⟨s, hs⟩ := (mem_compactSmoothIndSubmodule_open_iff_exists_finset V₀ hτ
    (compactSmoothIndSubmodule_apply_mul_left f)).mp f.2
  refine (mem_compactSmoothIndSubmodule_open_iff_exists_finset U
    (isSmooth_compactSmoothInd V₀U.toSubgroup τU) hL).mpr ⟨s, fun g hg ↦ ?_⟩
  have hex_u : ∃ u : U.toSubgroup, (f : G → W) ((u : G) * g) ≠ 0 := by
    by_contra! hall; exact hg (Subtype.ext (funext hall))
  obtain ⟨u, hu_ne⟩ := hex_u
  rcases Set.mem_iUnion₂.mp (hs hu_ne) with ⟨b, hbs, v, hvV₀, hv_eq⟩
  have hvb : v * b = (u : G) * g := hv_eq
  exact Set.mem_iUnion₂.mpr ⟨b, hbs, (u : G)⁻¹ * v, U.mul_mem (U.inv_mem u.2) (hVU hvV₀),
    by dsimp only; rw [mul_assoc, hvb, inv_mul_cancel_left]⟩

/-- Transitivity of compact smooth induction along nested open subgroups `V₀ ≤ U ≤ G`: for any
smooth representation `τ` of `V₀`, evaluation at `1 ∈ U` in the inner variable defines a
`G`-equivariant `k`-linear isomorphism
`c-Ind_U^G (c-Ind_{V₀}^U (τ)) ≃ c-Ind_{V₀}^G (τ)` with inverse `f ↦ (g ↦ (u ↦ f (u * g)))`. -/
noncomputable def compactSmoothIndTransEquiv {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth) :
    (compactSmoothInd U.toSubgroup
      (compactSmoothInd (V₀.toSubgroup.subgroupOf U.toSubgroup) (resSubgroupOf hVU τ))).Equiv
      (compactSmoothInd V₀.toSubgroup τ) where
  toLinearEquiv :=
    { toFun F := ⟨fun g ↦
        (((F : G → compactSmoothIndSubmodule _ (resSubgroupOf hVU τ)) g : U.toSubgroup → W) 1),
        transForward_mem_compactSmoothIndSubmodule hVU hτ F⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl
      invFun f := ⟨fun g ↦ ⟨fun u ↦ (f : G → W) ((u : G) * g),
        transBackward_inner_mem hVU hτ f g⟩, transBackward_mem hVU hτ f⟩
      left_inv F := Subtype.ext (funext fun g ↦ Subtype.ext (funext fun u ↦ by
        change (((F : G → compactSmoothIndSubmodule _ (resSubgroupOf hVU τ)) ((u : G) * g) :
            U.toSubgroup → W) 1) =
          (((F : G → compactSmoothIndSubmodule _ (resSubgroupOf hVU τ)) g : U.toSubgroup → W) u)
        rw [compactSmoothIndSubmodule_apply_mul_left F u g, coe_compactSmoothInd_apply, one_mul]))
      right_inv f := Subtype.ext (funext fun g ↦ congrArg (f : G → W) (one_mul g)) }
  isIntertwining' _ := by ext _ _; rfl

/-- Function-level unfolding of `compactSmoothIndTransEquiv hVU hτ F`. -/
theorem compactSmoothIndTransEquiv_def {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth)
    (F : compactSmoothIndSubmodule U.toSubgroup
      (compactSmoothInd (V₀.toSubgroup.subgroupOf U.toSubgroup) (resSubgroupOf hVU τ))) :
    (compactSmoothIndTransEquiv hVU hτ F : G → W) =
      fun g ↦ (((F : G → compactSmoothIndSubmodule _ (resSubgroupOf hVU τ)) g :
        U.toSubgroup → W) 1) := by rfl

/-- Pointwise evaluation of `compactSmoothIndTransEquiv hVU hτ F` at `g : G`. -/
@[simp, grind =]
theorem coe_compactSmoothIndTransEquiv_apply {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth)
    (F : compactSmoothIndSubmodule U.toSubgroup
      (compactSmoothInd (V₀.toSubgroup.subgroupOf U.toSubgroup) (resSubgroupOf hVU τ))) (g : G) :
    (compactSmoothIndTransEquiv hVU hτ F : G → W) g =
      (((F : G → compactSmoothIndSubmodule _ (resSubgroupOf hVU τ)) g :
        U.toSubgroup → W) 1) := by rfl

/-- Pointwise evaluation of the inverse transitivity equivalence
`(compactSmoothIndTransEquiv hVU hτ).symm f` at `g : G` and `u : U.toSubgroup`. -/
@[simp, grind =]
theorem coe_compactSmoothIndTransEquiv_symm_apply {U V₀ : OpenSubgroup G} (hVU : V₀ ≤ U)
    {τ : Representation k V₀.toSubgroup W} (hτ : τ.IsSmooth)
    (f : compactSmoothIndSubmodule V₀.toSubgroup τ) (g : G) (u : U.toSubgroup) :
    (((compactSmoothIndTransEquiv hVU hτ).symm f :
      G → compactSmoothIndSubmodule _ (resSubgroupOf hVU τ)) g : U.toSubgroup → W) u =
      (f : G → W) ((u : G) * g) := by rfl

/-- Right-coset invariance of the pairing integrand `g ↦ F(g)(f(g))` for
`F ∈ Ind_U^G(σ̃)` and `f ∈ c-Ind_U^G(σ)`. -/
theorem smoothIndDualPairing_coset_congr (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W)
    (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) {a b : G}
    (hab : QuotientGroup.rightRel U.toSubgroup a b) :
    (((F : G → σ.dual.smoothSubmodule) a : Module.Dual k W) ((f : G → W) a)) =
      (((F : G → σ.dual.smoothSubmodule) b : Module.Dual k W) ((f : G → W) b)) := by
  let u : U.toSubgroup := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩
  rw [show b = (u : G) * a from (inv_mul_cancel_right b a).symm,
    smoothIndSubmodule_apply_mul_left F u a, compactSmoothIndSubmodule_apply_mul_left f u a,
    smoothDual_apply_apply, inv_self_apply]

private def dualPairingSummand (U : OpenSubgroup G) (σ : Representation k U.toSubgroup W)
    (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (f : compactSmoothIndSubmodule U.toSubgroup σ)
    (q : Quotient (QuotientGroup.rightRel U.toSubgroup)) : k :=
  Quotient.liftOn q
    (fun g ↦ (((F : G → σ.dual.smoothSubmodule) g : Module.Dual k W) ((f : G → W) g)))
    fun _ _ hab ↦ smoothIndDualPairing_coset_congr U σ F f hab

private theorem dualPairingSummand_mk (U : OpenSubgroup G) (σ : Representation k U.toSubgroup W)
    (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) (g : G) :
    dualPairingSummand U σ F f (Quotient.mk (QuotientGroup.rightRel U.toSubgroup) g) =
      (((F : G → σ.dual.smoothSubmodule) g : Module.Dual k W) ((f : G → W) g)) := rfl

private theorem hasFiniteSupport_dualPairingSummand (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    Function.HasFiniteSupport (dualPairingSummand U σ F f) := by
  refine (finite_image_rightCoset_support U f).subset fun q hq ↦ ?_
  induction q using Quotient.inductionOn with | h g => ?_
  exact ⟨g, fun hfg ↦ hq (by rw [dualPairingSummand_mk, hfg, map_zero]), rfl⟩

/-- The `k`-linear functional `Λ_F : c-Ind_U^G(σ) →ₗ[k] k` associated to
`F ∈ Ind_U^G(σ̃)` by summing `F(g)(f(g))` over right cosets `U g ∈ U \ G`. -/
noncomputable def smoothIndDualPairingLinear (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) (F : smoothIndSubmodule U.toSubgroup σ.smoothDual) :
    Module.Dual k (compactSmoothIndSubmodule U.toSubgroup σ) where
  toFun f := ∑ᶠ q, dualPairingSummand U σ F f q
  map_add' f₁ f₂ := by
    have hadd : ∀ q, dualPairingSummand U σ F (f₁ + f₂) q =
        dualPairingSummand U σ F f₁ q + dualPairingSummand U σ F f₂ q := fun q ↦ by
      induction q using Quotient.inductionOn with | h g => ?_
      exact map_add ((F : G → σ.dual.smoothSubmodule) g : Module.Dual k W)
        ((f₁ : G → W) g) ((f₂ : G → W) g)
    simp_rw [hadd]
    exact finsum_add_distrib (hasFiniteSupport_dualPairingSummand U σ F f₁)
      (hasFiniteSupport_dualPairingSummand U σ F f₂)
  map_smul' c f := by
    have hsmul : ∀ q, dualPairingSummand U σ F (c • f) q =
        c * dualPairingSummand U σ F f q := fun q ↦ by
      induction q using Quotient.inductionOn with | h g => ?_
      exact map_smul ((F : G → σ.dual.smoothSubmodule) g : Module.Dual k W) c ((f : G → W) g)
    simp only [RingHom.id_apply, smul_eq_mul]; simp_rw [hsmul]
    exact (mul_finsum' (dualPairingSummand U σ F f) c
      (hasFiniteSupport_dualPairingSummand U σ F f)).symm

/-- Explicit right-coset `finsum` formula for `smoothIndDualPairingLinear U σ F f`. -/
theorem smoothIndDualPairingLinear_def (U : OpenSubgroup G) (σ : Representation k U.toSubgroup W)
    (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (f : compactSmoothIndSubmodule U.toSubgroup σ)
    (hcongr : ∀ a b : G, QuotientGroup.rightRel U.toSubgroup a b →
      (((F : G → σ.dual.smoothSubmodule) a : Module.Dual k W) ((f : G → W) a)) =
        (((F : G → σ.dual.smoothSubmodule) b : Module.Dual k W) ((f : G → W) b)) :=
      fun _ _ hab ↦ smoothIndDualPairing_coset_congr U σ F f hab) :
    smoothIndDualPairingLinear U σ F f =
      ∑ᶠ q : Quotient (QuotientGroup.rightRel U.toSubgroup),
        Quotient.liftOn q
          (fun g ↦ (((F : G → σ.dual.smoothSubmodule) g : Module.Dual k W) ((f : G → W) g)))
          hcongr := by
  change (∑ᶠ q, dualPairingSummand U σ F f q) = _
  refine finsum_congr fun q ↦ ?_; induction q using Quotient.inductionOn with | h _ => rfl

private theorem smoothIndDualPairingLinear_translate (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (x : G) (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    smoothIndDualPairingLinear U σ F (compactSmoothInd U.toSubgroup σ x⁻¹ f) =
      smoothIndDualPairingLinear U σ (smoothInd U.toSubgroup σ.smoothDual x F) f := by
  change (∑ᶠ q, dualPairingSummand U σ F (compactSmoothInd U.toSubgroup σ x⁻¹ f) q) =
    ∑ᶠ q, dualPairingSummand U σ (smoothInd U.toSubgroup σ.smoothDual x F) f q
  refine finsum_eq_of_bijective (dualRightCosetShift U.toSubgroup x⁻¹)
    (dualRightCosetShift_bijective U.toSubgroup x⁻¹) fun q ↦ ?_
  induction q using Quotient.inductionOn with | h g => ?_
  change (((F : G → σ.dual.smoothSubmodule) g : Module.Dual k W) ((f : G → W) (g * x⁻¹))) =
    (((F : G → σ.dual.smoothSubmodule) (g * x⁻¹ * x) : Module.Dual k W) ((f : G → W) (g * x⁻¹)))
  rw [inv_mul_cancel_right]

private theorem smoothIndDualPairingLinear_mem_smoothSubmodule (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) (F : smoothIndSubmodule U.toSubgroup σ.smoothDual) :
    smoothIndDualPairingLinear U σ F ∈
      (compactSmoothInd U.toSubgroup σ).dual.smoothSubmodule := by
  obtain ⟨_, U_F, hR⟩ := mem_smoothIndSubmodule_iff.mp F.2
  refine ⟨U_F, fun x hx ↦ LinearMap.ext fun f ↦ ?_⟩
  change smoothIndDualPairingLinear U σ F (compactSmoothInd U.toSubgroup σ x⁻¹ f) = _
  rw [smoothIndDualPairingLinear_translate,
    show smoothInd U.toSubgroup σ.smoothDual x F = F from Subtype.ext (funext (hR x hx))]

/-- The canonical `G`-equivariant map `Ind_U^G(σ̃) → (c-Ind_U^G(σ))˜` sending `F` to the smooth
functional `f ↦ ∑_{U g ∈ U \ G} F(g)(f(g))`. -/
noncomputable def smoothIndDualToCompactSmoothIndDual (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) :
    IntertwiningMap (smoothInd U.toSubgroup σ.smoothDual)
      (compactSmoothInd U.toSubgroup σ).smoothDual where
  toLinearMap :=
    { toFun F := ⟨smoothIndDualPairingLinear U σ F,
        smoothIndDualPairingLinear_mem_smoothSubmodule U σ F⟩
      map_add' F₁ F₂ := Subtype.ext (LinearMap.ext fun f ↦ by
        change (∑ᶠ q, dualPairingSummand U σ (F₁ + F₂) f q) = _
        have hadd : ∀ q, dualPairingSummand U σ (F₁ + F₂) f q =
            dualPairingSummand U σ F₁ f q + dualPairingSummand U σ F₂ f q := fun q ↦ by
          induction q using Quotient.inductionOn with | h _ => rfl
        simp_rw [hadd]
        exact finsum_add_distrib (hasFiniteSupport_dualPairingSummand U σ F₁ f)
          (hasFiniteSupport_dualPairingSummand U σ F₂ f))
      map_smul' c F := Subtype.ext (LinearMap.ext fun f ↦ by
        change (∑ᶠ q, dualPairingSummand U σ (c • F) f q) = _
        have hsmul : ∀ q, dualPairingSummand U σ (c • F) f q =
            c * dualPairingSummand U σ F f q := fun q ↦ by
          induction q using Quotient.inductionOn with | h _ => rfl
        simp_rw [hsmul]
        exact (mul_finsum' (dualPairingSummand U σ F f) c
          (hasFiniteSupport_dualPairingSummand U σ F f)).symm) }
  isIntertwining' x := by ext F f; exact (smoothIndDualPairingLinear_translate U σ F x f).symm

/-- Underlying linear functional of `smoothIndDualToCompactSmoothIndDual U σ F`. -/
theorem smoothIndDualToCompactSmoothIndDual_def (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) (F : smoothIndSubmodule U.toSubgroup σ.smoothDual) :
    (smoothIndDualToCompactSmoothIndDual U σ F :
      Module.Dual k (compactSmoothIndSubmodule U.toSubgroup σ)) =
      smoothIndDualPairingLinear U σ F := by rfl

/-- Pointwise evaluation of `smoothIndDualToCompactSmoothIndDual U σ F` on `f`. -/
@[simp, grind =]
theorem coe_smoothIndDualToCompactSmoothIndDual_apply (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    (smoothIndDualToCompactSmoothIndDual U σ F :
      Module.Dual k (compactSmoothIndSubmodule U.toSubgroup σ)) f =
      smoothIndDualPairingLinear U σ F f := by rfl

/-- Pairing `F` against the right translate `g⁻¹ • compactSmoothIndSingle U hσ w` recovers
`F g w`. -/
@[simp]
theorem smoothIndDualPairingLinear_apply_translate_single (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    (F : smoothIndSubmodule U.toSubgroup σ.smoothDual) (g : G) (w : W) :
    smoothIndDualPairingLinear U σ F
      (compactSmoothInd U.toSubgroup σ g⁻¹ (compactSmoothIndSingle U hσ w)) =
      (((F : G → σ.dual.smoothSubmodule) g : Module.Dual k W) w) := by
  change (∑ᶠ q, dualPairingSummand U σ F
    (compactSmoothInd U.toSubgroup σ g⁻¹ (compactSmoothIndSingle U hσ w)) q) = _
  rw [finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel U.toSubgroup) g)]
  · rw [dualPairingSummand_mk, coe_compactSmoothInd_apply, mul_inv_cancel,
      coe_compactSmoothIndSingle_apply_one]
  · intro q hqq_g; induction q using Quotient.inductionOn with | h y => ?_
    have hy : y * g⁻¹ ∉ U := fun hm ↦
      hqq_g (Quotient.sound (QuotientGroup.rightRel_apply.mpr hm)).symm
    rw [dualPairingSummand_mk, coe_compactSmoothInd_apply,
      coe_compactSmoothIndSingle_apply_of_notMem U hσ w hy, map_zero]

private noncomputable def dualInverseInnerLinear (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    (Λ : (compactSmoothInd U.toSubgroup σ).dual.smoothSubmodule) (g : G) : Module.Dual k W :=
  (Λ : Module.Dual k (compactSmoothIndSubmodule U.toSubgroup σ)).comp
    ((compactSmoothInd U.toSubgroup σ g⁻¹).comp (compactSmoothIndSingle U hσ).toLinearMap)

private theorem translate_single_mul_left (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (u : U.toSubgroup) (g : G) (w : W) :
    compactSmoothInd U.toSubgroup σ ((u : G) * g)⁻¹ (compactSmoothIndSingle U hσ w) =
      compactSmoothInd U.toSubgroup σ g⁻¹ (compactSmoothIndSingle U hσ (σ u⁻¹ w)) := by
  apply Subtype.ext; funext h
  change (compactSmoothIndSingle U hσ w : G → W) (h * ((u : G) * g)⁻¹) =
    (compactSmoothIndSingle U hσ (σ u⁻¹ w) : G → W) (h * g⁻¹)
  rw [show h * ((u : G) * g)⁻¹ = (h * g⁻¹) * (u⁻¹ : U.toSubgroup) by
    change h * ((u : G) * g)⁻¹ = (h * g⁻¹) * (u : G)⁻¹; group]
  exact (congrFun (congrArg (fun φ : compactSmoothIndSubmodule U.toSubgroup σ ↦ (φ : G → W))
    (IntertwiningMap.isIntertwining _ _ (compactSmoothIndSingle U hσ) u⁻¹ w)) (h * g⁻¹)).symm

private theorem dualInverseInnerLinear_mem_smoothSubmodule (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    (Λ : (compactSmoothInd U.toSubgroup σ).dual.smoothSubmodule) (g : G) :
    dualInverseInnerLinear U hσ Λ g ∈ σ.dual.smoothSubmodule := by
  obtain ⟨U_Λ, hU_Λ⟩ := Λ.2
  let K_G : OpenSubgroup G := U_Λ.comap (MulAut.conj g⁻¹) (IsTopologicalGroup.continuous_conj g⁻¹)
  refine ⟨K_G.comap U.toSubgroup.subtype continuous_subtype_val,
    fun u hu ↦ LinearMap.ext fun w ↦ ?_⟩
  let z : G := g⁻¹ * (u : G) * g
  have hz : z ∈ U_Λ := by
    change (MulAut.conj g⁻¹) (u : G) ∈ U_Λ at hu; rwa [MulAut.conj_apply, inv_inv] at hu
  change (Λ : Module.Dual k _)
      (compactSmoothInd U.toSubgroup σ g⁻¹ (compactSmoothIndSingle U hσ (σ u⁻¹ w))) =
    (Λ : Module.Dual k _) (compactSmoothInd U.toSubgroup σ g⁻¹ (compactSmoothIndSingle U hσ w))
  rw [← translate_single_mul_left U hσ u g w,
    show ((u : G) * g)⁻¹ = z⁻¹ * g⁻¹ by dsimp only [z]; group, map_mul, mul_apply_eq_comp]
  exact LinearMap.congr_fun (hU_Λ z hz) _

private theorem dualInverseFun_mem_smoothIndSubmodule (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    (Λ : (compactSmoothInd U.toSubgroup σ).dual.smoothSubmodule) :
    (fun g : G ↦ (⟨dualInverseInnerLinear U hσ Λ g,
      dualInverseInnerLinear_mem_smoothSubmodule U hσ Λ g⟩ : σ.dual.smoothSubmodule)) ∈
      smoothIndSubmodule U.toSubgroup σ.smoothDual := by
  obtain ⟨U_Λ, hU_Λ⟩ := Λ.2
  refine ⟨fun u g ↦ Subtype.ext (LinearMap.ext fun w ↦ ?_),
    U_Λ, fun z hz g ↦ Subtype.ext (LinearMap.ext fun w ↦ ?_)⟩
  · exact congrArg (Λ : Module.Dual k _) (translate_single_mul_left U hσ u g w)
  · change (Λ : Module.Dual k _)
        (compactSmoothInd U.toSubgroup σ (g * z)⁻¹ (compactSmoothIndSingle U hσ w)) = _
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp]; exact LinearMap.congr_fun (hU_Λ z hz) _

/-- Smooth contragredient duality for open compact induction: for an open subgroup `U ≤ G` and a
smooth `U`-representation `σ`, right-coset pairing defines a canonical `G`-equivariant `k`-linear
isomorphism `Ind_U^G(σ̃) ≃ (c-Ind_U^G(σ))˜`, with inverse sending `Λ` to
`g ↦ (w ↦ Λ (g⁻¹ • ι_σ w))`. -/
noncomputable def smoothIndDualEquivCompactSmoothIndDual (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) :
    (smoothInd U.toSubgroup σ.smoothDual).Equiv (compactSmoothInd U.toSubgroup σ).smoothDual where
  toLinearEquiv :=
    { toLinearMap := (smoothIndDualToCompactSmoothIndDual U σ).toLinearMap
      invFun Λ := ⟨fun g ↦ ⟨dualInverseInnerLinear U hσ Λ g,
        dualInverseInnerLinear_mem_smoothSubmodule U hσ Λ g⟩,
        dualInverseFun_mem_smoothIndSubmodule U hσ Λ⟩
      left_inv F := Subtype.ext (funext fun g ↦ Subtype.ext (LinearMap.ext fun w ↦
        smoothIndDualPairingLinear_apply_translate_single U hσ F g w))
      right_inv Λ := Subtype.ext (LinearMap.ext fun f ↦ by
        let F_Λ : smoothIndSubmodule U.toSubgroup σ.smoothDual :=
          ⟨fun g ↦ ⟨dualInverseInnerLinear U hσ Λ g,
            dualInverseInnerLinear_mem_smoothSubmodule U hσ Λ g⟩,
            dualInverseFun_mem_smoothIndSubmodule U hσ Λ⟩
        change smoothIndDualPairingLinear U σ F_Λ f = (Λ : Module.Dual k _) f
        have hs : ∀ q, Quotient.mk (QuotientGroup.rightRel U.toSubgroup) (Quotient.out q) = q :=
          Quotient.out_eq
        conv_rhs => rw [compactSmoothInd_eq_finsum_section U hσ hs f]
        have hfin : Function.HasFiniteSupport fun q ↦
            compactSmoothInd U.toSubgroup σ (Quotient.out q)⁻¹
              (compactSmoothIndSingle U hσ ((f : G → W) (Quotient.out q))) :=
          (finite_support_section_compactSmoothInd U hs f).subset fun q hq hzero ↦ hq (by
            change compactSmoothInd U.toSubgroup σ (Quotient.out q)⁻¹
              (compactSmoothIndSingle U hσ ((f : G → W) (Quotient.out q))) = 0
            rw [hzero, map_zero, map_zero])
        have hmap := (Λ : Module.Dual k _).toAddMonoidHom.map_finsum hfin
        rw [show (Λ : Module.Dual k _)
              (∑ᶠ q, compactSmoothInd U.toSubgroup σ (Quotient.out q)⁻¹
                (compactSmoothIndSingle U hσ ((f : G → W) (Quotient.out q)))) =
            ∑ᶠ q, (Λ : Module.Dual k _)
              (compactSmoothInd U.toSubgroup σ (Quotient.out q)⁻¹
                (compactSmoothIndSingle U hσ ((f : G → W) (Quotient.out q)))) from hmap]
        change (∑ᶠ q, dualPairingSummand U σ F_Λ f q) = _
        refine finsum_congr fun q ↦ ?_
        conv_lhs => rw [← hs q]
        rfl) }
  isIntertwining' x := (smoothIndDualToCompactSmoothIndDual U σ).isIntertwining' x

/-- Underlying intertwining map of `smoothIndDualEquivCompactSmoothIndDual U hσ`. -/
theorem smoothIndDualEquivCompactSmoothIndDual_def (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) :
    (smoothIndDualEquivCompactSmoothIndDual U hσ).toIntertwiningMap =
      smoothIndDualToCompactSmoothIndDual U σ := by ext _ _; rfl

/-- Pointwise evaluation of `smoothIndDualEquivCompactSmoothIndDual U hσ F` on `f`. -/
@[simp, grind =]
theorem coe_smoothIndDualEquivCompactSmoothIndDual_apply (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    (F : smoothIndSubmodule U.toSubgroup σ.smoothDual)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    (smoothIndDualEquivCompactSmoothIndDual U hσ F :
      Module.Dual k (compactSmoothIndSubmodule U.toSubgroup σ)) f =
      smoothIndDualPairingLinear U σ F f := by rfl

/-- Pointwise evaluation of `(smoothIndDualEquivCompactSmoothIndDual U hσ).symm Λ` at `g : G`
and `w : W`. -/
@[simp, grind =]
theorem coe_smoothIndDualEquivCompactSmoothIndDual_symm_apply (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    (Λ : (compactSmoothInd U.toSubgroup σ).dual.smoothSubmodule) (g : G) (w : W) :
    (((smoothIndDualEquivCompactSmoothIndDual U hσ).symm Λ :
      G → σ.dual.smoothSubmodule) g : Module.Dual k W) w =
      (Λ : Module.Dual k (compactSmoothIndSubmodule U.toSubgroup σ))
        (compactSmoothInd U.toSubgroup σ g⁻¹ (compactSmoothIndSingle U hσ w)) := by rfl

end TransitivityAndDuality

/-! ### Strict inclusion of compact smooth induction in smooth induction -/

section StrictInclusionExample

/-- On the infinite discrete group `Multiplicative ℤ` over `ℚ` with the trivial subgroup `⊥`, both
`compactSmoothIndSubmodule` and `smoothIndSubmodule` are nontrivial `ℚ`-modules, and
`compactSmoothIndSubmodule ⊥ σ` is strictly contained in `smoothIndSubmodule ⊥ σ` (the constant
function `1` is smooth-induced but not compactly supported). -/
theorem exists_nontrivial_compactSmoothInd_ne_smoothInd :
    Nontrivial (compactSmoothIndSubmodule (⊥ : Subgroup (Multiplicative ℤ))
      (trivial ℚ (⊥ : Subgroup (Multiplicative ℤ)) ℚ)) ∧
    compactSmoothIndSubmodule (⊥ : Subgroup (Multiplicative ℤ))
      (trivial ℚ (⊥ : Subgroup (Multiplicative ℤ)) ℚ) <
      smoothIndSubmodule (⊥ : Subgroup (Multiplicative ℤ))
        (trivial ℚ (⊥ : Subgroup (Multiplicative ℤ)) ℚ) := by
  let G := Multiplicative ℤ
  let U : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  let σ : Representation ℚ U.toSubgroup ℚ := trivial ℚ U.toSubgroup ℚ
  have hσ : σ.IsSmooth := isSmooth_trivial
  refine ⟨⟨0, compactSmoothIndSingle U hσ 1, fun h0 ↦ ?_⟩,
    lt_of_le_of_ne (compactSmoothIndSubmodule_le_smoothIndSubmodule U.toSubgroup σ) fun heq ↦ ?_⟩
  · have hval :=
      congrFun (congrArg (fun φ : compactSmoothIndSubmodule U.toSubgroup σ ↦ (φ : G → ℚ)) h0.symm) 1
    rw [coe_compactSmoothIndSingle_apply_one] at hval; exact one_ne_zero hval
  · let f_const : G → ℚ := fun _ ↦ 1
    have hf_sm : f_const ∈ smoothIndSubmodule U.toSubgroup σ :=
      ⟨fun _ _ ↦ rfl, U, fun _ _ _ ↦ rfl⟩
    obtain ⟨_, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp (heq.symm ▸ hf_sm)
    have hbot : (U.toSubgroup : Set G) * C = C := Set.ext fun x ↦ by
      simp only [Set.mem_mul, OpenSubgroup.coe_toSubgroup, SetLike.mem_coe]
      exact ⟨fun ⟨u, hu, c, hc, huc⟩ ↦ by rwa [← huc, Subgroup.mem_bot.mp hu, one_mul],
        fun hx ↦ ⟨1, Subgroup.one_mem _, x, hx, one_mul x⟩⟩
    have huniv : Function.support f_const = Set.univ := Set.eq_univ_of_forall fun _ ↦ one_ne_zero
    rw [hbot, huniv] at hsupp
    rw [Set.eq_univ_of_univ_subset hsupp] at hC
    exact Set.infinite_univ.not_finite hC.finite_of_discrete

end StrictInclusionExample

end Representation
