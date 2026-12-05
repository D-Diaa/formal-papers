module

public import PaperLib.RingTheory.OreLocalization.GabrielOverring
public import PaperLib.RingTheory.OreLocalization.IntermediateOverring.BaseChange
public import PaperLib.RingTheory.OreLocalization.IntermediateOverring.HNP

/-!
# Goodearl's Localization Theorem for Hereditary Noetherian Prime Domains

This module completes Goodearl's localization theorem for two-sided Noetherian, right hereditary
Ore domains $R$ inside `GoldieQuotient R`: surviving simple module classes `subringSimpleClasses`
with mutually inverse recovery `subringSimpleClasses_gabrielOverring` ($\mathcal{C}(R_X) = X$) and
`gabrielOverring_subringSimpleClasses` ($R_{\mathcal{C}(T)} = T$), the order-reversing bijection
`gabrielOverringOrderIso` (`gabrielOverringOrderIsoInt` on $\mathbb{Z}$), scalar-extension
simplicity `isSimpleModule_rightModuleTensorProduct_iff`, and simple right $R_X$-module
classification (`exists_mem_simpleRightModuleClass_tensorEquiv_of_isSimpleModule`,
`gabrielOverringSimpleClassEquiv`).

## Main declarations

- `subringSimpleClasses`, `subringSimpleClasses_gabrielOverring`,
  `gabrielOverring_subringSimpleClasses`, `gabrielOverringOrderIso`, `gabrielOverringOrderIsoInt`
- `isSimpleModule_rightModuleTensorProduct_iff`, `not_isSimpleModule_gabrielOverring_of_nonempty`,
  `exists_mem_simpleRightModuleClass_tensorEquiv_of_isSimpleModule`,
  `gabrielOverringSimpleClassEquiv`
-/

@[expose] public section

open scoped nonZeroDivisors

section SubringSimpleClasses
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]

/-- Surviving simple right $R$-module classes $\mathcal{C}(T)$ for a subring $T \le Q(R)$. -/
def subringSimpleClasses (T : Subring (GoldieQuotient R)) : Set (SimpleRightModuleClass R) :=
  {c | ∀ t ∈ T, c ∉ simpleSubquotientClasses R (R ⧸ conductorRightIdeal R t)}

/-- Definitional unfolding of `subringSimpleClasses`. -/
theorem subringSimpleClasses_def (T : Subring (GoldieQuotient R)) : subringSimpleClasses T =
    {c | ∀ t ∈ T, c ∉ simpleSubquotientClasses R (R ⧸ conductorRightIdeal R t)} := rfl

/-- Membership criterion for `subringSimpleClasses T`. -/
@[grind =] theorem mem_subringSimpleClasses_iff {T : Subring (GoldieQuotient R)}
    {c : SimpleRightModuleClass R} : c ∈ subringSimpleClasses T ↔
      ∀ t ∈ T, c ∉ simpleSubquotientClasses R (R ⧸ conductorRightIdeal R t) := Iff.rfl

/-- Inclusion of subrings of `GoldieQuotient R` reverses inclusion of `subringSimpleClasses`. -/
theorem subringSimpleClasses_anti {T₁ T₂ : Subring (GoldieQuotient R)} (h : T₁ ≤ T₂) :
    subringSimpleClasses T₂ ⊆ subringSimpleClasses T₁ := fun _ hc t ht ↦ hc t (h ht)
end SubringSimpleClasses

section GabrielOverringCorrespondence
variable {R : Type*} [Ring R] [IsDomain R] [OreLocalization.OreSet R⁰]

/-- Over a right Noetherian Ore domain $R$, $T \le R_{\mathcal{C}(T)}$ for every $T \le Q(R)$. -/
theorem le_gabrielOverring_subringSimpleClasses [IsNoetherian Rᵐᵒᵖ R]
    (T : Subring (GoldieQuotient R)) : T ≤ gabrielOverring R (subringSimpleClasses T) :=
  fun t ht ↦ mem_gabrielOverring_iff.mpr <| mem_gabrielFilter_iff.mpr
    ⟨conductorRightIdeal_ne_bot t, Set.disjoint_left.mpr fun _ hc hcT ↦ hcT t ht hc⟩

/-- $\mathcal{C}(R_X) = X$ over a non-simple right hereditary, right Noetherian Ore domain $R$. -/
theorem subringSimpleClasses_gabrielOverring [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : Set (SimpleRightModuleClass R)) : subringSimpleClasses (gabrielOverring R X) = X := by
  refine Set.Subset.antisymm (fun c hc ↦ ?_) (fun c hcX t ht hmem ↦ ?_)
  · by_contra hcX; obtain ⟨m, rfl⟩ := Quotient.exists_rep c
    have hm_ne_bot := maximalRightIdeal_ne_bot_of_not_isSimpleModule hns m
    obtain ⟨q, _, hq_cond⟩ := exists_notMem_ring_conductorRightIdeal_eq hHer m hm_ne_bot
    have hq_mem : q ∈ gabrielOverring R X := by
      rwa [mem_gabrielOverring_iff, hq_cond, maximalRightIdeal_mem_gabrielFilter_iff m hm_ne_bot]
    exact hc q hq_mem (hq_cond.symm ▸ mk_mem_simpleSubquotientClasses_quotient m)
  · rw [mem_gabrielOverring_iff, mem_gabrielFilter_iff] at ht
    exact Set.disjoint_left.mp ht.2 hmem hcX

/-- If $T$ contains $\iota(R)$ and $[R / \mathfrak{m}] \in \mathcal{C}_R(R / I_R(t))$ for $t \in T$,
some $t' \in T$ has $I_R(t') = \mathfrak{m}$. -/
theorem exists_mem_subring_conductorRightIdeal_eq_of_mem_simpleSubquotientClasses
    [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R) {T : Subring (GoldieQuotient R)}
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {t : GoldieQuotient R} (ht : t ∈ T) (m : MaximalRightIdeal R)
    (hmem : SimpleRightModuleClass.mk m ∈
      simpleSubquotientClasses R (R ⧸ conductorRightIdeal R t)) :
    ∃ t' ∈ T, conductorRightIdeal R t' = m.1 := by
  rcases mem_simpleSubquotientClasses_iff.mp hmem with ⟨A₁, B₁, m', _, hm_eq, ⟨e₀⟩⟩
  obtain ⟨e₁⟩ := (SimpleRightModuleClass.mk_eq_mk_iff m' m).mp hm_eq
  let e : subquotient A₁ B₁ ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1) := e₀.trans e₁
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Submodule.Quotient.mk 1))
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective (conductorRightIdeal R t) y.1
  let A : Submodule Rᵐᵒᵖ R := A₁.comap (conductorRightIdeal R t).mkQ
  have hIA : conductorRightIdeal R t ≤ A := fun r hr ↦ by
    simp [A, (Submodule.Quotient.mk_eq_zero _).mpr hr]
  have hbm_iff (r : R) : b * r ∈ A ↔ r ∈ m.1 := by
    have hsmul : Submodule.Quotient.mk (MulOpposite.op r • y) = e.symm (Submodule.Quotient.mk r) :=
      (Submodule.Quotient.mk_smul _ _ _).trans <| hy ▸ (e.symm.map_smul _ _).symm.trans <|
        congr_arg e.symm <| (Submodule.Quotient.mk_smul _ _ _).symm.trans (congr_arg _ (one_mul r))
    rw [← Submodule.Quotient.mk_eq_zero m.1, ← e.symm.map_eq_zero_iff, ← hsmul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp [Submodule.mem_comap, ← hb, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop]
  have h1_notMem : (1 : R) ∉ m.1 := fun h1 ↦
    (isSimpleModule_iff_isCoatom.mp m.2).1 <| Submodule.eq_top_iff'.mpr fun r ↦ by
      simpa using m.1.smul_mem (MulOpposite.op r) h1
  have hb_notMem : b ∉ A := fun hbA ↦ h1_notMem ((hbm_iff 1).mp (by simpa using hbA))
  have := isRightHereditaryRing_iff.mp hHer A
  obtain ⟨a₀, ha₀I, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (conductorRightIdeal_ne_bot t)
  have hnot_all : ¬ ∀ f : A →ₗ[Rᵐᵒᵖ] R,
      b ∈ conductorRightIdeal R (dualQuotientElem f ⟨a₀, hIA ha₀I⟩) := fun hall ↦ hb_notMem
    (mem_of_forall_mem_conductorRightIdeal_dualQuotientElem ⟨a₀, hIA ha₀I⟩ ha₀_ne hall)
  rcases Classical.not_forall.mp hnot_all with ⟨f, hf⟩
  let q := dualQuotientElem f ⟨a₀, hIA ha₀I⟩
  have hAq := le_conductorRightIdeal_dualQuotientElem f ⟨a₀, hIA ha₀I⟩ ha₀_ne
  refine ⟨q * OreLocalization.numeratorRingHom b,
    T.mul_mem (mem_subring_of_conductorRightIdeal_le hHer hRT ht (hIA.trans hAq)) (hRT ⟨b, rfl⟩),
    ((isSimpleModule_iff_isCoatom.mp m.2).le_iff.mp fun r hr ↦ ?_).resolve_left fun htop ↦ hf ?_⟩
  · simpa [mem_conductorRightIdeal_iff, mul_assoc, ← map_mul] using hAq ((hbm_iff r).mpr hr)
  · simpa [mem_conductorRightIdeal_iff, mul_assoc] using (htop ▸ Submodule.mem_top :
      (1 : R) ∈ conductorRightIdeal R (q * OreLocalization.numeratorRingHom b))

/-- If $[R / \mathfrak{m}] \notin \mathcal{C}(T)$, then $\mathfrak{m} T = T$. -/
theorem mapSubringRightIdeal_maximalRightIdeal_eq_top_of_notMem [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (m : MaximalRightIdeal R) (hnot : SimpleRightModuleClass.mk m ∉ subringSimpleClasses T) :
    mapSubringRightIdeal T hRT m.1 = ⊤ := by
  simp only [mem_subringSimpleClasses_iff, not_forall, Classical.not_not] at hnot
  rcases hnot with ⟨t, ht, hmem⟩
  obtain ⟨t', ht'T, hcond⟩ :=
    exists_mem_subring_conductorRightIdeal_eq_of_mem_simpleSubquotientClasses hHer hRT ht m hmem
  exact hcond ▸ mapSubringRightIdeal_conductorRightIdeal hHer T hRT ht'T

/-- Every proper nonzero right ideal $0 \ne A \subsetneq R$ admits $b \notin A$ with `(A :_r b)`
maximal and class in $\mathcal{C}_R(R / A)$. -/
theorem exists_notMem_residualRightIdeal_maximal [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) {A : Submodule Rᵐᵒᵖ R} (hA_bot : A ≠ ⊥) (hA_top : A ≠ ⊤) :
    ∃ (b : R) (_ : b ∉ A) (m : MaximalRightIdeal R),
      residualRightIdeal A b = m.1 ∧
        SimpleRightModuleClass.mk m ∈ simpleSubquotientClasses R (R ⧸ A) := by
  have := isArtinian_quotient_of_ne_bot hHer A hA_bot
  have : Nontrivial (R ⧸ A) := Submodule.Quotient.nontrivial_iff.mpr hA_top
  obtain ⟨N₀, hN₀_ne, hN₀_min⟩ :=
    wellFounded_lt.has_min {N : Submodule Rᵐᵒᵖ (R ⧸ A) | N ≠ ⊥} ⟨⊤, top_ne_bot⟩
  have : Nontrivial N₀ := Submodule.nontrivial_iff_ne_bot.mpr hN₀_ne
  have : IsSimpleOrder (Submodule Rᵐᵒᵖ N₀) := IsSimpleOrder.mk fun K ↦ by
    refine (em (K = ⊥)).imp id fun hK ↦ eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨k, hkK, hkne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hmap_ne : K.map N₀.subtype ≠ ⊥ := fun hbot ↦ hkne <| Subtype.ext <| by
      simpa using (hbot ▸ Submodule.mem_map_of_mem hkK : (k : R ⧸ A) ∈ (⊥ : Submodule Rᵐᵒᵖ (R ⧸ A)))
    have hmap_eq : K.map N₀.subtype = N₀ := by
      by_contra hlt; exact hN₀_min (K.map N₀.subtype) hmap_ne
        (lt_of_le_of_ne (Submodule.map_subtype_le N₀ K) hlt)
    have hx_map : (x : R ⧸ A) ∈ K.map N₀.subtype := by rw [hmap_eq]; exact x.2
    obtain ⟨y, hyK, hyx⟩ := Submodule.mem_map.mp hx_map
    exact (Subtype.ext hyx : y = x) ▸ hyK
  have : IsSimpleModule Rᵐᵒᵖ N₀ := IsSimpleModule.mk
  obtain ⟨y₀, hy₀N, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN₀_ne
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective A y₀
  have hbA : b ∉ A := fun hb ↦ hy₀_ne ((Submodule.Quotient.mk_eq_zero A).mpr hb)
  let φ : R →ₗ[Rᵐᵒᵖ] R ⧸ A := A.mkQ.comp (LinearMap.mulLeft Rᵐᵒᵖ b)
  have hrange_ne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ hy₀_ne <| by
    simpa [φ] using (hbot ▸ ⟨1, rfl⟩ : φ 1 ∈ (⊥ : Submodule Rᵐᵒᵖ (R ⧸ A)))
  have hrange_le : LinearMap.range φ ≤ N₀ := by
    rintro _ ⟨r, rfl⟩; simpa [φ, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul] using
      N₀.smul_mem (MulOpposite.op r) hy₀N
  let e₁ : (R ⧸ residualRightIdeal A b) ≃ₗ[Rᵐᵒᵖ] N₀ :=
    (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_mulLeft A b)).symm.trans (φ.quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (eq_of_le_of_not_lt hrange_le (hN₀_min _ hrange_ne))))
  let m : MaximalRightIdeal R := ⟨residualRightIdeal A b, IsSimpleModule.congr e₁⟩
  exact ⟨b, hbA, m, rfl, mem_simpleSubquotientClasses_iff.mpr
    ⟨⊥, N₀, m, bot_le, rfl, ⟨(subquotientBotLeftEquiv N₀).trans e₁.symm⟩⟩⟩

/-- Every $I \in \mathcal{F}_{\mathcal{C}(T)}$ extends to $I T = T$. -/
theorem mapSubringRightIdeal_eq_top_of_mem_gabrielFilter [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {I : Submodule Rᵐᵒᵖ R} (hI : I ∈ gabrielFilter R (subringSimpleClasses T)) :
    mapSubringRightIdeal T hRT I = ⊤ := by
  rw [mem_gabrielFilter_iff] at hI; by_contra hne
  obtain ⟨A, ⟨hIA, hAT_ne⟩, hA_max⟩ := wellFounded_gt.has_min
    {J : Submodule Rᵐᵒᵖ R | I ≤ J ∧ mapSubringRightIdeal T hRT J ≠ ⊤} ⟨I, le_rfl, hne⟩
  obtain ⟨b, hbA, m, hres, hm_mem⟩ := exists_notMem_residualRightIdeal_maximal hHer
    (ne_bot_of_le_ne_bot hI.1 hIA) (fun htop ↦ hAT_ne (htop ▸ mapSubringRightIdeal_top T hRT))
  have hm_memI := simpleSubquotientClasses_le_of_surjective (Submodule.factor hIA)
    (Submodule.factor_surjective hIA) hm_mem
  have hb_map := subringInclusion_mem_mapSubringRightIdeal_of_residual_eq_top T hRT A b
    (hres.symm ▸ mapSubringRightIdeal_maximalRightIdeal_eq_top_of_notMem hHer T hRT m
      (Set.disjoint_left.mp hI.2 hm_memI))
  let B : Submodule Rᵐᵒᵖ R := A ⊔ Submodule.span Rᵐᵒᵖ {b}
  have hAB : A < B := lt_of_le_of_ne le_sup_left fun heq ↦
    hbA (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
  have hBT : mapSubringRightIdeal T hRT B = mapSubringRightIdeal T hRT A := by
    refine le_antisymm ?_ (mapSubringRightIdeal_mono T hRT le_sup_left)
    rw [mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal, sup_le_iff,
      ← mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal, Submodule.span_singleton_le_iff_mem]
    exact ⟨le_rfl, hb_map⟩
  exact hA_max B ⟨hIA.trans le_sup_left, hBT ▸ hAT_ne⟩ hAB

/-- **Goodearl's overring recovery**: $R_{\mathcal{C}(T)} = T$ when $\iota(R) \subseteq T$. -/
theorem gabrielOverring_subringSimpleClasses [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    gabrielOverring R (subringSimpleClasses T) = T :=
  le_antisymm
    (fun _ hs ↦ mem_subring_of_mapSubringRightIdeal_conductorRightIdeal_eq_top hRT
      (mapSubringRightIdeal_eq_top_of_mem_gabrielFilter hHer T hRT (mem_gabrielOverring_iff.mp hs)))
    (le_gabrielOverring_subringSimpleClasses T)

/-- **Goodearl's order-reversing isomorphism** between `(Set (SimpleRightModuleClass R))ᵒᵈ` and
intermediate subrings $\iota(R) \subseteq T \subseteq Q(R)$. -/
noncomputable def gabrielOverringOrderIso [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R) :
    (Set (SimpleRightModuleClass R))ᵒᵈ ≃o
      {T : Subring (GoldieQuotient R) //
        Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T} where
  toFun X := ⟨gabrielOverring R (OrderDual.ofDual X),
    range_numeratorRingHom_subset_gabrielOverring (OrderDual.ofDual X)⟩
  invFun T := OrderDual.toDual (subringSimpleClasses T.1)
  left_inv X := congr_arg OrderDual.toDual
    (subringSimpleClasses_gabrielOverring hHer hns (OrderDual.ofDual X))
  right_inv T := Subtype.ext (gabrielOverring_subringSimpleClasses hHer T.1 T.2)
  map_rel_iff' {X Y} := ⟨fun h ↦ by
      have hsub : subringSimpleClasses (gabrielOverring R (OrderDual.ofDual Y)) ⊆
          subringSimpleClasses (gabrielOverring R (OrderDual.ofDual X)) :=
        subringSimpleClasses_anti h
      rwa [subringSimpleClasses_gabrielOverring hHer hns,
        subringSimpleClasses_gabrielOverring hHer hns] at hsub,
    fun h ↦ gabrielOverring_anti h⟩

/-- Forward evaluation of `gabrielOverringOrderIso` sending `X` to `gabrielOverring R X`. -/
@[simp, grind =] theorem gabrielOverringOrderIso_apply [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : (Set (SimpleRightModuleClass R))ᵒᵈ) : gabrielOverringOrderIso hHer hns X =
      ⟨gabrielOverring R (OrderDual.ofDual X),
        range_numeratorRingHom_subset_gabrielOverring (OrderDual.ofDual X)⟩ := rfl

/-- Underlying subring of `gabrielOverringOrderIso hHer hns X`. -/
@[grind =] theorem coe_gabrielOverringOrderIso_apply [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : (Set (SimpleRightModuleClass R))ᵒᵈ) :
    (gabrielOverringOrderIso hHer hns X).1 = gabrielOverring R (OrderDual.ofDual X) := rfl

/-- Inverse evaluation of `gabrielOverringOrderIso` sending `T` to `subringSimpleClasses T`. -/
@[simp, grind =] theorem gabrielOverringOrderIso_symm_apply [IsNoetherianRing R]
    [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (T : {T : Subring (GoldieQuotient R) //
      Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T}) :
    (gabrielOverringOrderIso hHer hns).symm T = OrderDual.toDual (subringSimpleClasses T.1) := rfl

/-- Underlying set `OrderDual.ofDual` of `(gabrielOverringOrderIso hHer hns).symm T`. -/
@[grind =] theorem ofDual_gabrielOverringOrderIso_symm_apply [IsNoetherianRing R]
    [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (T : {T : Subring (GoldieQuotient R) //
      Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T}) :
    OrderDual.ofDual ((gabrielOverringOrderIso hHer hns).symm T) = subringSimpleClasses T.1 := rfl

/-- Concrete instantiation of Goodearl's order-reversing bijection on $\mathbb{Z}$. -/
noncomputable def gabrielOverringOrderIsoInt :
    (Set (SimpleRightModuleClass ℤ))ᵒᵈ ≃o
      {T : Subring (GoldieQuotient ℤ) //
        Set.range (OreLocalization.numeratorRingHom (R := ℤ) (S := ℤ⁰)) ⊆ T} :=
  have : IsNoetherian ℤᵐᵒᵖ ℤ := isRightNoetherianRing_iff.mp isRightNoetherianRing_int
  gabrielOverringOrderIso isHNPRing_int.isRightHereditaryRing not_isSimpleModule_int_op

/-- Definitional unfolding of `gabrielOverringOrderIsoInt` on `ℤ`. -/
theorem gabrielOverringOrderIsoInt_def : gabrielOverringOrderIsoInt =
  (have : IsNoetherian ℤᵐᵒᵖ ℤ := isRightNoetherianRing_iff.mp isRightNoetherianRing_int
   gabrielOverringOrderIso isHNPRing_int.isRightHereditaryRing not_isSimpleModule_int_op) := rfl

/-- Nontriviality witness for intermediate subrings between $\mathbb{Z}$ and `GoldieQuotient ℤ`. -/
theorem nontrivial_intermediateSubring_int :
    Nontrivial {T : Subring (GoldieQuotient ℤ) //
      Set.range (OreLocalization.numeratorRingHom (R := ℤ) (S := ℤ⁰)) ⊆ T} := by
  have : IsNoetherian ℤᵐᵒᵖ ℤ := isRightNoetherianRing_iff.mp isRightNoetherianRing_int
  exact ⟨⟨gabrielOverring ℤ Set.univ, range_numeratorRingHom_subset_gabrielOverring Set.univ⟩,
    ⟨gabrielOverring ℤ ∅, range_numeratorRingHom_subset_gabrielOverring ∅⟩,
    fun heq ↦ gabrielOverring_int_univ_lt_empty.2.ne (congr_arg Subtype.val heq)⟩
end GabrielOverringCorrespondence

section SimpleModulesOverGabrielOverrings
variable {R : Type*} [Ring R] [IsDomain R] [OreLocalization.OreSet R⁰]

private noncomputable def cyclicResidualEquiv {S : Type*} [Ring S] (M : Submodule Sᵐᵒᵖ S)
    [IsSimpleModule Sᵐᵒᵖ (S ⧸ M)] {b : S} (hb : b ∉ M) :
    (S ⧸ residualRightIdeal M b) ≃ₗ[Sᵐᵒᵖ] (S ⧸ M) := by
  let φ := M.mkQ.comp (LinearMap.mulLeft Sᵐᵒᵖ b)
  have hφ1 : φ 1 ≠ 0 := fun h0 ↦ hb <| by simpa [φ, Submodule.Quotient.mk_eq_zero] using h0
  have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp <|
    (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hφ1 <| by
      simpa using (hbot ▸ ⟨1, rfl⟩ : φ 1 ∈ (⊥ : Submodule Sᵐᵒᵖ (S ⧸ M)))
  exact (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_mulLeft M b)).symm.trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)

/-- $R_X / \mathfrak{m} R_X$ is a simple right $R_X$-module iff $[R / \mathfrak{m}] \in X$. -/
theorem isSimpleModule_quotient_mapSubringRightIdeal_iff [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : Set (SimpleRightModuleClass R)) (m : MaximalRightIdeal R) :
    IsSimpleModule (gabrielOverring R X)ᵐᵒᵖ (gabrielOverring R X ⧸
      mapSubringRightIdeal (gabrielOverring R X)
        (range_numeratorRingHom_subset_gabrielOverring X) m.1) ↔
      SimpleRightModuleClass.mk m ∈ X := by
  let T := gabrielOverring R X; let hRT := range_numeratorRingHom_subset_gabrielOverring (R := R) X
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨fun hcoatom ↦ ?_, fun hmX ↦ ?_⟩
  · rw [← subringSimpleClasses_gabrielOverring hHer hns X]; by_contra hnot
    exact hcoatom.1 (mapSubringRightIdeal_maximalRightIdeal_eq_top_of_notMem hHer T hRT m hnot)
  · have hm_ne_bot := maximalRightIdeal_ne_bot_of_not_isSimpleModule hns m
    obtain ⟨q, _, hq_cond⟩ := exists_notMem_ring_conductorRightIdeal_eq hHer m hm_ne_bot
    have hne_top : mapSubringRightIdeal T hRT m.1 ≠ ⊤ := fun htop ↦ by
      have hqT := mem_subring_of_mapSubringRightIdeal_conductorRightIdeal_eq_top hRT
        (hq_cond.symm ▸ htop)
      rw [mem_gabrielOverring_iff, hq_cond, maximalRightIdeal_mem_gabrielFilter_iff m hm_ne_bot]
        at hqT
      exact hqT hmX
    refine ⟨hne_top, fun J hlt ↦ ?_⟩
    have hm_le := (mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal T hRT).mp hlt.le
    rcases (isSimpleModule_iff_isCoatom.mp m.2).le_iff.mp hm_le with hcomap_top | hcomap_eq
    · rw [← mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT J, hcomap_top,
        mapSubringRightIdeal_top]
    · exact absurd ((mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT J).symm.trans
        (congr_arg (mapSubringRightIdeal T hRT) hcomap_eq)) hlt.ne'

/-- Every nonzero maximal right ideal $M$ of $R_X$ satisfies
$R_X / M \simeq_{R_X} R_X / \mathfrak{m} R_X$ for some $[R / \mathfrak{m}] \in X$. -/
theorem exists_mem_simpleRightModuleClass_of_maximalRightIdeal
    [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R)
    (hns : ¬ IsSimpleModule Rᵐᵒᵖ R) (X : Set (SimpleRightModuleClass R))
    (M : MaximalRightIdeal (gabrielOverring R X)) (hM_bot : M.1 ≠ ⊥) :
    ∃ m : MaximalRightIdeal R, SimpleRightModuleClass.mk m ∈ X ∧
      Nonempty ((gabrielOverring R X ⧸ M.1) ≃ₗ[(gabrielOverring R X)ᵐᵒᵖ] (gabrielOverring R X ⧸
        mapSubringRightIdeal (gabrielOverring R X)
          (range_numeratorRingHom_subset_gabrielOverring X) m.1)) := by
  let T := gabrielOverring R X; let hRT := range_numeratorRingHom_subset_gabrielOverring (R := R) X
  have hI_bot : comapSubringRightIdeal T hRT M.1 ≠ ⊥ := fun hbot ↦ hM_bot <| by
    rw [← mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT M.1, hbot,
      mapSubringRightIdeal_bot]
  have hI_top : comapSubringRightIdeal T hRT M.1 ≠ ⊤ := fun htop ↦
    (isSimpleModule_iff_isCoatom.mp M.2).1 <| by
      rw [← mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT M.1, htop,
        mapSubringRightIdeal_top]
  obtain ⟨b, hbI, m, hres, _⟩ := exists_notMem_residualRightIdeal_maximal hHer hI_bot hI_top
  have : IsSimpleModule Tᵐᵒᵖ (T ⧸ M.1) := M.2
  have hcomap : comapSubringRightIdeal T hRT (residualRightIdeal M.1 (subringInclusion T hRT b)) =
      m.1 := by ext r; simp [← hres, mem_comapSubringRightIdeal_iff, ← map_mul]
  have hker := (mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT _).symm.trans
    (congr_arg (mapSubringRightIdeal T hRT) hcomap)
  let e : (T ⧸ mapSubringRightIdeal T hRT m.1) ≃ₗ[Tᵐᵒᵖ] (T ⧸ M.1) :=
    (Submodule.quotEquivOfEq _ _ hker).symm.trans (cyclicResidualEquiv M.1 hbI)
  exact ⟨m, (isSimpleModule_quotient_mapSubringRightIdeal_iff hHer hns X m).mp
    (IsSimpleModule.congr e), ⟨e.symm⟩⟩

/-- When $X$ is nonempty, `gabrielOverring R X` is not a simple right module over itself. -/
theorem not_isSimpleModule_gabrielOverring_of_nonempty [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty) :
    ¬ IsSimpleModule (gabrielOverring R X)ᵐᵒᵖ (gabrielOverring R X) := by
  intro hS; obtain ⟨c, hcX⟩ := hX; obtain ⟨m, rfl⟩ := Quotient.exists_rep c
  let T := gabrielOverring R X; let hRT := range_numeratorRingHom_subset_gabrielOverring (R := R) X
  have hm_ne_top := (isSimpleModule_iff_isCoatom.mp
    ((isSimpleModule_quotient_mapSubringRightIdeal_iff hHer hns X m).mpr hcX)).1
  obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (maximalRightIdeal_ne_bot_of_not_isSimpleModule hns m)
  have hm_ne_bot : mapSubringRightIdeal T hRT m.1 ≠ ⊥ := fun hbot ↦ hr_ne <|
    (subringInclusion_eq_zero_iff T hRT).mp <| by
      simpa using (hbot ▸ subringInclusion_mem_mapSubringRightIdeal T hRT hr_mem :
        subringInclusion T hRT r ∈ (⊥ : Submodule Tᵐᵒᵖ T))
  exact (eq_bot_or_eq_top (mapSubringRightIdeal T hRT m.1)).elim hm_ne_bot hm_ne_top

/-- When $X$ is nonempty, every maximal right ideal $M$ of `gabrielOverring R X` satisfies
$R_X / M \simeq_{R_X} R_X / \mathfrak{m} R_X$ for some $[R / \mathfrak{m}] \in X$. -/
theorem exists_mem_simpleRightModuleClass_of_nonempty [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (M : MaximalRightIdeal (gabrielOverring R X)) :
    ∃ m : MaximalRightIdeal R, SimpleRightModuleClass.mk m ∈ X ∧
      Nonempty ((gabrielOverring R X ⧸ M.1) ≃ₗ[(gabrielOverring R X)ᵐᵒᵖ] (gabrielOverring R X ⧸
        mapSubringRightIdeal (gabrielOverring R X)
          (range_numeratorRingHom_subset_gabrielOverring X) m.1)) :=
  exists_mem_simpleRightModuleClass_of_maximalRightIdeal hHer hns X M
    (maximalRightIdeal_ne_bot_of_not_isSimpleModule
      (not_isSimpleModule_gabrielOverring_of_nonempty hHer hns hX) M)

/-- When $X$ is nonempty, every simple right $R_X$-module $V$ is isomorphic to
$R_X / \mathfrak{m} R_X$ for some $[R / \mathfrak{m}] \in X$. -/
theorem exists_mem_simpleRightModuleClass_of_isSimpleModule
    [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R)
    (hns : ¬ IsSimpleModule Rᵐᵒᵖ R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (V : Type*) [AddCommGroup V] [Module (gabrielOverring R X)ᵐᵒᵖ V]
    [IsSimpleModule (gabrielOverring R X)ᵐᵒᵖ V] :
    ∃ m : MaximalRightIdeal R, SimpleRightModuleClass.mk m ∈ X ∧
      Nonempty (V ≃ₗ[(gabrielOverring R X)ᵐᵒᵖ] (gabrielOverring R X ⧸
        mapSubringRightIdeal (gabrielOverring R X)
          (range_numeratorRingHom_subset_gabrielOverring X) m.1)) := by
  obtain ⟨M, ⟨eM⟩⟩ := exists_maximalRightIdeal_linearEquiv_of_isSimpleModule (gabrielOverring R X) V
  exact let ⟨m, hmX, ⟨em⟩⟩ := exists_mem_simpleRightModuleClass_of_nonempty hHer hns hX M
    ⟨m, hmX, ⟨eM.trans em⟩⟩

/-- **Goodearl's base-change simplicity criterion**: $(R / \mathfrak{m}) \otimes_R R_X$ along
`subringInclusion` is a simple right $R_X$-module iff $[R / \mathfrak{m}] \in X$. -/
theorem isSimpleModule_rightModuleTensorProduct_iff [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : Set (SimpleRightModuleClass R)) (m : MaximalRightIdeal R) :
    IsSimpleModule (gabrielOverring R X)ᵐᵒᵖ (RightModuleTensorProduct (R ⧸ m.1)
      (subringInclusion (gabrielOverring R X)
        (range_numeratorRingHom_subset_gabrielOverring X))) ↔
      SimpleRightModuleClass.mk m ∈ X := by
  rw [← isSimpleModule_quotient_mapSubringRightIdeal_iff hHer hns X m]
  exact ⟨fun _ ↦ IsSimpleModule.congr (quotientTensorSubringEquivQuotientMap _ _ m.1).symm,
    fun _ ↦ IsSimpleModule.congr (quotientTensorSubringEquivQuotientMap _ _ m.1)⟩

/-- When $X$ is nonempty, every cyclic simple quotient $R_X / M$ is isomorphic to
$(R / \mathfrak{m}) \otimes_R R_X$ for some $[R / \mathfrak{m}] \in X$. -/
theorem exists_mem_simpleRightModuleClass_tensorEquiv_of_nonempty
    [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R)
    (hns : ¬ IsSimpleModule Rᵐᵒᵖ R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (M : MaximalRightIdeal (gabrielOverring R X)) :
    ∃ m : MaximalRightIdeal R, SimpleRightModuleClass.mk m ∈ X ∧
      Nonempty ((gabrielOverring R X ⧸ M.1) ≃ₗ[(gabrielOverring R X)ᵐᵒᵖ]
        RightModuleTensorProduct (R ⧸ m.1) (subringInclusion (gabrielOverring R X)
          (range_numeratorRingHom_subset_gabrielOverring X))) := by
  exact let ⟨m, hmX, ⟨em⟩⟩ := exists_mem_simpleRightModuleClass_of_nonempty hHer hns hX M
    ⟨m, hmX, ⟨em.trans (quotientTensorSubringEquivQuotientMap _ _ m.1).symm⟩⟩

/-- **Goodearl's simple module classification theorem**: when $X$ is nonempty, every simple right
$R_X$-module $V$ is isomorphic to $(R / \mathfrak{m}) \otimes_R R_X$ for some
$[R / \mathfrak{m}] \in X$. -/
theorem exists_mem_simpleRightModuleClass_tensorEquiv_of_isSimpleModule
    [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R)
    (hns : ¬ IsSimpleModule Rᵐᵒᵖ R) {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty)
    (V : Type*) [AddCommGroup V] [Module (gabrielOverring R X)ᵐᵒᵖ V]
    [IsSimpleModule (gabrielOverring R X)ᵐᵒᵖ V] :
    ∃ m : MaximalRightIdeal R, SimpleRightModuleClass.mk m ∈ X ∧
      Nonempty (V ≃ₗ[(gabrielOverring R X)ᵐᵒᵖ] RightModuleTensorProduct (R ⧸ m.1)
        (subringInclusion (gabrielOverring R X)
          (range_numeratorRingHom_subset_gabrielOverring X))) := by
  exact let ⟨m, hmX, ⟨em⟩⟩ := exists_mem_simpleRightModuleClass_of_isSimpleModule hHer hns hX V
    ⟨m, hmX, ⟨em.trans (quotientTensorSubringEquivQuotientMap _ _ m.1).symm⟩⟩

/-- For $[R / \mathfrak{m}_1] \in X$, $(R_X / \mathfrak{m}_1 R_X) \simeq_{R_X}
(R_X / \mathfrak{m}_2 R_X) \iff [R / \mathfrak{m}_1] = [R / \mathfrak{m}_2]$. -/
theorem nonempty_quotient_mapSubringRightIdeal_linearEquiv_iff [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} {m₁ m₂ : MaximalRightIdeal R}
    (hm₁ : SimpleRightModuleClass.mk m₁ ∈ X) :
    Nonempty ((gabrielOverring R X ⧸ mapSubringRightIdeal (gabrielOverring R X)
        (range_numeratorRingHom_subset_gabrielOverring X) m₁.1) ≃ₗ[(gabrielOverring R X)ᵐᵒᵖ]
      (gabrielOverring R X ⧸ mapSubringRightIdeal (gabrielOverring R X)
        (range_numeratorRingHom_subset_gabrielOverring X) m₂.1)) ↔
      SimpleRightModuleClass.mk m₁ = SimpleRightModuleClass.mk m₂ := by
  let T := gabrielOverring R X; let hRT := range_numeratorRingHom_subset_gabrielOverring (R := R) X
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hsimp₁ := (isSimpleModule_quotient_mapSubringRightIdeal_iff hHer hns X m₁).mpr hm₁
    obtain ⟨t₀, ht₀⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk 1))
    have ht₀_notMem : t₀ ∉ mapSubringRightIdeal T hRT m₂.1 := fun hmem ↦ by
      have h0 := ht₀.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
      exact (isSimpleModule_iff_isCoatom.mp hsimp₁).1 <| Submodule.eq_top_iff'.mpr fun x ↦ by
        simpa using (mapSubringRightIdeal T hRT m₁.1).smul_mem (MulOpposite.op x)
          ((Submodule.Quotient.mk_eq_zero _).mp (e.injective (h0.trans e.map_zero.symm)))
    have hkerT : mapSubringRightIdeal T hRT m₁.1 =
        residualRightIdeal (mapSubringRightIdeal T hRT m₂.1) t₀ := by
      ext x; rw [mem_residualRightIdeal_iff,
        ← Submodule.Quotient.mk_eq_zero (mapSubringRightIdeal T hRT m₂.1),
        ← Submodule.Quotient.mk_eq_zero (mapSubringRightIdeal T hRT m₁.1), ← e.map_eq_zero_iff]
      have hx : Submodule.Quotient.mk (p := mapSubringRightIdeal T hRT m₁.1) x =
          MulOpposite.op x • Submodule.Quotient.mk 1 := by
        simp [← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop]
      rw [hx, e.map_smul, ← ht₀, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
    have hne_top : comapSubringRightIdeal T hRT
        (residualRightIdeal (mapSubringRightIdeal T hRT m₂.1) t₀) ≠ ⊤ := fun htop ↦
      (isSimpleModule_iff_isCoatom.mp hsimp₁).1 <| by
        rw [hkerT, ← mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT
          (residualRightIdeal _ _), htop, mapSubringRightIdeal_top]
    have hm₁_eq : m₁.1 = comapSubringRightIdeal T hRT
        (residualRightIdeal (mapSubringRightIdeal T hRT m₂.1) t₀) := by
      have hle := le_comapSubringRightIdeal_mapSubringRightIdeal T hRT m₁.1; rw [hkerT] at hle
      exact (((isSimpleModule_iff_isCoatom.mp m₁.2).le_iff.mp hle).resolve_left hne_top).symm
    obtain ⟨s, c, q, hc, ht₀_eq⟩ := exists_dualBasis_sum_of_mem_subring hHer T hRT t₀
    have hex : ∃ i ∈ s, subringInclusion T hRT (c i) ∉ mapSubringRightIdeal T hRT m₂.1 := by
      by_contra hall; push Not at hall; apply ht₀_notMem; rw [ht₀_eq]
      exact Submodule.sum_mem _ fun i hi ↦
        (mapSubringRightIdeal T hRT m₂.1).smul_mem (MulOpposite.op (q i)) (hall i hi)
    obtain ⟨i₀, _, hci₀_not⟩ := hex
    have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m₂.1) := m₂.2
    have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m₁.1) := m₁.2
    let eR₁ := cyclicResidualEquiv m₂.1
      (fun hm : c i₀ ∈ m₂.1 ↦ hci₀_not (subringInclusion_mem_mapSubringRightIdeal T hRT hm))
    have hkerψ_le : residualRightIdeal m₂.1 (c i₀) ≤ residualRightIdeal m₁.1 (i₀ : R) := by
      intro r hr; rw [mem_residualRightIdeal_iff, hm₁_eq, mem_comapSubringRightIdeal_iff,
        mem_residualRightIdeal_iff]
      have hmul_eq : t₀ * subringInclusion T hRT ((i₀ : R) * r) =
          subringInclusion T hRT (c i₀ * r) := by
        rw [map_mul, map_mul, ← mul_assoc, ← hc i₀]
      exact hmul_eq.symm ▸ subringInclusion_mem_mapSubringRightIdeal T hRT hr
    have hres_ne_top : residualRightIdeal m₁.1 (i₀ : R) ≠ ⊤ := fun htop ↦ by
      have hi₀_m₁ := (eq_top_iff_mem_of_residualRightIdeal m₁.1 i₀).mp htop
      rw [hm₁_eq, mem_comapSubringRightIdeal_iff, mem_residualRightIdeal_iff] at hi₀_m₁
      exact hci₀_not (hc i₀ ▸ hi₀_m₁)
    have hres_eq : residualRightIdeal m₂.1 (c i₀) = residualRightIdeal m₁.1 (i₀ : R) :=
      (((isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr eR₁)).le_iff.mp hkerψ_le).resolve_left
        hres_ne_top).symm
    exact (SimpleRightModuleClass.mk_eq_mk_iff m₁ m₂).mpr ⟨(cyclicResidualEquiv m₁.1 fun hm ↦
      hres_ne_top ((eq_top_iff_mem_of_residualRightIdeal m₁.1 i₀).mpr hm)).symm.trans
        ((Submodule.quotEquivOfEq _ _ hres_eq.symm).trans eR₁)⟩
  · obtain ⟨eR⟩ := (SimpleRightModuleClass.mk_eq_mk_iff m₁ m₂).mp h
    let eT : RightModuleTensorProduct (R ⧸ m₁.1) (subringInclusion T hRT) ≃ₗ[Tᵐᵒᵖ]
        RightModuleTensorProduct (R ⧸ m₂.1) (subringInclusion T hRT) :=
      LinearEquiv.ofLinearMap (RightModuleTensorProduct.map (subringInclusion T hRT) eR.toLinearMap)
        (RightModuleTensorProduct.map (subringInclusion T hRT) eR.symm.toLinearMap)
        (by rw [← RightModuleTensorProduct.map_comp, eR.comp_symm, RightModuleTensorProduct.map_id])
        (by rw [← RightModuleTensorProduct.map_comp, eR.symm_comp, RightModuleTensorProduct.map_id])
    exact ⟨(quotientTensorSubringEquivQuotientMap T hRT m₁.1).symm.trans
      (eT.trans (quotientTensorSubringEquivQuotientMap T hRT m₂.1))⟩

/-- Packaged `MaximalRightIdeal (gabrielOverring R X)` for `SimpleRightModuleClass.mk m ∈ X`. -/
noncomputable def gabrielOverringMaximalRightIdeal [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (m : MaximalRightIdeal R)
    (hm : SimpleRightModuleClass.mk m ∈ X) : MaximalRightIdeal (gabrielOverring R X) :=
  ⟨mapSubringRightIdeal (gabrielOverring R X)
      (range_numeratorRingHom_subset_gabrielOverring X) m.1,
    (isSimpleModule_quotient_mapSubringRightIdeal_iff hHer hns X m).mpr hm⟩

/-- Definitional unfolding of `gabrielOverringMaximalRightIdeal`. -/
theorem gabrielOverringMaximalRightIdeal_def [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (m : MaximalRightIdeal R)
    (hm : SimpleRightModuleClass.mk m ∈ X) : gabrielOverringMaximalRightIdeal hHer hns m hm =
      ⟨mapSubringRightIdeal (gabrielOverring R X)
          (range_numeratorRingHom_subset_gabrielOverring X) m.1,
        (isSimpleModule_quotient_mapSubringRightIdeal_iff hHer hns X m).mpr hm⟩ := rfl

/-- Surjectivity of `SimpleRightModuleClass.mk`. -/
theorem SimpleRightModuleClass.mk_surjective {S : Type*} [Ring S] :
    Function.Surjective (SimpleRightModuleClass.mk (R := S)) := fun c ↦ by
  obtain ⟨m, hm⟩ := Quotient.exists_rep c; exact ⟨m, (SimpleRightModuleClass.mk_def m).trans hm⟩

/-- Scalar-extension map $X \to \mathcal{S}(R_X)$ on surviving simple module classes. -/
noncomputable def gabrielOverringSimpleClassMap [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : Set (SimpleRightModuleClass R)) (c : X) : SimpleRightModuleClass (gabrielOverring R X) :=
  SimpleRightModuleClass.mk (gabrielOverringMaximalRightIdeal hHer hns
    (SimpleRightModuleClass.mk_surjective c.1).choose
    ((SimpleRightModuleClass.mk_surjective c.1).choose_spec.symm ▸ c.2))

/-- Definitional unfolding of `gabrielOverringSimpleClassMap`. -/
theorem gabrielOverringSimpleClassMap_def [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : Set (SimpleRightModuleClass R)) (c : X) : gabrielOverringSimpleClassMap hHer hns X c =
      SimpleRightModuleClass.mk (gabrielOverringMaximalRightIdeal hHer hns
        (SimpleRightModuleClass.mk_surjective c.1).choose
        ((SimpleRightModuleClass.mk_surjective c.1).choose_spec.symm ▸ c.2)) := rfl

/-- Evaluation of `gabrielOverringSimpleClassMap` on `[R ⧸ m] ∈ X`. -/
@[simp, grind =] theorem gabrielOverringSimpleClassMap_mk [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (m : MaximalRightIdeal R)
    (hm : SimpleRightModuleClass.mk m ∈ X) :
    gabrielOverringSimpleClassMap hHer hns X ⟨SimpleRightModuleClass.mk m, hm⟩ =
      SimpleRightModuleClass.mk (gabrielOverringMaximalRightIdeal hHer hns m hm) := by
  have hrep := (SimpleRightModuleClass.mk_surjective (SimpleRightModuleClass.mk m)).choose_spec
  exact (SimpleRightModuleClass.mk_eq_mk_iff _ _).mpr <|
    (nonempty_quotient_mapSubringRightIdeal_linearEquiv_iff hHer hns (hrep.symm ▸ hm)).mpr hrep

/-- Injectivity of `gabrielOverringSimpleClassMap`. -/
theorem gabrielOverringSimpleClassMap_injective [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (X : Set (SimpleRightModuleClass R)) :
    Function.Injective (gabrielOverringSimpleClassMap hHer hns X) := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
  obtain ⟨m₁, rfl⟩ := SimpleRightModuleClass.mk_surjective c₁
  obtain ⟨m₂, rfl⟩ := SimpleRightModuleClass.mk_surjective c₂
  rw [gabrielOverringSimpleClassMap_mk hHer hns m₁ hc₁,
    gabrielOverringSimpleClassMap_mk hHer hns m₂ hc₂, SimpleRightModuleClass.mk_eq_mk_iff,
    gabrielOverringMaximalRightIdeal_def, gabrielOverringMaximalRightIdeal_def,
    nonempty_quotient_mapSubringRightIdeal_linearEquiv_iff hHer hns hc₁] at heq
  exact Subtype.ext heq

/-- **Canonical classification bijection** `X ≃ SimpleRightModuleClass (gabrielOverring R X)` for
nonempty $X \subseteq \mathcal{S}(R)$. -/
noncomputable def gabrielOverringSimpleClassEquiv [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty) :
    X ≃ SimpleRightModuleClass (gabrielOverring R X) :=
  Equiv.ofBijective (gabrielOverringSimpleClassMap hHer hns X)
    ⟨gabrielOverringSimpleClassMap_injective hHer hns X, fun C ↦ by
      obtain ⟨M, rfl⟩ := SimpleRightModuleClass.mk_surjective C
      obtain ⟨m, hmX, ⟨eM⟩⟩ := exists_mem_simpleRightModuleClass_of_nonempty hHer hns hX M
      exact ⟨⟨SimpleRightModuleClass.mk m, hmX⟩, (gabrielOverringSimpleClassMap_mk hHer hns m
        hmX).trans ((SimpleRightModuleClass.mk_eq_mk_iff _ M).mpr ⟨eM.symm⟩)⟩⟩

/-- Forward evaluation of `gabrielOverringSimpleClassEquiv` via `gabrielOverringSimpleClassMap`. -/
@[simp, grind =] theorem gabrielOverringSimpleClassEquiv_apply [IsNoetherianRing R]
    [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty) (c : X) :
    gabrielOverringSimpleClassEquiv hHer hns hX c =
      gabrielOverringSimpleClassMap hHer hns X c := rfl

/-- Evaluation of `gabrielOverringSimpleClassEquiv` on `⟨SimpleRightModuleClass.mk m, hm⟩`. -/
@[grind =] theorem gabrielOverringSimpleClassEquiv_mk [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty) (m : MaximalRightIdeal R)
    (hm : SimpleRightModuleClass.mk m ∈ X) :
    gabrielOverringSimpleClassEquiv hHer hns hX ⟨SimpleRightModuleClass.mk m, hm⟩ =
      SimpleRightModuleClass.mk (gabrielOverringMaximalRightIdeal hHer hns m hm) :=
  gabrielOverringSimpleClassMap_mk hHer hns m hm

/-- Inverse evaluation of `gabrielOverringSimpleClassEquiv` on an extended maximal right ideal. -/
@[simp, grind =] theorem gabrielOverringSimpleClassEquiv_symm_mk [IsNoetherianRing R]
    [IsNoetherian Rᵐᵒᵖ R] (hHer : IsRightHereditaryRing R) (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    {X : Set (SimpleRightModuleClass R)} (hX : X.Nonempty) (m : MaximalRightIdeal R)
    (hm : SimpleRightModuleClass.mk m ∈ X) :
    (gabrielOverringSimpleClassEquiv hHer hns hX).symm
      (SimpleRightModuleClass.mk (gabrielOverringMaximalRightIdeal hHer hns m hm)) =
        ⟨SimpleRightModuleClass.mk m, hm⟩ :=
  (gabrielOverringSimpleClassEquiv hHer hns hX).injective <| by
    rw [Equiv.apply_symm_apply, gabrielOverringSimpleClassEquiv_mk]
end SimpleModulesOverGabrielOverrings
