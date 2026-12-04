module

public import PaperLib.RingTheory.Syntomic.Basic.Standard

/-!
# Zariski-Local Syntomic Algebras and Ring Homomorphisms

This module develops Zariski-local syntomic algebras of fixed relative dimension
(`Algebra.IsSyntomicOfRelativeDimension`) and general mixed-dimension syntomic algebras and ring
homomorphisms (`Algebra.IsSyntomic`, `RingHom.IsSyntomic`), including bridges to
`RingHom.Locally`, target-local flatness and finite presentation, smooth-implies-syntomic, and
stability under algebra equivalence, base change, localization away, and composition.

## Main declarations

- `Algebra.IsSyntomicOfRelativeDimension`, `Algebra.isSyntomicOfRelativeDimension_iff`,
  `RingHom.locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff`,
  `Algebra.IsSyntomicOfRelativeDimension.trans`
- `Algebra.IsSyntomic`, `Algebra.isSyntomic_iff`, `Algebra.IsSyntomic.trans`,
  `Algebra.IsSyntomic.of_smooth`
- `RingHom.IsSyntomic`, `RingHom.isSyntomic_iff_locally`, `RingHom.Smooth.isSyntomic`,
  `RingHom.isSyntomic_propertyIsLocal`, `RingHom.isSyntomic_stableUnderComposition`,
  `RingHom.isSyntomic_isStableUnderBaseChange`
-/

public section

open TensorProduct

universe u v w

/-! ### Private localization gluing helpers -/

section LocalizationHelpers

private lemma span_range_mul_sec_eq_top {S : Type v} [CommRing S]
    {ι : Type*} (f : ι → S) (hf : Ideal.span (Set.range f) = ⊤)
    (T : ι → Type*) [∀ i, CommRing (T i)] [∀ i, Algebra S (T i)]
    [∀ i, IsLocalization.Away (f i) (T i)]
    (p : ∀ i, Set (T i)) (hp : ∀ i, Ideal.span (p i) = ⊤) :
    Ideal.span (Set.range fun x : (i : ι) × p i ↦
      f x.1 * (IsLocalization.Away.sec (f x.1) x.2.1).1) = ⊤ := by
  rw [← Ideal.radical_eq_top, _root_.eq_top_iff, ← hf, Ideal.span_le]
  rintro - ⟨i, rfl⟩
  have h₁ : Ideal.span (p i) ≤ Ideal.span
      (algebraMap S (T i) '' Set.range fun x : (i : ι) × p i ↦
        f x.1 * (IsLocalization.Away.sec (f x.1) x.2.1).1) := by
    rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, IsLocalization.mem_span_map (Submonoid.powers (f i))]
    refine ⟨f i * (IsLocalization.Away.sec (f i) x).1,
      Ideal.subset_span ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩,
      ⟨f i ^ ((IsLocalization.Away.sec (f i) x).2 + 1), _, rfl⟩, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, map_pow, map_mul, ← map_pow, pow_add, map_mul,
      ← mul_assoc, IsLocalization.Away.sec_spec (f i) x, mul_comm, pow_one]
  have h₂ : IsLocalization.mk' (T i) 1 (1 : Submonoid.powers (f i)) ∈ Ideal.span
      (algebraMap S (T i) '' Set.range fun x : (i : ι) × p i ↦
        f x.1 * (IsLocalization.Away.sec (f x.1) x.2.1).1) := by
    rw [IsLocalization.mk'_one]
    exact h₁ (by simp [hp i])
  rw [IsLocalization.mem_span_map (Submonoid.powers (f i))] at h₂
  obtain ⟨y, hy, ⟨-, m, rfl⟩, hyz⟩ := h₂
  obtain ⟨⟨-, k, rfl⟩, hc⟩ := IsLocalization.eq.mp hyz
  simp only [OneMemClass.coe_one, one_mul, mul_one] at hc
  exact ⟨k + m, by simpa [pow_add, hc] using Ideal.mul_mem_left _ _ hy⟩

private noncomputable def localizationAwayAlgEquivOfAlgEquiv
    {R : Type u} {S : Type v} {S' : Type w} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S'] (e : S ≃ₐ[R] S') (a : S) :
    Localization.Away a ≃ₐ[R] Localization.Away (e a) := by
  let _ : Algebra S (Localization.Away (e a)) :=
    ((algebraMap S' (Localization.Away (e a))).comp e.toRingHom).toAlgebra
  have : IsScalarTower R S (Localization.Away (e a)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R (Localization.Away (e a)) r =
        algebraMap S' (Localization.Away (e a)) (e (algebraMap R S r))
      rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsLocalization.Away a (Localization.Away (e a)) := by
    refine IsLocalization.Away.mk a
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (e a)) (e a))
      (fun z ↦ ?_) (fun x y hxy ↦ ?_)
    · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (e a) z
      refine ⟨n, e.symm b, ?_⟩
      change z * algebraMap S' _ (e a) ^ n = algebraMap S' _ (e (e.symm b))
      rw [e.apply_symm_apply, hb]
    · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (e a) hxy
      exact ⟨n, e.injective (by rw [map_mul, map_mul, map_pow]; exact hn)⟩
  exact (IsLocalization.algEquiv (Submonoid.powers a)
    (Localization.Away a) (Localization.Away (e a))).restrictScalars R

attribute [local instance] isScalarTower_localizationAlgebra in
private noncomputable def localizationAwayCommAlgEquiv
    {S : Type v} {T : Type w} [CommRing S] [CommRing T] [Algebra S T] (g : S) (x : T) :
    let T' := Localization.Away (algebraMap S T g)
    let _ : Algebra (Localization.Away g) T' := localizationAlgebra (.powers g) T
    Localization.Away g ⊗[S] Localization.Away x ≃ₐ[Localization.Away g]
      Localization.Away (algebraMap T T' x) := by
  let T' := Localization.Away (algebraMap S T g)
  let _ : Algebra (Localization.Away g) T' := localizationAlgebra (.powers g) T
  let T'' := Localization.Away (algebraMap T T' x)
  let _ : Algebra (Localization.Away x) T'' := localizationAlgebra (.powers x) T'
  have : IsScalarTower S (Localization.Away x) T'' := IsScalarTower.to₁₃₄ _ T _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid (Localization.Away x) (.powers g)) T'' := by
    have : Algebra.algebraMapSubmonoid (Localization.Away x) (.powers g) =
        Algebra.algebraMapSubmonoid (Localization.Away x) (.powers (algebraMap S T g)) := by
      simp [IsScalarTower.algebraMap_apply S T (Localization.Away x)]
    rw [this]
    exact IsLocalization.commutes _ T' _ (.powers x) (.powers (algebraMap S T g))
  exact (Algebra.isPushout_of_isLocalization (.powers g) _ _ _).symm.equiv

private lemma isLocalizationAway_comp_map {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (a g : S) [IsLocalization.Away g T] :
    let _ : Algebra (Localization.Away a) (Localization.Away (algebraMap S T a)) :=
      (IsLocalization.Away.map _ _ (algebraMap S T) a).toAlgebra
    IsScalarTower R (Localization.Away a) (Localization.Away (algebraMap S T a)) ∧
      IsLocalization.Away (algebraMap S (Localization.Away a) g)
        (Localization.Away (algebraMap S T a)) := by
  let _ : Algebra (Localization.Away a) (Localization.Away (algebraMap S T a)) :=
    (IsLocalization.Away.map _ _ (algebraMap S T) a).toAlgebra
  have : IsScalarTower S (Localization.Away a) (Localization.Away (algebraMap S T a)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, ← IsScalarTower.algebraMap_apply]
  exact ⟨IsScalarTower.to₁₃₄ R S _ _,
    IsLocalization.Away.commutes _ T (Localization.Away (algebraMap S T a)) a g⟩

private lemma mul_span_eq_top {S : Type v} {T : Type w} [CommRing S] [CommRing T] [Algebra S T]
    {s : Set S} {t : Set T} {u : Set T} (hs : Ideal.span s = ⊤) (ht : Ideal.span t = ⊤)
    (hsub : ∀ g ∈ s, ∀ x ∈ t, algebraMap S T g * x ∈ Ideal.span u) :
    Ideal.span u = ⊤ := by
  have h1 := congr(Ideal.map (algebraMap S T) $hs)
  rw [Ideal.map_top, Ideal.map_span] at h1
  rw [_root_.eq_top_iff]
  calc (⊤ : Ideal T) = ⊤ * ⊤ := (Ideal.top_mul ⊤).symm
    _ = Ideal.span (algebraMap S T '' s) * Ideal.span t := by rw [h1, ht]
    _ ≤ Ideal.span u := by
      rw [Ideal.span_mul_span, Ideal.span_le, Set.mul_subset_iff]
      rintro - ⟨g, hg, rfl⟩ x hx
      exact hsub g hg x hx

end LocalizationHelpers

/-! ### Syntomic algebras of fixed relative dimension -/

namespace Algebra

/-- An `R`-algebra `S` is **syntomic of relative dimension `n`** if `Spec S` is covered by
principal open subsets `D(t)` (`Ideal.span s = ⊤`) whose coordinate rings `S[1/t]` are standard
syntomic of relative dimension `n` over `R`. -/
class IsSyntomicOfRelativeDimension (n : ℕ) (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- Principal open cover of `S` by standard syntomic `R`-algebras of relative dimension `n`. -/
  exists_span_eq_top :
    ∃ (s : Set S), Ideal.span s = ⊤ ∧
      ∀ t ∈ s, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away t)

/-- Characterization of `Algebra.IsSyntomicOfRelativeDimension` via principal open covers. -/
@[simp, grind =]
theorem isSyntomicOfRelativeDimension_iff (n : ℕ) (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] :
    IsSyntomicOfRelativeDimension n R S ↔
      ∃ (s : Set S), Ideal.span s = ⊤ ∧
        ∀ t ∈ s, TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away t) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end Algebra

/-- Same-universe bridge identifying `RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension
n) (algebraMap R S)` with `Algebra.IsSyntomicOfRelativeDimension n R S`. -/
@[simp]
theorem RingHom.locally_isStandardSyntomicOfRelativeDimension_algebraMap_iff
    {n : ℕ} {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension n) (algebraMap R S) ↔
      Algebra.IsSyntomicOfRelativeDimension n R S := by
  refine ⟨fun ⟨s, hs, hst⟩ ↦ ⟨⟨s, hs, fun t ht ↦ ?_⟩⟩,
    fun ⟨s, hs, hst⟩ ↦ ⟨s, hs, fun t ht ↦ ?_⟩⟩
  · rw [← TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap,
      IsScalarTower.algebraMap_eq R S]
    exact hst t ht
  · change TauCeti.IsStandardSyntomicOfRelativeDimension n
      ((algebraMap S (Localization.Away t)).comp (algebraMap R S))
    rw [← IsScalarTower.algebraMap_eq R S,
      TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap]
    exact hst t ht

namespace Algebra.IsSyntomicOfRelativeDimension

variable {n m : ℕ} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Every standard syntomic algebra of relative dimension `n` is syntomic of relative dimension
`n`. -/
instance (priority := 100) of_isStandardSyntomicOfRelativeDimension
    [TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S] :
    IsSyntomicOfRelativeDimension n R S where
  exists_span_eq_top := ⟨{1}, Ideal.span_singleton_one, fun t ht ↦ by
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans_localization_away
      (S := S) (1 : S)⟩

variable (n R S) in
/-- Elements `g : S` with `S[1/g]` standard syntomic of relative dimension `n` span `⊤`. -/
theorem span_eq_top [h : IsSyntomicOfRelativeDimension n R S] :
    Ideal.span
      {g : S | TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away g)} =
      ⊤ := by
  obtain ⟨s, hs, hst⟩ := h.1
  rw [_root_.eq_top_iff, ← hs, Ideal.span_le]
  exact fun g hg ↦ Ideal.subset_span (hst g hg)

/-- Target locality of `Algebra.IsSyntomicOfRelativeDimension` along localization-away covers. -/
theorem of_span_range_eq_top {ι : Type*} (f : ι → S) (hf : Ideal.span (Set.range f) = ⊤)
    (T : ι → Type*) [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)] [∀ i, Algebra S (T i)]
    [∀ i, IsScalarTower R S (T i)] [∀ i, IsLocalization.Away (f i) (T i)]
    (hT : ∀ i, IsSyntomicOfRelativeDimension n R (T i)) :
    IsSyntomicOfRelativeDimension n R S := by
  choose p hp hstd using fun i ↦ (hT i).exists_span_eq_top
  refine ⟨⟨Set.range fun x : (i : ι) × p i ↦ f x.1 * (IsLocalization.Away.sec (f x.1) x.2.1).1,
    span_range_mul_sec_eq_top f hf T p hp, ?_⟩⟩
  rintro - ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩
  have : IsLocalization.Away (algebraMap S (T i) (IsLocalization.Away.sec (f i) x).1)
      (Localization.Away x) :=
    IsLocalization.Away.of_associated (IsLocalization.Away.associated_sec_fst (f i) x).symm
  have : IsLocalization.Away (f i * (IsLocalization.Away.sec (f i) x).1)
      (Localization.Away x) :=
    IsLocalization.Away.mul' (T i) (Localization.Away x) (f i) _
  have := hstd i x hx
  exact .of_algEquiv
    ((IsLocalization.algEquiv (Submonoid.powers (f i * (IsLocalization.Away.sec (f i) x).1))
      (Localization.Away x) _).restrictScalars R)

/-- A syntomic algebra of relative dimension `n` is flat over its base ring. -/
theorem flat [h : IsSyntomicOfRelativeDimension n R S] : Module.Flat R S :=
  let ⟨s, hs, hst⟩ := h.1
  Module.flat_of_isLocalized_span S S s hs (fun r ↦ Localization.Away r.1)
    (fun r ↦ Algebra.linearMap S (Localization.Away r.1)) fun r ↦ (hst r.1 r.2).flat

/-- A syntomic algebra of relative dimension `n` is of finite presentation over its base ring. -/
theorem finitePresentation [h : IsSyntomicOfRelativeDimension n R S] :
    FinitePresentation R S :=
  let ⟨s, hs, hst⟩ := h.1
  FinitePresentation.of_span_eq_top_target s hs fun t ht ↦ (hst t ht).finitePresentation

/-- Syntomic algebras of relative dimension `n` are invariant under `R`-algebra isomorphism. -/
theorem of_algEquiv {S' : Type w} [CommRing S'] [Algebra R S']
    [h : IsSyntomicOfRelativeDimension n R S] (e : S ≃ₐ[R] S') :
    IsSyntomicOfRelativeDimension n R S' := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨e '' s, by rw [← Ideal.map_span, hs, Ideal.map_top], ?_⟩⟩
  rintro - ⟨a, ha, rfl⟩
  have := hst a ha
  exact .of_algEquiv (localizationAwayAlgEquivOfAlgEquiv e a)

/-- Syntomic algebras of relative dimension `n` are stable under arbitrary base change. -/
instance baseChange (T : Type w) [CommRing T] [Algebra R T]
    [h : IsSyntomicOfRelativeDimension n R S] :
    IsSyntomicOfRelativeDimension n T (T ⊗[R] S) := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨TensorProduct.includeRight '' s,
    by rw [← Ideal.map_span, hs, Ideal.map_top], ?_⟩⟩
  rintro - ⟨g, hg, rfl⟩
  have := hst g hg
  exact .of_algEquiv (IsLocalization.Away.tensorProductEquivTMulRight R T g (Localization.Away g))

variable (S) in
/-- A localization away from one element is syntomic of relative dimension zero. -/
theorem localization_away (r : R) [IsLocalization.Away r S] : IsSyntomicOfRelativeDimension 0 R S :=
  have := TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.localization_away S r
  inferInstance

/-- Localizing a syntomic `R`-algebra of relative dimension `n` away from `g ∈ S` preserves
syntomicity and relative dimension `n`. -/
theorem trans_localization_away (T : Type w) [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [h : IsSyntomicOfRelativeDimension n R S]
    (g : S) [IsLocalization.Away g T] :
    IsSyntomicOfRelativeDimension n R T := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨algebraMap S T '' s, by rw [← Ideal.map_span, hs, Ideal.map_top], ?_⟩⟩
  rintro - ⟨a, ha, rfl⟩
  let _ : Algebra (Localization.Away a) (Localization.Away (algebraMap S T a)) :=
    (IsLocalization.Away.map _ _ (algebraMap S T) a).toAlgebra
  obtain ⟨_, _⟩ := isLocalizationAway_comp_map (R := R) a g (T := T)
  have := hst a ha
  exact TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans_localization_away
    (algebraMap S (Localization.Away a) g)

/-- An algebra that is syntomic of relative dimension `n` over `R[1/r]` is syntomic of relative
dimension `n` over `R`. -/
theorem localization_away_trans {T : Type w} [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (r : R) [IsLocalization.Away r S]
    [h : IsSyntomicOfRelativeDimension n S T] :
    IsSyntomicOfRelativeDimension n R T := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨s, hs, fun t ht ↦ ?_⟩⟩
  have := hst t ht
  have : IsScalarTower R S (Localization.Away t) := IsScalarTower.to₁₂₄ R S T _
  exact TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.localization_away_trans (S := S) r

attribute [local instance] isScalarTower_localizationAlgebra in
variable (R S) in
/-- Syntomic algebras of relative dimensions `n` and `m` compose to a syntomic algebra of relative
dimension `n + m`. -/
theorem trans (T : Type w) [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [IsSyntomicOfRelativeDimension n R S]
    [IsSyntomicOfRelativeDimension m S T] :
    IsSyntomicOfRelativeDimension (n + m) R T := by
  let s : Set S :=
    {g : S | TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away g)}
  let T' (g : S) := Localization.Away (algebraMap S T g)
  let _ (g : S) : Algebra (Localization.Away g) (T' g) := localizationAlgebra (.powers g) T
  let T'' (g : S) (x : T) := Localization.Away (algebraMap T (T' g) x)
  let t (g : S) : Set T :=
    {x : T | TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension m
      (Localization.Away g) (T'' g x)}
  let ι := Σ i : s, t i.1
  have h : Ideal.span (Set.range fun i : ι ↦ algebraMap S T i.1 * i.2) = ⊤ :=
    mul_span_eq_top (span_eq_top n R S) (span_eq_top m S T) fun g hg x hx ↦
      have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension m S (Localization.Away x) := hx
      Ideal.subset_span ⟨⟨⟨g, hg⟩, ⟨x,
        (TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.baseChange
          (n := m) (R := S) (S := Localization.Away x) (Localization.Away g)).of_algEquiv
          (localizationAwayCommAlgEquiv g x)⟩⟩, rfl⟩
  have (i : ι) : IsLocalization.Away (algebraMap S T i.1.1 * i.2.1) (T'' i.1.1 i.2.1) :=
    IsLocalization.Away.mul' (T' i.1.1) (T'' i.1.1 i.2.1) (algebraMap S T i.1.1) i.2.1
  refine of_span_range_eq_top _ h (fun i : ι ↦ T'' i.1.1 i.2.1) fun i ↦ ?_
  have : IsScalarTower R (Localization.Away i.1.1) (T' i.1.1) := IsScalarTower.to₁₃₄ _ S _ _
  have : IsScalarTower R (Localization.Away i.1.1) (T'' i.1.1 i.2.1) :=
    IsScalarTower.to₁₂₄ R (Localization.Away i.1.1) (T' i.1.1) (T'' i.1.1 i.2.1)
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R (Localization.Away i.1.1) :=
    i.1.2
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension m (Localization.Away i.1.1)
      (T'' i.1.1 i.2.1) := i.2.2
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension (n + m) R (T'' i.1.1 i.2.1) :=
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.trans
      (R := R) (S := Localization.Away i.1.1) (T := T'' i.1.1 i.2.1)
  infer_instance

end Algebra.IsSyntomicOfRelativeDimension

/-! ### General syntomic algebras and ring homomorphisms -/

namespace Algebra

/-- An `R`-algebra `S` is **syntomic** if `Spec S` is covered by principal open subsets `D(t)`
(`Ideal.span s = ⊤`) whose coordinate rings `S[1/t]` are standard syntomic over `R` (with possibly
varying relative dimensions across different open charts). -/
class IsSyntomic (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- Principal open cover of `S` by standard syntomic `R`-algebras. -/
  exists_span_eq_top :
    ∃ (s : Set S), Ideal.span s = ⊤ ∧
      ∀ t ∈ s, IsStandardSyntomic R (Localization.Away t)

/-- Characterization of `Algebra.IsSyntomic` via principal open covers by standard syntomic
charts. -/
@[simp, grind =]
theorem isSyntomic_iff (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] :
    IsSyntomic R S ↔
      ∃ (s : Set S), Ideal.span s = ⊤ ∧
        ∀ t ∈ s, IsStandardSyntomic R (Localization.Away t) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every syntomic algebra of fixed relative dimension `n` is syntomic. -/
theorem IsSyntomicOfRelativeDimension.isSyntomic (n : ℕ) {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [h : IsSyntomicOfRelativeDimension n R S] :
    IsSyntomic R S :=
  let ⟨s, hs, hst⟩ := h.1; ⟨⟨s, hs, fun t ht ↦ ⟨⟨n, hst t ht⟩⟩⟩⟩

namespace IsSyntomic

section Basic

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Explicit dimension bridge from `Algebra.IsSyntomicOfRelativeDimension n R S` to
`Algebra.IsSyntomic R S`. -/
theorem of_isSyntomicOfRelativeDimension (n : ℕ) [IsSyntomicOfRelativeDimension n R S] :
    IsSyntomic R S :=
  IsSyntomicOfRelativeDimension.isSyntomic n

/-- Every syntomic algebra of relative dimension zero is syntomic. -/
instance (priority := 100) instOfZero [IsSyntomicOfRelativeDimension 0 R S] :
    IsSyntomic R S :=
  of_isSyntomicOfRelativeDimension 0

/-- Every syntomic algebra of relative dimension one is syntomic. -/
instance (priority := 100) instOfOne [IsSyntomicOfRelativeDimension 1 R S] :
    IsSyntomic R S :=
  of_isSyntomicOfRelativeDimension 1

/-- Every standard syntomic algebra is syntomic. -/
instance (priority := 100) of_isStandardSyntomic [IsStandardSyntomic R S] :
    IsSyntomic R S where
  exists_span_eq_top := ⟨{1}, Ideal.span_singleton_one, fun t ht ↦ by
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact IsStandardSyntomic.trans_localization_away (S := S)
      (T := Localization.Away (1 : S)) (1 : S)⟩

variable (R S) in
/-- Elements `g : S` with `S[1/g]` standard syntomic over `R` span the unit ideal of `S`. -/
theorem span_eq_top [h : IsSyntomic R S] :
    Ideal.span {g : S | IsStandardSyntomic R (Localization.Away g)} = ⊤ := by
  obtain ⟨s, hs, hst⟩ := h.1
  rw [_root_.eq_top_iff, ← hs, Ideal.span_le]
  exact fun g hg ↦ Ideal.subset_span (hst g hg)

/-- Target locality of `Algebra.IsSyntomic` along localization-away covers. -/
theorem of_span_range_eq_top {ι : Type*} (f : ι → S) (hf : Ideal.span (Set.range f) = ⊤)
    (T : ι → Type*) [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)] [∀ i, Algebra S (T i)]
    [∀ i, IsScalarTower R S (T i)] [∀ i, IsLocalization.Away (f i) (T i)]
    (hT : ∀ i, IsSyntomic R (T i)) :
    IsSyntomic R S := by
  choose p hp hstd using fun i ↦ (hT i).exists_span_eq_top
  refine ⟨⟨Set.range fun x : (i : ι) × p i ↦ f x.1 * (IsLocalization.Away.sec (f x.1) x.2.1).1,
    span_range_mul_sec_eq_top f hf T p hp, ?_⟩⟩
  rintro - ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩
  have : IsLocalization.Away (algebraMap S (T i) (IsLocalization.Away.sec (f i) x).1)
      (Localization.Away x) :=
    IsLocalization.Away.of_associated (IsLocalization.Away.associated_sec_fst (f i) x).symm
  have : IsLocalization.Away (f i * (IsLocalization.Away.sec (f i) x).1)
      (Localization.Away x) :=
    IsLocalization.Away.mul' (T i) (Localization.Away x) (f i) _
  have := hstd i x hx
  exact .of_algEquiv
    ((IsLocalization.algEquiv (Submonoid.powers (f i * (IsLocalization.Away.sec (f i) x).1))
      (Localization.Away x) _).restrictScalars R)

/-- Every syntomic algebra is flat over its base ring. -/
theorem flat [h : IsSyntomic R S] : Module.Flat R S :=
  let ⟨s, hs, hst⟩ := h.1
  Module.flat_of_isLocalized_span S S s hs (fun r ↦ Localization.Away r.1)
    (fun r ↦ Algebra.linearMap S (Localization.Away r.1)) fun r ↦ (hst r.1 r.2).flat

/-- Every syntomic algebra is of finite presentation over its base ring. -/
theorem finitePresentation [h : IsSyntomic R S] : FinitePresentation R S :=
  let ⟨s, hs, hst⟩ := h.1
  FinitePresentation.of_span_eq_top_target s hs fun t ht ↦ (hst t ht).finitePresentation

/-- Syntomic algebras are invariant under `R`-algebra isomorphism. -/
theorem of_algEquiv {S' : Type w} [CommRing S'] [Algebra R S']
    [h : IsSyntomic R S] (e : S ≃ₐ[R] S') :
    IsSyntomic R S' := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨e '' s, by rw [← Ideal.map_span, hs, Ideal.map_top], ?_⟩⟩
  rintro - ⟨a, ha, rfl⟩
  have := hst a ha
  exact .of_algEquiv (localizationAwayAlgEquivOfAlgEquiv e a)

/-- Syntomic algebras are stable under arbitrary base change. -/
instance baseChange (T : Type w) [CommRing T] [Algebra R T] [h : IsSyntomic R S] :
    IsSyntomic T (T ⊗[R] S) := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨TensorProduct.includeRight '' s,
    by rw [← Ideal.map_span, hs, Ideal.map_top], ?_⟩⟩
  rintro - ⟨g, hg, rfl⟩
  have := hst g hg
  exact .of_algEquiv (IsLocalization.Away.tensorProductEquivTMulRight R T g (Localization.Away g))

variable (S) in
/-- A localization away from one element is syntomic over its base ring. -/
theorem localization_away (r : R) [IsLocalization.Away r S] : IsSyntomic R S :=
  have := IsStandardSyntomic.localization_away S r
  inferInstance

/-- Localizing a syntomic `R`-algebra `S` away from any `g ∈ S` yields a syntomic `R`-algebra. -/
theorem trans_localization_away (T : Type w) [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [h : IsSyntomic R S] (g : S) [IsLocalization.Away g T] :
    IsSyntomic R T := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨algebraMap S T '' s, by rw [← Ideal.map_span, hs, Ideal.map_top], ?_⟩⟩
  rintro - ⟨a, ha, rfl⟩
  let _ : Algebra (Localization.Away a) (Localization.Away (algebraMap S T a)) :=
    (IsLocalization.Away.map _ _ (algebraMap S T) a).toAlgebra
  obtain ⟨_, _⟩ := isLocalizationAway_comp_map (R := R) a g (T := T)
  have := hst a ha
  exact IsStandardSyntomic.trans_localization_away (algebraMap S (Localization.Away a) g)

/-- An algebra that is syntomic over `R[1/r]` is syntomic over `R`. -/
theorem localization_away_trans {T : Type w} [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (r : R) [IsLocalization.Away r S] [h : IsSyntomic S T] :
    IsSyntomic R T := by
  obtain ⟨s, hs, hst⟩ := h.1
  refine ⟨⟨s, hs, fun t ht ↦ ?_⟩⟩
  have := hst t ht
  have : IsScalarTower R S (Localization.Away t) := IsScalarTower.to₁₂₄ R S T _
  exact IsStandardSyntomic.localization_away_trans (S := S) r

attribute [local instance] isScalarTower_localizationAlgebra in
variable (R S) in
/-- Syntomic algebras are closed under composition of scalar towers. -/
theorem trans (T : Type w) [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [IsSyntomic R S] [IsSyntomic S T] :
    IsSyntomic R T := by
  let s : Set S := {g : S | IsStandardSyntomic R (Localization.Away g)}
  let T' (g : S) := Localization.Away (algebraMap S T g)
  let _ (g : S) : Algebra (Localization.Away g) (T' g) := localizationAlgebra (.powers g) T
  let T'' (g : S) (x : T) := Localization.Away (algebraMap T (T' g) x)
  let t (g : S) : Set T := {x : T | IsStandardSyntomic (Localization.Away g) (T'' g x)}
  let ι := Σ i : s, t i.1
  have h : Ideal.span (Set.range fun i : ι ↦ algebraMap S T i.1 * i.2) = ⊤ :=
    mul_span_eq_top (span_eq_top R S) (span_eq_top S T) fun g hg x hx ↦
      have : IsStandardSyntomic S (Localization.Away x) := hx
      Ideal.subset_span ⟨⟨⟨g, hg⟩, ⟨x,
        (IsStandardSyntomic.baseChange
          (R := S) (S := Localization.Away x) (Localization.Away g)).of_algEquiv
          (localizationAwayCommAlgEquiv g x)⟩⟩, rfl⟩
  have (i : ι) : IsLocalization.Away (algebraMap S T i.1.1 * i.2.1) (T'' i.1.1 i.2.1) :=
    IsLocalization.Away.mul' (T' i.1.1) (T'' i.1.1 i.2.1) (algebraMap S T i.1.1) i.2.1
  refine of_span_range_eq_top _ h (fun i : ι ↦ T'' i.1.1 i.2.1) fun i ↦ ?_
  have : IsScalarTower R (Localization.Away i.1.1) (T' i.1.1) := IsScalarTower.to₁₃₄ _ S _ _
  have : IsScalarTower R (Localization.Away i.1.1) (T'' i.1.1 i.2.1) :=
    IsScalarTower.to₁₂₄ R (Localization.Away i.1.1) (T' i.1.1) (T'' i.1.1 i.2.1)
  have : IsStandardSyntomic R (Localization.Away i.1.1) := i.1.2
  have : IsStandardSyntomic (Localization.Away i.1.1) (T'' i.1.1 i.2.1) := i.2.2
  have : IsStandardSyntomic R (T'' i.1.1 i.2.1) :=
    IsStandardSyntomic.trans R (Localization.Away i.1.1) (T'' i.1.1 i.2.1)
  infer_instance

/-- Every smooth `R`-algebra is syntomic over `R` (Stacks Tag 00TA). -/
instance (priority := 100) of_smooth [Smooth R S] : IsSyntomic R S := by
  obtain ⟨s, hs, hst⟩ := Smooth.exists_span_eq_top_isStandardSmooth R S
  exact ⟨⟨s, hs, fun x hx ↦
    have := hst x hx
    inferInstance⟩⟩

end Basic

end IsSyntomic

end Algebra

namespace RingHom

/-- A ring homomorphism `f : R →+* S` is **syntomic** if `S` is a syntomic `R`-algebra via
`f.toAlgebra`. -/
def IsSyntomic {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.IsSyntomic R S _ _ f.toAlgebra

/-- Unfolding characterization of `RingHom.IsSyntomic`. -/
theorem isSyntomic_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) :
    f.IsSyntomic ↔ @Algebra.IsSyntomic R S _ _ f.toAlgebra :=
  Iff.rfl

/-- The ring-homomorphism and algebra notions of syntomicity agree on `algebraMap R S`. -/
@[simp, grind =]
theorem isSyntomic_algebraMap {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).IsSyntomic ↔ Algebra.IsSyntomic R S := by
  rw [isSyntomic_iff, toAlgebra_algebraMap]

/-- Same-universe characterization of `RingHom.IsSyntomic` as `RingHom.Locally
RingHom.IsStandardSyntomic`. -/
theorem isSyntomic_iff_locally {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    f.IsSyntomic ↔ Locally IsStandardSyntomic f := by
  let _ := f.toAlgebra
  refine ⟨fun ⟨s, hs, hst⟩ ↦ ⟨s, hs, fun t ht ↦ ?_⟩,
    fun ⟨s, hs, hst⟩ ↦ ⟨⟨s, hs, fun t ht ↦ ?_⟩⟩⟩
  · change IsStandardSyntomic ((algebraMap S (Localization.Away t)).comp (algebraMap R S))
    rw [← IsScalarTower.algebraMap_eq R S, isStandardSyntomic_algebraMap]
    exact hst t ht
  · rw [← isStandardSyntomic_algebraMap, IsScalarTower.algebraMap_eq R S]
    exact hst t ht

/-- Every smooth ring homomorphism is syntomic (Stacks Tag 00TA). -/
theorem Smooth.isSyntomic {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Smooth) : f.IsSyntomic := by
  let _ := f.toAlgebra
  have : Algebra.Smooth R S := hf.toAlgebra
  rw [isSyntomic_iff]
  infer_instance

private lemma isSyntomic_eq_locally :
    (@IsSyntomic.{u, u}) =
      fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) ↦
        Locally (@IsStandardSyntomic.{u, u}) f := by
  ext R S _ _ f
  exact isSyntomic_iff_locally f

/-- Being syntomic is a local property of ring homomorphisms on both source and target. -/
theorem isSyntomic_propertyIsLocal : PropertyIsLocal (@IsSyntomic.{u, u}) := by
  rw [isSyntomic_eq_locally]
  exact locally_propertyIsLocal
    isStandardSyntomic_isStableUnderBaseChange.localizationPreserves.away
    isStandardSyntomic_stableUnderCompositionWithLocalizationAway

/-- Being syntomic is stable under composition of ring homomorphisms. -/
theorem isSyntomic_stableUnderComposition : StableUnderComposition (@IsSyntomic.{u, u}) := by
  rw [isSyntomic_eq_locally]
  exact locally_stableUnderComposition isStandardSyntomic_respectsIso
    isStandardSyntomic_localizationPreserves isStandardSyntomic_stableUnderComposition

/-- Being syntomic is stable under arbitrary base change of ring homomorphisms. -/
theorem isSyntomic_isStableUnderBaseChange : IsStableUnderBaseChange (@IsSyntomic.{u, u}) := by
  rw [isSyntomic_eq_locally]
  exact locally_isStableUnderBaseChange isStandardSyntomic_respectsIso
    isStandardSyntomic_isStableUnderBaseChange

end RingHom
