module

public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.Basic

/-!
# Algebraic Haar Measure, Modular Character, Pro-Order Invertibility, and Elementary Sections

This module develops `R`-valued algebraic Haar volumes, algebraic modular characters on
topological groups equipped with a compact open subgroup `U₀` whose pro-order is invertible in `R`,
and elementary sections `F_{v, U}` of compact smooth induction from a subgroup `K ≤ H`.

Given a commutative ring `R`, a topological group `H`, and an open subgroup `U₀` satisfying
`OpenSubgroup.IsProOrderInvertible R U₀`, every compact open subgroup `U ≤ H` receives an
`R`-valued volume `OpenSubgroup.algHaarVol U₀ hU₀ U hU` normalized by `vol(U₀) = 1` and satisfying
index multiplicativity `vol(U) = [U : V] * vol(V)` for `V ≤ U`. Conjugation rescales volumes by
the algebraic modular character `OpenSubgroup.algModularChar U₀ hU₀ : H →* Rˣ`, which is
independent of `U₀` and restricts to open subgroups `L ≤ H`. In addition, for any subgroup `K ≤ H`
and representation `τ` of `K` on `V`, `Representation.compactSmoothIndSection K τ v U hU hv`
constructs the elementary section `F_{v, U}` supported on `K U`, together with its `K`-translation,
normal-refinement, and finite double-coset spanning formulas.

## Main declarations

* `Subgroup.instNonarchimedeanGroup`: every subgroup of a nonarchimedean group is nonarchimedean in
  the subspace topology.
* `OpenSubgroup.IsProOrderInvertible`, `OpenSubgroup.IsProOrderInvertible.mono`,
  `OpenSubgroup.IsProOrderInvertible.conj`, `OpenSubgroup.IsProOrderInvertible.comap_open`,
  `OpenSubgroup.IsProOrderInvertible.comap_closed`,
  `OpenSubgroup.isProOrderInvertible_of_charZero`: pro-order invertibility and stability.
* `OpenSubgroup.algHaarVol`, `OpenSubgroup.algHaarVol_self`,
  `OpenSubgroup.algHaarVol_eq_index_mul`, `OpenSubgroup.algHaarVol_isUnit_of_isProOrderInvertible`,
  `OpenSubgroup.algHaarVol_isUnit_of_le`, `OpenSubgroup.algModularChar`,
  `OpenSubgroup.algModularChar_comp_openSubgroup`, `OpenSubgroup.IsAlgUnimodular`: normalized
  `R`-valued algebraic Haar volume, modular character, and unimodularity.
* `Subgroup.relIndex_eq_mul_map_ker`: relative-index multiplicativity `[K : W] = [f(K) : f(W)] *
  [K ∩ ker f : W ∩ ker f]` across any group homomorphism `f : G →* Q`.
* `OpenSubgroup.isProOrderInvertible_comap_equiv`, `OpenSubgroup.isProOrderInvertible_map_open`,
  `OpenSubgroup.algAutoModulus`, `OpenSubgroup.topConjAut`, `OpenSubgroup.algAutoModulus_conj`,
  `OpenSubgroup.algAutoModulus_eq_of_isProOrderInvertible`,
  `OpenSubgroup.algAutoModulus_equiv_congr`, `OpenSubgroup.algAutoModulus_exact`:
  automorphism modulus `[α(K) : K]`, lattice-index transport, and exact-sequence modulus
  factorization.
* `Representation.compactSmoothIndSection`, `Representation.compactSmoothIndSection_map_k`,
  `Representation.compactSmoothIndSection_refinement`, `Representation.doubleCosetSetoid`,
  `Representation.finite_image_doubleCoset_support`,
  `Representation.compactSmoothInd_eq_finsum_doubleCoset`: elementary sections `F_{v, U}`,
  `K`-translation, normal refinement, and finite double-coset spanning decomposition.
-/

public section

open scoped Pointwise Topology

/-- Every subgroup of a nonarchimedean group is a nonarchimedean group in the subspace topology. -/
instance Subgroup.instNonarchimedeanGroup {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (K : Subgroup G) : NonarchimedeanGroup K where
  is_nonarchimedean U hU := by
    rw [nhds_induced] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨V, hVW⟩ := NonarchimedeanGroup.is_nonarchimedean W hW
    exact ⟨V.comap K.subtype continuous_subtype_val, fun _ hx ↦ hWU (hVW hx)⟩

/-! ### Pro-order invertibility, algebraic Haar volume, and modular character -/

namespace OpenSubgroup

section ConjHelpers

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Membership in a conjugate open subgroup `U.comap (MulAut.conj h)`. -/
@[simp, grind =]
theorem mem_comap_conj (U : OpenSubgroup H) (h x : H) :
    x ∈ U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h) ↔
      h * x * h⁻¹ ∈ U := by
  change (MulAut.conj h) x ∈ U ↔ _; rw [MulAut.conj_apply]

/-- Membership in `U.comap (MulAut.conj h⁻¹)` (i.e. `h U h⁻¹`). -/
@[grind =]
theorem mem_comap_conj_inv (U : OpenSubgroup H) (h x : H) :
    x ∈ U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹) ↔
      h⁻¹ * x * h ∈ U := by
  rw [mem_comap_conj, inv_inv]

/-- Composition law for conjugating an open subgroup. -/
@[simp]
theorem comap_conj_comp (U : OpenSubgroup H) (g h : H) :
    (U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)).comap
        (MulAut.conj g : H →* H) (IsTopologicalGroup.continuous_conj g) =
      U.comap (MulAut.conj (h * g) : H →* H) (IsTopologicalGroup.continuous_conj (h * g)) := by
  ext x; simp only [mem_comap_conj, mul_inv_rev, mul_assoc]

/-- Conjugating an open subgroup by `1` is the identity. -/
theorem comap_conj_one (U : OpenSubgroup H) :
    U.comap (MulAut.conj (1 : H) : H →* H) (IsTopologicalGroup.continuous_conj 1) = U := by
  ext x; simp only [mem_comap_conj, one_mul, inv_one, mul_one]

/-- Conjugating a compact open subgroup preserves compactness. -/
theorem isCompact_comap_conj {U : OpenSubgroup H} (hU : IsCompact (U : Set H)) (h : H) :
    IsCompact ((U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h) :
      OpenSubgroup H) : Set H) := by
  have hEq : ((U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h) :
      OpenSubgroup H) : Set H) = (fun y ↦ h⁻¹ * y * h) '' (U : Set H) := by
    ext x; refine ⟨fun hx ↦ ⟨h * x * h⁻¹, (mem_comap_conj U h x).mp hx, by group⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_comap_conj, show h * (h⁻¹ * y * h) * h⁻¹ = y by group]; exact hy
  exact hEq ▸ hU.image ((continuous_const_mul h⁻¹).mul_const h)

private theorem index_comap_conj (U V : OpenSubgroup H) (h : H) :
    ((V.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)).toSubgroup.subgroupOf
      (U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)).toSubgroup).index =
    (V.toSubgroup.subgroupOf U.toSubgroup).index := by
  set Uh := U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)
  set Vh := V.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)
  let e : Uh.toSubgroup ≃* U.toSubgroup :=
    { toFun := fun x ↦ ⟨h * x.1 * h⁻¹, (mem_comap_conj U h x.1).mp x.2⟩
      invFun := fun y ↦ ⟨h⁻¹ * y.1 * h, (mem_comap_conj U h _).mpr
        (by rw [show h * (h⁻¹ * y.1 * h) * h⁻¹ = y.1 by group]; exact y.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by group), right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun x y ↦ Subtype.ext (show h * (x.1 * y.1) * h⁻¹ =
        (h * x.1 * h⁻¹) * (h * y.1 * h⁻¹) by group) }
  have hmap : (Vh.toSubgroup.subgroupOf Uh.toSubgroup).map (e : Uh.toSubgroup →* U.toSubgroup) =
      V.toSubgroup.subgroupOf U.toSubgroup := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_comap_conj V h x.1).mp hx, fun hy ↦ ?_⟩
    refine ⟨e.symm y, (mem_comap_conj V h _).mpr ?_, e.apply_symm_apply y⟩
    change h * (h⁻¹ * y.1 * h) * h⁻¹ ∈ V
    rw [show h * (h⁻¹ * y.1 * h) * h⁻¹ = y.1 by group]; exact hy
  rw [← hmap, Subgroup.index_map_equiv]

end ConjHelpers

section ProOrderInvertible

/-- A compact open subgroup `U₀` of a topological group `H` has pro-order invertible in `R` if `U₀`
is compact and every divisor of the index `[U₀ : V]` of any open subgroup `V ≤ U₀` is a unit in
`R`. -/
def IsProOrderInvertible (R : Type*) [CommRing R] {H : Type*} [Group H] [TopologicalSpace H]
    (U₀ : OpenSubgroup H) : Prop :=
  IsCompact (U₀ : Set H) ∧
    ∀ V : OpenSubgroup H, V ≤ U₀ →
      ∀ d : ℕ, d ∣ (V.toSubgroup.subgroupOf U₀.toSubgroup).index → IsUnit (d : R)

section ProOrderInvertibleLemmas

variable {R H : Type*} [CommRing R] [Group H] [TopologicalSpace H]

/-- Defining equivalence for `OpenSubgroup.IsProOrderInvertible`. -/
@[simp, grind =]
theorem isProOrderInvertible_iff {U₀ : OpenSubgroup H} :
    U₀.IsProOrderInvertible R ↔
      IsCompact (U₀ : Set H) ∧
        ∀ V : OpenSubgroup H, V ≤ U₀ →
          ∀ d : ℕ, d ∣ (V.toSubgroup.subgroupOf U₀.toSubgroup).index → IsUnit (d : R) := Iff.rfl

/-- An open subgroup with `R`-invertible pro-order is compact. -/
theorem IsProOrderInvertible.isCompact {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R) :
    IsCompact (U₀ : Set H) := hU₀.1

/-- The index `[U₀ : V]` of any open subgroup `V ≤ U₀` is a unit in `R`. -/
theorem IsProOrderInvertible.isUnit_index {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R)
    (V : OpenSubgroup H) (hV : V ≤ U₀) :
    IsUnit (((V.toSubgroup.subgroupOf U₀.toSubgroup).index : ℕ) : R) := hU₀.2 V hV _ dvd_rfl

/-- Pro-order invertibility inherits to any smaller open subgroup `U ≤ U₀`. -/
theorem IsProOrderInvertible.mono [IsTopologicalGroup H] {U₀ U : OpenSubgroup H}
    (hU₀ : U₀.IsProOrderInvertible R) (hU : U ≤ U₀) : U.IsProOrderInvertible R :=
  ⟨hU₀.1.of_isClosed_subset U.isClosed hU, fun V hVU d hd ↦ hU₀.2 V (hVU.trans hU) d
    (hd.trans ⟨_, (Subgroup.relIndex_mul_relIndex V.toSubgroup U.toSubgroup U₀.toSubgroup
      hVU hU).symm⟩)⟩

/-- Pro-order invertibility is preserved under conjugation `U₀.comap (MulAut.conj h)`. -/
theorem IsProOrderInvertible.conj [IsTopologicalGroup H] {U₀ : OpenSubgroup H}
    (hU₀ : U₀.IsProOrderInvertible R) (h : H) :
    (U₀.comap (MulAut.conj h : H →* H)
      (IsTopologicalGroup.continuous_conj h)).IsProOrderInvertible R := by
  set U₁ := U₀.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)
  refine ⟨isCompact_comap_conj hU₀.1 h, fun V hVU₁ d hd ↦ ?_⟩
  set V' := V.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)
  have hV'U₀ : V' ≤ U₀ := fun x hx ↦ by
    convert (mem_comap_conj U₀ h _).mp (hVU₁ ((mem_comap_conj_inv V h x).mp hx)) using 1; group
  have hV_eq : V = V'.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h) := by
    rw [comap_conj_comp, inv_mul_cancel, comap_conj_one]
  have hidx : (V.toSubgroup.subgroupOf U₁.toSubgroup).index =
      (V'.toSubgroup.subgroupOf U₀.toSubgroup).index := by
    rw [hV_eq]; exact index_comap_conj U₀ V' h
  exact hU₀.2 V' hV'U₀ d (hidx ▸ hd)

/-- Pro-order invertibility restricts to any open subgroup `L ≤ H`. -/
theorem IsProOrderInvertible.comap_open [IsTopologicalGroup H] {U₀ : OpenSubgroup H}
    (hU₀ : U₀.IsProOrderInvertible R) (L : OpenSubgroup H) :
    (U₀.comap L.toSubgroup.subtype continuous_subtype_val).IsProOrderInvertible R := by
  set U₀L := U₀.comap L.toSubgroup.subtype continuous_subtype_val
  have hcomp : IsCompact (U₀L : Set L.toSubgroup) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' (U₀L : Set L.toSubgroup) = ((U₀ ⊓ L : OpenSubgroup H) : Set H) := by
      ext x; exact ⟨fun ⟨⟨_, hL⟩, hU, h⟩ ↦ h ▸ ⟨hU, hL⟩, fun ⟨hU, hL⟩ ↦ ⟨⟨x, hL⟩, hU, rfl⟩⟩
    exact himg ▸ (hU₀.mono inf_le_left).isCompact
  refine ⟨hcomp, fun V hVU₀L d hd ↦ ?_⟩
  let V' : OpenSubgroup H :=
    ⟨V.toSubgroup.map L.toSubgroup.subtype, L.isOpen.isOpenMap_subtype_val _ V.isOpen⟩
  have hV'le : V' ≤ U₀ ⊓ L := fun _ ⟨y, hy, h⟩ ↦ h ▸ ⟨hVU₀L hy, y.2⟩
  let e : U₀L.toSubgroup ≃* (U₀ ⊓ L : OpenSubgroup H).toSubgroup :=
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hmap : (V.toSubgroup.subgroupOf U₀L.toSubgroup).map (e : U₀L.toSubgroup →* _) =
      V'.toSubgroup.subgroupOf (U₀ ⊓ L : OpenSubgroup H).toSubgroup := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.1, hx, rfl⟩,
      fun ⟨z, hz, hzy⟩ ↦ ⟨⟨z, hVU₀L hz⟩, hz, Subtype.ext hzy⟩⟩
  have hidx : (V.toSubgroup.subgroupOf U₀L.toSubgroup).index =
      (V'.toSubgroup.subgroupOf (U₀ ⊓ L : OpenSubgroup H).toSubgroup).index := by
    rw [← hmap, Subgroup.index_map_equiv]
  exact (hU₀.mono inf_le_left).2 V' hV'le d (hidx ▸ hd)

/-- Pro-order invertibility inherits to any closed subgroup `K ≤ H` of a nonarchimedean topological
group `H`. -/
theorem IsProOrderInvertible.comap_closed [NonarchimedeanGroup H]
    {U₀ : OpenSubgroup H} (hU₀ : U₀.IsProOrderInvertible R) {K : Subgroup H}
    (hK : IsClosed (K : Set H)) :
    (U₀.comap K.subtype continuous_subtype_val).IsProOrderInvertible R := by
  set U₀K := U₀.comap K.subtype continuous_subtype_val
  have hcomp : IsCompact (U₀K : Set K) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' (U₀K : Set K) = (K : Set H) ∩ (U₀ : Set H) := by
      ext x; exact ⟨fun ⟨⟨_, hK'⟩, hU, h⟩ ↦ h ▸ ⟨hK', hU⟩, fun ⟨hK', hU⟩ ↦ ⟨⟨x, hK'⟩, hU, rfl⟩⟩
    exact himg ▸ hU₀.1.inter_left hK
  refine ⟨hcomp, fun V hVU₀K d hd ↦ ?_⟩
  obtain ⟨Ω, hΩ_open, hΩ_eq⟩ := isOpen_induced_iff.mp V.isOpen
  obtain ⟨W', hW'Ω⟩ := NonarchimedeanGroup.is_nonarchimedean Ω
    (hΩ_open.mem_nhds (show (1 : K) ∈ Subtype.val ⁻¹' Ω from hΩ_eq.symm ▸ V.one_mem))
  set W : OpenSubgroup H := W' ⊓ U₀
  set N : Subgroup U₀.toSubgroup := (W.toSubgroup.subgroupOf U₀.toSubgroup).normalCore
  have hN_open : IsOpen (N : Set U₀.toSubgroup) :=
    Representation.isOpen_normalCore_of_isOpen_subgroup hU₀.1 _
      (W.isOpen.preimage continuous_subtype_val)
  have : N.FiniteIndex := Representation.finiteIndex_normalCore_of_isOpen_subgroup hU₀.1 _
    (W.isOpen.preimage continuous_subtype_val)
  have : N.Normal := Subgroup.normalCore_normal _
  set Wnorm : OpenSubgroup H :=
    ⟨N.map U₀.toSubgroup.subtype, U₀.isOpen.isOpenMap_subtype_val _ hN_open⟩
  have hWnorm_sub_N : Wnorm.toSubgroup.subgroupOf U₀.toSubgroup = N := by
    ext y; exact ⟨fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  let WnormK : OpenSubgroup K := Wnorm.comap K.subtype continuous_subtype_val
  have hWnormK_le_V : WnormK ≤ V := fun x hx ↦ by
    rcases hx with ⟨y, hyN, hyx⟩
    have hyW' : (y : H) ∈ W' := (Subgroup.normalCore_le _ hyN).1
    have hyx' : (y : H) = (x : H) := hyx
    exact (SetLike.mem_coe (p := V)).mp (hΩ_eq ▸ hW'Ω (hyx' ▸ hyW'))
  let ι : U₀K.toSubgroup →* U₀.toSubgroup :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let φ : U₀K.toSubgroup →* U₀.toSubgroup ⧸ N := (QuotientGroup.mk' N).comp ι
  have hker : φ.ker = WnormK.toSubgroup.subgroupOf U₀K.toSubgroup := by
    ext x
    simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, OpenSubgroup.mem_toSubgroup]
    refine ⟨fun hxN ↦ ⟨ι x, hxN, rfl⟩, fun hx ↦ ?_⟩
    rcases hx with ⟨y, hyN, hyx⟩
    exact (Subtype.ext hyx : y = ι x) ▸ hyN
  have hdvd₁ : (WnormK.toSubgroup.subgroupOf U₀K.toSubgroup).index ∣ N.index := by
    have : Finite (U₀.toSubgroup ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    rw [← hker, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, Subgroup.index_eq_card]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hdvd₂ : (V.toSubgroup.subgroupOf U₀K.toSubgroup).index ∣
      (WnormK.toSubgroup.subgroupOf U₀K.toSubgroup).index := by
    have hmul : (WnormK.toSubgroup.subgroupOf V.toSubgroup).index *
        (V.toSubgroup.subgroupOf U₀K.toSubgroup).index =
        (WnormK.toSubgroup.subgroupOf U₀K.toSubgroup).index :=
      Subgroup.relIndex_mul_relIndex WnormK.toSubgroup V.toSubgroup U₀K.toSubgroup
        hWnormK_le_V hVU₀K
    exact ⟨_, Nat.mul_comm _ _ ▸ hmul.symm⟩
  exact hU₀.2 Wnorm (fun _ ⟨y, _, hyx⟩ ↦ hyx ▸ y.2) d
    (hWnorm_sub_N ▸ hd.trans (hdvd₂.trans hdvd₁))

end ProOrderInvertibleLemmas

/-- In characteristic zero over a field, every compact open subgroup has invertible pro-order. -/
theorem isProOrderInvertible_of_charZero (R : Type*) [Field R] [CharZero R]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (U₀ : OpenSubgroup H) (hU₀ : IsCompact (U₀ : Set H)) :
    U₀.IsProOrderInvertible R := by
  refine ⟨hU₀, fun V _ d hd ↦ ?_⟩
  have hfin : (V.toSubgroup.subgroupOf U₀.toSubgroup).FiniteIndex :=
    Representation.finiteIndex_of_isOpen_subgroup hU₀ _ (V.isOpen.preimage continuous_subtype_val)
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr fun h ↦
    hfin.index_ne_zero (zero_dvd_iff.mp (h ▸ hd)))

end ProOrderInvertible

/-! ### Algebraic Haar volume and modular character -/

section AlgHaarVol

variable {R H : Type*} [CommRing R] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Normalized `R`-valued algebraic Haar volume of a compact open subgroup `U ≤ H`, normalized so
that `algHaarVol U₀ hU₀ U₀ _ = 1`. -/
noncomputable def algHaarVol (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) : R :=
  let _ : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp hU
  let _ : Finite (U.toSubgroup ⧸ (U₀ ⊓ U).toSubgroup.subgroupOf U.toSubgroup) :=
    ((U₀ ⊓ U).toSubgroup.subgroupOf U.toSubgroup).quotient_finite_of_isOpen
      ((U₀ ⊓ U).isOpen.preimage continuous_subtype_val)
  ((@Fintype.card (U.toSubgroup ⧸ (U₀ ⊓ U).toSubgroup.subgroupOf U.toSubgroup)
      (Fintype.ofFinite _) : ℕ) : R) *
    ((hU₀.isUnit_index (U₀ ⊓ U) inf_le_left).unit⁻¹ : Rˣ)

/-- Index-ratio formula for `OpenSubgroup.algHaarVol`. -/
theorem algHaarVol_def (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) :
    algHaarVol U₀ hU₀ U hU =
      (((U₀ ⊓ U).toSubgroup.subgroupOf U.toSubgroup).index : R) *
        ((hU₀.isUnit_index (U₀ ⊓ U) inf_le_left).unit⁻¹ : Rˣ) := by
  simp only [algHaarVol, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]

private theorem algHaarVol_mul_index (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) :
    algHaarVol U₀ hU₀ U hU * (((U₀ ⊓ U).toSubgroup.subgroupOf U₀.toSubgroup).index : R) =
      (((U₀ ⊓ U).toSubgroup.subgroupOf U.toSubgroup).index : R) := by
  rw [algHaarVol_def, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- The reference compact open subgroup `U₀` has normalized volume `1`. -/
@[simp, grind =]
theorem algHaarVol_self (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (hU : IsCompact (U₀ : Set H)) : algHaarVol U₀ hU₀ U₀ hU = 1 := by
  rw [algHaarVol_def, IsUnit.mul_val_inv]

/-- Index multiplicativity of algebraic Haar volume: `vol(U) = [U : V] * vol(V)` for `V ≤ U`. -/
theorem algHaarVol_eq_index_mul (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {U V : OpenSubgroup H} (hU : IsCompact (U : Set H)) (hV : IsCompact (V : Set H))
    (hVU : V ≤ U) :
    algHaarVol U₀ hU₀ U hU =
      ((V.toSubgroup.subgroupOf U.toSubgroup).index : R) * algHaarVol U₀ hU₀ V hV := by
  set W : OpenSubgroup H := U₀ ⊓ V
  have hmul₁ : (W.toSubgroup.subgroupOf (U₀ ⊓ U).toSubgroup).index *
      ((U₀ ⊓ U).toSubgroup.subgroupOf U₀.toSubgroup).index =
      (W.toSubgroup.subgroupOf U₀.toSubgroup).index :=
    Subgroup.relIndex_mul_relIndex W.toSubgroup (U₀ ⊓ U).toSubgroup U₀.toSubgroup
      (inf_le_inf_left U₀ hVU) inf_le_left
  have hmul₂ : (W.toSubgroup.subgroupOf (U₀ ⊓ U).toSubgroup).index *
      ((U₀ ⊓ U).toSubgroup.subgroupOf U.toSubgroup).index =
      (W.toSubgroup.subgroupOf U.toSubgroup).index :=
    Subgroup.relIndex_mul_relIndex W.toSubgroup (U₀ ⊓ U).toSubgroup U.toSubgroup
      (inf_le_inf_left U₀ hVU) inf_le_right
  have hmul₃ : (W.toSubgroup.subgroupOf V.toSubgroup).index *
      (V.toSubgroup.subgroupOf U.toSubgroup).index =
      (W.toSubgroup.subgroupOf U.toSubgroup).index :=
    Subgroup.relIndex_mul_relIndex W.toSubgroup V.toSubgroup U.toSubgroup inf_le_right hVU
  refine (hU₀.isUnit_index W inf_le_left).mul_right_cancel ?_
  calc algHaarVol U₀ hU₀ U hU * ((W.toSubgroup.subgroupOf U₀.toSubgroup).index : R)
      = algHaarVol U₀ hU₀ U hU * (((U₀ ⊓ U).toSubgroup.subgroupOf U₀.toSubgroup).index : R) *
          ((W.toSubgroup.subgroupOf (U₀ ⊓ U).toSubgroup).index : R) := by
            rw [← hmul₁, Nat.cast_mul, mul_comm ((W.toSubgroup.subgroupOf _).index : R), mul_assoc]
    _ = ((W.toSubgroup.subgroupOf U.toSubgroup).index : R) := by
          rw [algHaarVol_mul_index, mul_comm, ← Nat.cast_mul, hmul₂]
    _ = ((V.toSubgroup.subgroupOf U.toSubgroup).index : R) *
          algHaarVol U₀ hU₀ V hV * ((W.toSubgroup.subgroupOf U₀.toSubgroup).index : R) := by
          rw [← hmul₃, Nat.cast_mul, mul_comm, mul_assoc, algHaarVol_mul_index]

/-- Any open subgroup `U` whose pro-order is invertible in `R` has unit volume in `R`. -/
theorem algHaarVol_isUnit_of_isProOrderInvertible (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) :
    IsUnit (algHaarVol U₀ hU₀ U hU.isCompact) := by
  rw [algHaarVol_def]; exact (hU.isUnit_index (U₀ ⊓ U) inf_le_right).mul (Units.isUnit _)

/-- Any open subgroup `U ≤ U₀` has unit volume in `R`. -/
theorem algHaarVol_isUnit_of_le (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {U : OpenSubgroup H} (hU : U ≤ U₀) (hUc : IsCompact (U : Set H)) :
    IsUnit (algHaarVol U₀ hU₀ U hUc) :=
  algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U (hU₀.mono hU)

/-- Changing the reference compact open subgroup rescales `algHaarVol` by `algHaarVol U₀ hU₀ U₁`.
-/
theorem algHaarVol_change_base (U₀ U₁ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (hU₁ : U₁.IsProOrderInvertible R) (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) :
    algHaarVol U₀ hU₀ U hU =
      algHaarVol U₀ hU₀ U₁ hU₁.isCompact * algHaarVol U₁ hU₁ U hU := by
  set W : OpenSubgroup H := U₀ ⊓ U₁ ⊓ U
  have hWc : IsCompact (W : Set H) := (hU₀.mono (inf_le_left.trans inf_le_left)).isCompact
  have h1 := algHaarVol_eq_index_mul U₀ hU₀ hU hWc inf_le_right
  have h2 := algHaarVol_eq_index_mul U₁ hU₁ hU hWc inf_le_right
  have h3 := algHaarVol_eq_index_mul U₀ hU₀ hU₁.isCompact hWc (inf_le_left.trans inf_le_right)
  have h4 := algHaarVol_eq_index_mul U₁ hU₁ hU₁.isCompact hWc (inf_le_left.trans inf_le_right)
  rw [algHaarVol_self] at h4
  refine (hU₁.isUnit_index W (inf_le_left.trans inf_le_right)).mul_right_cancel ?_
  calc algHaarVol U₀ hU₀ U hU * ((W.toSubgroup.subgroupOf U₁.toSubgroup).index : R)
      = ((W.toSubgroup.subgroupOf U.toSubgroup).index : R) *
          algHaarVol U₀ hU₀ U₁ hU₁.isCompact := by
          rw [h1, mul_assoc, mul_comm (algHaarVol _ _ _ _), ← h3]
    _ = algHaarVol U₀ hU₀ U₁ hU₁.isCompact * algHaarVol U₁ hU₁ U hU *
          ((W.toSubgroup.subgroupOf U₁.toSubgroup).index : R) := by
          rw [h2]; linear_combination ((W.toSubgroup.subgroupOf U.toSubgroup).index : R) *
            algHaarVol U₀ hU₀ U₁ hU₁.isCompact * h4

private theorem algHaarVol_comap_conj_inv_eq (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) (h : H) (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) :
    algHaarVol U₀ hU₀
        (U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹))
        (isCompact_comap_conj hU h⁻¹) =
      algHaarVol U₀ hU₀
        (U₀.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹))
        (hU₀.conj h⁻¹).isCompact *
      algHaarVol U₀ hU₀ U hU := by
  set W : OpenSubgroup H := U₀ ⊓ U
  have hWc : IsCompact (W : Set H) := (hU₀.mono inf_le_left).isCompact
  set Uh := U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)
  set U₀h := U₀.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)
  have h1 := algHaarVol_eq_index_mul U₀ hU₀ (isCompact_comap_conj hU h⁻¹)
    (isCompact_comap_conj hWc h⁻¹) (fun _ hx ↦ hx.2)
  have h2 := algHaarVol_eq_index_mul U₀ hU₀ (hU₀.conj h⁻¹).isCompact
    (isCompact_comap_conj hWc h⁻¹) (fun _ hx ↦ hx.1)
  have h3 := algHaarVol_eq_index_mul U₀ hU₀ hU hWc inf_le_right
  have h4 := algHaarVol_eq_index_mul U₀ hU₀ hU₀.isCompact hWc inf_le_left
  rw [algHaarVol_self] at h4
  refine (hU₀.isUnit_index W inf_le_left).mul_right_cancel ?_
  calc algHaarVol U₀ hU₀ Uh (isCompact_comap_conj hU h⁻¹) *
        ((W.toSubgroup.subgroupOf U₀.toSubgroup).index : R)
      = ((W.toSubgroup.subgroupOf U.toSubgroup).index : R) *
          algHaarVol U₀ hU₀ U₀h (hU₀.conj h⁻¹).isCompact := by
            rw [h1, index_comap_conj U W h⁻¹, mul_assoc,
              mul_comm (algHaarVol _ _ _ _), ← index_comap_conj U₀ W h⁻¹, ← h2]
    _ = algHaarVol U₀ hU₀ U₀h (hU₀.conj h⁻¹).isCompact * algHaarVol U₀ hU₀ U hU *
          ((W.toSubgroup.subgroupOf U₀.toSubgroup).index : R) := by
            rw [h3]; linear_combination ((W.toSubgroup.subgroupOf U.toSubgroup).index : R) *
              algHaarVol U₀ hU₀ U₀h (hU₀.conj h⁻¹).isCompact * h4

/-- The algebraic modular character `δ_H : H →* Rˣ` associated to a compact open subgroup `U₀`
with `R`-invertible pro-order, satisfying `vol(h U h⁻¹) = δ_H(h) * vol(U)`. -/
noncomputable def algModularChar (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R) :
    H →* Rˣ where
  toFun h := (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ _ (hU₀.conj h⁻¹)).unit
  map_one' := by
    apply Units.ext
    rw [(algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ _ (hU₀.conj (1 : H)⁻¹)).unit_spec,
      Units.val_one]
    have hEq : U₀.comap (MulAut.conj (1 : H)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj _) =
        U₀ := by rw [inv_one, comap_conj_one]
    simp only [hEq, algHaarVol_self]
  map_mul' g h := by
    apply Units.ext
    rw [Units.val_mul,
      (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ _ (hU₀.conj (g * h)⁻¹)).unit_spec,
      (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ _ (hU₀.conj g⁻¹)).unit_spec,
      (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ _ (hU₀.conj h⁻¹)).unit_spec]
    have hEq : U₀.comap (MulAut.conj (g * h)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj _) =
        (U₀.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)).comap
          (MulAut.conj g⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj g⁻¹) := by
      rw [comap_conj_comp, mul_inv_rev]
    simpa only [hEq] using algHaarVol_comap_conj_inv_eq U₀ hU₀ g _ (hU₀.conj h⁻¹).isCompact

/-- Unfolding the underlying value of `OpenSubgroup.algModularChar`. -/
theorem algModularChar_apply (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R) (h : H) :
    (algModularChar U₀ hU₀ h : R) =
      algHaarVol U₀ hU₀
        (U₀.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹))
        (hU₀.conj h⁻¹).isCompact :=
  (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ _ (hU₀.conj h⁻¹)).unit_spec

/-- Volume transformation under `h U h⁻¹`: `vol(h U h⁻¹) = δ(h) * vol(U)`. -/
theorem algHaarVol_conj_inv (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R) (h : H)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (hUh : IsCompact ((U.comap (MulAut.conj h⁻¹ : H →* H)
      (IsTopologicalGroup.continuous_conj h⁻¹) : OpenSubgroup H) : Set H)) :
    algHaarVol U₀ hU₀
        (U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)) hUh =
      (algModularChar U₀ hU₀ h : R) * algHaarVol U₀ hU₀ U hU := by
  rw [algModularChar_apply]; exact algHaarVol_comap_conj_inv_eq U₀ hU₀ h U hU

/-- Volume transformation under `h⁻¹ U h`: `δ(h) * vol(h⁻¹ U h) = vol(U)`. -/
theorem algModularChar_mul_algHaarVol_conj (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (h : H) (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (hUh : IsCompact ((U.comap (MulAut.conj h : H →* H)
      (IsTopologicalGroup.continuous_conj h) : OpenSubgroup H) : Set H)) :
    (algModularChar U₀ hU₀ h : R) *
        algHaarVol U₀ hU₀
          (U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)) hUh =
      algHaarVol U₀ hU₀ U hU := by
  have h1 := algHaarVol_conj_inv U₀ hU₀ h
    (U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)) hUh
    (isCompact_comap_conj hUh h⁻¹)
  have hEq : (U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)).comap
      (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹) = U := by
    rw [comap_conj_comp, mul_inv_cancel, comap_conj_one]
  simpa only [hEq] using h1.symm

/-- `algModularChar` is independent of the choice of reference compact open subgroup `U₀`. -/
theorem algModularChar_eq_of_isProOrderInvertible (U₀ U₁ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) (hU₁ : U₁.IsProOrderInvertible R) :
    algModularChar U₀ hU₀ = algModularChar U₁ hU₁ := by
  ext h
  refine (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U₁ hU₁).mul_right_cancel ?_
  rw [← algHaarVol_conj_inv U₀ hU₀ h U₁ hU₁.isCompact (hU₁.conj h⁻¹).isCompact,
    algHaarVol_change_base U₀ U₁ hU₀ hU₁ _ (hU₁.conj h⁻¹).isCompact, algModularChar_apply, mul_comm]

/-- Elements of a compact open subgroup `U` with `R`-invertible pro-order lie in the kernel of
`algModularChar`. -/
theorem algModularChar_apply_of_mem (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {U : OpenSubgroup H} (hU : U.IsProOrderInvertible R) {u : H} (hu : u ∈ U) :
    algModularChar U₀ hU₀ u = 1 := by
  rw [algModularChar_eq_of_isProOrderInvertible U₀ U hU₀ hU]
  apply Units.ext; rw [algModularChar_apply, Units.val_one]
  have hEq : U.comap (MulAut.conj u⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj u⁻¹) = U := by
    ext x; rw [mem_comap_conj_inv]
    exact ⟨fun hx ↦ by simpa [mul_assoc] using U.mul_mem (U.mul_mem hu hx) (U.inv_mem hu),
      fun hx ↦ U.mul_mem (U.mul_mem (U.inv_mem hu) hx) hu⟩
  simp only [hEq, algHaarVol_self]

/-- The kernel of `algModularChar U₀ hU₀` is open in `H` (it contains `U₀`). -/
theorem isOpen_ker_algModularChar (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R) :
    IsOpen ((algModularChar U₀ hU₀).ker : Set H) :=
  (algModularChar U₀ hU₀).ker.isOpen_of_openSubgroup (U := U₀) fun _ hu ↦
    algModularChar_apply_of_mem U₀ hU₀ hU₀ hu

/-- The modular character of an open subgroup `L ≤ H` is the restriction of the modular character
of `H` (`lm stab`). -/
theorem algModularChar_comp_openSubgroup (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (L : OpenSubgroup H) :
    (algModularChar U₀ hU₀).comp L.toSubgroup.subtype =
      algModularChar (U₀.comap L.toSubgroup.subtype continuous_subtype_val) (hU₀.comap_open L) := by
  set U₁ : OpenSubgroup H := U₀ ⊓ L
  have hU₁ : U₁.IsProOrderInvertible R := hU₀.mono inf_le_left
  set U₀L : OpenSubgroup L.toSubgroup := U₀.comap L.toSubgroup.subtype continuous_subtype_val
  have hU₀L : U₀L.IsProOrderInvertible R := hU₀.comap_open L
  rw [algModularChar_eq_of_isProOrderInvertible U₀ U₁ hU₀ hU₁]
  ext l
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, algModularChar_apply, algHaarVol_def]
  set U₁l := U₁.comap (MulAut.conj (l : H)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj _)
  set U₀Ll := U₀L.comap (MulAut.conj l⁻¹ : L.toSubgroup →* _) (IsTopologicalGroup.continuous_conj _)
  have hU₁l_le_L : U₁l ≤ L := fun x hx ↦ by
    simpa [mul_assoc] using L.mul_mem (L.mul_mem l.2 ((mem_comap_conj_inv U₁ _ x).mp hx).2)
      (L.inv_mem l.2)
  let eL : U₀L.toSubgroup ≃* U₁.toSubgroup :=
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  let eLl : U₀Ll.toSubgroup ≃* U₁l.toSubgroup :=
    { toFun := fun x ↦ ⟨x.1.1, (mem_comap_conj_inv U₁ _ _).mpr
        ⟨(mem_comap_conj_inv U₀L l x.1).mp x.2, L.mul_mem (L.mul_mem (L.inv_mem l.2) x.1.2) l.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hU₁l_le_L y.2⟩, (mem_comap_conj_inv U₀L l _).mpr
        ((mem_comap_conj_inv U₁ _ y.1).mp y.2).1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hmap₁ : ((U₀L ⊓ U₀Ll).toSubgroup.subgroupOf U₀L.toSubgroup).map (eL : U₀L.toSubgroup →* _) =
      (U₁ ⊓ U₁l).toSubgroup.subgroupOf U₁.toSubgroup := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨⟨x.2, x.1.2⟩, (eLl ⟨x.1, hx.2⟩).2⟩,
      fun hy ↦ ⟨eL.symm y, ⟨y.2.1, (eLl.symm ⟨y.1, hy.2⟩).2⟩, eL.apply_symm_apply y⟩⟩
  have hmap₂ :
      ((U₀L ⊓ U₀Ll).toSubgroup.subgroupOf U₀Ll.toSubgroup).map (eLl : U₀Ll.toSubgroup →* _) =
      (U₁ ⊓ U₁l).toSubgroup.subgroupOf U₁l.toSubgroup := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨⟨hx.1, x.1.2⟩, (eLl x).2⟩,
      fun hy ↦ ⟨eLl.symm y, ⟨hy.1.1, (eLl.symm y).2⟩, eLl.apply_symm_apply y⟩⟩
  have hidx₁ : ((U₁ ⊓ U₁l).toSubgroup.subgroupOf U₁.toSubgroup).index =
      ((U₀L ⊓ U₀Ll).toSubgroup.subgroupOf U₀L.toSubgroup).index := by
    rw [← hmap₁, Subgroup.index_map_equiv]
  have hidx₂ : ((U₁ ⊓ U₁l).toSubgroup.subgroupOf U₁l.toSubgroup).index =
      ((U₀L ⊓ U₀Ll).toSubgroup.subgroupOf U₀Ll.toSubgroup).index := by
    rw [← hmap₂, Subgroup.index_map_equiv]
  have hunit_eq : ((hU₁.isUnit_index (U₁ ⊓ U₁l) inf_le_left).unit⁻¹ : Rˣ) =
      ((hU₀L.isUnit_index (U₀L ⊓ U₀Ll) inf_le_left).unit⁻¹ : Rˣ) :=
    inv_inj.mpr (Units.ext (by rw [(hU₁.isUnit_index (U₁ ⊓ U₁l) inf_le_left).unit_spec,
      (hU₀L.isUnit_index (U₀L ⊓ U₀Ll) inf_le_left).unit_spec, hidx₁]))
  rw [hidx₂, hunit_eq]

/-- A topological group `H` with compact open subgroup `U₀` of `R`-invertible pro-order is
algebraically unimodular if its algebraic modular character is trivial. -/
def IsAlgUnimodular (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R) : Prop :=
  algModularChar U₀ hU₀ = 1

/-- Defining equivalence for `OpenSubgroup.IsAlgUnimodular`. -/
@[simp, grind =]
theorem isAlgUnimodular_iff (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R) :
    IsAlgUnimodular U₀ hU₀ ↔ algModularChar U₀ hU₀ = 1 := Iff.rfl

/-- Evaluation of `algModularChar` under `IsAlgUnimodular`. -/
theorem IsAlgUnimodular.apply {U₀ : OpenSubgroup H} {hU₀ : U₀.IsProOrderInvertible R}
    (hunim : IsAlgUnimodular U₀ hU₀) (h : H) : algModularChar U₀ hU₀ h = 1 := by
  rw [(isAlgUnimodular_iff U₀ hU₀).mp hunim, MonoidHom.one_apply]

/-- Every discrete group with a compact open subgroup of `R`-invertible pro-order is algebraically
unimodular. -/
theorem isAlgUnimodular_of_discreteTopology [DiscreteTopology H] (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) : IsAlgUnimodular U₀ hU₀ := by
  set Ubot : OpenSubgroup H := ⟨⊥, isOpen_discrete _⟩
  have hUbot : Ubot.IsProOrderInvertible R :=
    hU₀.mono (fun x hx ↦ (Subgroup.mem_bot.mp hx).symm ▸ U₀.one_mem)
  rw [isAlgUnimodular_iff, algModularChar_eq_of_isProOrderInvertible U₀ Ubot hU₀ hUbot]
  ext h; rw [algModularChar_apply, MonoidHom.one_apply, Units.val_one]
  have hEq : Ubot.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹) =
      Ubot := by
    ext x; rw [mem_comap_conj_inv]
    exact ⟨fun hx ↦ Subgroup.mem_bot.mpr (by
        simpa [mul_assoc] using congrArg (fun y ↦ h * y * h⁻¹) (Subgroup.mem_bot.mp hx)),
      fun hx ↦ Subgroup.mem_bot.mpr (by simp [Subgroup.mem_bot.mp hx])⟩
  simp only [hEq, algHaarVol_self]

end AlgHaarVol

end OpenSubgroup

/-- Subgroup relative-index multiplicativity across a group homomorphism `f : G →* Q`: for any
`W ≤ K ≤ G`, `[K : W] = [f(K) : f(W)] * [K ∩ ker f : W ∩ ker f]`. -/
theorem Subgroup.relIndex_eq_mul_map_ker {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    {W K : Subgroup G} (hWK : W ≤ K) :
    W.relIndex K =
      (W.map f).relIndex (K.map f) *
        (W.comap f.ker.subtype).relIndex (K.comap f.ker.subtype) := by
  let fK : K →* Q := f.comp K.subtype
  let W' : Subgroup K := W.subgroupOf K
  let N' : Subgroup K := fK.ker
  have hmul : W'.relIndex (W' ⊔ N') * (W' ⊔ N').index = W'.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have hW'map : W'.map fK = W.map f := by
    ext q
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, fK, MonoidHom.comp_apply,
      Subgroup.coe_subtype, W']
    exact ⟨fun ⟨⟨x, _⟩, hxW, hEq⟩ ↦ ⟨x, hxW, hEq⟩, fun ⟨x, hxW, hEq⟩ ↦ ⟨⟨x, hWK hxW⟩, hxW, hEq⟩⟩
  have hrange : fK.range = K.map f := by ext q; simp [fK]
  have hquotIdx : (W' ⊔ N').index = (W.map f).relIndex (K.map f) := by
    rw [← Subgroup.comap_map_eq fK W', Subgroup.index_comap, hW'map, hrange]
  let j : N' →* (W' ⊔ N' : Subgroup K) :=
    { toFun := fun n ↦ ⟨n.1, Subgroup.mem_sup_right n.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let φ : N' ⧸ (W'.subgroupOf N') → (W' ⊔ N' : Subgroup K) ⧸ (W'.subgroupOf (W' ⊔ N')) :=
    Quotient.lift (fun n ↦ QuotientGroup.mk (j n)) fun n₁ n₂ hrel ↦ by
      refine Quotient.sound ((QuotientGroup.leftRel_apply (s := W'.subgroupOf (W' ⊔ N'))).mpr ?_)
      exact (QuotientGroup.leftRel_apply (s := W'.subgroupOf N')).mp hrel
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ fun n₁ n₂ hEq ↦ ?_
      refine Quotient.sound ((QuotientGroup.leftRel_apply (s := W'.subgroupOf N')).mpr ?_)
      exact (QuotientGroup.leftRel_apply (s := W'.subgroupOf (W' ⊔ N'))).mp (Quotient.exact hEq)
    · intro q
      refine Quotient.inductionOn q fun z ↦ ?_
      have hz : fK z.1 ∈ W'.map fK := by
        have hmem : z.1 ∈ (W'.map fK).comap fK := by
          rw [Subgroup.comap_map_eq]
          exact z.2
        exact hmem
      obtain ⟨w, hwW', hfw⟩ := hz
      have hn : z.1 * w⁻¹ ∈ N' := by
        change fK (z.1 * w⁻¹) = 1
        rw [map_mul, map_inv, hfw, mul_inv_cancel]
      refine ⟨QuotientGroup.mk ⟨z.1 * w⁻¹, hn⟩,
        Quotient.sound ((QuotientGroup.leftRel_apply (s := W'.subgroupOf (W' ⊔ N'))).mpr ?_)⟩
      change ((j ⟨z.1 * w⁻¹, hn⟩)⁻¹ * z).1 ∈ W'
      have hval : ((j ⟨z.1 * w⁻¹, hn⟩)⁻¹ * z).1 = w := by
        change (z.1 * w⁻¹)⁻¹ * z.1 = w
        group
      rw [hval]
      exact hwW'
  have hkerIdx : W'.relIndex (W' ⊔ N') =
      (W.comap f.ker.subtype).relIndex (K.comap f.ker.subtype) := by
    have hcard : W'.relIndex (W' ⊔ N') = (W'.subgroupOf N').index :=
      (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
    let eN : N' ≃* (K.comap f.ker.subtype) :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    have hmapW : (W'.subgroupOf N').map (eN : N' →* _) =
        (W.comap f.ker.subtype).subgroupOf (K.comap f.ker.subtype) := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨eN.symm y, hy, eN.apply_symm_apply y⟩⟩
    rw [hcard]
    change (W'.subgroupOf N').index =
      ((W.comap f.ker.subtype).subgroupOf (K.comap f.ker.subtype)).index
    rw [← hmapW, Subgroup.index_map_equiv]
  calc W.relIndex K = W'.index := rfl
    _ = (W' ⊔ N').index * W'.relIndex (W' ⊔ N') := by rw [← hmul, mul_comm]
    _ = (W.map f).relIndex (K.map f) *
          (W.comap f.ker.subtype).relIndex (K.comap f.ker.subtype) := by rw [hquotIdx, hkerIdx]

namespace OpenSubgroup

section AutoModulus

/-- Preimage of an `R`-pro-order-invertible compact open subgroup along a topological group
isomorphism `ψ : H₁ ≃ₜ* H₂` has `R`-invertible pro-order. -/
theorem isProOrderInvertible_comap_equiv {R H₁ H₂ : Type*} [CommRing R] [Group H₁] [Group H₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] {U₀ : OpenSubgroup H₂}
    (hU₀ : U₀.IsProOrderInvertible R) (ψ : H₁ ≃ₜ* H₂) :
    (U₀.comap ψ.toMonoidHom ψ.continuous).IsProOrderInvertible R := by
  obtain ⟨hU₀c, hU₀u⟩ := isProOrderInvertible_iff.mp hU₀
  let U₁ := U₀.comap ψ.toMonoidHom ψ.continuous
  rw [isProOrderInvertible_iff]
  have hcomp : IsCompact (U₁ : Set H₁) := by
    have himg : (U₁ : Set H₁) = ψ.symm '' (U₀ : Set H₂) := by
      ext x
      exact ⟨fun hx ↦ ⟨ψ x, hx, ψ.symm_apply_apply x⟩,
        fun ⟨y, hy, hEq⟩ ↦ hEq ▸ (by change ψ (ψ.symm y) ∈ U₀; rwa [ψ.apply_symm_apply])⟩
    exact himg ▸ hU₀c.image ψ.symm.continuous
  refine ⟨hcomp, fun V hVU₁ d hd ↦ ?_⟩
  let V₀ : OpenSubgroup H₂ :=
    ⟨V.toSubgroup.map ψ.toMonoidHom, ψ.toHomeomorph.isOpenMap _ V.isOpen⟩
  have hV₀le : V₀ ≤ U₀ := by rintro _ ⟨x, hx, rfl⟩; exact hVU₁ hx
  let eU : U₁.toSubgroup ≃* U₀.toSubgroup :=
    { toFun := fun x ↦ ⟨ψ x.1, x.2⟩
      invFun := fun y ↦
        ⟨ψ.symm y.1, by change ψ (ψ.symm y.1) ∈ U₀; rw [ψ.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1) }
  have hmap : (V.toSubgroup.subgroupOf U₁.toSubgroup).map (eU : U₁.toSubgroup →* _) =
      V₀.toSubgroup.subgroupOf U₀.toSubgroup := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.1, hx, rfl⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hVU₁ hx⟩, hx, Subtype.ext hxy⟩⟩
  have hidx : (V.toSubgroup.subgroupOf U₁.toSubgroup).index =
      (V₀.toSubgroup.subgroupOf U₀.toSubgroup).index := by
    rw [← hmap, Subgroup.index_map_equiv]
  exact hU₀u V₀ hV₀le d (hidx ▸ hd)

/-- Image of an `R`-pro-order-invertible compact open subgroup along a continuous open group
homomorphism `f : G →* Q` has `R`-invertible pro-order. -/
theorem isProOrderInvertible_map_open {R G Q : Type*} [CommRing R] [Group G] [Group Q]
    [TopologicalSpace G] [TopologicalSpace Q] {K : OpenSubgroup G}
    (hK : K.IsProOrderInvertible R) (f : G →* Q) (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) :
    (⟨K.toSubgroup.map f, hf_open K K.isOpen⟩ : OpenSubgroup Q).IsProOrderInvertible R := by
  obtain ⟨hKc, hKu⟩ := isProOrderInvertible_iff.mp hK
  let Kbar : OpenSubgroup Q := ⟨K.toSubgroup.map f, hf_open K K.isOpen⟩
  rw [isProOrderInvertible_iff]
  refine ⟨hKc.image hf_cont, fun V _ d hd ↦ ?_⟩
  let V' : OpenSubgroup G := (V.comap f hf_cont) ⊓ K
  have hidx : (V.toSubgroup.subgroupOf Kbar.toSubgroup).index =
      (V'.toSubgroup.subgroupOf K.toSubgroup).index := by
    let fK : K.toSubgroup →* Kbar.toSubgroup :=
      { toFun := fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
    have hsurj : Function.Surjective fK := fun ⟨_, x, hx, hEq⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hEq⟩
    have hcomap : (V.toSubgroup.subgroupOf Kbar.toSubgroup).comap fK =
        V'.toSubgroup.subgroupOf K.toSubgroup := by
      ext x; exact ⟨fun hx ↦ ⟨hx, x.2⟩, fun hx ↦ hx.1⟩
    rw [← hcomap, Subgroup.index_comap_of_surjective _ hsurj]
  exact hKu V' inf_le_right d (hidx ▸ hd)

/-- Generalized subgroup index `[α(K) : K] ∈ Rˣ` of a topological group automorphism
`α : H ≃ₜ* H` measured on a compact open subgroup `K` with `R`-invertible pro-order. -/
noncomputable def algAutoModulus {R H : Type*} [CommRing R] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (K : OpenSubgroup H) (hK : K.IsProOrderInvertible R)
    (α : H ≃ₜ* H) : Rˣ :=
  (algHaarVol_isUnit_of_isProOrderInvertible K hK
    (K.comap α.symm.toMonoidHom α.symm.continuous)
    (isProOrderInvertible_comap_equiv hK α.symm)).unit

/-- Coercing `algAutoModulus K hK α` to `R` evaluates `algHaarVol K hK (α(K))`. -/
theorem coe_algAutoModulus {R H : Type*} [CommRing R] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (K : OpenSubgroup H) (hK : K.IsProOrderInvertible R) (α : H ≃ₜ* H) :
    (algAutoModulus K hK α : R) =
      algHaarVol K hK (K.comap α.symm.toMonoidHom α.symm.continuous)
        (isProOrderInvertible_comap_equiv hK α.symm).isCompact :=
  (algHaarVol_isUnit_of_isProOrderInvertible K hK
    (K.comap α.symm.toMonoidHom α.symm.continuous)
    (isProOrderInvertible_comap_equiv hK α.symm)).unit_spec

/-- Topological conjugation automorphism `x ↦ h * x * h⁻¹` as `H ≃ₜ* H`. -/
def topConjAut {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (h : H) :
    H ≃ₜ* H where
  toMulEquiv := MulAut.conj h
  continuous_toFun := IsTopologicalGroup.continuous_conj h
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

/-- On inner conjugation `topConjAut h`, `algAutoModulus` recovers `OpenSubgroup.algModularChar`. -/
theorem algAutoModulus_conj {R H : Type*} [CommRing R] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (K : OpenSubgroup H) (hK : K.IsProOrderInvertible R) (h : H) :
    algAutoModulus K hK (topConjAut h) = algModularChar K hK h := by
  apply Units.ext
  rw [coe_algAutoModulus, algModularChar_apply]
  have hEq : K.comap (topConjAut h).symm.toMonoidHom (topConjAut h).symm.continuous =
      K.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹) := by
    ext x; change h⁻¹ * x * h ∈ K ↔ h⁻¹ * x * h⁻¹⁻¹ ∈ K; rw [inv_inv]
  simp only [hEq]

/-- Independence of `algAutoModulus` from the reference compact open subgroup `K`. -/
theorem algAutoModulus_eq_of_isProOrderInvertible {R H : Type*} [CommRing R] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (K₀ K₁ : OpenSubgroup H)
    (hK₀ : K₀.IsProOrderInvertible R) (hK₁ : K₁.IsProOrderInvertible R) (α : H ≃ₜ* H) :
    algAutoModulus K₀ hK₀ α = algAutoModulus K₁ hK₁ α := by
  set W : OpenSubgroup H := K₀ ⊓ K₁
  have hW : W.IsProOrderInvertible R := hK₀.mono inf_le_left
  suffices ∀ (K : OpenSubgroup H) (hK : K.IsProOrderInvertible R), W ≤ K →
      algAutoModulus K hK α = algAutoModulus W hW α by
    exact (this K₀ hK₀ inf_le_left).trans (this K₁ hK₁ inf_le_right).symm
  intro K hK hWK
  let Kα := K.comap α.symm.toMonoidHom α.symm.continuous
  let Wα := W.comap α.symm.toMonoidHom α.symm.continuous
  have hWKα : Wα ≤ Kα := fun _ hx ↦ hWK hx
  have hidxEq : (Wα.toSubgroup.subgroupOf Kα.toSubgroup).index =
      (W.toSubgroup.subgroupOf K.toSubgroup).index := by
    let eK : Kα.toSubgroup ≃* K.toSubgroup :=
      { toFun := fun x ↦ ⟨α.symm x.1, x.2⟩
        invFun := fun y ↦ ⟨α y.1, by change α.symm (α y.1) ∈ K; rw [α.symm_apply_apply]; exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (α.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (α.symm_apply_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul α.symm x.1 y.1) }
    have hmap : (Wα.toSubgroup.subgroupOf Kα.toSubgroup).map (eK : Kα.toSubgroup →* _) =
        W.toSubgroup.subgroupOf K.toSubgroup := by
      ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
      refine ⟨eK.symm y, ?_, eK.apply_symm_apply y⟩
      change α.symm (α (y : H)) ∈ W; rw [α.symm_apply_apply]; exact hy
    rw [← hmap, Subgroup.index_map_equiv]
  apply Units.ext
  refine (hK.isUnit_index W hWK).mul_right_cancel ?_
  have h1 := algHaarVol_eq_index_mul K hK
    (isProOrderInvertible_comap_equiv hK α.symm).isCompact
    (isProOrderInvertible_comap_equiv hW α.symm).isCompact hWKα
  have h2 := algHaarVol_change_base K W hK hW Wα
    (isProOrderInvertible_comap_equiv hW α.symm).isCompact
  have h3 := algHaarVol_eq_index_mul K hK hK.isCompact hW.isCompact hWK
  rw [algHaarVol_self] at h3
  rw [coe_algAutoModulus, coe_algAutoModulus]
  change algHaarVol K hK Kα _ * ((W.toSubgroup.subgroupOf K.toSubgroup).index : R) =
    algHaarVol W hW Wα _ * ((W.toSubgroup.subgroupOf K.toSubgroup).index : R)
  rw [h1, hidxEq, h2]
  calc ((W.toSubgroup.subgroupOf K.toSubgroup).index : R) *
        (algHaarVol K hK W hW.isCompact *
          algHaarVol W hW Wα (isProOrderInvertible_comap_equiv hW α.symm).isCompact) *
        ((W.toSubgroup.subgroupOf K.toSubgroup).index : R)
      = (((W.toSubgroup.subgroupOf K.toSubgroup).index : R) *
          algHaarVol K hK W hW.isCompact) *
          (algHaarVol W hW Wα (isProOrderInvertible_comap_equiv hW α.symm).isCompact *
            ((W.toSubgroup.subgroupOf K.toSubgroup).index : R)) := by ring
    _ = algHaarVol W hW Wα (isProOrderInvertible_comap_equiv hW α.symm).isCompact *
          ((W.toSubgroup.subgroupOf K.toSubgroup).index : R) := by rw [← h3, one_mul]

/-- **Lattice-index transport**: if `ψ : H₁ ≃ₜ* H₂` intertwines `α₁` and `α₂`, then
`[α₁(K₁) : K₁] = [α₂(N₂) : N₂]` for any compact open subgroups `K₁ ≤ H₁` and `N₂ ≤ H₂` with
`R`-invertible pro-order. -/
theorem algAutoModulus_equiv_congr {R H₁ H₂ : Type*} [CommRing R] [Group H₁] [Group H₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [IsTopologicalGroup H₁] [IsTopologicalGroup H₂]
    (ψ : H₁ ≃ₜ* H₂) {α₁ : H₁ ≃ₜ* H₁} {α₂ : H₂ ≃ₜ* H₂}
    (hcomm : ∀ x, ψ (α₁ x) = α₂ (ψ x))
    (K₁ : OpenSubgroup H₁) (hK₁ : K₁.IsProOrderInvertible R)
    (N₂ : OpenSubgroup H₂) (hN₂ : N₂.IsProOrderInvertible R) :
    algAutoModulus K₁ hK₁ α₁ = algAutoModulus N₂ hN₂ α₂ := by
  let K₁' : OpenSubgroup H₁ := N₂.comap ψ.toMonoidHom ψ.continuous
  have hK₁' : K₁'.IsProOrderInvertible R := isProOrderInvertible_comap_equiv hN₂ ψ
  rw [algAutoModulus_eq_of_isProOrderInvertible K₁ K₁' hK₁ hK₁']
  apply Units.ext
  rw [coe_algAutoModulus, coe_algAutoModulus, algHaarVol_def, algHaarVol_def]
  have hsymm : ∀ y, ψ (α₁.symm y) = α₂.symm (ψ y) := fun y ↦ by
    apply α₂.injective
    rw [α₂.apply_symm_apply, ← hcomm (α₁.symm y), α₁.apply_symm_apply]
  let K₁'α := K₁'.comap α₁.symm.toMonoidHom α₁.symm.continuous
  let N₂α := N₂.comap α₂.symm.toMonoidHom α₂.symm.continuous
  let e₁ : K₁'.toSubgroup ≃* N₂.toSubgroup :=
    { toFun := fun x ↦ ⟨ψ x.1, x.2⟩
      invFun := fun y ↦
        ⟨ψ.symm y.1, by change ψ (ψ.symm y.1) ∈ N₂; rw [ψ.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1) }
  let e₂ : K₁'α.toSubgroup ≃* N₂α.toSubgroup :=
    { toFun := fun x ↦ ⟨ψ x.1, by change α₂.symm (ψ x.1) ∈ N₂; rw [← hsymm x.1]; exact x.2⟩
      invFun := fun y ↦ ⟨ψ.symm y.1, by
        change ψ (α₁.symm (ψ.symm y.1)) ∈ N₂; rw [hsymm, ψ.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1) }
  have hmap₁ : ((K₁' ⊓ K₁'α).toSubgroup.subgroupOf K₁'.toSubgroup).map (e₁ : K₁'.toSubgroup →* _) =
      (N₂ ⊓ N₂α).toSubgroup.subgroupOf N₂.toSubgroup := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.2, (e₂ ⟨x.1, hx.2⟩).2⟩, fun hy ↦ ?_⟩
    exact ⟨e₁.symm y, ⟨(e₁.symm y).2, (e₂.symm ⟨y.1, hy.2⟩).2⟩, e₁.apply_symm_apply y⟩
  have hmap₂ :
      ((K₁' ⊓ K₁'α).toSubgroup.subgroupOf K₁'α.toSubgroup).map (e₂ : K₁'α.toSubgroup →* _) =
        (N₂ ⊓ N₂α).toSubgroup.subgroupOf N₂α.toSubgroup := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hx.1, (e₂ x).2⟩, fun hy ↦ ?_⟩
    exact ⟨e₂.symm y, ⟨(e₁.symm ⟨y.1, hy.1⟩).2, (e₂.symm y).2⟩, e₂.apply_symm_apply y⟩
  have hidx₁ : ((K₁' ⊓ K₁'α).toSubgroup.subgroupOf K₁'.toSubgroup).index =
      ((N₂ ⊓ N₂α).toSubgroup.subgroupOf N₂.toSubgroup).index := by
    rw [← hmap₁, Subgroup.index_map_equiv]
  have hidx₂ : ((K₁' ⊓ K₁'α).toSubgroup.subgroupOf K₁'α.toSubgroup).index =
      ((N₂ ⊓ N₂α).toSubgroup.subgroupOf N₂α.toSubgroup).index := by
    rw [← hmap₂, Subgroup.index_map_equiv]
  have hunit : ((hK₁'.isUnit_index (K₁' ⊓ K₁'α) inf_le_left).unit⁻¹ : Rˣ) =
      ((hN₂.isUnit_index (N₂ ⊓ N₂α) inf_le_left).unit⁻¹ : Rˣ) :=
    inv_inj.mpr (Units.ext (by
      rw [(hK₁'.isUnit_index (K₁' ⊓ K₁'α) inf_le_left).unit_spec,
        (hN₂.isUnit_index (N₂ ⊓ N₂α) inf_le_left).unit_spec, hidx₁]))
  rw [hidx₂, hunit]

private theorem algAutoModulus_mul_relIndex {R H : Type*} [CommRing R] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (U : OpenSubgroup H)
    (hU : U.IsProOrderInvertible R) (β : H ≃ₜ* H) :
    (algAutoModulus U hU β : R) *
        ((U ⊓ U.comap β.symm.toMonoidHom β.symm.continuous).toSubgroup.relIndex U.toSubgroup : R) =
      ((U ⊓ U.comap β.symm.toMonoidHom β.symm.continuous).toSubgroup.relIndex
        (U.comap β.symm.toMonoidHom β.symm.continuous).toSubgroup : R) := by
  rw [coe_algAutoModulus, algHaarVol_def, mul_assoc,
    Subgroup.relIndex, Subgroup.relIndex, IsUnit.val_inv_mul, mul_one]

/-- **Single-step exact-sequence index factorization**: across a continuous open homomorphism
`f : G →* Q`, `algAutoModulus` on `G` equals the product of `algAutoModulus` on the quotient
image `K̄ ≤ Q` and on the kernel slice `K ∩ ker f`. -/
theorem algAutoModulus_exact {R G Q : Type*} [CommRing R] [Group G] [Group Q]
    [TopologicalSpace G] [TopologicalSpace Q] [IsTopologicalGroup G] [IsTopologicalGroup Q]
    (f : G →* Q) (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (α : G ≃ₜ* G) (αBar : Q ≃ₜ* Q) (αKer : f.ker ≃ₜ* f.ker)
    (hfα : ∀ g, f (α g) = αBar (f g))
    (hkerα : ∀ x : f.ker, (αKer x : G) = α x.1)
    (K : OpenSubgroup G) (hK : K.IsProOrderInvertible R)
    (hKN : (K.comap f.ker.subtype continuous_subtype_val).IsProOrderInvertible R) :
    algAutoModulus K hK α =
      algAutoModulus ⟨K.toSubgroup.map f, hf_open K K.isOpen⟩
        (isProOrderInvertible_map_open hK f hf_cont hf_open) αBar *
        algAutoModulus (K.comap f.ker.subtype continuous_subtype_val) hKN αKer := by
  let Kbar : OpenSubgroup Q := ⟨K.toSubgroup.map f, hf_open K K.isOpen⟩
  have hKbar : Kbar.IsProOrderInvertible R := isProOrderInvertible_map_open hK f hf_cont hf_open
  let KN : OpenSubgroup f.ker := K.comap f.ker.subtype continuous_subtype_val
  let Kα : OpenSubgroup G := K.comap α.symm.toMonoidHom α.symm.continuous
  let Kbarα : OpenSubgroup Q := Kbar.comap αBar.symm.toMonoidHom αBar.symm.continuous
  let KNα : OpenSubgroup f.ker := KN.comap αKer.symm.toMonoidHom αKer.symm.continuous
  let W : OpenSubgroup G := K ⊓ Kα
  let Wbar : OpenSubgroup Q := ⟨W.toSubgroup.map f, hf_open W W.isOpen⟩
  have hfαsymm : ∀ g, f (α.symm g) = αBar.symm (f g) := fun g ↦
    αBar.injective (by rw [αBar.apply_symm_apply, ← hfα (α.symm g), α.apply_symm_apply])
  have hkerαsymm : ∀ x : f.ker, (αKer.symm x : G) = α.symm x.1 := fun x ↦ by
    apply α.injective; rw [← hkerα (αKer.symm x), αKer.apply_symm_apply, α.apply_symm_apply]
  have hKα_map : Kα.toSubgroup.map f = Kbarα.toSubgroup := by
    ext q; simp only [Subgroup.mem_map]; refine ⟨fun ⟨g, hg, hfg⟩ ↦ ?_, fun hq ↦ ?_⟩
    · change αBar.symm q ∈ Kbar; rw [← hfg, ← hfαsymm]; exact ⟨α.symm g, hg, rfl⟩
    · obtain ⟨x, hxK, hfx⟩ : ∃ x ∈ K, f x = αBar.symm q := hq
      refine ⟨α x, by change α.symm (α x) ∈ K; rw [α.symm_apply_apply]; exact hxK, ?_⟩
      rw [hfα, hfx, αBar.apply_symm_apply]
  have hKα_ker : Kα.toSubgroup.comap f.ker.subtype = KNα.toSubgroup := by
    ext x; change α.symm x.1 ∈ K ↔ (αKer.symm x).1 ∈ K; rw [hkerαsymm]
  have hW_ker : (K.toSubgroup ⊓ Kα.toSubgroup).comap f.ker.subtype = (KN ⊓ KNα).toSubgroup := by
    ext x; change x.1 ∈ K ∧ α.symm x.1 ∈ K ↔ x.1 ∈ K ∧ (αKer.symm x).1 ∈ K; rw [hkerαsymm]
  have hWbar_le_Kbar : Wbar ≤ Kbar := fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ ⟨x, hx.1, rfl⟩
  have hWbar_le_Kbarα : Wbar ≤ Kbarα := by
    rintro q ⟨x, hx, rfl⟩; change f x ∈ Kbarα.toSubgroup; rw [← hKα_map]; exact ⟨x, hx.2, rfl⟩
  have hWbar_le_inf : Wbar ≤ Kbar ⊓ Kbarα := le_inf hWbar_le_Kbar hWbar_le_Kbarα
  have hrel₁ := Subgroup.relIndex_eq_mul_map_ker f (inf_le_left : W.toSubgroup ≤ K.toSubgroup)
  have hrel₂ := Subgroup.relIndex_eq_mul_map_ker f (inf_le_right : W.toSubgroup ≤ Kα.toSubgroup)
  rw [hW_ker] at hrel₁ hrel₂; rw [hKα_map, hKα_ker] at hrel₂
  have hbar₁ : Wbar.toSubgroup.relIndex Kbar.toSubgroup =
      Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup *
        (Kbar ⊓ Kbarα).toSubgroup.relIndex Kbar.toSubgroup :=
    (Subgroup.relIndex_mul_relIndex _ _ _ hWbar_le_inf inf_le_left).symm
  have hbar₂ : Wbar.toSubgroup.relIndex Kbarα.toSubgroup =
      Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup *
        (Kbar ⊓ Kbarα).toSubgroup.relIndex Kbarα.toSubgroup :=
    (Subgroup.relIndex_mul_relIndex _ _ _ hWbar_le_inf inf_le_right).symm
  have hm_unit : IsUnit ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : ℕ) : R) :=
    (hKbar.mono inf_le_left).isUnit_index Wbar hWbar_le_inf
  have hdenK : IsUnit ((W.toSubgroup.relIndex K.toSubgroup : ℕ) : R) :=
    hK.isUnit_index W inf_le_left
  apply Units.ext
  refine (hm_unit.mul hdenK).mul_right_cancel ?_
  have hvolK := algAutoModulus_mul_relIndex K hK α
  have hvolKbar := algAutoModulus_mul_relIndex Kbar hKbar αBar
  have hvolKN := algAutoModulus_mul_relIndex KN hKN αKer
  change (algAutoModulus K hK α : R) *
      ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
        (W.toSubgroup.relIndex K.toSubgroup : R)) =
    (algAutoModulus Kbar hKbar αBar : R) * (algAutoModulus KN hKN αKer : R) *
      ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
        (W.toSubgroup.relIndex K.toSubgroup : R))
  have hcast₁ : (W.toSubgroup.relIndex K.toSubgroup : R) =
      (Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
        ((Kbar ⊓ Kbarα).toSubgroup.relIndex Kbar.toSubgroup : R) *
        ((KN ⊓ KNα).toSubgroup.relIndex KN.toSubgroup : R) := by
    have h := congrArg (Nat.cast (R := R)) (hrel₁.trans (congrArg (· * _) hbar₁))
    push_cast at h; exact h
  have hcast₂ : (W.toSubgroup.relIndex Kα.toSubgroup : R) =
      (Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
        ((Kbar ⊓ Kbarα).toSubgroup.relIndex Kbarα.toSubgroup : R) *
        ((KN ⊓ KNα).toSubgroup.relIndex KNα.toSubgroup : R) := by
    have h := congrArg (Nat.cast (R := R)) (hrel₂.trans (congrArg (· * _) hbar₂))
    push_cast at h; exact h
  calc (algAutoModulus K hK α : R) *
        ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
          (W.toSubgroup.relIndex K.toSubgroup : R))
      = (Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
          ((algAutoModulus K hK α : R) * (W.toSubgroup.relIndex K.toSubgroup : R)) := by ring
    _ = (Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
          (W.toSubgroup.relIndex Kα.toSubgroup : R) := by rw [hvolK]
    _ = (Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
          ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
            ((algAutoModulus Kbar hKbar αBar : R) *
              ((Kbar ⊓ Kbarα).toSubgroup.relIndex Kbar.toSubgroup : R)) *
            ((algAutoModulus KN hKN αKer : R) *
              ((KN ⊓ KNα).toSubgroup.relIndex KN.toSubgroup : R))) := by
        rw [hcast₂, ← hvolKbar, ← hvolKN]
    _ = (algAutoModulus Kbar hKbar αBar : R) * (algAutoModulus KN hKN αKer : R) *
          ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
            ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
              ((Kbar ⊓ Kbarα).toSubgroup.relIndex Kbar.toSubgroup : R) *
              ((KN ⊓ KNα).toSubgroup.relIndex KN.toSubgroup : R))) := by ring
    _ = (algAutoModulus Kbar hKbar αBar : R) * (algAutoModulus KN hKN αKer : R) *
          ((Wbar.toSubgroup.relIndex (Kbar ⊓ Kbarα).toSubgroup : R) *
            (W.toSubgroup.relIndex K.toSubgroup : R)) := by rw [← hcast₁]

end AutoModulus

end OpenSubgroup

/-! ### Elementary sections, refinement, and double-coset spanning decomposition -/

namespace Representation

open OpenSubgroup

section ElementarySections

variable {A H V : Type*} [CommRing A] [Group H] [TopologicalSpace H]
  [AddCommGroup V] [Module A V]

private noncomputable def compactSmoothIndSectionFun (K : Subgroup H) (τ : Representation A K V)
    (v : V) (U : OpenSubgroup H) (g : H) : V := by
  classical exact if hg : ∃ k : K, (k : H)⁻¹ * g ∈ U then τ hg.choose v else 0

private theorem compactSmoothIndSectionFun_apply_mul (K : Subgroup H) (τ : Representation A K V)
    {v : V} {U : OpenSubgroup H} (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) (k : K) {u : H}
    (hu : u ∈ U) : compactSmoothIndSectionFun K τ v U ((k : H) * u) = τ k v := by
  classical
  have hg : ∃ k' : K, (k' : H)⁻¹ * ((k : H) * u) ∈ U := ⟨k, by simpa using hu⟩
  dsimp only [compactSmoothIndSectionFun]; rw [dite_eq_left hg]
  have hfix := hv (hg.choose⁻¹ * k)
    (by simpa [mul_assoc] using U.mul_mem hg.choose_spec (U.inv_mem hu))
  calc τ hg.choose v = τ hg.choose (τ (hg.choose⁻¹ * k) v) := by rw [hfix]
    _ = τ (hg.choose * (hg.choose⁻¹ * k)) v := by rw [← mul_apply_eq_comp, ← map_mul]
    _ = τ k v := by simp

private theorem compactSmoothIndSectionFun_apply_of_notMem (K : Subgroup H)
    (τ : Representation A K V) (v : V) (U : OpenSubgroup H) {g : H}
    (hg : g ∉ (K : Set H) * (U : Set H)) : compactSmoothIndSectionFun K τ v U g = 0 := by
  classical
  have hnot : ¬ ∃ k : K, (k : H)⁻¹ * g ∈ U := fun ⟨k, hk⟩ ↦
    hg (Set.mem_mul.mpr ⟨k, k.2, (k : H)⁻¹ * g, hk, mul_inv_cancel_left (k : H) g⟩)
  dsimp only [compactSmoothIndSectionFun]; rw [dite_eq_right hnot]

private theorem compactSmoothIndSectionFun_mem (K : Subgroup H) (τ : Representation A K V)
    {v : V} {U : OpenSubgroup H} (hU : IsCompact (U : Set H))
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    compactSmoothIndSectionFun K τ v U ∈ compactSmoothIndSubmodule K τ := by
  refine ⟨⟨fun k₀ g ↦ ?_, U, fun u₀ hu₀ g ↦ ?_⟩, (U : Set H), hU, fun g hg ↦ ?_⟩
  · by_cases hmem : g ∈ (K : Set H) * (U : Set H)
    · rcases Set.mem_mul.mp hmem with ⟨k, hkK, u, huU, rfl⟩
      rw [← mul_assoc, show (k₀ : H) * k = ((k₀ * ⟨k, hkK⟩ : K) : H) from rfl,
        compactSmoothIndSectionFun_apply_mul K τ hv (k₀ * ⟨k, hkK⟩) huU,
        compactSmoothIndSectionFun_apply_mul K τ hv ⟨k, hkK⟩ huU, map_mul, mul_apply_eq_comp]
    · have hmem' : (k₀ : H) * g ∉ (K : Set H) * (U : Set H) := fun h ↦ by
        rcases Set.mem_mul.mp h with ⟨k, hkK, u, huU, heq⟩
        exact hmem (Set.mem_mul.mpr ⟨(k₀ : H)⁻¹ * k, K.mul_mem (K.inv_mem k₀.2) hkK, u, huU,
          by rw [mul_assoc, heq, inv_mul_cancel_left]⟩)
      rw [compactSmoothIndSectionFun_apply_of_notMem K τ v U hmem',
        compactSmoothIndSectionFun_apply_of_notMem K τ v U hmem, map_zero]
  · by_cases hmem : g ∈ (K : Set H) * (U : Set H)
    · rcases Set.mem_mul.mp hmem with ⟨k, hkK, u, huU, rfl⟩
      rw [mul_assoc, compactSmoothIndSectionFun_apply_mul K τ hv ⟨k, hkK⟩ (U.mul_mem huU hu₀),
        compactSmoothIndSectionFun_apply_mul K τ hv ⟨k, hkK⟩ huU]
    · have hmem' : g * u₀ ∉ (K : Set H) * (U : Set H) := fun h ↦ by
        rcases Set.mem_mul.mp h with ⟨k, hkK, u, huU, heq⟩
        exact hmem (Set.mem_mul.mpr ⟨k, hkK, u * u₀⁻¹, U.mul_mem huU (U.inv_mem hu₀),
          by rw [← mul_assoc, heq, mul_inv_cancel_right]⟩)
      rw [compactSmoothIndSectionFun_apply_of_notMem K τ v U hmem',
        compactSmoothIndSectionFun_apply_of_notMem K τ v U hmem]
  · by_contra hnot; exact hg (compactSmoothIndSectionFun_apply_of_notMem K τ v U hnot)

/-- The elementary section `F_{v, U} ∈ compactSmoothIndSubmodule K τ` supported on `K U` and
defined by `F_{v, U}(k * u) = τ k v` for `k : K` and `u ∈ U`. -/
noncomputable def compactSmoothIndSection (K : Subgroup H) (τ : Representation A K V) (v : V)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    compactSmoothIndSubmodule K τ :=
  ⟨compactSmoothIndSectionFun K τ v U, compactSmoothIndSectionFun_mem K τ hU hv⟩

/-- Value of `compactSmoothIndSection K τ v U hU hv` at `k * u` (`k : K`, `u ∈ U`). -/
@[simp, grind =]
theorem coe_compactSmoothIndSection_apply_mul (K : Subgroup H) (τ : Representation A K V) (v : V)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) (hv : ∀ k : K, (k : H) ∈ U → τ k v = v)
    (k : K) {u : H} (hu : u ∈ U) :
    (compactSmoothIndSection K τ v U hU hv : H → V) ((k : H) * u) = τ k v :=
  compactSmoothIndSectionFun_apply_mul K τ hv k hu

/-- Value of `compactSmoothIndSection K τ v U hU hv` outside `(K : Set H) * (U : Set H)`. -/
theorem coe_compactSmoothIndSection_apply_of_notMem (K : Subgroup H) (τ : Representation A K V)
    (v : V) (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) {g : H} (hg : g ∉ (K : Set H) * (U : Set H)) :
    (compactSmoothIndSection K τ v U hU hv : H → V) g = 0 :=
  compactSmoothIndSectionFun_apply_of_notMem K τ v U hg

/-- Evaluating `compactSmoothIndSection K τ v U hU hv` at `1 : H` recovers `v`. -/
@[simp, grind =]
theorem coe_compactSmoothIndSection_apply_one (K : Subgroup H) (τ : Representation A K V) (v : V)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    (compactSmoothIndSection K τ v U hU hv : H → V) 1 = v := by
  simpa using coe_compactSmoothIndSection_apply_mul K τ v U hU hv 1 U.one_mem

/-- `compactSmoothIndSection K τ v U hU hv` is right `U`-invariant. -/
theorem compactSmoothIndSection_rightInv (K : Subgroup H) (τ : Representation A K V) (v : V)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) (hv : ∀ k : K, (k : H) ∈ U → τ k v = v)
    {u : H} (hu : u ∈ U) (g : H) :
    (compactSmoothIndSection K τ v U hU hv : H → V) (g * u) =
      (compactSmoothIndSection K τ v U hU hv : H → V) g := by
  by_cases hm : g ∈ (K : Set H) * (U : Set H)
  · rcases Set.mem_mul.mp hm with ⟨k, hkK, w, hwU, rfl⟩
    rw [mul_assoc, show k * (w * u) = ((⟨k, hkK⟩ : K) : H) * (w * u) from rfl,
      coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ (U.mul_mem hwU hu),
      show k * w = ((⟨k, hkK⟩ : K) : H) * w from rfl,
      coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ hwU]
  · have hm' : g * u ∉ (K : Set H) * (U : Set H) := fun h ↦ hm (by
      rcases Set.mem_mul.mp h with ⟨k, hkK, w, hwU, heq⟩
      exact Set.mem_mul.mpr ⟨k, hkK, w * u⁻¹, U.mul_mem hwU (U.inv_mem hu), by
        have := congrArg (· * u⁻¹) heq; simpa [mul_assoc] using this⟩)
    rw [coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hm',
      coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hm]

/-- `compactSmoothIndSection` vanishes at `0 : V`. -/
@[simp]
theorem compactSmoothIndSection_zero (K : Subgroup H) (τ : Representation A K V)
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) (h0 : ∀ k : K, (k : H) ∈ U → τ k 0 = 0) :
    compactSmoothIndSection K τ 0 U hU h0 = 0 := by
  apply Subtype.ext; funext g
  by_cases hm : g ∈ (K : Set H) * (U : Set H)
  · rcases Set.mem_mul.mp hm with ⟨k, hkK, u, huU, rfl⟩
    rw [show k * u = ((⟨k, hkK⟩ : K) : H) * u from rfl,
      coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ huU, map_zero]; rfl
  · exact coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hm

/-- `compactSmoothIndSection` is additive in `v`. -/
theorem compactSmoothIndSection_add (K : Subgroup H) (τ : Representation A K V) {v₁ v₂ : V}
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) (hv₁ : ∀ k : K, (k : H) ∈ U → τ k v₁ = v₁)
    (hv₂ : ∀ k : K, (k : H) ∈ U → τ k v₂ = v₂) :
    compactSmoothIndSection K τ (v₁ + v₂) U hU
        (fun k hk ↦ by rw [map_add, hv₁ k hk, hv₂ k hk]) =
      compactSmoothIndSection K τ v₁ U hU hv₁ + compactSmoothIndSection K τ v₂ U hU hv₂ := by
  apply Subtype.ext; funext g
  by_cases hm : g ∈ (K : Set H) * (U : Set H)
  · rcases Set.mem_mul.mp hm with ⟨k, hkK, u, huU, rfl⟩
    have huU' : u ∈ U := huU
    change (compactSmoothIndSection K τ (v₁ + v₂) U hU _ : H → V) (((⟨k, hkK⟩ : K) : H) * u) =
      (compactSmoothIndSection K τ v₁ U hU hv₁ : H → V) (((⟨k, hkK⟩ : K) : H) * u) +
      (compactSmoothIndSection K τ v₂ U hU hv₂ : H → V) (((⟨k, hkK⟩ : K) : H) * u)
    rw [coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ huU',
      coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ huU',
      coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ huU', map_add]
  · change (compactSmoothIndSection K τ (v₁ + v₂) U hU _ : H → V) g =
      (compactSmoothIndSection K τ v₁ U hU hv₁ : H → V) g +
      (compactSmoothIndSection K τ v₂ U hU hv₂ : H → V) g
    simp only [coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hm, add_zero]

/-- `compactSmoothIndSection` is `A`-homogeneous in `v`. -/
theorem compactSmoothIndSection_smul (K : Subgroup H) (τ : Representation A K V) (a : A) {v : V}
    (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    compactSmoothIndSection K τ (a • v) U hU (fun k hk ↦ by rw [map_smul, hv k hk]) =
      a • compactSmoothIndSection K τ v U hU hv := by
  apply Subtype.ext; funext g
  by_cases hm : g ∈ (K : Set H) * (U : Set H)
  · rcases Set.mem_mul.mp hm with ⟨k, hkK, u, huU, rfl⟩
    have huU' : u ∈ U := huU
    change (compactSmoothIndSection K τ (a • v) U hU _ : H → V) (((⟨k, hkK⟩ : K) : H) * u) =
      a • (compactSmoothIndSection K τ v U hU hv : H → V) (((⟨k, hkK⟩ : K) : H) * u)
    rw [coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ huU',
      coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ huU', map_smul]
  · change (compactSmoothIndSection K τ (a • v) U hU _ : H → V) g =
      a • (compactSmoothIndSection K τ v U hU hv : H → V) g
    simp only [coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hm, smul_zero]

/-- `K`-translation formula for elementary sections: `F_{τ k₀ v, U} = k₀ • F_{v, k₀⁻¹ U k₀}`. -/
theorem compactSmoothIndSection_map_k [IsTopologicalGroup H] (K : Subgroup H)
    (τ : Representation A K V) (k₀ : K) (v : V) (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (hv : ∀ k : K, (k : H) ∈ U → τ k (τ k₀ v) = τ k₀ v) :
    compactSmoothIndSection K τ (τ k₀ v) U hU hv =
      compactSmoothInd K τ (k₀ : H)
        (compactSmoothIndSection K τ v
          (U.comap (MulAut.conj (k₀ : H) : H →* H) (IsTopologicalGroup.continuous_conj (k₀ : H)))
          (isCompact_comap_conj hU (k₀ : H))
          (fun k hk ↦ by
            have h2 : τ k₀ (τ k v) = τ k₀ v := by
              simpa [map_mul] using hv (k₀ * k * k₀⁻¹) ((mem_comap_conj U _ _).mp hk)
            simpa [← mul_apply_eq_comp, ← map_mul] using congrArg (τ k₀⁻¹) h2)) := by
  set U' := U.comap (MulAut.conj (k₀ : H) : H →* H) (IsTopologicalGroup.continuous_conj (k₀ : H))
  apply Subtype.ext; funext g; rw [coe_compactSmoothInd_apply]
  by_cases hmem : g ∈ (K : Set H) * (U : Set H)
  · rcases Set.mem_mul.mp hmem with ⟨k, hkK, u, huU, rfl⟩
    have hu' : (k₀ : H)⁻¹ * u * (k₀ : H) ∈ U' := by
      rw [mem_comap_conj, show (k₀ : H) * ((k₀ : H)⁻¹ * u * (k₀ : H)) * (k₀ : H)⁻¹ = u by group]
      exact huU
    have heq : k * u * (k₀ : H) = ((⟨k, hkK⟩ * k₀ : K) : H) * ((k₀ : H)⁻¹ * u * (k₀ : H)) := by
      change k * u * (k₀ : H) = k * (k₀ : H) * ((k₀ : H)⁻¹ * u * (k₀ : H)); group
    rw [heq, coe_compactSmoothIndSection_apply_mul K τ v U' _ _ _ hu',
      show k * u = ((⟨k, hkK⟩ : K) : H) * u from rfl,
      coe_compactSmoothIndSection_apply_mul K τ (τ k₀ v) U hU hv ⟨k, hkK⟩ huU,
      map_mul, mul_apply_eq_comp]
  · have hmem' : g * (k₀ : H) ∉ (K : Set H) * (U' : Set H) := fun h ↦ by
      rcases Set.mem_mul.mp h with ⟨k, hkK, u', hu'U', heq⟩
      exact hmem (Set.mem_mul.mpr ⟨k * (k₀ : H)⁻¹, K.mul_mem hkK (K.inv_mem k₀.2),
        (k₀ : H) * u' * (k₀ : H)⁻¹, (mem_comap_conj U _ _).mp hu'U', by
          have := congrArg (· * (k₀ : H)⁻¹) heq; simpa [mul_assoc] using this⟩)
    rw [coe_compactSmoothIndSection_apply_of_notMem K τ (τ k₀ v) U hU hv hmem,
      coe_compactSmoothIndSection_apply_of_notMem K τ v U' _ _ hmem']

/-- Finiteness of the right-coset quotient `((K ∩ U) ⊔ (W ∩ U)) \ U` for compact open `U ≤ H`
and open `W ≤ H`. -/
theorem finite_rightRel_sup [IsTopologicalGroup H] (K : Subgroup H) {U W : OpenSubgroup H}
    (hU : IsCompact (U : Set H)) :
    Finite (Quotient (QuotientGroup.rightRel
      (K.subgroupOf U.toSubgroup ⊔ W.toSubgroup.subgroupOf U.toSubgroup))) := by
  let L := K.subgroupOf U.toSubgroup ⊔ W.toSubgroup.subgroupOf U.toSubgroup
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp hU
  have : Finite (U.toSubgroup ⧸ L) := L.quotient_finite_of_isOpen
    (L.isOpen_of_openSubgroup (U := ⟨W.toSubgroup.subgroupOf U.toSubgroup,
      W.isOpen.preimage continuous_subtype_val⟩) (fun _ hx ↦ Subgroup.mem_sup_right hx))
  exact Finite.of_equiv (U.toSubgroup ⧸ L)
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm

/-- Normal refinement sum formula for elementary sections: if `W ≤ U` is compact open and normal in
`U`, then `F_{v, U} = ∑_q (s q)⁻¹ • F_{v, W}` over any right-coset section `s` of
`(K ∩ U) W \ U`. -/
theorem compactSmoothIndSection_refinement [IsTopologicalGroup H] (K : Subgroup H)
    (τ : Representation A K V) (v : V) {U W : OpenSubgroup H} (hU : IsCompact (U : Set H))
    (hWU : W ≤ U) (hWnorm : (W.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v)
    {s : Quotient (QuotientGroup.rightRel (K.subgroupOf U.toSubgroup ⊔
      W.toSubgroup.subgroupOf U.toSubgroup)) → U.toSubgroup}
    (hs : ∀ q, Quotient.mk _ (s q) = q) :
    compactSmoothIndSection K τ v U hU hv =
      ∑ᶠ q, compactSmoothInd K τ ((s q : U.toSubgroup) : H)⁻¹
        (compactSmoothIndSection K τ v W (hU.of_isClosed_subset W.isClosed hWU)
          (fun k hk ↦ hv k (hWU hk))) := by
  let L := K.subgroupOf U.toSubgroup ⊔ W.toSubgroup.subgroupOf U.toSubgroup
  have : Finite (Quotient (QuotientGroup.rightRel L)) := finite_rightRel_sup K hU
  let evalAt : H → (compactSmoothIndSubmodule K τ →+ V) := fun g ↦
    { toFun := fun f ↦ (f : H → V) g, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  apply Subtype.ext; funext g
  change (compactSmoothIndSection K τ v U hU hv : H → V) g = evalAt g _
  rw [(evalAt g).map_finsum (Set.toFinite _)]
  by_cases hmem : g ∈ (K : Set H) * (U : Set H)
  · rcases Set.mem_mul.mp hmem with ⟨k, hkK, u, huU, rfl⟩
    let u₀ : U.toSubgroup := ⟨u, huU⟩
    let q₀ : Quotient (QuotientGroup.rightRel L) := Quotient.mk _ u₀
    rw [finsum_eq_single _ q₀]
    · have hrel : u₀ * (s q₀)⁻¹ ∈ (K.subgroupOf U.toSubgroup : Set U.toSubgroup) *
          (W.toSubgroup.subgroupOf U.toSubgroup : Set U.toSubgroup) := by
        rw [← Subgroup.mul_normal (K.subgroupOf U.toSubgroup)
          (W.toSubgroup.subgroupOf U.toSubgroup)]
        exact QuotientGroup.rightRel_apply.mp (Quotient.exact (hs q₀))
      rcases Set.mem_mul.mp hrel with ⟨k', hk', w', hw', hkw⟩
      have hgw : k * u * ((s q₀ : U.toSubgroup) : H)⁻¹ =
          ((⟨k, hkK⟩ * ⟨k'.1, hk'⟩ : K) : H) * (w' : H) := by
        have hkw' : (k' : H) * (w' : H) = u * ((s q₀ : U.toSubgroup) : H)⁻¹ :=
          congrArg Subtype.val hkw
        change k * u * ((s q₀ : U.toSubgroup) : H)⁻¹ = k * (k' : H) * (w' : H)
        rw [mul_assoc k (k' : H), hkw', mul_assoc]
      have hwW : (w' : H) ∈ W := hw'
      simp only [evalAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_compactSmoothInd_apply]
      rw [hgw, coe_compactSmoothIndSection_apply_mul K τ v W _ _ _ hwW,
        show k * u = ((⟨k, hkK⟩ : K) : H) * u from rfl,
        coe_compactSmoothIndSection_apply_mul K τ v U hU hv ⟨k, hkK⟩ huU,
        map_mul, mul_apply_eq_comp, hv ⟨k'.1, hk'⟩ k'.2]
    · intro q hqq₀
      simp only [evalAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_compactSmoothInd_apply]
      refine coe_compactSmoothIndSection_apply_of_notMem K τ v W _ _ fun hm ↦ hqq₀ ?_
      rcases Set.mem_mul.mp hm with ⟨k', hk'K, w, hwW, heq⟩
      have hu_eq : u * ((s q : U.toSubgroup) : H)⁻¹ = (k⁻¹ * k') * w := by
        have := congrArg (k⁻¹ * ·) heq.symm; simpa [mul_assoc] using this
      have hkk'U : k⁻¹ * k' ∈ U := by
        simpa [hu_eq, mul_assoc] using
          U.mul_mem (U.mul_mem huU (U.inv_mem (s q).2)) (U.inv_mem (hWU hwW))
      have hmemL : u₀ * (s q)⁻¹ ∈ L := by
        rw [show u₀ * (s q)⁻¹ = ⟨k⁻¹ * k', hkk'U⟩ * ⟨w, hWU hwW⟩ from Subtype.ext hu_eq]
        exact L.mul_mem (Subgroup.mem_sup_left (K.mul_mem (K.inv_mem hkK) hk'K))
          (Subgroup.mem_sup_right hwW)
      exact (hs q).symm.trans (Quotient.sound (QuotientGroup.rightRel_apply.mpr hmemL))
  · rw [coe_compactSmoothIndSection_apply_of_notMem K τ v U hU hv hmem]
    symm; refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
    simp only [evalAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_compactSmoothInd_apply]
    refine coe_compactSmoothIndSection_apply_of_notMem K τ v W _ _ fun hm ↦ hmem ?_
    rcases Set.mem_mul.mp hm with ⟨k, hkK, w, hwW, heq⟩
    exact Set.mem_mul.mpr ⟨k, hkK, w * (s q : H), U.mul_mem (hWU hwW) (s q).2, by
      have := congrArg (· * (s q : H)) heq; simpa [mul_assoc] using this⟩

/-- Double-coset equivalence relation on `H` for `K \ H / U`: `g₁ ≈ g₂` iff `g₂ ∈ K g₁ U`. -/
@[expose] def doubleCosetSetoid (K : Subgroup H) (U : OpenSubgroup H) : Setoid H where
  r g₁ g₂ := ∃ k ∈ K, ∃ u ∈ U, g₂ = k * g₁ * u
  iseqv :=
    { refl := fun g ↦ ⟨1, K.one_mem, 1, U.one_mem, by simp⟩
      symm := fun ⟨k, hk, u, hu, h⟩ ↦ ⟨k⁻¹, K.inv_mem hk, u⁻¹, U.inv_mem hu, by rw [h]; group⟩
      trans := fun ⟨k₁, hk₁, u₁, hu₁, h₁⟩ ⟨k₂, hk₂, u₂, hu₂, h₂⟩ ↦
        ⟨k₂ * k₁, K.mul_mem hk₂ hk₁, u₁ * u₂, U.mul_mem hu₁ hu₂, by rw [h₂, h₁]; group⟩ }

/-- Characterization of the relation in `Representation.doubleCosetSetoid`. -/
@[simp]
theorem doubleCosetSetoid_rel_iff (K : Subgroup H) (U : OpenSubgroup H) (g₁ g₂ : H) :
    (doubleCosetSetoid K U).r g₁ g₂ ↔ ∃ k ∈ K, ∃ u ∈ U, g₂ = k * g₁ * u := Iff.rfl

/-- Every `F ∈ compactSmoothIndSubmodule K τ` is supported on finitely many `(K, U)`-double
cosets. -/
theorem finite_image_doubleCoset_support [IsTopologicalGroup H] (K : Subgroup H)
    {τ : Representation A K V} (U : OpenSubgroup H) (F : compactSmoothIndSubmodule K τ) :
    (Quotient.mk (doubleCosetSetoid K U) '' Function.support (F : H → V)).Finite := by
  obtain ⟨_, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp F.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c : H ↦ (fun u : H ↦ c * u) '' (U : Set H))
    (fun c ↦ isOpenMap_mul_left c (U : Set H) U.isOpen)
    (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, 1, U.one_mem, mul_one c⟩)
  refine (s.finite_toSet.image (Quotient.mk (doubleCosetSetoid K U))).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  rcases Set.mem_mul.mp (hsupp hg) with ⟨k, hkK, c, hcC, rfl⟩
  rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨b, hbs, u, huU, rfl⟩
  exact ⟨b, hbs, Quotient.sound ⟨k, hkK, u, huU, (mul_assoc k b u).symm⟩⟩

/-- Along any double-coset section `s : (K \ H / U) → H`, the translated elementary sections
`(s q)⁻¹ • F_{F(s q), (s q) U (s q)⁻¹}` have finite support in `q`. -/
theorem hasFiniteSupport_doubleCoset_section [IsTopologicalGroup H] (K : Subgroup H)
    {τ : Representation A K V} (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (F : compactSmoothIndSubmodule K τ)
    {s : Quotient (doubleCosetSetoid K U) → H} (hs : ∀ q, Quotient.mk _ (s q) = q)
    (hfix : ∀ q (k : K), (k : H) ∈ U.comap (MulAut.conj (s q)⁻¹ : H →* H)
      (IsTopologicalGroup.continuous_conj (s q)⁻¹) → τ k ((F : H → V) (s q)) = (F : H → V) (s q)) :
    Function.HasFiniteSupport (fun q : Quotient (doubleCosetSetoid K U) ↦
      compactSmoothInd K τ (s q)⁻¹ (compactSmoothIndSection K τ ((F : H → V) (s q))
        (U.comap (MulAut.conj (s q)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj (s q)⁻¹))
        (isCompact_comap_conj hU (s q)⁻¹) (hfix q))) := by
  refine (finite_image_doubleCoset_support K U F).subset fun q hq ↦ ⟨s q, fun hzero ↦ hq ?_, hs q⟩
  apply Subtype.ext; funext g
  simp only [coe_compactSmoothInd_apply, Submodule.coe_zero, Pi.zero_apply]
  by_cases hmem : g * (s q)⁻¹ ∈ (K : Set H) *
      ((U.comap (MulAut.conj (s q)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj (s q)⁻¹) :
        OpenSubgroup H) : Set H)
  · rcases Set.mem_mul.mp hmem with ⟨k, hkK, u', hu', heq⟩
    have hu'' : u' ∈ U.comap (MulAut.conj (s q)⁻¹ : H →* H)
        (IsTopologicalGroup.continuous_conj (s q)⁻¹) := hu'
    rw [← heq, show k * u' = ((⟨k, hkK⟩ : K) : H) * u' from rfl,
      coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ hu'', hzero, map_zero]
  · exact coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hmem

/-- Finite double-coset spanning decomposition of `compactSmoothIndSubmodule K τ`: if `F` is
right-invariant under a compact open subgroup `U`, then
`F = ∑ᶠ q, (s q)⁻¹ • F_{F(s q), (s q) U (s q)⁻¹}` along any section `s` of `K \ H / U`. -/
theorem compactSmoothInd_eq_finsum_doubleCoset [IsTopologicalGroup H] (K : Subgroup H)
    {τ : Representation A K V} (U : OpenSubgroup H) (hU : IsCompact (U : Set H))
    (F : compactSmoothIndSubmodule K τ)
    (hRU : ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g)
    {s : Quotient (doubleCosetSetoid K U) → H} (hs : ∀ q, Quotient.mk _ (s q) = q) :
    F = ∑ᶠ q : Quotient (doubleCosetSetoid K U),
      compactSmoothInd K τ (s q)⁻¹
        (compactSmoothIndSection K τ ((F : H → V) (s q))
          (U.comap (MulAut.conj (s q)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj (s q)⁻¹))
          (isCompact_comap_conj hU (s q)⁻¹)
          (fun k hk ↦ by
            have hu : (s q)⁻¹ * (k : H) * (s q) ∈ U := (mem_comap_conj_inv U _ _).mp hk
            rw [← compactSmoothIndSubmodule_apply_mul_left F k (s q),
              show (k : H) * s q = s q * ((s q)⁻¹ * (k : H) * s q) by group, hRU _ hu])) := by
  let evalAt : H → (compactSmoothIndSubmodule K τ →+ V) := fun g ↦
    { toFun := fun f ↦ (f : H → V) g, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  apply Subtype.ext; funext g; change (F : H → V) g = evalAt g _
  rw [(evalAt g).map_finsum (hasFiniteSupport_doubleCoset_section K U hU F hs _),
    finsum_eq_single _ (Quotient.mk (doubleCosetSetoid K U) g)]
  · set q₀ := Quotient.mk (doubleCosetSetoid K U) g
    rcases Quotient.exact (hs q₀) with ⟨k, hkK, u, huU, heq⟩
    have hu' : s q₀ * u * (s q₀)⁻¹ ∈
        U.comap (MulAut.conj (s q₀)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj (s q₀)⁻¹) := by
      rw [mem_comap_conj_inv]; convert huU using 1; group
    have hg_eq : g * (s q₀)⁻¹ = ((⟨k, hkK⟩ : K) : H) * (s q₀ * u * (s q₀)⁻¹) := by
      rw [heq]; change k * s q₀ * u * (s q₀)⁻¹ = k * (s q₀ * u * (s q₀)⁻¹); group
    simp only [evalAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_compactSmoothInd_apply]
    rw [hg_eq, coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ hu',
      ← compactSmoothIndSubmodule_apply_mul_left F ⟨k, hkK⟩ (s q₀), heq, hRU u huU]
  · intro q hqq₀
    simp only [evalAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_compactSmoothInd_apply]
    refine coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ fun hm ↦ hqq₀ ?_
    rcases Set.mem_mul.mp hm with ⟨k, hkK, u', hu', heq⟩
    have huU : (s q)⁻¹ * u' * s q ∈ U := (mem_comap_conj_inv U _ _).mp hu'
    refine (hs q).symm.trans (Quotient.sound ⟨k, hkK, (s q)⁻¹ * u' * s q, huU, ?_⟩)
    have := congrArg (· * s q) heq.symm; simpa [mul_assoc] using this

end ElementarySections

end Representation
