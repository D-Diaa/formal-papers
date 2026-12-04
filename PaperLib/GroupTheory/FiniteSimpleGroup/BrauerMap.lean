module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.BrauerBlock.DefectGroup
public import PaperLib.RepresentationTheory.BrauerBlock.HenselianLift
public import PaperLib.RepresentationTheory.BrauerBlock.PrincipalBlockNilpotent
public import Mathlib.GroupTheory.Transfer

import Mathlib.GroupTheory.PGroup

/-!
# Brauer Support Restriction and the Even-Class Ideal at the Prime $2$

This module provides the foundational algebra for Brauer's Third Main Theorem at `p = 2`:
- `PraegerSocle.sum_eq_sum_fixed_of_isPGroup_two`: orbit-sum reduction mod `2` for `2`-group
  actions.
- `PraegerSocle.brauerRestrictAut` and `PraegerSocle.brauerRestrict`: Brauer support restriction
  maps `F[H] → F[H^R]` and `F[G] → F[C_G(Q)]`.
- `PraegerSocle.evenClassIdeal`: the ideal of `Z(F[G])` supported on even-size conjugacy classes,
  which becomes nilpotent upon multiplication by `principalBlockIdempotent F G`.
- `PraegerSocle.isPNilpotent_centralizer_sylow`: `C_G(P)` is `2`-nilpotent for `P : Sylow 2 G`.
-/

@[expose] public section

open scoped MonoidAlgebra

namespace PraegerSocle

section OrbitSumModTwo

/-- For a finite $2$-group `R` acting on a finite type `α` and an `R`-invariant function `f : α → F`
into a commutative ring of characteristic `2`, the sum of `f` over `α` equals its sum over the
`R`-fixed points. -/
lemma sum_eq_sum_fixed_of_isPGroup_two {F R α : Type*} [CommRing F] [CharP F 2]
    [Group R] [Finite R] [MulAction R α] [Fintype α]
    [DecidablePred fun a : α ↦ ∀ r : R, r • a = a]
    (hR : IsPGroup 2 R) {f : α → F} (hf : ∀ (r : R) (a : α), f (r • a) = f a) :
    ∑ a : α, f a = ∑ a ∈ Finset.univ.filter (fun a : α ↦ ∀ r : R, r • a = a), f a := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let Ω := MulAction.orbitRel.Quotient R α
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hpart : ∑ a : α, f a =
      ∑ ω : Ω, ∑ a ∈ Finset.univ.filter (fun a : α ↦ (⟦a⟧ : Ω) = ω), f a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : α ↦ (⟦a⟧ : Ω))
      (fun _ _ ↦ Finset.mem_univ _)]
  have hfixed_part :
      ∑ a ∈ Finset.univ.filter (fun a : α ↦ ∀ r : R, r • a = a), f a =
      ∑ ω : Ω, ∑ a ∈ (Finset.univ.filter (fun a : α ↦ ∀ r : R, r • a = a)).filter
        (fun a : α ↦ (⟦a⟧ : Ω) = ω), f a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : α ↦ (⟦a⟧ : Ω))
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart, hfixed_part]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  obtain ⟨a₀, rfl⟩ := Quotient.exists_rep ω
  set S := Finset.univ.filter (fun a : α ↦ (⟦a⟧ : Ω) = ⟦a₀⟧)
  have hmemS : ∀ a : α, a ∈ S ↔ a ∈ MulAction.orbit R a₀ := fun a ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.eq (r := MulAction.orbitRel R α)
  have hconst : ∀ a ∈ S, f a = f a₀ := fun a ha ↦ by
    obtain ⟨r, rfl⟩ := (hmemS a).mp ha
    exact hf r a₀
  have hScard : S.card = Nat.card (MulAction.orbit R a₀) := by
    have heq : (S : Set α) = MulAction.orbit R a₀ := Set.ext hmemS
    rw [← heq, Nat.card_eq_fintype_card]; simp
  have hdvd : S.card ∣ Nat.card R := by
    rw [hScard]
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer R a₀)]
    exact Subgroup.index_dvd_card (MulAction.stabilizer R a₀)
  obtain ⟨k, hk⟩ := hR.exists_card_eq
  rw [hk] at hdvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  by_cases hj0 : j = 0
  · have hcard1 : S.card = 1 := by rw [hj, hj0, pow_zero]
    have ha₀S : a₀ ∈ S := (hmemS a₀).mpr (MulAction.mem_orbit_self a₀)
    have hS_eq : S = {a₀} := Finset.card_eq_one.mp hcard1 |>.elim fun b hb ↦ by
      have : a₀ = b := Finset.mem_singleton.mp (hb ▸ ha₀S)
      rwa [this]
    have hfix_a₀ : ∀ r : R, r • a₀ = a₀ := fun r ↦ by
      have hmem : r • a₀ ∈ S := (hmemS _).mpr ⟨r, rfl⟩
      rw [hS_eq, Finset.mem_singleton] at hmem
      exact hmem
    have hfilter_eq :
        (Finset.univ.filter (fun a : α ↦ ∀ r : R, r • a = a)).filter
          (fun a : α ↦ (⟦a⟧ : Ω) = ⟦a₀⟧) = S := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · exact fun h ↦ h.2
      · intro ha
        have ha_eq : a = a₀ := Finset.mem_singleton.mp (hS_eq ▸
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩ : a ∈ S))
        exact ⟨ha_eq ▸ hfix_a₀, ha⟩
    rw [hfilter_eq]
  · have h2dvd : 2 ∣ S.card := hj ▸ dvd_pow_self 2 hj0
    have hlhs : ∑ a ∈ S, f a = 0 := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      obtain ⟨q, hq⟩ := h2dvd
      rw [hq, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul, zero_mul]
    have hrhs_empty :
        (Finset.univ.filter (fun a : α ↦ ∀ r : R, r • a = a)).filter
          (fun a : α ↦ (⟦a⟧ : Ω) = ⟦a₀⟧) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [Finset.mem_filter, Finset.mem_filter] at ha
      have hfix_a := ha.1.2
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.2⟩
      obtain ⟨r, rfl⟩ := (hmemS a).mp haS
      have hsub : S ⊆ {r • a₀} := fun b hb ↦ by
        rw [Finset.mem_singleton]
        obtain ⟨s, rfl⟩ := (hmemS b).mp hb
        calc s • a₀ = (s * r⁻¹) • (r • a₀) := by rw [mul_smul, inv_smul_smul]
          _ = r • a₀ := hfix_a (s * r⁻¹)
      have hle : S.card ≤ 1 := Finset.card_le_card hsub
      have h2le : 2 ≤ S.card := Nat.le_of_dvd (by rw [hj]; positivity) h2dvd
      omega
    rw [hlhs, hrhs_empty, Finset.sum_empty]

/-- The augmentation of an element of `F[G]` equals the sum of its coefficients. -/
lemma augmentation_eq_sum_coeff {F G : Type*} [CommRing F] [Monoid G] [Fintype G] (z : F[G]) :
    MonoidAlgebra.augmentation F G z = ∑ g : G, z.coeff g := by
  classical
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv, Finset.sum_add_distrib]
  | single g r =>
    simp only [MonoidAlgebra.augmentation_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end OrbitSumModTwo

section BrauerRestrictAut

variable {F R H : Type*}

/-- Fixed-point subgroup of a group action by automorphisms `φ : R →* MulAut H`. -/
def autFixedSubgroup [Group R] [Group H] (φ : R →* MulAut H) : Subgroup H where
  carrier := {h : H | ∀ r : R, φ r h = h}
  mul_mem' {a b} ha hb r := by rw [map_mul, ha r, hb r]
  one_mem' r := map_one (φ r)
  inv_mem' {a} ha r := by rw [map_inv, ha r]

@[simp]
lemma mem_autFixedSubgroup [Group R] [Group H] (φ : R →* MulAut H) {h : H} :
    h ∈ autFixedSubgroup φ ↔ ∀ r : R, φ r h = h := Iff.rfl

/-- Support restriction `F[H] → F[autFixedSubgroup φ]` for an automorphism action `φ`. -/
noncomputable def brauerRestrictAut (F : Type*) [CommRing F] {R H : Type*} [Group R] [Group H]
    [Finite H] (φ : R →* MulAut H) (z : F[H]) : F[autFixedSubgroup φ] := by
  classical
  let _ : Fintype (autFixedSubgroup φ) := Fintype.ofFinite _
  exact ∑ c : autFixedSubgroup φ, MonoidAlgebra.single c (z.coeff c.1)

lemma coeff_finset_sum_apply {F G ι : Type*} [CommRing F] {s : Finset ι} (f : ι → F[G]) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

@[simp]
lemma brauerRestrictAut_coeff [CommRing F] [Group R] [Group H] [Finite H]
    (φ : R →* MulAut H) (z : F[H]) (c : autFixedSubgroup φ) :
    (brauerRestrictAut F φ z).coeff c = z.coeff c.1 := by
  classical
  let _ : Fintype (autFixedSubgroup φ) := Fintype.ofFinite _
  unfold brauerRestrictAut
  simp only [coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma brauerRestrictAut_zero [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H) :
    brauerRestrictAut F φ 0 = 0 := by
  ext c; simp

lemma brauerRestrictAut_one [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H) :
    brauerRestrictAut F φ 1 = 1 := by
  classical
  ext c
  rw [brauerRestrictAut_coeff, MonoidAlgebra.one_def, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  have hiff : (1 : H) = c.1 ↔ (1 : autFixedSubgroup φ) = c :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  by_cases hc : (1 : autFixedSubgroup φ) = c
  · simp [hiff.mpr hc, hc]
  · simp [mt hiff.mp hc, hc]

lemma brauerRestrictAut_add [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H)
    (u v : F[H]) :
    brauerRestrictAut F φ (u + v) = brauerRestrictAut F φ u + brauerRestrictAut F φ v := by
  ext c; simp

lemma brauerRestrictAut_sub [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H)
    (u v : F[H]) :
    brauerRestrictAut F φ (u - v) = brauerRestrictAut F φ u - brauerRestrictAut F φ v := by
  ext c; simp

lemma brauerRestrictAut_smul [CommRing F] [Group R] [Group H] [Finite H] (φ : R →* MulAut H)
    (a : F) (u : F[H]) :
    brauerRestrictAut F φ (a • u) = a • brauerRestrictAut F φ u := by
  ext c; simp

lemma coeff_mul_group_eq_sum {F G : Type*} [CommRing F] [Group G] [Fintype G]
    (u v : F[G]) (c : G) :
    (u * v).coeff c = ∑ g : G, u.coeff g * v.coeff (g⁻¹ * c) := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rw [Finset.sum_eq_single (a⁻¹ * c)]
  · simp [mul_inv_cancel_left]
  · intro b _ hne
    have hneq : a * b ≠ c := fun heq ↦ hne (eq_inv_mul_of_mul_eq heq)
    simp [hneq]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma brauerRestrictAut_mul_of_inv [CommRing F] [CharP F 2] [Group R] [Finite R]
    [Group H] [Finite H] {φ : R →* MulAut H} (hR : IsPGroup 2 R) {u v : F[H]}
    (hu : ∀ (r : R) (h : H), u.coeff (φ r h) = u.coeff h)
    (hv : ∀ (r : R) (h : H), v.coeff (φ r h) = v.coeff h) :
    brauerRestrictAut F φ (u * v) = brauerRestrictAut F φ u * brauerRestrictAut F φ v := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (autFixedSubgroup φ) := Fintype.ofFinite _
  let _ : MulAction R H := MulAction.compHom H φ
  ext c
  rw [brauerRestrictAut_coeff, coeff_mul_group_eq_sum, coeff_mul_group_eq_sum]
  have hinv : ∀ (r : R) (h : H),
      u.coeff (r • h) * v.coeff ((r • h)⁻¹ * c.1) = u.coeff h * v.coeff (h⁻¹ * c.1) := fun r h ↦ by
    change u.coeff (φ r h) * v.coeff ((φ r h)⁻¹ * c.1) = u.coeff h * v.coeff (h⁻¹ * c.1)
    have h1 : (φ r h)⁻¹ * c.1 = φ r (h⁻¹ * c.1) := by
      rw [map_mul, map_inv, c.2 r]
    rw [hu r h, h1, hv r (h⁻¹ * c.1)]
  rw [sum_eq_sum_fixed_of_isPGroup_two hR hinv]
  refine Finset.sum_bij
    (fun (a : H) ha ↦ (⟨a, (Finset.mem_filter.mp ha).2⟩ : autFixedSubgroup φ))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun d _ ↦ ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ d.1, d.2⟩, Subtype.ext rfl⟩)
    (fun a ha ↦ by simp only [brauerRestrictAut_coeff]; rfl)

lemma augmentation_brauerRestrictAut_of_inv [CommRing F] [CharP F 2] [Group R] [Finite R]
    [Group H] [Finite H] {φ : R →* MulAut H} (hR : IsPGroup 2 R) {z : F[H]}
    (hz : ∀ (r : R) (h : H), z.coeff (φ r h) = z.coeff h) :
    MonoidAlgebra.augmentation F (autFixedSubgroup φ) (brauerRestrictAut F φ z) =
      MonoidAlgebra.augmentation F H z := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (autFixedSubgroup φ) := Fintype.ofFinite _
  let _ : MulAction R H := MulAction.compHom H φ
  rw [augmentation_eq_sum_coeff, augmentation_eq_sum_coeff]
  rw [sum_eq_sum_fixed_of_isPGroup_two hR (fun r h ↦ hz r h)]
  symm
  refine Finset.sum_bij
    (fun (a : H) ha ↦ (⟨a, (Finset.mem_filter.mp ha).2⟩ : autFixedSubgroup φ))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun d _ ↦ ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ d.1, d.2⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ by simp only [brauerRestrictAut_coeff])

lemma brauerRestrictAut_mem_center [CommRing F] [Group R] [Group H] [Finite H]
    (φ : R →* MulAut H) {z : F[H]} (hz : z ∈ Subalgebra.center F F[H]) :
    brauerRestrictAut F φ z ∈ Subalgebra.center F F[autFixedSubgroup φ] := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | single c r =>
    ext d
    have hcomm := congrArg (fun w : F[H] ↦ w.coeff d.1)
      (Subalgebra.mem_center_iff.mp hz (MonoidAlgebra.single c.1 r))
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      brauerRestrictAut_coeff] at hcomm ⊢
    exact hcomm

end BrauerRestrictAut

section BrauerRestrictSubgroup

/-- Conjugation action of `Q : Subgroup G` on `G`. -/
def conjAction {G : Type*} [Group G] (Q : Subgroup G) : Q →* MulAut G :=
  MulAut.conj.comp Q.subtype

lemma autFixedSubgroup_conjAction {G : Type*} [Group G] (Q : Subgroup G) :
    autFixedSubgroup (conjAction Q) = Subgroup.centralizer (Q : Set G) := by
  ext g
  simp only [mem_autFixedSubgroup, conjAction, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulAut.conj_apply, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg q hq
    have := hg ⟨q, hq⟩
    calc q * g = (q * g * q⁻¹) * q := by group
      _ = g * q := by rw [this]
  · intro hg ⟨q, hq⟩
    calc q * g * q⁻¹ = (g * q) * q⁻¹ := by rw [hg q hq]
      _ = g := by group

/-- Brauer support restriction `F[G] → F[C_G(Q)]` for a subgroup `Q ≤ G`. -/
noncomputable def brauerRestrict (F : Type*) [CommRing F] {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (z : F[G]) : F[Subgroup.centralizer (Q : Set G)] := by
  classical
  let _ : Fintype (Subgroup.centralizer (Q : Set G)) := Fintype.ofFinite _
  exact ∑ c : Subgroup.centralizer (Q : Set G), MonoidAlgebra.single c (z.coeff c.1)

@[simp]
lemma brauerRestrict_coeff {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (z : F[G]) (c : Subgroup.centralizer (Q : Set G)) :
    (brauerRestrict F Q z).coeff c = z.coeff c.1 := by
  classical
  let _ : Fintype (Subgroup.centralizer (Q : Set G)) := Fintype.ofFinite _
  unfold brauerRestrict
  simp only [coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma coeff_conj_eq_of_mem_center {F G : Type*} [CommRing F] [Group G]
    {z : F[G]} (hz : z ∈ Subalgebra.center F F[G]) (g x : G) :
    z.coeff (g * x * g⁻¹) = z.coeff x := by
  have hcomm := congrArg (fun w : F[G] ↦ w.coeff (g * x))
    (Subalgebra.mem_center_iff.mp hz (MonoidAlgebra.single g (1 : F)))
  simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
    one_mul, mul_one, inv_mul_cancel_left] at hcomm
  exact hcomm.symm

/-- Build a central element of `F[G]` from a conjugation-invariant coefficient function `G → F`. -/
noncomputable def centralElemOfConjInv {F G : Type*} [CommRing F] [Group G] [Finite G]
    (f : G → F) (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) : Subalgebra.center F F[G] := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨∑ g : G, MonoidAlgebra.single g (f g), ?_⟩
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single g r =>
    ext x
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_comm]
    congr 1
    have h1 := hf g (g⁻¹ * x)
    simpa [mul_assoc] using h1.symm

@[simp]
lemma centralElemOfConjInv_coeff {F G : Type*} [CommRing F] [Group G] [Finite G]
    (f : G → F) (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) (g : G) :
    (centralElemOfConjInv f hf).1.coeff g = f g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  unfold centralElemOfConjInv
  simp only [coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Equivalence identifying `F[autFixedSubgroup (conjAction Q)]` with `F[C_G(Q)]`. -/
noncomputable def brauerRestrictEquiv (F : Type*) [CommRing F] {G : Type*} [Group G]
    (Q : Subgroup G) :
    F[autFixedSubgroup (conjAction Q)] ≃ₐ[F] F[Subgroup.centralizer (Q : Set G)] :=
  MonoidAlgebra.domCongr F F (MulEquiv.subgroupCongr (autFixedSubgroup_conjAction Q))

lemma brauerRestrict_eq_equiv_aut {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) (z : F[G]) :
    brauerRestrict F Q z = brauerRestrictEquiv F Q (brauerRestrictAut F (conjAction Q) z) := by
  ext c
  rw [brauerRestrict_coeff, brauerRestrictEquiv, MonoidAlgebra.coeff_domCongr,
    brauerRestrictAut_coeff]
  rfl

lemma brauerRestrict_zero {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G) :
    brauerRestrict F Q 0 = 0 := by ext c; simp

lemma brauerRestrict_one {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G) :
    brauerRestrict F Q 1 = 1 := by
  rw [brauerRestrict_eq_equiv_aut, brauerRestrictAut_one, map_one]

lemma brauerRestrict_add {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G)
    (u v : F[G]) : brauerRestrict F Q (u + v) = brauerRestrict F Q u + brauerRestrict F Q v := by
  ext c; simp

lemma brauerRestrict_sub {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G)
    (u v : F[G]) : brauerRestrict F Q (u - v) = brauerRestrict F Q u - brauerRestrict F Q v := by
  ext c; simp

lemma brauerRestrict_smul {F G : Type*} [CommRing F] [Group G] [Finite G] (Q : Subgroup G)
    (a : F) (u : F[G]) : brauerRestrict F Q (a • u) = a • brauerRestrict F Q u := by
  ext c; simp

lemma brauerRestrict_mul {F G : Type*} [CommRing F] [CharP F 2] [Group G] [Finite G]
    {Q : Subgroup G} (hQ : IsPGroup 2 Q) {u v : F[G]}
    (hu : u ∈ Subalgebra.center F F[G]) (hv : v ∈ Subalgebra.center F F[G]) :
    brauerRestrict F Q (u * v) = brauerRestrict F Q u * brauerRestrict F Q v := by
  rw [brauerRestrict_eq_equiv_aut, brauerRestrict_eq_equiv_aut, brauerRestrict_eq_equiv_aut,
    ← map_mul]
  congr 1
  exact brauerRestrictAut_mul_of_inv hQ
    (fun q g ↦ coeff_conj_eq_of_mem_center hu q.1 g)
    (fun q g ↦ coeff_conj_eq_of_mem_center hv q.1 g)

lemma brauerRestrict_pow {F G : Type*} [CommRing F] [CharP F 2] [Group G] [Finite G]
    {Q : Subgroup G} (hQ : IsPGroup 2 Q) {u : F[G]} (hu : u ∈ Subalgebra.center F F[G]) :
    ∀ k : ℕ, 1 ≤ k → brauerRestrict F Q (u ^ k) = (brauerRestrict F Q u) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [pow_succ, pow_succ, brauerRestrict_mul hQ (Subalgebra.pow_mem _ hu m) hu, ih (by omega)]

lemma brauerRestrict_mem_center {F G : Type*} [CommRing F] [Group G] [Finite G]
    (Q : Subgroup G) {z : F[G]} (hz : z ∈ Subalgebra.center F F[G]) :
    brauerRestrict F Q z ∈ Subalgebra.center F F[Subgroup.centralizer (Q : Set G)] := by
  rw [brauerRestrict_eq_equiv_aut, Subalgebra.mem_center_iff]
  intro y
  have h1 := brauerRestrictAut_mem_center (conjAction Q) hz
  have hy := Subalgebra.mem_center_iff.mp h1 ((brauerRestrictEquiv F Q).symm y)
  have hmap := congrArg (brauerRestrictEquiv F Q) hy
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using hmap

lemma brauerRestrict_mem_centralIdempotents {F G : Type*} [CommRing F] [CharP F 2]
    [Group G] [Finite G] {Q : Subgroup G} (hQ : IsPGroup 2 Q) {e : F[G]}
    (he : e ∈ TauCeti.centralIdempotents F[G]) :
    brauerRestrict F Q e ∈ TauCeti.centralIdempotents F[Subgroup.centralizer (Q : Set G)] := by
  rcases TauCeti.mem_centralIdempotents.mp he with ⟨heid, hcent⟩
  have hz : e ∈ Subalgebra.center F F[G] :=
    Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp hcent)
  refine TauCeti.mem_centralIdempotents.mpr ⟨?_, ?_⟩
  · change brauerRestrict F Q e * brauerRestrict F Q e = brauerRestrict F Q e
    rw [← brauerRestrict_mul hQ hz hz, heid.eq]
  · exact Subring.mem_center_iff.mpr
      (Subalgebra.mem_center_iff.mp (brauerRestrict_mem_center Q hz))

lemma augmentation_brauerRestrict {F G : Type*} [CommRing F] [CharP F 2] [Group G] [Finite G]
    {Q : Subgroup G} (hQ : IsPGroup 2 Q) {z : F[G]} (hz : z ∈ Subalgebra.center F F[G]) :
    MonoidAlgebra.augmentation F (Subgroup.centralizer (Q : Set G)) (brauerRestrict F Q z) =
      MonoidAlgebra.augmentation F G z := by
  rw [brauerRestrict_eq_equiv_aut]
  have haug_dom :
      MonoidAlgebra.augmentation F (Subgroup.centralizer (Q : Set G))
        (brauerRestrictEquiv F Q (brauerRestrictAut F (conjAction Q) z)) =
      MonoidAlgebra.augmentation F (autFixedSubgroup (conjAction Q))
        (brauerRestrictAut F (conjAction Q) z) := by
    induction brauerRestrictAut F (conjAction Q) z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g r => simp [brauerRestrictEquiv]
  rw [haug_dom]
  exact augmentation_brauerRestrictAut_of_inv hQ (fun q g ↦ coeff_conj_eq_of_mem_center hz q.1 g)

end BrauerRestrictSubgroup

section EvenClassIdeal

/-- In a commutative Artinian local ring, every non-unit is nilpotent. -/
lemma isNilpotent_of_not_isUnit_local_artinian {A : Type*} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] {c : A} (hc : ¬ IsUnit c) : IsNilpotent c := by
  let chain : ℕ →o (Ideal A)ᵒᵈ :=
    { toFun := fun n ↦ OrderDual.toDual (Ideal.span {c ^ n})
      monotone' := fun m n hmn ↦ by
        change Ideal.span {c ^ n} ≤ Ideal.span {c ^ m}
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow c hmn }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have hle : Ideal.span {c ^ n} ≤ Ideal.span {c ^ (n + 1)} :=
    le_of_eq (OrderDual.toDual.injective (hn (n + 1) (Nat.le_succ n)))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self (c ^ n)))
  have hzero : c ^ n * (1 - r * c) = 0 := by
    calc c ^ n * (1 - r * c) = c ^ n - c ^ (n + 1) * r := by rw [pow_succ]; ring
      _ = 0 := by rw [← hr, sub_self]
  have hrc_nu : ¬ IsUnit (r * c) := fun h ↦ hc (isUnit_of_mul_isUnit_right h)
  have hunit : IsUnit (1 - r * c) := by
    by_contra hnu
    have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      simpa using Ideal.add_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        ((IsLocalRing.mem_maximalIdeal _).mpr hrc_nu)
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨v, hv⟩ := hunit
  refine ⟨n, ?_⟩
  calc c ^ n = c ^ n * (1 - r * c) * (v⁻¹ : Units A).val := by
        rw [mul_assoc, ← hv, Units.mul_inv, mul_one]
    _ = 0 := by rw [hzero, zero_mul]

/-- The ideal of `Z(F[G])` supported on conjugacy classes of even size (`2 ∣ [G : C_G(g)]`). -/
def evenClassIdeal (F G : Type*) [Field F] [CharP F 2] [Group G] [Finite G] :
    Ideal (Subalgebra.center F F[G]) where
  carrier := {z | ∀ g : G, z.1.coeff g ≠ 0 → 2 ∣ (Subgroup.centralizer ({g} : Set G)).index}
  zero_mem' g hg := absurd (by simp) hg
  add_mem' {a b} ha hb g hg := by
    have hcoeff : a.1.coeff g + b.1.coeff g ≠ 0 := by simpa using hg
    by_cases ha0 : a.1.coeff g = 0
    · rw [ha0, zero_add] at hcoeff; exact hb g hcoeff
    · exact ha g ha0
  smul_mem' a {b} hb z hz := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    change (a.1 * b.1).coeff z ≠ 0 at hz
    let Cz := Subgroup.centralizer ({z} : Set G)
    obtain ⟨S⟩ : Nonempty (Sylow 2 Cz) := inferInstance
    let S' : Subgroup G := S.map Cz.subtype
    have hS'_2 : IsPGroup 2 S' := S.isPGroup.map Cz.subtype
    let _ : MulAction S' G := MulAction.compHom G (conjAction S')
    have hS'_fix_z : ∀ s : S', s.1 * z * s.1⁻¹ = z := fun ⟨s, hs⟩ ↦ by
      rcases hs with ⟨⟨x, hx⟩, _, rfl⟩
      have hxz : z * x = x * z := hx z rfl
      calc x * z * x⁻¹ = (z * x) * x⁻¹ := by rw [← hxz]
        _ = z := by group
    have hinv : ∀ (s : S') (g : G),
        a.1.coeff (s • g) * b.1.coeff ((s • g)⁻¹ * z) = a.1.coeff g * b.1.coeff (g⁻¹ * z) := by
      intro s g
      change a.1.coeff (s.1 * g * s.1⁻¹) * b.1.coeff ((s.1 * g * s.1⁻¹)⁻¹ * z) =
        a.1.coeff g * b.1.coeff (g⁻¹ * z)
      have h1 : (s.1 * g * s.1⁻¹)⁻¹ * z = s.1 * (g⁻¹ * z) * s.1⁻¹ := by
        calc (s.1 * g * s.1⁻¹)⁻¹ * z = s.1 * g⁻¹ * s.1⁻¹ * (s.1 * z * s.1⁻¹) := by
              rw [hS'_fix_z s]; group
          _ = s.1 * (g⁻¹ * z) * s.1⁻¹ := by group
      rw [coeff_conj_eq_of_mem_center a.2 s.1 g, h1,
        coeff_conj_eq_of_mem_center b.2 s.1 (g⁻¹ * z)]
    rw [coeff_mul_group_eq_sum, sum_eq_sum_fixed_of_isPGroup_two hS'_2 hinv] at hz
    obtain ⟨g, hg_mem, hg_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hfix_g := (Finset.mem_filter.mp hg_mem).2
    have hb_ne : b.1.coeff (g⁻¹ * z) ≠ 0 := right_ne_zero_of_mul hg_ne
    have h2w : 2 ∣ (Subgroup.centralizer ({g⁻¹ * z} : Set G)).index := hb (g⁻¹ * z) hb_ne
    have hS'_le_Cw : S' ≤ Subgroup.centralizer ({g⁻¹ * z} : Set G) := by
      intro s hs
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      have hsg : s * g * s⁻¹ = g := hfix_g ⟨s, hs⟩
      have hsz : s * z * s⁻¹ = z := hS'_fix_z ⟨s, hs⟩
      have hsw : s * (g⁻¹ * z) * s⁻¹ = g⁻¹ * z := by
        calc s * (g⁻¹ * z) * s⁻¹ = (s * g * s⁻¹)⁻¹ * (s * z * s⁻¹) := by group
          _ = g⁻¹ * z := by rw [hsg, hsz]
      calc (g⁻¹ * z) * s = (s * (g⁻¹ * z) * s⁻¹) * s := by rw [hsw]
        _ = s * (g⁻¹ * z) := by group
    have hS'_card : Nat.card S' = Nat.card S :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ Cz.subtype_injective).symm.toEquiv
    have hS'_dvd_Cw : Nat.card S ∣ Nat.card (Subgroup.centralizer ({g⁻¹ * z} : Set G)) := by
      rw [← hS'_card]
      exact Subgroup.card_dvd_of_le hS'_le_Cw
    have hCz_mul := Subgroup.card_mul_index Cz
    have hCw_mul := Subgroup.card_mul_index (Subgroup.centralizer ({g⁻¹ * z} : Set G))
    have hS_mul := Subgroup.card_mul_index (S : Subgroup Cz)
    have hS_ndvd : ¬ 2 ∣ (S : Subgroup Cz).index := S.not_dvd_index
    by_contra hCz_ndvd
    have h2_ndvd_prod : ¬ 2 ∣ (S : Subgroup Cz).index * Cz.index :=
      Nat.Prime.not_dvd_mul Nat.prime_two hS_ndvd hCz_ndvd
    have hG_eq : Nat.card S * ((S : Subgroup Cz).index * Cz.index) = Nat.card G := by
      rw [← mul_assoc, hS_mul, hCz_mul]
    obtain ⟨q, hq⟩ := hS'_dvd_Cw
    obtain ⟨r, hr⟩ := h2w
    have hG_eq2 : Nat.card S * (q * (2 * r)) = Nat.card G := by
      calc Nat.card S * (q * (2 * r)) = (Nat.card S * q) * (2 * r) := by ring
        _ = Nat.card (Subgroup.centralizer ({g⁻¹ * z} : Set G)) *
              (Subgroup.centralizer ({g⁻¹ * z} : Set G)).index := by rw [← hq, ← hr]
        _ = Nat.card G := hCw_mul
    have heq_cancel : (S : Subgroup Cz).index * Cz.index = q * (2 * r) :=
      mul_left_cancel₀ Nat.card_pos.ne' (hG_eq.trans hG_eq2.symm)
    exact h2_ndvd_prod ⟨q * r, by rw [heq_cancel]; ring⟩

variable {F G : Type*} [Field F] [CharP F 2] [Group G] [Finite G]

lemma augmentation_eq_zero_of_mem_evenClassIdeal {z : Subalgebra.center F F[G]}
    (hz : z ∈ evenClassIdeal F G) :
    MonoidAlgebra.augmentation F G z.1 = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [augmentation_eq_sum_coeff]
  let Ω := MulAction.orbitRel.Quotient (ConjAct G) G
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : G ↦ (⟦a⟧ : Ω))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  obtain ⟨g, rfl⟩ := Quotient.exists_rep ω
  set S := Finset.univ.filter (fun a : G ↦ (⟦a⟧ : Ω) = ⟦g⟧)
  have hmemS : ∀ a : G, a ∈ S ↔ a ∈ MulAction.orbit (ConjAct G) g := fun a ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.eq (r := MulAction.orbitRel (ConjAct G) G)
  have hconst : ∀ a ∈ S, z.1.coeff a = z.1.coeff g := fun a ha ↦ by
    obtain ⟨x, rfl⟩ := (hmemS a).mp ha
    change z.1.coeff (ConjAct.ofConjAct x * g * (ConjAct.ofConjAct x)⁻¹) = z.1.coeff g
    exact coeff_conj_eq_of_mem_center z.2 (ConjAct.ofConjAct x) g
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  by_cases hg0 : z.1.coeff g = 0
  · rw [hg0, mul_zero]
  · have h2dvd : 2 ∣ (Subgroup.centralizer ({g} : Set G)).index := hz g hg0
    have hstab_equiv :
        MulAction.stabilizer (ConjAct G) g ≃ Subgroup.centralizer ({g} : Set G) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.ofConjAct x, by
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          have hxg : ConjAct.ofConjAct x * g * (ConjAct.ofConjAct x)⁻¹ = g := hx
          calc g * ConjAct.ofConjAct x
              = (ConjAct.ofConjAct x * g * (ConjAct.ofConjAct x)⁻¹) * ConjAct.ofConjAct x := by
                rw [hxg]
            _ = ConjAct.ofConjAct x * g := by group⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct x, by
          change x * g * x⁻¹ = g
          have h := hx g rfl
          calc x * g * x⁻¹ = (g * x) * x⁻¹ := by rw [← h]
            _ = g := by group⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext rfl }
    have hstab_idx : (MulAction.stabilizer (ConjAct G) g).index =
        (Subgroup.centralizer ({g} : Set G)).index := by
      have h1 := Subgroup.card_mul_index (MulAction.stabilizer (ConjAct G) g)
      have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({g} : Set G))
      have hG_eq : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
      rw [Nat.card_congr hstab_equiv, hG_eq] at h1
      exact mul_left_cancel₀ Nat.card_pos.ne' (h1.trans h2.symm)
    have hScard : S.card = (Subgroup.centralizer ({g} : Set G)).index := by
      have heq : (S : Set G) = MulAction.orbit (ConjAct G) g := Set.ext hmemS
      have h1 : S.card = Nat.card (MulAction.orbit (ConjAct G) g) := by
        rw [← heq, Nat.card_eq_fintype_card]; simp
      rw [h1, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) g)]
      exact hstab_idx
    obtain ⟨q, hq⟩ := h2dvd
    rw [hScard, hq, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul, zero_mul]

lemma isNilpotent_mul_principalBlockIdempotent_of_mem_evenClassIdeal
    {z : Subalgebra.center F F[G]} (hz : z ∈ evenClassIdeal F G) :
    IsNilpotent (MonoidAlgebra.principalBlockIdempotent F G * z.1) := by
  set b₀ := MonoidAlgebra.principalBlockIdempotent F G
  have hb₀ : Ring.IsBlockIdempotent b₀ :=
    MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent F G
  have _ : IsLocalRing hb₀.isIdempotentElem_centerElem.Corner := hb₀.isLocalRing_centerCorner
  have _ : IsArtinianRing hb₀.isIdempotentElem_centerElem.Corner := IsArtinianRing.of_finite F _
  let c : hb₀.isIdempotentElem_centerElem.Corner :=
    ⟨hb₀.centerElem * z, (Subsemigroup.mem_corner_iff hb₀.isIdempotentElem_centerElem).mpr
      ⟨by rw [← mul_assoc, hb₀.isIdempotentElem_centerElem.eq],
       by rw [mul_comm hb₀.centerElem z, mul_assoc, hb₀.isIdempotentElem_centerElem.eq,
         mul_comm z hb₀.centerElem]⟩⟩
  have hc_not_unit : ¬ IsUnit c := by
    rintro ⟨u, hu⟩
    have hmul : (c * (u⁻¹ : Units _).val).1.1 = b₀ := by
      have h1 : (c * (u⁻¹ : Units _).val : hb₀.isIdempotentElem_centerElem.Corner) = 1 := by
        rw [← hu]; exact Units.mul_inv u
      exact congrArg (fun x : hb₀.isIdempotentElem_centerElem.Corner ↦ x.1.1) h1
    have haug := congrArg (MonoidAlgebra.augmentation F G) hmul
    rw [MonoidAlgebra.augmentation_principalBlockIdempotent] at haug
    have hmul_val : (c * (u⁻¹ : Units _).val).1.1 = b₀ * z.1 * (u⁻¹ : Units _).val.1.1 := rfl
    rw [hmul_val, map_mul, map_mul, augmentation_eq_zero_of_mem_evenClassIdeal hz,
      mul_zero, zero_mul] at haug
    exact zero_ne_one haug
  obtain ⟨n, hn⟩ := isNilpotent_of_not_isUnit_local_artinian hc_not_unit
  refine ⟨n + 1, ?_⟩
  have hpow_val : ∀ k : ℕ, 1 ≤ k → (c ^ k).1.1 = (b₀ * z.1) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; rw [pow_one, pow_one]; rfl
      · rw [pow_succ, pow_succ, ← ih (by omega)]; rfl
  have h0 : (c ^ (n + 1)).1.1 = 0 := by
    rw [pow_succ, hn, zero_mul]; rfl
  rwa [hpow_val (n + 1) (Nat.succ_pos n)] at h0

end EvenClassIdeal

section CentralizerSylow

/-- If `P` is a Sylow $2$-subgroup of `G`, then `C_G(P)` is $2$-nilpotent. -/
theorem isPNilpotent_centralizer_sylow {G : Type*} [Group G] [Finite G] (P : Sylow 2 G) :
    Group.IsPNilpotent 2 (Subgroup.centralizer (P : Set G)) := by
  set C := Subgroup.centralizer (P : Set G)
  let Z : Subgroup C := (P : Subgroup G).subgroupOf C
  have hZ_2 : IsPGroup 2 Z := fun ⟨⟨x, hxC⟩, hxP⟩ ↦ by
    obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
    have hval : x ^ 2 ^ k = 1 := by
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hval
  have hZ_sylow : ∀ Q : Subgroup C, IsPGroup 2 Q → Z ≤ Q → Q ≤ Z := fun Q hQ hZQ ↦ by
    let Q' : Subgroup G := Q.map C.subtype
    have hQ'_2 : IsPGroup 2 Q' := hQ.map C.subtype
    have hcomm : ∀ x ∈ (P : Subgroup G), ∀ y ∈ Q', x * y = y * x := by
      rintro x hx _ ⟨⟨y, hyC⟩, -, rfl⟩
      exact hyC x hx
    have hmul_sub : ∀ a b : G, a ∈ (P : Subgroup G) → b ∈ Q' →
        ∃ k : ℕ, (a * b) ^ (2 ^ k) = 1 := fun a b ha hb ↦ by
      obtain ⟨k₁, hk₁⟩ := P.isPGroup ⟨a, ha⟩
      obtain ⟨k₂, hk₂⟩ := hQ'_2 ⟨b, hb⟩
      have ha1 : a ^ 2 ^ k₁ = 1 := by
        simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk₁
      have hb1 : b ^ 2 ^ k₂ = 1 := by
        simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk₂
      refine ⟨max k₁ k₂, ?_⟩
      rw [Commute.mul_pow (hcomm a ha b hb)]
      obtain ⟨r₁, hr₁⟩ := Nat.pow_dvd_pow 2 (le_max_left k₁ k₂)
      obtain ⟨r₂, hr₂⟩ := Nat.pow_dvd_pow 2 (le_max_right k₁ k₂)
      have ha' : a ^ 2 ^ max k₁ k₂ = 1 := by rw [hr₁, pow_mul, ha1, one_pow]
      have hb' : b ^ 2 ^ max k₁ k₂ = 1 := by rw [hr₂, pow_mul, hb1, one_pow]
      rw [ha', hb', one_mul]
    let PQ : Subgroup G :=
      { carrier := {g : G | ∃ a ∈ (P : Subgroup G), ∃ b ∈ Q', a * b = g}
        one_mem' := ⟨1, P.one_mem, 1, Q'.one_mem, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, P.mul_mem ha₁ ha₂, b₁ * b₂, Q'.mul_mem hb₁ hb₂, ?_⟩
          calc (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by simp only [mul_assoc]
            _ = a₁ * (b₁ * a₂) * b₂ := by rw [hcomm a₂ ha₂ b₁ hb₁]
            _ = (a₁ * b₁) * (a₂ * b₂) := by simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨a⁻¹, P.inv_mem ha, b⁻¹, Q'.inv_mem hb, ?_⟩
          rw [mul_inv_rev, ← hcomm a⁻¹ (P.inv_mem ha) b⁻¹ (Q'.inv_mem hb)] }
    have hPQ_2 : IsPGroup 2 PQ := fun ⟨g, a, ha, b, hb, hab⟩ ↦ by
      obtain ⟨k, hk⟩ := hmul_sub a b ha hb
      exact ⟨k, Subtype.ext (by simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one, ← hab])⟩
    have hP_le_PQ : (P : Subgroup G) ≤ PQ := fun a ha ↦ ⟨a, ha, 1, Q'.one_mem, mul_one a⟩
    have hQ'_le_PQ : Q' ≤ PQ := fun b hb ↦ ⟨1, P.one_mem, b, hb, one_mul b⟩
    have hPQ_le_P : PQ ≤ P := P.maximal_isPGroup.le_of_ge hPQ_2 hP_le_PQ
    have hQ'_le_P : Q' ≤ P := hQ'_le_PQ.trans hPQ_le_P
    intro ⟨x, hxC⟩ hxQ
    exact hQ'_le_P ⟨⟨x, hxC⟩, hxQ, rfl⟩
  let S : Sylow 2 C :=
    { toSubgroup := Z
      maximal_isPGroup := ⟨hZ_2, fun Q hQ hZQ ↦ hZ_sylow Q hQ hZQ⟩ }
  have hS_cent : Subgroup.normalizer (S : Set C) ≤ Subgroup.centralizer (S : Set C) :=
    fun ⟨g, hgC⟩ _ ⟨x, hxC⟩ hxS ↦ Subtype.ext (hgC x hxS)
  have hcomp : (MonoidHom.transferSylow S hS_cent).ker.IsComplement' (S : Subgroup C) :=
    MonoidHom.ker_transferSylow_isComplement' S hS_cent
  set N := (MonoidHom.transferSylow S hS_cent).ker
  have hN_ndvd : ¬ 2 ∣ Nat.card N := by
    rw [← hcomp.index_eq_card]
    exact S.not_dvd_index
  have hN_pi : IsPiGroup ({2}ᶜ : Set ℕ) N := by
    rw [isPiGroup_iff_prime_dvd_card]
    intro q _ hqdvd hq2
    rw [Set.mem_singleton_iff] at hq2
    exact hN_ndvd (hq2 ▸ hqdvd)
  rw [Group.isPNilpotent_iff_exists_normal_isComplement'_sylow Nat.prime_two]
  refine ⟨N, inferInstance, hN_pi, fun T ↦ ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq C S T
  have hN_norm : N.Normal := inferInstance
  have hconj : N.map (MulAut.conj g).toMonoidHom = N := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hN_norm.conj_mem y hy g
    · intro hx; refine ⟨g⁻¹ * x * g, by simpa using hN_norm.conj_mem x hx g⁻¹, by group⟩
  have hT : ((g • S : Sylow 2 C) : Subgroup C) =
      (S : Subgroup C).map (MulAut.conj g).toMonoidHom := by
    ext x; simp only [Subgroup.mem_map]; rfl
  rw [hT, ← hconj]
  let f := MulAut.conj g
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    rcases ha₁ with ⟨x₁, hx₁, rfl⟩; rcases hb₁ with ⟨y₁, hy₁, rfl⟩
    rcases ha₂ with ⟨x₂, hx₂, rfl⟩; rcases hb₂ with ⟨y₂, hy₂, rfl⟩
    have hmul : f (x₁ * y₁) = f (x₂ * y₂) := by simpa [f] using heq
    have hxy : x₁ * y₁ = x₂ * y₂ := f.injective hmul
    have hpair := hcomp.1 (a₁ := (⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩)) (a₂ := (⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩)) hxy
    have hx : x₁ = x₂ := congrArg (fun p ↦ p.1.1) hpair
    have hy : y₁ = y₂ := congrArg (fun p ↦ p.2.1) hpair
    ext <;> simp [hx, hy]
  · intro z
    obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩ := hcomp.2 (f.symm z)
    refine ⟨(⟨f x, ⟨x, hx, rfl⟩⟩, ⟨f y, ⟨y, hy, rfl⟩⟩), ?_⟩
    change f x * f y = z
    dsimp only at hxy
    rw [← map_mul, hxy, MulEquiv.apply_symm_apply]

end CentralizerSylow

end PraegerSocle
