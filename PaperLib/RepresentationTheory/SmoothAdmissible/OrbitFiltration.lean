module

public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.Topology.Instances.Rat
public import TauCeti.RepresentationTheory.Character.Twist

import Mathlib.RingTheory.Filtration

/-!
# Double-Coset Orbit Filtrations, Support Exact Sequences, and Krull Specialization

Reusable topological and representation-theoretic infrastructure for analyzing smoothly induced
representations via double-coset filtrations:

1. **Finite-index double-coset topology**: openness, closedness, and finiteness equivalences for
   `P g H` vs. `P g K` (`H ≤ K` normal of finite index), plus the double-coset frontier condition.
2. **Finite locally closed stratifications**: open-prefix and adapted open-prefix orderings placing
   `(closure (O i₀))ᶜ`, `O i₀`, and `closure (O i₀) \ O i₀` consecutively.
3. **Support filtrations and orbit restriction**: `supportSubrep`, `orbitRestriction` into
   `compactSmoothInd`, kernel identification, nonarchimedean surjectivity, and the coborder
   compact-support equivalence.
4. **Semidirect stabilizers and coinvariant reduction**: modular subgroup identities,
   `semidirectProj`, `coinvariantsQuotRep`, and `coinvariantsInflHomEquiv`.
5. **Krull intersection specialization**: nonzero specialized `R`-linear `G`-equivariant form on
   `V ⧸ (ker ev • ⊤)` over a Noetherian integral domain `A`, plus `[Nontrivial]` witnesses.
-/

public section

open Function
open scoped Pointwise Topology

/-! ### 1. Finite-index double-coset openness, closedness, and finiteness -/

namespace DoubleCoset

section FiniteIndexDoubleCosets

private lemma mem_dc {G : Type*} [Group G] {P H : Subgroup G} {u x : G} :
    x ∈ (P : Set G) * {u} * (H : Set G) ↔ ∃ p ∈ P, ∃ h ∈ H, x = p * u * h :=
  DoubleCoset.mem_doubleCoset

private lemma exists_nonempty_interior_of_finite_iUnion_isLocallyClosed {X ι : Type*}
    [TopologicalSpace X] [Nonempty X] [Finite ι] {A : ι → Set X}
    (hloc : ∀ i, IsLocallyClosed (A i)) (hcov : ⋃ i, A i = Set.univ) :
    ∃ i, (interior (A i)).Nonempty := by
  classical
  by_contra hall; push Not at hall
  have hdense : ∀ i, Dense (closure (A i))ᶜ := fun i ↦ by
    rw [← interior_eq_empty_iff_dense_compl]; by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨y, hy_int, hy_s⟩ :=
      mem_closure_iff.mp (interior_subset hx) (interior (closure (A i))) isOpen_interior hx
    have hy : y ∈ interior (A i) := mem_interior.mpr ⟨interior (closure (A i)) ∩ coborder (A i),
      fun _ ⟨hz₁, hz₂⟩ ↦ coborder_inter_closure (s := A i) ▸ ⟨hz₂, interior_subset hz₁⟩,
      isOpen_interior.inter (hloc i).isOpen_coborder, ⟨hy_int, subset_coborder hy_s⟩⟩
    rwa [hall i] at hy
  have hfin : ∀ s : Finset ι, Dense (⋂ i ∈ s, (closure (A i))ᶜ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [dense_univ]
    | @insert a s _ ih =>
      rw [Finset.set_biInter_insert, dense_iff_inter_open]; intro U hU hUne
      obtain ⟨x, hxU, hxa⟩ := (hdense a).inter_open_nonempty U hU hUne
      obtain ⟨y, ⟨hyU, hya⟩, hys⟩ := ih.inter_open_nonempty (U ∩ (closure (A a))ᶜ)
        (hU.inter isClosed_closure.isOpen_compl) ⟨x, hxU, hxa⟩
      exact ⟨y, hyU, hya, hys⟩
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := (by simpa only [Finset.mem_univ, Set.iInter_true] using hfin Finset.univ :
    Dense (⋂ i : ι, (closure (A i))ᶜ)).nonempty
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
  exact (Set.mem_iInter.mp hx i) (subset_closure hi)

private lemma mul_right_doubleCoset_eq_of_normal {G : Type*} [Group G] (P : Subgroup G)
    {H K : Subgroup G} (hHK : H ≤ K) [hN : (H.subgroupOf K).Normal] (g : G) {k : G} (hk : k ∈ K) :
    (fun x : G ↦ x * k) '' ((P : Set G) * {g} * (H : Set G)) =
      (P : Set G) * {g * k} * (H : Set G) := by
  ext x; simp only [Set.mem_image, mem_dc]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, h, hh, rfl⟩, rfl⟩
    refine ⟨p, hp, k⁻¹ * h * k, ?_, by group⟩
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      hN.conj_mem ⟨h, hHK hh⟩ hh ⟨k, hk⟩⁻¹
  · rintro ⟨p, hp, h, hh, rfl⟩
    refine ⟨p * g * (k * h * k⁻¹), ⟨p, hp, k * h * k⁻¹, ?_, rfl⟩, by group⟩
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using
      hN.conj_mem ⟨h, hHK hh⟩ hh ⟨k, hk⟩

private lemma iUnion_doubleCoset_eq_of_normal {G : Type*} [Group G] (P : Subgroup G)
    {H K : Subgroup G} (hHK : H ≤ K) (g : G) :
    ⋃ q : K ⧸ H.subgroupOf K, (P : Set G) * {g * (q.out : G)} * (H : Set G) =
      (P : Set G) * {g} * (K : Set G) := by
  ext x; simp only [Set.mem_iUnion, mem_dc]
  refine ⟨fun ⟨q, p, hp, h, hh, hEq⟩ ↦
    ⟨p, hp, (q.out : G) * h, K.mul_mem q.out.2 (hHK hh), by rw [hEq]; group⟩, ?_⟩
  rintro ⟨p, hp, k, hk, rfl⟩
  let q : K ⧸ H.subgroupOf K := QuotientGroup.mk ⟨k, hk⟩
  have hrel : (q.out)⁻¹ * (⟨k, hk⟩ : K) ∈ H.subgroupOf K :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))
  exact ⟨q, p, hp, (q.out : G)⁻¹ * k, hrel, by group⟩

private lemma isClopen_preimage_doubleCoset_of_finiteIndex {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (P : Subgroup G) {H K : Subgroup G}
    (hHK : H ≤ K) [(H.subgroupOf K).Normal] [(H.subgroupOf K).FiniteIndex] (g : G)
    (hloc : IsLocallyClosed ((P : Set G) * {g} * (H : Set G))) :
    IsClopen (((↑) : ((P : Set G) * {g} * (K : Set G)) → G) ⁻¹'
      ((P : Set G) * {g} * (H : Set G))) := by
  set S : Set G := (P : Set G) * {g} * (K : Set G)
  have : Nonempty S := ⟨⟨g, DoubleCoset.mem_doubleCoset_self P K g⟩⟩
  let D : K ⧸ H.subgroupOf K → Set G := fun q ↦ (P : Set G) * {g * (q.out : G)} * (H : Set G)
  let A : K ⧸ H.subgroupOf K → Set S := fun q ↦ (↑) ⁻¹' (D q)
  have hD_eq : ∀ q, D q = (Homeomorph.mulRight (q.out : G)) '' ((P : Set G) * {g} * (H : Set G)) :=
    fun q ↦ (mul_right_doubleCoset_eq_of_normal P hHK g q.out.2).symm
  have hA_loc : ∀ q, IsLocallyClosed (A q) := fun q ↦
    (by rw [hD_eq q, (Homeomorph.mulRight (q.out : G)).image_eq_preimage_symm]
        exact hloc.preimage (Homeomorph.mulRight (q.out : G)).symm.continuous :
      IsLocallyClosed (D q)).preimage continuous_subtype_val
  have hA_cov : ⋃ q, A q = Set.univ := by
    ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, A]
    exact Set.mem_iUnion.mp (by rwa [iUnion_doubleCoset_eq_of_normal P hHK g])
  have : Finite (K ⧸ H.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨q₀, ⟨x₀, hx₀⟩⟩ := exists_nonempty_interior_of_finite_iUnion_isLocallyClosed hA_loc hA_cov
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := mem_interior.mp hx₀
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hW_open
  have hx₀U : (x₀ : G) ∈ U := Set.mem_preimage.mp (hU_eq.symm ▸ hx₀W)
  have hUS : U ∩ S ⊆ D q₀ := fun y ⟨hyU, hyS⟩ ↦
    hW_sub (hU_eq ▸ (Set.mem_preimage.mpr hyU : (⟨y, hyS⟩ : S) ∈ Subtype.val ⁻¹' U))
  have hopen_q : ∀ q, IsOpen (A q) := fun q ↦ by
    rw [isOpen_induced_iff]
    let kq : G := (q₀.out : G)⁻¹ * (q.out : G)
    have hkqK : kq ∈ K := K.mul_mem (K.inv_mem q₀.out.2) q.out.2
    have hD_shift : (fun z : G ↦ z * kq) '' D q₀ = D q := by
      rw [hD_eq q₀, ← Set.image_comp]
      have : ((fun z : G ↦ z * kq) ∘ ⇑(Homeomorph.mulRight (q₀.out : G))) =
          (fun z : G ↦ z * (q.out : G)) := by ext z; simp [kq, mul_assoc]
      rw [this, mul_right_doubleCoset_eq_of_normal P hHK g q.out.2]
    refine ⟨⋃ p ∈ P, ⋃ h ∈ H, (fun z : G ↦ p * z * h * kq) '' U,
      isOpen_biUnion fun p _ ↦ isOpen_biUnion fun h _ ↦ ?_, ?_⟩
    · let φ : G ≃ₜ G :=
        ((Homeomorph.mulLeft p).trans (Homeomorph.mulRight h)).trans (Homeomorph.mulRight kq)
      rw [show (fun z : G ↦ p * z * h * kq) = ⇑φ by ext z; simp [φ]]; exact φ.isOpenMap U hU_open
    · ext ⟨y, hyS⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, A]
      refine ⟨?_, fun hyD ↦ ?_⟩
      · rintro ⟨p, hp, h, hh, z, hzU, hEqy⟩
        obtain ⟨p', hp', k', hk', hEq⟩ := mem_dc.mp hyS
        have hzS : z ∈ S := mem_dc.mpr ⟨p⁻¹ * p', P.mul_mem (P.inv_mem hp) hp',
          k' * kq⁻¹ * h⁻¹, K.mul_mem (K.mul_mem hk' (K.inv_mem hkqK)) (K.inv_mem (hHK hh)), by
            have : p * z * h * kq = p' * g * k' := hEqy.trans hEq
            calc z = p⁻¹ * (p * z * h * kq) * kq⁻¹ * h⁻¹ := by group
              _ = p⁻¹ * p' * g * (k' * kq⁻¹ * h⁻¹) := by rw [this]; group⟩
        obtain ⟨p₁, hp₁, h₁, hh₁, hEq₁⟩ := mem_dc.mp (hUS ⟨hzU, hzS⟩)
        exact hEqy ▸ hD_shift ▸ ⟨p * z * h, mem_dc.mpr ⟨p * p₁, P.mul_mem hp hp₁, h₁ * h,
          H.mul_mem hh₁ hh, by rw [hEq₁]; group⟩, rfl⟩
      · obtain ⟨w, hw, hwEq⟩ := hD_shift.symm ▸ hyD
        have hy_pre : y * kq⁻¹ ∈ D q₀ := by rwa [show y * kq⁻¹ = w by rw [← hwEq]; group]
        have hEq_dc : (P : Set G) * {(x₀ : G)} * (H : Set G) = D q₀ :=
          DoubleCoset.doubleCoset_eq_of_mem (hW_sub hx₀W)
        obtain ⟨p, hp, h, hh, hEq⟩ := mem_dc.mp (hEq_dc.symm ▸ hy_pre)
        exact ⟨p, hp, h, hh, (x₀ : G), hx₀U, by rw [← hEq, inv_mul_cancel_right]⟩
  let q₁ : K ⧸ H.subgroupOf K := QuotientGroup.mk 1
  have hDq₁ : D q₁ = (P : Set G) * {g} * (H : Set G) := by
    have hrel : (q₁.out)⁻¹ * (1 : K) ∈ H.subgroupOf K :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q₁))
    have hq₁ : (q₁.out : G) ∈ H := by
      simpa only [mul_one, Subgroup.mem_subgroupOf, Subgroup.coe_inv, Subgroup.inv_mem_iff]
        using hrel
    exact DoubleCoset.doubleCoset_eq_of_mem (mem_dc.mpr ⟨1, P.one_mem, q₁.out, hq₁, by simp⟩)
  refine ⟨?_, hDq₁ ▸ hopen_q q₁⟩
  rw [← isOpen_compl_iff]
  have hcompl : (((↑) : S → G) ⁻¹' ((P : Set G) * {g} * (H : Set G)))ᶜ =
      ⋃ (q : K ⧸ H.subgroupOf K) (_ : D q ≠ (P : Set G) * {g} * (H : Set G)), A q := by
    ext ⟨x, hxS⟩; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, A]
    refine ⟨fun hxnot ↦ ?_, fun ⟨q, hne, hxq⟩ hxH ↦
      hne (DoubleCoset.eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨x, hxq, hxH⟩))⟩
    obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp (by rwa [iUnion_doubleCoset_eq_of_normal P hHK g])
    exact ⟨q, fun hEq ↦ hxnot (hEq ▸ hxq), hxq⟩
  rw [hcompl]; exact isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ hopen_q q

private lemma image_preimage_doubleCoset_eq {G : Type*} [Group G] (P : Subgroup G)
    {H K : Subgroup G} (hHK : H ≤ K) (g : G) :
    ((↑) : ((P : Set G) * {g} * (K : Set G)) → G) ''
      (((↑) : ((P : Set G) * {g} * (K : Set G)) → G) ⁻¹' ((P : Set G) * {g} * (H : Set G))) =
      (P : Set G) * {g} * (H : Set G) :=
  (Subtype.image_preimage_coe _ _).trans <| Set.inter_eq_right.mpr fun _ hx ↦
    let ⟨p, hp, h, hh, hEq⟩ := mem_dc.mp hx; mem_dc.mpr ⟨p, hp, h, hHK hh, hEq⟩

/-- If `H ≤ K` is normal of finite index in `K` and `P g H` is locally closed in a topological
group `G`, then `P g H` is open in `G` if and only if `P g K` is open in `G`. -/
theorem isOpen_doubleCoset_iff_of_finiteIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Subgroup G) {H K : Subgroup G} (hHK : H ≤ K)
    [(H.subgroupOf K).Normal] [(H.subgroupOf K).FiniteIndex] (g : G)
    (hloc : IsLocallyClosed ((P : Set G) * {g} * (H : Set G))) :
    IsOpen ((P : Set G) * {g} * (H : Set G)) ↔ IsOpen ((P : Set G) * {g} * (K : Set G)) :=
  ⟨fun hopen ↦ (iUnion_doubleCoset_eq_of_normal P hHK g) ▸ isOpen_iUnion fun q ↦
      (mul_right_doubleCoset_eq_of_normal P hHK g q.out.2) ▸
        (Homeomorph.mulRight (q.out : G)).isOpenMap _ hopen,
    fun hopenK ↦ (image_preimage_doubleCoset_eq P hHK g) ▸ hopenK.isOpenMap_subtype_val _
      (isClopen_preimage_doubleCoset_of_finiteIndex P hHK g hloc).isOpen⟩

/-- If `H ≤ K` is normal of finite index in `K` and `P g H` is locally closed in a topological
group `G`, then `P g H` is closed in `G` if and only if `P g K` is closed in `G`. -/
theorem isClosed_doubleCoset_iff_of_finiteIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Subgroup G) {H K : Subgroup G} (hHK : H ≤ K)
    [(H.subgroupOf K).Normal] [(H.subgroupOf K).FiniteIndex] (g : G)
    (hloc : IsLocallyClosed ((P : Set G) * {g} * (H : Set G))) :
    IsClosed ((P : Set G) * {g} * (H : Set G)) ↔ IsClosed ((P : Set G) * {g} * (K : Set G)) :=
  ⟨fun hclosed ↦ by
      have : Finite (K ⧸ H.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
      exact (iUnion_doubleCoset_eq_of_normal P hHK g) ▸ isClosed_iUnion_of_finite fun q ↦
        (mul_right_doubleCoset_eq_of_normal P hHK g q.out.2) ▸
          (Homeomorph.mulRight (q.out : G)).isClosedMap _ hclosed,
    fun hclosedK ↦ (image_preimage_doubleCoset_eq P hHK g) ▸ hclosedK.isClosedMap_subtype_val _
      (isClopen_preimage_doubleCoset_of_finiteIndex P hHK g hloc).isClosed⟩

/-- If `H ≤ K` has finite index in `K`, then the double coset space `P \ G / H` is finite if and
only if `P \ G / K` is finite. -/
theorem finite_doubleCosets_iff_of_finiteIndex {G : Type*} [Group G] (P : Subgroup G)
    {H K : Subgroup G} (hHK : H ≤ K) [(H.subgroupOf K).FiniteIndex] :
    Finite (DoubleCoset.Quotient (P : Set G) (H : Set G)) ↔
      Finite (DoubleCoset.Quotient (P : Set G) (K : Set G)) := by
  constructor
  · intro _
    let f : DoubleCoset.Quotient (P : Set G) (H : Set G) →
        DoubleCoset.Quotient (P : Set G) (K : Set G) :=
      Quotient.lift (fun g ↦ DoubleCoset.mk P K g) fun _ _ h ↦
        let ⟨p, hp, x, hx, hEq⟩ := DoubleCoset.rel_iff.mp h
        DoubleCoset.eq.mpr ⟨p, hp, x, hHK hx, hEq⟩
    exact Finite.of_surjective f fun q ↦ Quotient.inductionOn q fun g ↦ ⟨DoubleCoset.mk P H g, rfl⟩
  · intro _
    have : Finite (K ⧸ H.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
    refine Finite.of_surjective (fun qr : DoubleCoset.Quotient (P : Set G) (K : Set G) ×
        (K ⧸ H.subgroupOf K) ↦ DoubleCoset.mk P H (qr.1.out * (qr.2.out : G)))
      fun q ↦ Quotient.inductionOn q fun g ↦ ?_
    let qK : DoubleCoset.Quotient (P : Set G) (K : Set G) := DoubleCoset.mk P K g
    obtain ⟨p, hp, k, hk, hgk⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' qK)
    let r : K ⧸ H.subgroupOf K := QuotientGroup.mk ⟨k, hk⟩
    have hr : (r.out)⁻¹ * (⟨k, hk⟩ : K) ∈ H.subgroupOf K :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq r))
    exact ⟨(qK, r), DoubleCoset.eq.mpr ⟨p, hp, (r.out : G)⁻¹ * k, hr, by rw [hgk]; group⟩⟩

/-- Double cosets of two subgroups in any topological group automatically satisfy the frontier
condition: if `P u H` meets `closure (P v H)`, then `P u H ⊆ closure (P v H)`. -/
theorem subset_closure_doubleCoset_of_inter_nonempty {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P H : Subgroup G) (u v : G)
    (hne : (((P : Set G) * {u} * (H : Set G)) ∩
      closure ((P : Set G) * {v} * (H : Set G))).Nonempty) :
    (P : Set G) * {u} * (H : Set G) ⊆ closure ((P : Set G) * {v} * (H : Set G)) := by
  obtain ⟨x, hxU, hxC⟩ := hne
  have hEq : (P : Set G) * {x} * (H : Set G) = (P : Set G) * {u} * (H : Set G) :=
    DoubleCoset.doubleCoset_eq_of_mem hxU
  intro y hy; obtain ⟨p, hp, h, hh, rfl⟩ := mem_dc.mp (hEq.symm ▸ hy)
  let φ : G ≃ₜ G := (Homeomorph.mulLeft p).trans (Homeomorph.mulRight h)
  have hinv : φ '' ((P : Set G) * {v} * (H : Set G)) = (P : Set G) * {v} * (H : Set G) := by
    ext z; simp only [Set.mem_image, mem_dc]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p', hp', h', hh', rfl⟩, rfl⟩
      exact ⟨p * p', P.mul_mem hp hp', h' * h, H.mul_mem hh' hh, by simp [φ, mul_assoc]⟩
    · rintro ⟨p', hp', h', hh', rfl⟩
      exact ⟨p⁻¹ * p' * v * (h' * h⁻¹),
        ⟨p⁻¹ * p', P.mul_mem (P.inv_mem hp) hp', h' * h⁻¹, H.mul_mem hh' (H.inv_mem hh), rfl⟩,
        by simp [φ]; group⟩
  have hmem : φ x ∈ φ '' closure ((P : Set G) * {v} * (H : Set G)) := ⟨x, hxC, rfl⟩
  rwa [φ.image_closure, hinv] at hmem

end FiniteIndexDoubleCosets

end DoubleCoset

/-! ### 2. Finite locally closed stratifications and adapted open orderings -/

namespace Topology

section FiniteStratification

private lemma exists_antitone_equiv_fin {α : Type*} [PartialOrder α] [Fintype α] :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ j₁ j₂, e j₁ ≤ e j₂ → j₂ ≤ j₁ := by
  classical
  suffices h : ∀ n : ℕ, ∀ {β : Type _} [PartialOrder β] [Fintype β], Fintype.card β = n →
      ∃ e : Fin n ≃ β, ∀ j₁ j₂, e j₁ ≤ e j₂ → j₂ ≤ j₁ from h (Fintype.card α) rfl
  intro n; induction n with
  | zero =>
    intro β _ _ hcard
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) β, fun j ↦ j.elim0⟩
  | succ n ih =>
    intro β _ _ hcard
    have hcard' : (Finset.univ : Finset β).card = n + 1 := hcard
    obtain ⟨m, hm⟩ := (Finset.univ : Finset β).exists_maximal (Finset.card_pos.mp (by omega))
    have hcardγ : Fintype.card {b : β // b ≠ m} = n := by
      have h1 := Fintype.card_subtype_compl (fun b : β ↦ b = m)
      have h2 : Fintype.card {b : β // b = m} = 1 := Fintype.card_unique
      change Fintype.card {b : β // ¬ b = m} = n; omega
    obtain ⟨e', he'⟩ := ih (β := {b : β // b ≠ m}) hcardγ
    let e : Fin (n + 1) ≃ β :=
      { toFun := Fin.cases m (fun j ↦ (e' j).1)
        invFun := fun b ↦ if hb : b = m then 0 else (e'.symm ⟨b, hb⟩).succ
        left_inv := fun j ↦ Fin.cases (by simp) (fun i ↦ by simp [(e' i).2]) j
        right_inv := fun b ↦ by by_cases hb : b = m <;> simp [hb] }
    refine ⟨e, fun j₁ j₂ hle ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨i₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨i₂, rfl⟩
    · exact le_refl _
    · have hmle : m ≤ (e' i₂).1 := by simpa [e] using hle
      exact False.elim ((e' i₂).2 (le_antisymm (hm.2 (Finset.mem_univ _) hmle) hmle))
    · exact Fin.zero_le _
    · exact Fin.succ_le_succ_iff.mpr (he' i₁ i₂ (by simpa [e] using hle))

private lemma isOpen_biUnion_upper_of_stratification {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (O : ι → Set X) (hdisj : Pairwise (Disjoint on O)) (hcover : ⋃ i, O i = Set.univ)
    (hfront : ∀ i j, (O i ∩ closure (O j)).Nonempty → O i ⊆ closure (O j))
    (S : Set ι) (hupper : ∀ i ∈ S, ∀ j, O i ⊆ closure (O j) → j ∈ S) :
    IsOpen (⋃ i ∈ S, O i) := by
  rw [← isClosed_compl_iff]
  have hcompl : (⋃ i ∈ S, O i)ᶜ = ⋃ i ∈ Sᶜ, O i := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    refine ⟨fun hx ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
      ⟨i, fun hiS ↦ hx i hiS hi, hi⟩, fun ⟨i, hiSc, hi⟩ j hjS hj ↦
      hiSc ((by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hi hj : i = j) ▸ hjS)⟩
  rw [hcompl, ← closure_subset_iff_isClosed, (Set.toFinite Sᶜ).closure_biUnion]
  intro x hx; obtain ⟨j, hjSc, hxj⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
  exact Set.mem_iUnion₂.mpr ⟨i, fun hiS ↦ hjSc (hupper i hiS j (hfront i j ⟨x, hxi, hxj⟩)), hxi⟩

/-- Given a finite partition of a topological space into nonempty locally closed strata satisfying
the frontier condition and a distinguished stratum `i₀`, there exists an ordering `e` and an index
`a` with `e a = i₀` such that every prefix union is open, the prefix before `a` equals
`(closure (O i₀))ᶜ`, the prefix through `a` equals `(closure (O i₀) \ O i₀)ᶜ`, and every stratum
strictly after `a` lies in `closure (O i₀) \ O i₀`. -/
theorem exists_adapted_open_prefix_ordering {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (O : ι → Set X) (hdisj : Pairwise (Disjoint on O)) (hcover : ⋃ i, O i = Set.univ)
    (hne : ∀ i, (O i).Nonempty) (hloc : ∀ i, IsLocallyClosed (O i))
    (hfront : ∀ i j, (O i ∩ closure (O j)).Nonempty → O i ⊆ closure (O j)) (i₀ : ι) :
    ∃ (e : Fin (Fintype.card ι) ≃ ι) (a : Fin (Fintype.card ι)),
      e a = i₀ ∧
      (∀ k : Fin (Fintype.card ι + 1),
        IsOpen (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < k.1), O (e j))) ∧
      (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < a.castSucc.1), O (e j)) = (closure (O i₀))ᶜ ∧
      (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < a.succ.1), O (e j)) = (closure (O i₀) \ O i₀)ᶜ ∧
      (∀ j : Fin (Fintype.card ι), a < j → O (e j) ⊆ closure (O i₀) \ O i₀) := by
  classical
  have hanti : ∀ i j, O i ⊆ closure (O j) → O j ⊆ closure (O i) → i = j := fun i j hij hji ↦ by
    by_contra hne_ij
    have hcl : closure (O i) = closure (O j) :=
      le_antisymm (closure_minimal hij isClosed_closure) (closure_minimal hji isClosed_closure)
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨y, hy_cob, hy_j⟩ := mem_closure_iff.mp (hcl ▸ subset_closure hx)
      (coborder (O i)) (hloc i).isOpen_coborder (subset_coborder hx)
    exact Set.disjoint_left.mp (hdisj hne_ij)
      (coborder_inter_closure (s := O i) ▸ ⟨hy_cob, hcl.symm ▸ subset_closure hy_j⟩) hy_j
  let rk : ι → Fin 3 := fun i ↦ if O i ⊆ closure (O i₀) then if i = i₀ then 1 else 0 else 2
  have hrk_mono : ∀ i j, O i ⊆ closure (O j) → rk i ≤ rk j := fun i j hij ↦ by
    by_cases hi : O i ⊆ closure (O i₀) <;> by_cases hj : O j ⊆ closure (O i₀)
    · by_cases h1 : i = i₀ <;> by_cases h2 : j = i₀
      · simp [rk, h1, h2]
      · exact False.elim (h2 (hanti i₀ j (h1 ▸ hij) hj).symm)
      · simp [rk, hi, h1, h2]
      · simp [rk, hi, hj, h1, h2]
    · simp only [rk, hi, hj, ↓reduceIte]; split_ifs <;> decide
    · exact False.elim (hi (hij.trans (closure_minimal hj isClosed_closure)))
    · simp [rk, hi, hj]
  let po : PartialOrder ι :=
    { le i j := rk i < rk j ∨ (rk i = rk j ∧ O i ⊆ closure (O j))
      le_refl _ := Or.inr ⟨rfl, subset_closure⟩
      le_trans _ _ _ h₁ h₂ := by
        rcases h₁ with h₁ | ⟨hr₁, hs₁⟩ <;> rcases h₂ with h₂ | ⟨hr₂, hs₂⟩
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inl (hr₂ ▸ h₁)
        · exact Or.inl (hr₁.symm ▸ h₂)
        · exact Or.inr ⟨hr₁.trans hr₂, hs₁.trans (closure_minimal hs₂ isClosed_closure)⟩
      le_antisymm i j h₁ h₂ := by
        rcases h₁ with h₁ | ⟨hr₁, hs₁⟩ <;> rcases h₂ with h₂ | ⟨hr₂, hs₂⟩
        · exact False.elim (lt_asymm h₁ h₂)
        · exact False.elim (lt_irrefl _ (hr₂ ▸ h₁))
        · exact False.elim (lt_irrefl _ (hr₁ ▸ h₂))
        · exact hanti i j hs₁ hs₂ }
  obtain ⟨e, he⟩ := @exists_antitone_equiv_fin ι po _
  let a : Fin (Fintype.card ι) := e.symm i₀
  have hrk_i₀ : rk i₀ = 1 := by simp [rk, subset_closure]
  have hcl_sub : ∀ j : Fin (Fintype.card ι), j < a ↔ ¬ O (e j) ⊆ closure (O i₀) := fun j ↦
    ⟨fun hj hsub ↦ not_lt_of_ge (he j a (Or.inl (by
        have hne_i₀ : e j ≠ i₀ := fun h ↦ (ne_of_lt hj) (by simp [a, ← h])
        simp [a, rk, hsub, hne_i₀, hrk_i₀]))) hj,
      fun hnsub ↦ lt_of_le_of_ne (he a j (Or.inl (by simp [a, rk, hnsub, hrk_i₀])))
        fun h ↦ hnsub (by rw [h, show e a = i₀ by simp [a]]; exact subset_closure)⟩
  have hpre_a : (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < a.castSucc.1), O (e j)) =
      (closure (O i₀))ᶜ := by
    ext x; simp only [Fin.val_castSucc, Set.mem_iUnion, Set.mem_compl_iff]
    refine ⟨fun ⟨j, hj, hxj⟩ hcl ↦ (hcl_sub j).mp hj (hfront (e j) i₀ ⟨x, hxj, hcl⟩), fun hx ↦ ?_⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
    exact ⟨e.symm i, (hcl_sub (e.symm i)).mpr (by simpa using fun h ↦ hx (h hxi)),
      by simpa using hxi⟩
  refine ⟨e, a, e.apply_symm_apply i₀, fun k ↦ ?_, hpre_a, ?_, fun j hj x hx ↦ ?_⟩
  · have hEq : (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < k.1), O (e j)) =
        ⋃ i ∈ {i : ι | (e.symm i).1 < k.1}, O i := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨e j, by simpa using hj, hx⟩,
        fun ⟨i, hi, hx⟩ ↦ ⟨e.symm i, hi, by simpa using hx⟩⟩
    rw [hEq]
    refine isOpen_biUnion_upper_of_stratification O hdisj hcover hfront _ fun i hi j hij ↦ ?_
    have hpo : po.le (e (e.symm i)) (e (e.symm j)) := by
      simp only [Equiv.apply_symm_apply]
      exact (lt_or_eq_of_le (hrk_mono i j hij)).elim Or.inl fun heq ↦ Or.inr ⟨heq, hij⟩
    exact lt_of_le_of_lt (Fin.le_def.mp (he (e.symm i) (e.symm j) hpo)) hi
  · have hsplit : (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < a.succ.1), O (e j)) =
        (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < a.castSucc.1), O (e j)) ∪ O (e a) := by
      ext x; simp only [Fin.val_succ, Fin.val_castSucc, Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨j, hj, hx⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun h ↦ Or.inl ⟨j, h, hx⟩)
        (fun h ↦ Or.inr (Fin.ext h ▸ hx)), fun h ↦ h.elim (fun ⟨j, hj, hx⟩ ↦
          ⟨j, Nat.lt_succ_of_lt hj, hx⟩) (fun hx ↦ ⟨a, Nat.lt_succ_self a.1, hx⟩)⟩
    rw [hsplit, hpre_a, e.apply_symm_apply, Set.compl_sdiff, Set.union_comm]
  · exact ⟨not_not.mp (fun h ↦ not_lt_of_gt hj ((hcl_sub j).mpr h)) hx, fun hxi₀ ↦
      Set.disjoint_left.mp (hdisj (fun h ↦ (ne_of_gt hj) (by simp [a, ← h]))) hx hxi₀⟩

/-- Any finite partition of a topological space into nonempty locally closed strata satisfying the
frontier condition admits an ordering `e : Fin (Fintype.card ι) ≃ ι` for which every prefix union
`⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < k.1), O (e j)` is open. -/
theorem exists_open_prefix_ordering {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (O : ι → Set X) (hdisj : Pairwise (Disjoint on O)) (hcover : ⋃ i, O i = Set.univ)
    (hne : ∀ i, (O i).Nonempty) (hloc : ∀ i, IsLocallyClosed (O i))
    (hfront : ∀ i j, (O i ∩ closure (O j)).Nonempty → O i ⊆ closure (O j)) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ k : Fin (Fintype.card ι + 1),
      IsOpen (⋃ (j : Fin (Fintype.card ι)) (_ : j.1 < k.1), O (e j)) := by
  by_cases hne_ι : Nonempty ι
  · obtain ⟨e, _, _, hopen, _⟩ :=
      exists_adapted_open_prefix_ordering O hdisj hcover hne hloc hfront hne_ι.some
    exact ⟨e, hopen⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne_ι
    exact ⟨(finCongr Fintype.card_eq_zero).trans (Equiv.equivOfIsEmpty (Fin 0) ι),
      fun _ ↦ by simp [Fintype.card_eq_zero]⟩

end FiniteStratification

end Topology

/-! ### 3. Support filtration, orbit restriction, and well-supported sections -/

namespace Representation

section SupportSubrep

variable {k G W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid W] [Module k W]

/-- For a right-`H`-invariant subset `Y ⊆ G`, the `H`-subrepresentation of `(smoothInd P σ)|_H`
consisting of smooth `P`-induced functions whose support is contained in `Y`. -/
@[expose] def supportSubrep (H P : Subgroup G) (σ : Representation k P W) (Y : Set G)
    (hY : ∀ y ∈ Y, ∀ h ∈ H, y * h ∈ Y) :
    Subrepresentation ((smoothInd P σ).comp H.subtype) where
  toSubmodule :=
    { carrier := {f : smoothIndSubmodule P σ | Function.support (f : G → W) ⊆ Y}
      zero_mem' := by simp
      add_mem' {f₁ f₂} hf₁ hf₂ :=
        (Function.support_add (f₁ : G → W) (f₂ : G → W)).trans (Set.union_subset hf₁ hf₂)
      smul_mem' c f hf := fun g hg ↦ hf fun hfg ↦ hg (by simp [hfg]) }
  apply_mem_toSubmodule h f hf g hg := by
    simpa only [Subgroup.coe_subtype, mul_inv_cancel_right] using
      hY _ (hf hg) (h : G)⁻¹ (H.inv_mem h.2)

/-- Carrier characterization of `Representation.supportSubrep`. -/
theorem supportSubrep_def (H P : Subgroup G) (σ : Representation k P W) (Y : Set G)
    (hY : ∀ y ∈ Y, ∀ h ∈ H, y * h ∈ Y) :
    ((supportSubrep H P σ Y hY).toSubmodule : Set (smoothIndSubmodule P σ)) =
      {f : smoothIndSubmodule P σ | Function.support (f : G → W) ⊆ Y} := rfl

/-- Membership characterization for `Representation.supportSubrep`. -/
@[simp, grind =]
theorem mem_supportSubrep_iff {H P : Subgroup G} {σ : Representation k P W} {Y : Set G}
    {hY : ∀ y ∈ Y, ∀ h ∈ H, y * h ∈ Y} {f : smoothIndSubmodule P σ} :
    f ∈ supportSubrep H P σ Y hY ↔ Function.support (f : G → W) ⊆ Y := Iff.rfl

/-- Monotonicity of `Representation.supportSubrep` in the support set `Y`. -/
theorem supportSubrep_mono (H P : Subgroup G) (σ : Representation k P W) {Y₁ Y₂ : Set G}
    (hY₁ : ∀ y ∈ Y₁, ∀ h ∈ H, y * h ∈ Y₁) (hY₂ : ∀ y ∈ Y₂, ∀ h ∈ H, y * h ∈ Y₂)
    (hsub : Y₁ ⊆ Y₂) :
    supportSubrep H P σ Y₁ hY₁ ≤ supportSubrep H P σ Y₂ hY₂ := fun _ hf ↦ hf.trans hsub

/-- The support subrepresentation attached to the empty set is `⊥`. -/
@[simp]
theorem supportSubrep_empty (H P : Subgroup G) (σ : Representation k P W) :
    supportSubrep H P σ ∅ (fun _ hy _ _ ↦ False.elim hy) = ⊥ := by
  apply Subrepresentation.toSubmodule_injective; ext f
  simp only [Subrepresentation.mem_toSubmodule, mem_supportSubrep_iff, Set.subset_empty_iff,
    Function.support_eq_empty_iff, Subrepresentation.toSubmodule_bot, Submodule.mem_bot]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- The support subrepresentation attached to `Set.univ` is `⊤`. -/
@[simp]
theorem supportSubrep_univ (H P : Subgroup G) (σ : Representation k P W) :
    supportSubrep H P σ Set.univ (fun _ _ _ _ ↦ Set.mem_univ _) = ⊤ := by
  apply Subrepresentation.toSubmodule_injective; ext f; simp

end SupportSubrep

section OrbitStab

variable {k G W : Type*} [CommSemiring k] [Group G] [AddCommMonoid W] [Module k W]

/-- The orbit stabilizer `H ∩ u⁻¹ P u` viewed as a subgroup of `H`. -/
@[expose] def orbitStabSubgroup (H P : Subgroup G) (u : G) : Subgroup H :=
  (P.map (MulAut.conj u⁻¹)).subgroupOf H

/-- Definitional unfolding of `Representation.orbitStabSubgroup`. -/
theorem orbitStabSubgroup_def (H P : Subgroup G) (u : G) :
    orbitStabSubgroup H P u = (P.map (MulAut.conj u⁻¹)).subgroupOf H := rfl

/-- Membership characterization for `Representation.orbitStabSubgroup`. -/
@[simp, grind =]
theorem mem_orbitStabSubgroup_iff {H P : Subgroup G} {u : G} {h : H} :
    h ∈ orbitStabSubgroup H P u ↔ u * (h : G) * u⁻¹ ∈ P := by
  simp only [orbitStabSubgroup, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  refine ⟨?_, fun hp ↦ ⟨u * (h : G) * u⁻¹, hp, by
    change u⁻¹ * (u * (h : G) * u⁻¹) * (u⁻¹)⁻¹ = (h : G); group⟩⟩
  rintro ⟨p, hp, hEq⟩
  change u⁻¹ * p * (u⁻¹)⁻¹ = (h : G) at hEq
  rwa [show u * (h : G) * u⁻¹ = p by rw [← hEq]; group]

/-- Conjugation by `u` maps `orbitStabSubgroup H P u` homomorphically into `P`. -/
@[expose] def orbitStabConjHom (H P : Subgroup G) (u : G) : orbitStabSubgroup H P u →* P where
  toFun h := ⟨u * (h.1 : G) * u⁻¹, mem_orbitStabSubgroup_iff.mp h.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

/-- Coercion of `Representation.orbitStabConjHom` to the ambient group `G`. -/
@[simp, grind =]
theorem coe_orbitStabConjHom_apply (H P : Subgroup G) (u : G) (h : orbitStabSubgroup H P u) :
    (orbitStabConjHom H P u h : G) = u * (h.1 : G) * u⁻¹ := rfl

/-- The conjugated representation `u⁻¹ · σ` of `orbitStabSubgroup H P u` on `W`. -/
@[expose] def orbitConjRep (H P : Subgroup G) (u : G) (σ : Representation k P W) :
    Representation k (orbitStabSubgroup H P u) W := σ.comp (orbitStabConjHom H P u)

/-- Definitional unfolding of `Representation.orbitConjRep`. -/
theorem orbitConjRep_def (H P : Subgroup G) (u : G) (σ : Representation k P W) :
    orbitConjRep H P u σ = σ.comp (orbitStabConjHom H P u) := rfl

/-- Evaluation of `Representation.orbitConjRep`. -/
@[simp, grind =]
theorem orbitConjRep_apply (H P : Subgroup G) (u : G) (σ : Representation k P W)
    (h : orbitStabSubgroup H P u) (w : W) :
    orbitConjRep H P u σ h w = σ (orbitStabConjHom H P u h) w := rfl

/-- The canonical injective orbit map `(H ∩ u⁻¹ P u) \ H → P \ G`, `⟦h⟧ ↦ ⟦u * h⟧`. -/
@[expose] def orbitQuotientMap (H P : Subgroup G) (u : G) :
    Quotient (QuotientGroup.rightRel (orbitStabSubgroup H P u)) →
      Quotient (QuotientGroup.rightRel P) :=
  Quotient.lift (fun h : H ↦ Quotient.mk (QuotientGroup.rightRel P) (u * (h : G))) fun a b hab ↦
    Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
      have hmem : u * ((b * a⁻¹ : H) : G) * u⁻¹ ∈ P :=
        mem_orbitStabSubgroup_iff.mp (QuotientGroup.rightRel_apply.mp hab)
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using hmem)

/-- Evaluation of `Representation.orbitQuotientMap` on a right coset class. -/
@[simp, grind =]
theorem orbitQuotientMap_mk (H P : Subgroup G) (u : G) (h : H) :
    orbitQuotientMap H P u (Quotient.mk (QuotientGroup.rightRel (orbitStabSubgroup H P u)) h) =
      Quotient.mk (QuotientGroup.rightRel P) (u * (h : G)) := rfl

/-- `Representation.orbitQuotientMap` is injective. -/
theorem orbitQuotientMap_injective (H P : Subgroup G) (u : G) :
    Function.Injective (orbitQuotientMap H P u) := fun q₁ q₂ hEq ↦
  Quotient.inductionOn₂ q₁ q₂ (fun _ _ hEq ↦ Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
    rw [mem_orbitStabSubgroup_iff]
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using
      QuotientGroup.rightRel_apply.mp (Quotient.exact hEq))) hEq

/-- The range of `Representation.orbitQuotientMap H P u` is the image of `P u H` in `P \ G`. -/
theorem range_orbitQuotientMap (H P : Subgroup G) (u : G) :
    Set.range (orbitQuotientMap H P u) =
      Quotient.mk (QuotientGroup.rightRel P) '' ((P : Set G) * {u} * (H : Set G)) := by
  ext q; refine Quotient.inductionOn q fun g ↦ ?_
  simp only [Set.mem_range, Set.mem_image]
  refine ⟨fun ⟨qH, hqH⟩ ↦ Quotient.inductionOn qH (fun h hqH ↦
    ⟨u * (h : G), DoubleCoset.mem_doubleCoset.mpr ⟨1, P.one_mem, h.1, h.2, by simp⟩, hqH⟩) hqH,
    ?_⟩
  rintro ⟨x, hx, hEq⟩
  obtain ⟨p, hp, h, hh, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  refine ⟨Quotient.mk (QuotientGroup.rightRel (orbitStabSubgroup H P u)) ⟨h, hh⟩, ?_⟩
  rw [orbitQuotientMap_mk, ← hEq]
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
    rw [show p * u * h * (u * h)⁻¹ = p by group]; exact hp)

end OrbitStab

section OrbitRestriction

variable {k G W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid W] [Module k W]

/-- `Representation.orbitQuotientMap` is continuous. -/
theorem orbitQuotientMap_continuous (H P : Subgroup G) (u : G) :
    Continuous (orbitQuotientMap H P u) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_const.mul continuous_subtype_val))

private lemma isOpenMap_rightRel_mk {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (S : Subgroup Γ) :
    IsOpenMap (Quotient.mk (QuotientGroup.rightRel S)) := fun U hU ↦ by
  rw [isOpen_coinduced]
  have hpre : Quotient.mk (QuotientGroup.rightRel S) ⁻¹'
      (Quotient.mk (QuotientGroup.rightRel S) '' U) =
      ⋃ s : S, (fun g : Γ ↦ (s : Γ) * g) '' U := by
    ext g; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨x, hxU, hEq⟩ ↦ ⟨⟨g * x⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hEq)⟩,
      x, hxU, inv_mul_cancel_right g x⟩, fun ⟨s, x, hxU, hEq⟩ ↦ ⟨x, hxU, Quotient.sound
      (QuotientGroup.rightRel_apply.mpr <| by simpa only [← hEq, mul_inv_cancel_right] using s.2)⟩⟩
  change IsOpen (Quotient.mk (QuotientGroup.rightRel S) ⁻¹'
    (Quotient.mk (QuotientGroup.rightRel S) '' U))
  rw [hpre]; exact isOpen_iUnion fun s ↦ (Homeomorph.mulLeft (s : Γ)).isOpenMap U hU

private lemma isClopen_support_of_mem_smoothIndSubmodule {P : Subgroup G}
    {σ : Representation k P W} {f : G → W} (hf : f ∈ smoothIndSubmodule P σ) :
    IsClopen (Function.support f) := by
  obtain ⟨_, U, hU⟩ := mem_smoothIndSubmodule_iff.mp hf
  refine ⟨by rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro g hg; exact
    ⟨(fun x : G ↦ g * x) '' (U : Set G), fun _ ⟨x, hx, hxEq⟩ hne ↦
      hg (by simpa only [← hxEq, Function.mem_support, hU x hx g] using hne),
      (Homeomorph.mulLeft g).isOpenMap _ U.isOpen, ⟨1, U.one_mem, mul_one g⟩⟩,
    isOpen_iff_forall_mem_open.mpr fun g hg ↦ ⟨(fun x : G ↦ g * x) '' (U : Set G),
      fun _ ⟨x, hx, hxEq⟩ ↦ by simpa only [← hxEq, Function.mem_support, hU x hx g] using hg,
      (Homeomorph.mulLeft g).isOpenMap _ U.isOpen, ⟨1, U.one_mem, mul_one g⟩⟩⟩

omit [IsTopologicalGroup G] in
private lemma left_mul_mem_support_iff {P : Subgroup G} {σ : Representation k P W} {f : G → W}
    (hf : f ∈ smoothIndSubmodule P σ) (p : P) (g : G) :
    (p : G) * g ∈ Function.support f ↔ g ∈ Function.support f := by
  obtain ⟨hL, _⟩ := mem_smoothIndSubmodule_iff.mp hf
  simp only [Function.mem_support, ne_eq, hL p g]
  exact ⟨fun h hfg ↦ h (by rw [hfg, map_zero]), fun h hpf ↦ h <| by
    simpa only [map_zero, inv_self_apply] using congrArg (σ p⁻¹) hpf⟩

private lemma exists_compact_mul_cover_of_isCompact_quotient {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] (S : Subgroup Γ)
    {K : Set (Quotient (QuotientGroup.rightRel S))} (hK : IsCompact K) :
    ∃ C : Set Γ, IsCompact C ∧
      Quotient.mk (QuotientGroup.rightRel S) ⁻¹' K ⊆ (S : Set Γ) * C := by
  classical
  let q := Quotient.mk (QuotientGroup.rightRel S)
  choose V hV_comp hV_nhds using fun g : Γ ↦ exists_compact_mem_nhds g
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun g : Γ ↦ q '' interior (V g))
    (fun g ↦ isOpenMap_rightRel_mk S _ isOpen_interior)
    (fun x _ ↦ Quotient.inductionOn x fun g ↦
      Set.mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (hV_nhds g), rfl⟩)
  refine ⟨⋃ g ∈ s, V g, s.isCompact_biUnion fun g _ ↦ hV_comp g, fun x hx ↦ ?_⟩
  obtain ⟨g, hgs, y, hy, hEq⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Set.mem_mul.mpr ⟨x * y⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hEq), y,
    Set.mem_iUnion₂.mpr ⟨g, hgs, interior_subset hy⟩, inv_mul_cancel_right x y⟩

private lemma restrict_mem_compactSmoothIndSubmodule {H P : Subgroup G} {σ : Representation k P W}
    {Y₁ Y₂ : Set G} {u : G} (hY₁_open : IsOpen Y₁)
    (hdiff : Y₂ \ Y₁ = (P : Set G) * {u} * (H : Set G))
    [CompactSpace (Quotient (QuotientGroup.rightRel P))] [LocallyCompactSpace H]
    (h_emb : Topology.IsInducing (orbitQuotientMap H P u)) {f : G → W}
    (hf : f ∈ smoothIndSubmodule P σ) (hsupp : Function.support f ⊆ Y₂) :
    (fun h : H ↦ f (u * (h : G))) ∈
      compactSmoothIndSubmodule (orbitStabSubgroup H P u) (orbitConjRep H P u σ) := by
  obtain ⟨hL, U, hR⟩ := mem_smoothIndSubmodule_iff.mp hf
  have hsm : (fun h : H ↦ f (u * (h : G))) ∈
      smoothIndSubmodule (orbitStabSubgroup H P u) (orbitConjRep H P u σ) :=
    ⟨fun h₁ h₂ ↦ by
        change f (u * ((h₁.1 : G) * (h₂ : G))) = σ (orbitStabConjHom H P u h₁) (f (u * (h₂ : G)))
        rw [show u * ((h₁.1 : G) * (h₂ : G)) = (orbitStabConjHom H P u h₁ : G) * (u * (h₂ : G)) by
          simp [mul_assoc]]
        exact hL (orbitStabConjHom H P u h₁) (u * (h₂ : G)),
      U.comap H.subtype continuous_subtype_val, fun x hx h ↦ by
        change f (u * ((h : G) * (x : G))) = f (u * (h : G))
        rw [← mul_assoc]; exact hR x.1 hx (u * (h : G))⟩
  refine mem_compactSmoothIndSubmodule_iff.mpr ⟨hsm, ?_⟩
  let qP := Quotient.mk (QuotientGroup.rightRel P); let O := (P : Set G) * {u} * (H : Set G)
  have hEq_int : Function.support f ∩ O = Function.support f \ Y₁ := by
    ext x; refine ⟨fun ⟨hx, hxO⟩ ↦ ⟨hx, (hdiff.symm ▸ hxO : x ∈ Y₂ \ Y₁).2⟩, fun ⟨hx, hx₁⟩ ↦
      ⟨hx, by change x ∈ (P : Set G) * {u} * (H : Set G); rw [← hdiff]; exact ⟨hsupp hx, hx₁⟩⟩⟩
  have hpre_K : qP ⁻¹' (qP '' (Function.support f ∩ O)) = Function.support f ∩ O := by
    ext x; refine ⟨fun ⟨y, ⟨hyf, hyO⟩, hEq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hrel : x * y⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact hEq)
    have hxf : x ∈ Function.support f := by
      have := (left_mul_mem_support_iff hf ⟨x * y⁻¹, hrel⟩ y).mpr hyf
      rwa [inv_mul_cancel_right] at this
    obtain ⟨p, hp, h, hh, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hyO
    exact ⟨hxf, DoubleCoset.mem_doubleCoset.mpr
      ⟨(x * (p * u * h)⁻¹) * p, P.mul_mem hrel hp, h, hh, by group⟩⟩
  have hK_closed : IsClosed (qP '' (Function.support f ∩ O)) := by
    rw [isClosed_coinduced]; change IsClosed (qP ⁻¹' (qP '' (Function.support f ∩ O)))
    rw [hpre_K, hEq_int]
    exact (isClopen_support_of_mem_smoothIndSubmodule hf).isClosed.sdiff hY₁_open
  have hKH_comp : IsCompact (orbitQuotientMap H P u ⁻¹' (qP '' (Function.support f ∩ O))) :=
    (h_emb.isCompact_preimage_iff (by
      rintro _ ⟨y, ⟨_, hyO⟩, rfl⟩; rw [range_orbitQuotientMap]; exact ⟨y, hyO, rfl⟩)).mpr
      hK_closed.isCompact
  obtain ⟨C, hC_comp, hC_sub⟩ :=
    exists_compact_mul_cover_of_isCompact_quotient (orbitStabSubgroup H P u) hKH_comp
  refine ⟨C, hC_comp, fun h hh ↦ hC_sub ?_⟩
  change orbitQuotientMap H P u (Quotient.mk _ h) ∈ qP '' (Function.support f ∩ O)
  exact ⟨u * (h : G), ⟨hh, DoubleCoset.mem_doubleCoset.mpr ⟨1, P.one_mem, h.1, h.2, by simp⟩⟩, rfl⟩

section OrbitRestrictionMap

variable (H P : Subgroup G) (σ : Representation k P W) {Y₁ Y₂ : Set G} (u : G)
  (hY₂_R : ∀ y ∈ Y₂, ∀ h ∈ H, y * h ∈ Y₂) (hY₁_open : IsOpen Y₁)
  (hdiff : Y₂ \ Y₁ = (P : Set G) * {u} * (H : Set G))
  [CompactSpace (Quotient (QuotientGroup.rightRel P))] [LocallyCompactSpace H]
  (h_emb : Topology.IsInducing (orbitQuotientMap H P u))

/-- The `H`-equivariant restriction map `f ↦ (h ↦ f (u * h))` from `supportSubrep H P σ Y₂` to
`compactSmoothInd (orbitStabSubgroup H P u) (orbitConjRep H P u σ)` for `Y₁` open with
`Y₂ \ Y₁ = P u H`. -/
def orbitRestriction :
    IntertwiningMap (supportSubrep H P σ Y₂ hY₂_R).toRepresentation
      (compactSmoothInd (orbitStabSubgroup H P u) (orbitConjRep H P u σ)) where
  toLinearMap :=
    { toFun f := ⟨fun h : H ↦ (f.1 : G → W) (u * (h : G)),
        restrict_mem_compactSmoothIndSubmodule hY₁_open hdiff h_emb f.1.2 f.2⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  isIntertwining' h := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    change (f.1 : G → W) (u * (x : G) * (h : G)) = (f.1 : G → W) (u * ((x : G) * (h : G)))
    rw [mul_assoc])

/-- Definitional unfolding of `Representation.orbitRestriction`. -/
theorem orbitRestriction_def (f : (supportSubrep H P σ Y₂ hY₂_R).toSubmodule) :
    (orbitRestriction H P σ u hY₂_R hY₁_open hdiff h_emb f : H → W) =
      fun h : H ↦ (f.1 : G → W) (u * (h : G)) := by rfl

/-- Pointwise evaluation of `Representation.orbitRestriction`. -/
@[simp, grind =]
theorem coe_orbitRestriction_apply (f : (supportSubrep H P σ Y₂ hY₂_R).toSubmodule) (h : H) :
    (orbitRestriction H P σ u hY₂_R hY₁_open hdiff h_emb f : H → W) h =
      (f.1 : G → W) (u * (h : G)) := by rfl

/-- The kernel of `Representation.orbitRestriction` consists precisely of sections supported in
`Y₁`. -/
theorem mem_ker_orbitRestriction_iff (hY₁_R : ∀ y ∈ Y₁, ∀ h ∈ H, y * h ∈ Y₁)
    (f : (supportSubrep H P σ Y₂ hY₂_R).toSubmodule) :
    f ∈ (orbitRestriction H P σ u hY₂_R hY₁_open hdiff h_emb).ker ↔
      f.1 ∈ supportSubrep H P σ Y₁ hY₁_R := by
  rw [← Subrepresentation.mem_toSubmodule, IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker,
    IntertwiningMap.coe_toLinearMap, mem_supportSubrep_iff]
  refine ⟨fun hker g hg ↦ by_contra fun hg₁ ↦ ?_, fun hsupp₁ ↦ Subtype.ext (funext fun h ↦
    by_contra fun hne ↦ (hdiff.symm ▸ DoubleCoset.mem_doubleCoset.mpr
      ⟨1, P.one_mem, h.1, h.2, by simp⟩ : u * (h : G) ∈ Y₂ \ Y₁).2 (hsupp₁ hne))⟩
  obtain ⟨p, hp, h, hh, rfl⟩ := DoubleCoset.mem_doubleCoset.mp
    (hdiff ▸ (⟨f.2 hg, hg₁⟩ : g ∈ Y₂ \ Y₁) : g ∈ (P : Set G) * {u} * (H : Set G))
  have hf0 : (f.1 : G → W) (u * h) = 0 := congrFun (congrArg Subtype.val hker) ⟨h, hh⟩
  exact hg (by rw [mul_assoc, smoothIndSubmodule_apply_mul_left f.1 ⟨p, hp⟩ (u * h), hf0, map_zero])

end OrbitRestrictionMap

private lemma isClosed_mul_of_isClosed_isCompact {A B : Set G} (hA : IsClosed A)
    (hB : IsCompact B) : IsClosed (A * B) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro z hz
  have hopen_pre : IsOpen ((fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' Aᶜ) :=
    hA.isOpen_compl.preimage (continuous_fst.mul continuous_snd.inv)
  have hsub : ({z} : Set G) ×ˢ B ⊆ (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' Aᶜ :=
    fun ⟨_, b⟩ ⟨hx, hb⟩ hmem ↦ hz (Set.mem_mul.mpr ⟨z * b⁻¹, Set.mem_singleton_iff.mp hx ▸ hmem,
      b, hb, inv_mul_cancel_right z b⟩)
  obtain ⟨U, _, hU_open, _, hzU, hBV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hB hopen_pre hsub
  refine ⟨U, fun _ hxU hxAB ↦ ?_, hU_open, hzU rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hxAB
  exact hUV (⟨hxU, hBV hb⟩ : (a * b, b) ∈ U ×ˢ _) (by simpa only [mul_inv_cancel_right] using ha)

/-- Right-`H`-invariance of the coborder `(closure (P u H) \ P u H)ᶜ`. -/
theorem coborder_doubleCoset_right_invariant (H P : Subgroup G) (u : G) :
    ∀ y ∈ (closure ((P : Set G) * {u} * (H : Set G)) \ ((P : Set G) * {u} * (H : Set G)))ᶜ,
      ∀ h ∈ H, y * h ∈
        (closure ((P : Set G) * {u} * (H : Set G)) \ ((P : Set G) * {u} * (H : Set G)))ᶜ := by
  intro y hy h hh hmem; apply hy
  let φ : G ≃ₜ G := Homeomorph.mulRight h⁻¹
  have hinv : φ '' ((P : Set G) * {u} * (H : Set G)) = (P : Set G) * {u} * (H : Set G) := by
    ext z; simp only [Set.mem_image]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, h', hh', rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨p, hp, h' * h⁻¹, H.mul_mem hh' (H.inv_mem hh), by simp [φ, mul_assoc]⟩
    · obtain ⟨p, hp, h', hh', rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
      exact ⟨p * u * (h' * h), DoubleCoset.mem_doubleCoset.mpr
        ⟨p, hp, h' * h, H.mul_mem hh' hh, rfl⟩, by simp [φ]; group⟩
  refine ⟨?_, fun hyO ↦ hmem.2 ?_⟩
  · have : φ (y * h) ∈ φ '' closure ((P : Set G) * {u} * (H : Set G)) := ⟨y * h, hmem.1, rfl⟩
    rw [φ.image_closure, hinv] at this; simpa [φ] using this
  · obtain ⟨p, hp, h', hh', rfl⟩ := DoubleCoset.mem_doubleCoset.mp hyO
    exact DoubleCoset.mem_doubleCoset.mpr ⟨p, hp, h' * h, H.mul_mem hh' hh, by group⟩

/-- Identification of the well-supported space (`eq support space equals filtration`): when
`P \ G` is compact, `P` is closed, `H` is locally compact, and `(H ∩ u⁻¹ P u) \ H → P \ G` is a
topological embedding, a section `f ∈ smoothIndSubmodule P σ` vanishes on
`closure (P u H) \ P u H` if and only if `h ↦ f (u * h)` has compact support modulo
`H ∩ u⁻¹ P u`. -/
theorem mem_supportSubrep_coborder_iff_compactSupport (H P : Subgroup G) (σ : Representation k P W)
    (u : G) [CompactSpace (Quotient (QuotientGroup.rightRel P))] [LocallyCompactSpace H]
    (hP_closed : IsClosed (P : Set G)) (h_emb : Topology.IsInducing (orbitQuotientMap H P u))
    (f : smoothIndSubmodule P σ) :
    f ∈ supportSubrep H P σ
        (closure ((P : Set G) * {u} * (H : Set G)) \ ((P : Set G) * {u} * (H : Set G)))ᶜ
        (coborder_doubleCoset_right_invariant H P u) ↔
      (fun h : H ↦ (f : G → W) (u * (h : G))) ∈
        compactSmoothIndSubmodule (orbitStabSubgroup H P u) (orbitConjRep H P u σ) := by
  set O : Set G := (P : Set G) * {u} * (H : Set G)
  refine ⟨fun hf ↦ restrict_mem_compactSmoothIndSubmodule isClosed_closure.isOpen_compl
    (by ext x; simp only [Set.mem_sdiff, Set.mem_compl_iff, not_and, not_not]
        exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁ h₂, fun hx ↦ ⟨fun _ ↦ hx, subset_closure hx⟩⟩)
    h_emb f.2 (mem_supportSubrep_iff.mp hf), fun hcomp ↦ ?_⟩
  obtain ⟨_, C, hC_comp, hC_supp⟩ := mem_compactSmoothIndSubmodule_iff.mp hcomp
  let KG : Set G := (fun h : H ↦ u * (h : G)) '' C
  have hPKG_closed : IsClosed ((P : Set G) * KG) :=
    isClosed_mul_of_isClosed_isCompact hP_closed
      (hC_comp.image (continuous_const.mul continuous_subtype_val))
  have hPKG_sub : (P : Set G) * KG ⊆ O := fun _ ⟨p, hp, _, ⟨c, _, rfl⟩, hEq⟩ ↦
    DoubleCoset.mem_doubleCoset.mpr ⟨p, hp, c.1, c.2, by rw [← hEq]; group⟩
  rw [mem_supportSubrep_iff]; intro x hxf hx_bd
  obtain ⟨y, ⟨hyf, hyNot⟩, hyO⟩ := mem_closure_iff.mp hx_bd.1 _
    ((isClopen_support_of_mem_smoothIndSubmodule f.2).isOpen.inter hPKG_closed.isOpen_compl)
    ⟨hxf, fun h ↦ hx_bd.2 (hPKG_sub h)⟩
  obtain ⟨p, hp, h, hh, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hyO
  have huh_supp : (⟨h, hh⟩ : H) ∈ Function.support (fun t : H ↦ (f : G → W) (u * (t : G))) :=
    (left_mul_mem_support_iff f.2 ⟨p, hp⟩ (u * h)).mp (by simpa only [mul_assoc] using hyf)
  obtain ⟨h₀, hh₀, c, hcC, hEq⟩ := Set.mem_mul.mp (hC_supp huh_supp)
  exact hyNot (Set.mem_mul.mpr ⟨p * (u * (h₀ : G) * u⁻¹),
    P.mul_mem hp (mem_orbitStabSubgroup_iff.mp hh₀), u * (c : G), ⟨c, hcC, rfl⟩, by
      rw [show h = (h₀ : G) * (c : G) from congrArg Subtype.val hEq.symm]; group⟩)

end OrbitRestriction

section NonarchimedeanSurjectivity

variable {k G W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [AddCommMonoid W] [Module k W]

private lemma exists_local_extension_piece {H P : Subgroup G} {σ : Representation k P W}
    (hσ : σ.IsSmooth) {Y₂ : Set G} {u : G} (hY₂_open : IsOpen Y₂)
    (hY₂_L : ∀ y ∈ Y₂, ∀ p ∈ P, p * y ∈ Y₂) (hO_sub : (P : Set G) * {u} * (H : Set G) ⊆ Y₂)
    (h_emb : Topology.IsInducing (orbitQuotientMap H P u))
    {g : H → W} (hg_L : ∀ (h₁ : orbitStabSubgroup H P u) (h₂ : H),
      g ((h₁ : H) * h₂) = orbitConjRep H P u σ h₁ (g h₂))
    (U_H : OpenSubgroup H) (hU_H : ∀ x ∈ U_H, ∀ h : H, g (h * x) = g h) (c : H) :
    ∃ (K_c : OpenSubgroup G) (ψ : G → W),
      (∀ (p : P) (x : G), ψ ((p : G) * x) = σ p (ψ x)) ∧
      (∀ x ∈ K_c, ∀ y : G, ψ (y * x) = ψ y) ∧
      (P : Set G) * {u * (c : G)} * (K_c : Set G) ⊆ Y₂ ∧
      (∀ h : H, u * (h : G) ∈ (P : Set G) * {u * (c : G)} * (K_c : Set G) →
        ψ (u * (h : G)) = g h) := by
  classical
  obtain ⟨V_c, hV_c⟩ := isSmooth_iff.mp hσ (g c)
  obtain ⟨Ω_V, hΩ_V_open, hΩ_V_eq⟩ := isOpen_induced_iff.mp V_c.isOpen
  have h1_Ω_V : (1 : G) ∈ Ω_V := (hΩ_V_eq.symm ▸ V_c.one_mem : (1 : P) ∈ ((↑) : P → G) ⁻¹' Ω_V)
  let uc : G := u * (c : G)
  have hucY₂ : uc ∈ Y₂ :=
    hO_sub (DoubleCoset.mem_doubleCoset.mpr ⟨1, P.one_mem, c.1, c.2, by simp [uc]⟩)
  have hcont_conj : Continuous (fun x : G ↦ uc * x * uc⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hcont_mul : Continuous (fun x : G ↦ uc * x) := continuous_const.mul continuous_id
  obtain ⟨L_c, hL_c⟩ := NonarchimedeanGroup.is_nonarchimedean _ <| Filter.inter_mem
    ((hΩ_V_open.preimage hcont_conj).mem_nhds (by simpa [uc] using h1_Ω_V))
    ((hY₂_open.preimage hcont_mul).mem_nhds (by simpa [uc] using hucY₂))
  let U_c : OpenSubgroup H := U_H ⊓ L_c.comap H.subtype continuous_subtype_val
  let qH := Quotient.mk (QuotientGroup.rightRel (orbitStabSubgroup H P u))
  let qP := Quotient.mk (QuotientGroup.rightRel P)
  obtain ⟨W_c, hW_c_open, hW_c_eq⟩ := h_emb.isOpen_iff.mp <|
    isOpenMap_rightRel_mk _ _ ((Homeomorph.mulLeft c).isOpenMap _ U_c.isOpen)
  have huc_Ω_c : uc ∈ qP ⁻¹' W_c :=
    (hW_c_eq.symm ▸ ⟨c, ⟨1, U_c.one_mem, mul_one c⟩, rfl⟩ : qH c ∈ orbitQuotientMap H P u ⁻¹' W_c)
  have hcont_qP : Continuous qP := continuous_quot_mk
  obtain ⟨K_c', hK_c'⟩ := NonarchimedeanGroup.is_nonarchimedean _ <|
    ((hW_c_open.preimage hcont_qP).preimage hcont_mul).mem_nhds
      (by simpa only [Set.mem_preimage, mul_one] using huc_Ω_c)
  let K_c : OpenSubgroup G := K_c' ⊓ L_c
  have hfix : ∀ (p : P), (∃ x ∈ L_c, (p : G) = uc * x * uc⁻¹) → σ p (g c) = g c := by
    rintro p ⟨x, hxL, hp_eq⟩
    have hp_pre : p ∈ ((↑) : P → G) ⁻¹' Ω_V := by
      change (p : G) ∈ Ω_V; rw [hp_eq]; exact (hL_c hxL).1
    rw [hΩ_V_eq] at hp_pre; exact hV_c p hp_pre
  let ψ : G → W := fun x ↦
    if hx : ∃ p ∈ P, ∃ k ∈ K_c, x = p * uc * k then σ ⟨hx.choose, hx.choose_spec.1⟩ (g c) else 0
  have hψ_eval : ∀ (p : P) (k : G), k ∈ K_c → ψ ((p : G) * uc * k) = σ p (g c) := fun p k hk ↦ by
    have hex : ∃ p' ∈ P, ∃ k' ∈ K_c, (p : G) * uc * k = p' * uc * k' := ⟨p.1, p.2, k, hk, rfl⟩
    simp only [ψ, hex, ↓reduceDIte]
    set p' : P := ⟨hex.choose, hex.choose_spec.1⟩
    obtain ⟨k', hk', hEq⟩ := hex.choose_spec.2
    have hfix' : σ (p⁻¹ * p') (g c) = g c := hfix (p⁻¹ * p')
      ⟨k * k'⁻¹, L_c.mul_mem hk.2 (L_c.inv_mem hk'.2), by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        calc (p : G)⁻¹ * (p' : G) = (p : G)⁻¹ * ((p' : G) * uc * k') * k'⁻¹ * uc⁻¹ := by group
          _ = uc * (k * k'⁻¹) * uc⁻¹ := by rw [← hEq]; group⟩
    calc σ p' (g c) = σ p (σ (p⁻¹ * p') (g c)) := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      _ = σ p (g c) := by rw [hfix']
  refine ⟨K_c, ψ, fun p x ↦ ?_, fun k hk x ↦ ?_, fun x hx ↦ ?_, fun h hh ↦ ?_⟩
  · by_cases hx : ∃ p' ∈ P, ∃ k ∈ K_c, x = p' * uc * k
    · obtain ⟨p', hp', k, hk, rfl⟩ := hx
      rw [hψ_eval ⟨p', hp'⟩ k hk, ← mul_assoc, ← mul_assoc]
      simpa only [Subgroup.coe_mul, map_mul, mul_apply_eq_comp] using hψ_eval (p * ⟨p', hp'⟩) k hk
    · have hpx : ¬ ∃ p' ∈ P, ∃ k ∈ K_c, (p : G) * x = p' * uc * k := fun ⟨p', hp', k, hk, hEq⟩ ↦
        hx ⟨(p : G)⁻¹ * p', P.mul_mem (P.inv_mem p.2) hp', k, hk, by
          calc x = (p : G)⁻¹ * ((p : G) * x) := by group
            _ = (p : G)⁻¹ * p' * uc * k := by rw [hEq]; group⟩
      simp only [ψ, hx, hpx, ↓reduceDIte, map_zero]
  · by_cases hx : ∃ p' ∈ P, ∃ k' ∈ K_c, x = p' * uc * k'
    · obtain ⟨p', hp', k', hk', rfl⟩ := hx
      rw [hψ_eval ⟨p', hp'⟩ k' hk', mul_assoc]
      exact hψ_eval ⟨p', hp'⟩ (k' * k) (K_c.mul_mem hk' hk)
    · have hxk : ¬ ∃ p' ∈ P, ∃ k' ∈ K_c, x * k = p' * uc * k' := fun ⟨p', hp', k', hk', hEq⟩ ↦
        hx ⟨p', hp', k' * k⁻¹, K_c.mul_mem hk' (K_c.inv_mem hk), by
          calc x = (x * k) * k⁻¹ := by group
            _ = p' * uc * (k' * k⁻¹) := by rw [hEq]; group⟩
      simp only [ψ, hx, hxk, ↓reduceDIte]
  · obtain ⟨p, hp, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    rw [mul_assoc]; exact hY₂_L _ (hL_c hk.2).2 p hp
  · obtain ⟨p, hp, k, hk, hEq⟩ := DoubleCoset.mem_doubleCoset.mp hh
    rw [hEq, hψ_eval ⟨p, hp⟩ k hk]
    have hq_mem : qH h ∈ orbitQuotientMap H P u ⁻¹' W_c := by
      have hrel : qP (u * (h : G)) = qP (uc * k) := hEq ▸ Quotient.sound
        (QuotientGroup.rightRel_apply.mpr <| by
          rw [show (uc * k) * (p * (u * (c : G)) * k)⁻¹ = p⁻¹ by simp [uc]; group]
          exact P.inv_mem hp)
      change qP (u * (h : G)) ∈ W_c; rw [hrel]; exact hK_c' hk.1
    obtain ⟨_, ⟨h', hh'U, rfl⟩, hrelH⟩ := hW_c_eq ▸ hq_mem
    let h₀ : orbitStabSubgroup H P u :=
      ⟨h * (c * h')⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hrelH)⟩
    have hh_decomp : h = h₀.1 * (c * h') := (inv_mul_cancel_right h (c * h')).symm
    let p₀ : P := orbitStabConjHom H P u h₀
    have hEq₀ : (p₀ : G) * uc * (h' : G) = p * uc * k := by
      rw [← hEq]
      calc (p₀ : G) * uc * (h' : G) = u * ((h₀.1 : G) * ((c : G) * (h' : G))) := by
            simp [p₀, uc]; group
        _ = u * (h : G) := by rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← hh_decomp]
    have hfix' : σ (⟨p, hp⟩⁻¹ * p₀) (g c) = g c := hfix (⟨p, hp⟩⁻¹ * p₀)
      ⟨k * (h' : G)⁻¹, L_c.mul_mem hk.2 (L_c.inv_mem hh'U.2), by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        calc p⁻¹ * (p₀ : G) = p⁻¹ * ((p₀ : G) * uc * (h' : G)) * (h' : G)⁻¹ * uc⁻¹ := by group
          _ = uc * (k * (h' : G)⁻¹) * uc⁻¹ := by rw [hEq₀]; group⟩
    calc σ ⟨p, hp⟩ (g c) = σ ⟨p, hp⟩ (σ (⟨p, hp⟩⁻¹ * p₀) (g c)) := by rw [hfix']
      _ = σ p₀ (g c) := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      _ = orbitConjRep H P u σ h₀ (g (c * h')) := by rw [hU_H h' hh'U.1 c]; rfl
      _ = g h := by rw [← hg_L h₀ (c * h'), ← hh_decomp]

/-- On a nonarchimedean topological group `G`, if `σ` is smooth and `Y₂` is open and
`(P, H)`-bi-invariant, then `Representation.orbitRestriction` is surjective. -/
theorem orbitRestriction_surjective (H P : Subgroup G) {σ : Representation k P W} (hσ : σ.IsSmooth)
    {Y₁ Y₂ : Set G} (u : G) (hY₂_open : IsOpen Y₂)
    (hY₂_L : ∀ y ∈ Y₂, ∀ p ∈ P, p * y ∈ Y₂) (hY₂_R : ∀ y ∈ Y₂, ∀ h ∈ H, y * h ∈ Y₂)
    (hY₁_open : IsOpen Y₁) (hdiff : Y₂ \ Y₁ = (P : Set G) * {u} * (H : Set G))
    [CompactSpace (Quotient (QuotientGroup.rightRel P))] [LocallyCompactSpace H]
    (h_emb : Topology.IsInducing (orbitQuotientMap H P u)) :
    Function.Surjective (orbitRestriction H P σ u hY₂_R hY₁_open hdiff h_emb) := by
  classical
  intro g
  obtain ⟨hg_sm, C, hC_comp, hsupp_g⟩ := mem_compactSmoothIndSubmodule_iff.mp g.2
  obtain ⟨hg_L, U_H, hU_H⟩ := mem_smoothIndSubmodule_iff.mp hg_sm
  have hC'_comp : IsCompact (Function.support (g : H → W) ∩ C) :=
    hC_comp.inter_left (isClopen_support_of_mem_smoothIndSubmodule hg_sm).isClosed
  choose K_c ψ hψ_L hψ_R hE_sub hψ_agree using fun c : H ↦
    exists_local_extension_piece hσ hY₂_open hY₂_L (hdiff ▸ Set.sdiff_subset) h_emb hg_L U_H hU_H c
  let E : H → Set G := fun c ↦ (P : Set G) * {u * (c : G)} * (K_c c : Set G)
  let S : H → Set H := fun c ↦ (fun h : H ↦ u * (h : G)) ⁻¹' (E c)
  have hS_open : ∀ c, IsOpen (S c) := fun c ↦ by
    have hE_eq : E c = ⋃ p ∈ P, (fun x : G ↦ p * (u * (c : G)) * x) '' (K_c c : Set G) := by
      ext x; simp only [E, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun hx ↦ let ⟨p, hp, k, hk, hEq⟩ := DoubleCoset.mem_doubleCoset.mp hx
        ⟨p, hp, k, hk, hEq.symm⟩, fun ⟨p, hp, k, hk, hEq⟩ ↦
        DoubleCoset.mem_doubleCoset.mpr ⟨p, hp, k, hk, hEq.symm⟩⟩
    exact (hE_eq ▸ isOpen_biUnion fun p _ ↦
      (Homeomorph.mulLeft (p * (u * (c : G)))).isOpenMap _ (K_c c).isOpen).preimage
      (continuous_const.mul continuous_subtype_val)
  obtain ⟨s, hs⟩ := hC'_comp.elim_finite_subcover S hS_open fun c _ ↦
    Set.mem_iUnion.mpr ⟨c, DoubleCoset.mem_doubleCoset.mpr ⟨1, P.one_mem, 1, (K_c c).one_mem,
      by simp⟩⟩
  let l : List H := s.toList; let n : ℕ := l.length; let c : Fin n → H := fun i ↦ l.get i
  have hsupp_cov : Function.support (g : H → W) ⊆ ⋃ i : Fin n, S (c i) := fun h hh ↦ by
    obtain ⟨h₀, hh₀, c₀, hc₀, rfl⟩ := Set.mem_mul.mp (hsupp_g hh)
    obtain ⟨c₁, hc₁s, hc₀S⟩ := Set.mem_iUnion₂.mp
      (hs ⟨(left_mul_mem_support_iff hg_sm ⟨h₀, hh₀⟩ c₀).mp hh, hc₀⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc₁s)
    obtain ⟨p, hp, k, hk, hEq⟩ := DoubleCoset.mem_doubleCoset.mp hc₀S
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change u * ((h₀ : G) * (c₀ : G)) ∈ E (c i); rw [show c i = c₁ from hi]
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨(u * (h₀ : G) * u⁻¹) * p, P.mul_mem (mem_orbitStabSubgroup_iff.mp hh₀) hp, k, hk, ?_⟩
    have hEq' : u * (c₀ : G) = p * (u * (c₁ : G)) * k := hEq
    calc u * ((h₀ : G) * (c₀ : G)) = (u * (h₀ : G) * u⁻¹) * (u * (c₀ : G)) := by group
      _ = (u * (h₀ : G) * u⁻¹) * p * (u * (c₁ : G)) * k := by rw [hEq']; group
  let K₀ : OpenSubgroup G := Finset.univ.inf (fun i : Fin n ↦ K_c (c i))
  have hK₀_le : ∀ i : Fin n, K₀ ≤ K_c (c i) := fun i ↦ Finset.inf_le (Finset.mem_univ i)
  let F : Fin n → Set G := fun i ↦ E (c i) \ ⋃ (j : Fin n) (_ : j < i), E (c j)
  have hE_L : ∀ (i : Fin n) (p : P) (x : G), (p : G) * x ∈ E (c i) ↔ x ∈ E (c i) := fun i p x ↦
    ⟨fun hx ↦ let ⟨p', hp', k, hk, hEq⟩ := DoubleCoset.mem_doubleCoset.mp hx
      DoubleCoset.mem_doubleCoset.mpr ⟨(p : G)⁻¹ * p', P.mul_mem (P.inv_mem p.2) hp', k, hk, by
        calc x = (p : G)⁻¹ * ((p : G) * x) := by group
          _ = (p : G)⁻¹ * p' * (u * (c i : G)) * k := by rw [hEq]; group⟩,
    fun hx ↦ let ⟨p', hp', k, hk, hEq⟩ := DoubleCoset.mem_doubleCoset.mp hx
      DoubleCoset.mem_doubleCoset.mpr ⟨(p : G) * p', P.mul_mem p.2 hp', k, hk, by rw [hEq]; group⟩⟩
  have hE_R : ∀ (i : Fin n) {k : G}, k ∈ K₀ → ∀ x : G, x * k ∈ E (c i) ↔ x ∈ E (c i) :=
    fun i k hk x ↦
      ⟨fun hx ↦ let ⟨p', hp', k', hk', hEq⟩ := DoubleCoset.mem_doubleCoset.mp hx
        DoubleCoset.mem_doubleCoset.mpr
          ⟨p', hp', k' * k⁻¹, (K_c (c i)).mul_mem hk' ((K_c (c i)).inv_mem (hK₀_le i hk)), by
            calc x = (x * k) * k⁻¹ := by group
              _ = p' * (u * (c i : G)) * (k' * k⁻¹) := by rw [hEq]; group⟩,
      fun hx ↦ let ⟨p', hp', k', hk', hEq⟩ := DoubleCoset.mem_doubleCoset.mp hx
        DoubleCoset.mem_doubleCoset.mpr
          ⟨p', hp', k' * k, (K_c (c i)).mul_mem hk' (hK₀_le i hk), by rw [hEq]; group⟩⟩
  let fFun : G → W := fun x ↦ ∑ i : Fin n, if x ∈ F i then ψ (c i) x else 0
  have hf_sm : fFun ∈ smoothIndSubmodule P σ := ⟨fun p x ↦ by
      simp only [fFun, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hF : (p : G) * x ∈ F i ↔ x ∈ F i := by simp only [F, Set.mem_sdiff, Set.mem_iUnion, hE_L]
      by_cases hxF : x ∈ F i
      · simp only [hxF, hF.mpr hxF, ↓reduceIte, hψ_L (c i) p x]
      · simp only [hxF, (mt hF.mp) hxF, ↓reduceIte, map_zero],
    K₀, fun k hk x ↦ Finset.sum_congr rfl fun i _ ↦ by
      have hF : x * k ∈ F i ↔ x ∈ F i := by simp only [F, Set.mem_sdiff, Set.mem_iUnion, hE_R _ hk]
      by_cases hxF : x ∈ F i
      · simp only [hxF, hF.mpr hxF, ↓reduceIte, hψ_R (c i) k (hK₀_le i hk) x]
      · simp only [hxF, (mt hF.mp) hxF, ↓reduceIte]⟩
  have hf_supp : Function.support fFun ⊆ Y₂ := fun x hx ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x ∈ F i := by_contra fun hall ↦ by
      push Not at hall; exact hx (Finset.sum_eq_zero fun i _ ↦ by simp only [hall i, ↓reduceIte])
    exact hE_sub (c i) hi.1
  refine ⟨⟨⟨fFun, hf_sm⟩, hf_supp⟩, Subtype.ext (funext fun h ↦ ?_)⟩
  change fFun (u * (h : G)) = (g : H → W) h
  by_cases hmem : ∃ i : Fin n, u * (h : G) ∈ E (c i)
  · have hnat : ∃ m : ℕ, ∃ hm : m < n, u * (h : G) ∈ E (c ⟨m, hm⟩) :=
      let ⟨i, hi⟩ := hmem; ⟨i.1, i.2, hi⟩
    let m₀ := Nat.find hnat; obtain ⟨hm₀, hEm₀⟩ := Nat.find_spec hnat
    let i₀ : Fin n := ⟨m₀, hm₀⟩
    have hi₀F : u * (h : G) ∈ F i₀ := ⟨hEm₀, fun hU ↦ by
      obtain ⟨j, hj, hEj⟩ := Set.mem_iUnion₂.mp hU; exact Nat.find_min hnat hj ⟨j.2, hEj⟩⟩
    have huniq : ∀ i : Fin n, i ≠ i₀ → u * (h : G) ∉ F i := fun i hne hiF ↦
      (lt_or_gt_of_ne hne).elim (fun hlt ↦ Nat.find_min hnat hlt ⟨i.2, hiF.1⟩)
        (fun hgt ↦ hiF.2 (Set.mem_iUnion₂.mpr ⟨i₀, hgt, hEm₀⟩))
    simp only [fFun]
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp only [huniq i hne, ↓reduceIte])
      (fun habs ↦ absurd (Finset.mem_univ i₀) habs)]
    simp only [hi₀F, ↓reduceIte, hψ_agree (c i₀) h hEm₀]
  · push Not at hmem
    have hg0 : (g : H → W) h = 0 := by_contra fun hgne ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp (hsupp_cov hgne); hmem i hi
    simp only [fFun, hg0]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hnot : u * (h : G) ∉ F i := fun hiF ↦ hmem i hiF.1; simp only [hnot, ↓reduceIte]

end NonarchimedeanSurjectivity

end Representation

/-! ### 4. Semidirect stabilizer identities and coinvariant Hom reduction -/

namespace Subgroup

section SemidirectStabilizer

variable {G : Type*} [Group G]

/-- Modular law for an internal semidirect product: if `Pθ = Lθ * N` with `N ≤ K`, then
`Pθ ∩ K = (Lθ ∩ K) * N`. -/
theorem semidirect_inf_eq {Pθ Lθ N K : Subgroup G}
    (hprod : (Pθ : Set G) = (Lθ : Set G) * (N : Set G)) (hNK : N ≤ K) :
    ((Pθ ⊓ K : Subgroup G) : Set G) = ((Lθ ⊓ K : Subgroup G) : Set G) * (N : Set G) := by
  ext x; simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_mul]
  refine ⟨fun ⟨hxP, hxK⟩ ↦ ?_, fun ⟨l, ⟨hlL, hlK⟩, n, hn, hEq⟩ ↦
    ⟨hEq ▸ (hprod.symm ▸ Set.mem_mul.mpr ⟨l, hlL, n, hn, rfl⟩ : l * n ∈ (Pθ : Set G)),
      hEq ▸ K.mul_mem hlK (hNK hn)⟩⟩
  obtain ⟨l, hl, n, hn, rfl⟩ := Set.mem_mul.mp (hprod ▸ hxP : x ∈ (Lθ : Set G) * (N : Set G))
  exact ⟨l, ⟨hl, by simpa only [mul_inv_cancel_right] using K.mul_mem hxK (K.inv_mem (hNK hn))⟩,
    n, hn, rfl⟩

/-- Disjointness of semidirect factors passes to intersections with `K`. -/
theorem semidirect_inf_disjoint {Lθ N K : Subgroup G} (hdisj : Lθ ⊓ N = ⊥) :
    (Lθ ⊓ K) ⊓ N = ⊥ := eq_bot_iff.mpr <| (inf_le_inf_right N inf_le_left).trans hdisj.le

/-- If `P = M * V`, `V ≤ U`, `N ≤ P`, and the `M`-projection of `N` lies in `U`, then `N ≤ U`. -/
theorem le_of_mul_eq_of_proj_le {P M V U N : Subgroup G}
    (hP : (P : Set G) = (M : Set G) * (V : Set G)) (hVU : V ≤ U) (hNP : N ≤ P)
    (hproj : ∀ m ∈ M, ∀ v ∈ V, m * v ∈ N → m ∈ U) : N ≤ U := fun n hn ↦ by
  obtain ⟨m, hm, v, hv, rfl⟩ := Set.mem_mul.mp (hP ▸ hNP hn : n ∈ (M : Set G) * (V : Set G))
  exact U.mul_mem (hproj m hm v hv hn) (hVU hv)

/-- Stabilizer equality `P ⊓ K = Q ⊓ K` from `P ⊓ K = (L ⊓ K) * N` with `N ≤ U`, `L ≤ Q`,
`U ≤ Q`, and `Q ≤ P`. -/
theorem inf_eq_of_semidirect_le {P Q L U N K : Subgroup G}
    (hprod : ((P ⊓ K : Subgroup G) : Set G) = ((L ⊓ K : Subgroup G) : Set G) * (N : Set G))
    (hNK : N ≤ K) (hNU : N ≤ U) (hLQ : L ≤ Q) (hUQ : U ≤ Q) (hQP : Q ≤ P) :
    P ⊓ K = Q ⊓ K := by
  refine le_antisymm (fun x hx ↦ ?_) (inf_le_inf_right K hQP)
  obtain ⟨l, ⟨hlL, hlK⟩, n, hn, rfl⟩ :=
    Set.mem_mul.mp (hprod ▸ hx : x ∈ ((L ⊓ K : Subgroup G) : Set G) * (N : Set G))
  exact ⟨Q.mul_mem (hLQ hlL) (hUQ (hNU hn)), K.mul_mem hlK (hNK hn)⟩

private lemma exists_factor {P L N : Subgroup G}
    (hprod : (P : Set G) = (L : Set G) * (N : Set G)) {x : G} (hx : x ∈ P) :
    ∃ l ∈ L, ∃ n ∈ N, l * n = x :=
  Set.mem_mul.mp (hprod ▸ hx : x ∈ (L : Set G) * (N : Set G))

private lemma eq_of_mul_eq_of_disjoint {L N : Subgroup G} (hdisj : L ⊓ N = ⊥)
    {l₁ l₂ n₁ n₂ : G} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N)
    (hEq : l₁ * n₁ = l₂ * n₂) : l₁ = l₂ := by
  have hmem : l₂⁻¹ * l₁ ∈ L ⊓ N := ⟨L.mul_mem (L.inv_mem hl₂) hl₁, by
    rw [show l₂⁻¹ * l₁ = n₂ * n₁⁻¹ by
      calc l₂⁻¹ * l₁ = l₂⁻¹ * (l₁ * n₁) * n₁⁻¹ := by group
        _ = n₂ * n₁⁻¹ := by rw [hEq]; group]
    exact N.mul_mem hn₂ (N.inv_mem hn₁)⟩
  rw [hdisj] at hmem; exact (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp hmem)).symm

/-- Canonical surjective projection `P →* L` for an internal semidirect product `P = L ⋉ N` of
subgroups of `G`. -/
noncomputable def semidirectProj {P L N : Subgroup G}
    (hprod : (P : Set G) = (L : Set G) * (N : Set G)) (hdisj : L ⊓ N = ⊥)
    (hnorm : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N) : P →* L where
  toFun p := by
    classical exact ⟨(exists_factor hprod p.2).choose, (exists_factor hprod p.2).choose_spec.1⟩
  map_one' := by
    classical
    apply Subtype.ext; obtain ⟨n, hn, hEq⟩ := (exists_factor hprod (1 : P).2).choose_spec.2
    exact eq_of_mul_eq_of_disjoint hdisj (exists_factor hprod (1 : P).2).choose_spec.1
      L.one_mem hn N.one_mem (hEq.trans (mul_one 1).symm)
  map_mul' p₁ p₂ := by
    classical
    apply Subtype.ext
    have h1 := exists_factor hprod p₁.2; have h2 := exists_factor hprod p₂.2
    have h12 := exists_factor hprod (p₁ * p₂).2
    obtain ⟨n₁, hn₁, hEq₁⟩ := h1.choose_spec.2; obtain ⟨n₂, hn₂, hEq₂⟩ := h2.choose_spec.2
    obtain ⟨n₁₂, hn₁₂, hEq₁₂⟩ := h12.choose_spec.2
    have hconj : h2.choose⁻¹ * n₁ * h2.choose ∈ N := by
      simpa only [inv_inv] using hnorm h2.choose⁻¹ (L.inv_mem h2.choose_spec.1) n₁ hn₁
    refine eq_of_mul_eq_of_disjoint hdisj h12.choose_spec.1
      (L.mul_mem h1.choose_spec.1 h2.choose_spec.1) hn₁₂ (N.mul_mem hconj hn₂) ?_
    calc h12.choose * n₁₂ = (h1.choose * n₁) * (h2.choose * n₂) := by
          rw [hEq₁₂, Subgroup.coe_mul, hEq₁, hEq₂]
      _ = (h1.choose * h2.choose) * (h2.choose⁻¹ * n₁ * h2.choose * n₂) := by group

/-- Evaluation of `Subgroup.semidirectProj` on a factored element `l * n`. -/
@[simp, grind =]
theorem semidirectProj_mul {P L N : Subgroup G}
    (hprod : (P : Set G) = (L : Set G) * (N : Set G)) (hdisj : L ⊓ N = ⊥)
    (hnorm : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N) {l n : G} (hl : l ∈ L) (hn : n ∈ N)
    (hln : l * n ∈ P) : semidirectProj hprod hdisj hnorm ⟨l * n, hln⟩ = ⟨l, hl⟩ := by
  classical
  apply Subtype.ext; obtain ⟨n', hn', hEq⟩ := (exists_factor hprod hln).choose_spec.2
  exact eq_of_mul_eq_of_disjoint hdisj (exists_factor hprod hln).choose_spec.1 hl hn' hn hEq

/-- `Subgroup.semidirectProj` is surjective. -/
theorem semidirectProj_surjective {P L N : Subgroup G}
    (hprod : (P : Set G) = (L : Set G) * (N : Set G)) (hdisj : L ⊓ N = ⊥)
    (hnorm : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N) :
    Function.Surjective (semidirectProj hprod hdisj hnorm) := fun ⟨l, hl⟩ ↦ by
  have hlP : l * 1 ∈ (P : Set G) := hprod.symm ▸ Set.mem_mul.mpr ⟨l, hl, 1, N.one_mem, rfl⟩
  exact ⟨⟨l * 1, hlP⟩, semidirectProj_mul hprod hdisj hnorm hl N.one_mem hlP⟩

/-- The kernel of `Subgroup.semidirectProj` is `N.subgroupOf P`. -/
@[simp, grind =]
theorem ker_semidirectProj {P L N : Subgroup G}
    (hprod : (P : Set G) = (L : Set G) * (N : Set G)) (hdisj : L ⊓ N = ⊥)
    (hnorm : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N) :
    (semidirectProj hprod hdisj hnorm).ker = N.subgroupOf P := by
  ext ⟨p, hp⟩; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  obtain ⟨l, hl, n, hn, hEq⟩ := exists_factor hprod hp
  have hval : semidirectProj hprod hdisj hnorm ⟨p, hp⟩ = ⟨l, hl⟩ := by
    rw [show (⟨p, hp⟩ : P) = ⟨l * n, hEq.symm ▸ hp⟩ from Subtype.ext hEq.symm]
    exact semidirectProj_mul hprod hdisj hnorm hl hn (hEq.symm ▸ hp)
  rw [hval]
  exact ⟨fun h1 ↦ by rw [← hEq, show l = 1 from congrArg Subtype.val h1, one_mul]; exact hn,
    fun hpN ↦ Subtype.ext (eq_of_mul_eq_of_disjoint hdisj hl L.one_mem hn hpN
      (by rw [hEq, Subgroup.coe_one, one_mul]))⟩

end SemidirectStabilizer

end Subgroup

namespace Representation

section CoinvariantsInflEquiv

variable {k P L V W : Type*} [CommRing k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private lemma apply_mem_coinvariantsKer_of_ker (π : P →* L) (τ : Representation k P V) (p : P)
    {v : V} (hv : v ∈ Coinvariants.ker (τ.comp π.ker.subtype)) :
    τ p v ∈ Coinvariants.ker (τ.comp π.ker.subtype) :=
  (by rw [Coinvariants.ker, Submodule.span_le]; rintro _ ⟨⟨n, w⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, MonoidHom.comp_apply, Subgroup.coe_subtype]
      have hconj : p * (n : P) * p⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp n.2, mul_one,
          mul_inv_cancel]
      rw [show τ p (τ (n : P) w) = τ (p * (n : P) * p⁻¹) (τ p w) by
        simp only [map_mul, mul_apply_eq_comp, inv_self_apply]]
      exact Coinvariants.sub_mem_ker (ρ := τ.comp π.ker.subtype)
        ⟨p * (n : P) * p⁻¹, hconj⟩ (τ p w) :
    Coinvariants.ker (τ.comp π.ker.subtype) ≤
      (Coinvariants.ker (τ.comp π.ker.subtype)).comap (τ p)) hv

private def coinvariantsPAction (π : P →* L) (τ : Representation k P V) (p : P) :
    Coinvariants (τ.comp π.ker.subtype) →ₗ[k] Coinvariants (τ.comp π.ker.subtype) :=
  Submodule.mapQ _ _ (τ p) fun _ hv ↦ apply_mem_coinvariantsKer_of_ker π τ p hv

private lemma coinvariantsPAction_eq_of_map_eq (π : P →* L) (τ : Representation k P V)
    {p₁ p₂ : P} (h : π p₁ = π p₂) : coinvariantsPAction π τ p₁ = coinvariantsPAction π τ p₂ := by
  apply Coinvariants.hom_ext; ext v
  change Coinvariants.mk _ (τ p₁ v) = Coinvariants.mk _ (τ p₂ v)
  rw [Coinvariants.mk_eq_iff, show τ p₁ v - τ p₂ v = τ p₂ (τ (p₂⁻¹ * p₁) v - v) by
    simp only [map_sub, map_mul, mul_apply_eq_comp, self_inv_apply]]
  exact apply_mem_coinvariantsKer_of_ker π τ p₂ (Coinvariants.sub_mem_ker
    (ρ := τ.comp π.ker.subtype)
    ⟨p₂⁻¹ * p₁, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]⟩ v)

/-- Given a surjective group homomorphism `π : P →* L` and a `P`-representation `τ`, the induced
`L`-representation on the `π.ker`-coinvariants of `τ`. -/
noncomputable def coinvariantsQuotRep (π : P →* L) (hπ : Function.Surjective π)
    (τ : Representation k P V) : Representation k L (Coinvariants (τ.comp π.ker.subtype)) where
  toFun l := by classical exact coinvariantsPAction π τ (hπ l).choose
  map_one' := by
    classical
    change coinvariantsPAction π τ (hπ 1).choose = 1
    have h1 : π (hπ 1).choose = π 1 := by rw [(hπ 1).choose_spec, map_one]
    rw [coinvariantsPAction_eq_of_map_eq π τ h1]; apply Coinvariants.hom_ext; ext v
    change Coinvariants.mk _ (τ 1 v) = Coinvariants.mk _ v; rw [map_one, one_apply_eq_self]
  map_mul' l₁ l₂ := by
    classical
    change coinvariantsPAction π τ (hπ (l₁ * l₂)).choose =
      (coinvariantsPAction π τ (hπ l₁).choose).comp (coinvariantsPAction π τ (hπ l₂).choose)
    have hm : π (hπ (l₁ * l₂)).choose = π ((hπ l₁).choose * (hπ l₂).choose) := by
      rw [(hπ (l₁ * l₂)).choose_spec, map_mul, (hπ l₁).choose_spec, (hπ l₂).choose_spec]
    rw [coinvariantsPAction_eq_of_map_eq π τ hm]; apply Coinvariants.hom_ext; ext v
    change Coinvariants.mk _ (τ ((hπ l₁).choose * (hπ l₂).choose) v) =
      Coinvariants.mk _ (τ (hπ l₁).choose (τ (hπ l₂).choose v))
    rw [map_mul, mul_apply_eq_comp]

/-- Evaluation of `Representation.coinvariantsQuotRep` on a coinvariant class. -/
@[simp, grind =]
theorem coinvariantsQuotRep_apply_mk (π : P →* L) (hπ : Function.Surjective π)
    (τ : Representation k P V) (p : P) (v : V) :
    coinvariantsQuotRep π hπ τ (π p) (Coinvariants.mk (τ.comp π.ker.subtype) v) =
      Coinvariants.mk (τ.comp π.ker.subtype) (τ p v) := by
  classical
  change coinvariantsPAction π τ (hπ (π p)).choose (Coinvariants.mk _ v) = _
  rw [coinvariantsPAction_eq_of_map_eq π τ (hπ (π p)).choose_spec]; rfl

/-- Universal coinvariant-inflation Hom isomorphism: for any surjective `π : P →* L`, a
`P`-representation `τ`, and an `L`-representation `ω`, `P`-intertwining maps `τ → ω.comp π` are
canonically `k`-linearly isomorphic to `L`-intertwining maps `coinvariantsQuotRep π hπ τ → ω`. -/
noncomputable def coinvariantsInflHomEquiv (π : P →* L) (hπ : Function.Surjective π)
    (τ : Representation k P V) (ω : Representation k L W) :
    IntertwiningMap τ (ω.comp π) ≃ₗ[k] IntertwiningMap (coinvariantsQuotRep π hπ τ) ω where
  toFun Φ :=
    { toLinearMap := Coinvariants.lift (τ.comp π.ker.subtype) Φ.toLinearMap fun n ↦
        LinearMap.ext fun v ↦ by
          change Φ (τ n.1 v) = Φ v
          simpa only [MonoidHom.comp_apply, MonoidHom.mem_ker.mp n.2, map_one,
            one_apply_eq_self] using IntertwiningMap.isIntertwining τ (ω.comp π) Φ n.1 v
      isIntertwining' l := by
        obtain ⟨p, rfl⟩ := hπ l; apply Coinvariants.hom_ext; ext v
        simp only [LinearMap.comp_apply, coinvariantsQuotRep_apply_mk, Coinvariants.lift_mk,
          IntertwiningMap.coe_toLinearMap]
        exact IntertwiningMap.isIntertwining τ (ω.comp π) Φ p v }
  invFun Ψ :=
    { toLinearMap := Ψ.toLinearMap.comp (Coinvariants.mk (τ.comp π.ker.subtype))
      isIntertwining' p := LinearMap.ext fun v ↦ by
        change Ψ (Coinvariants.mk _ (τ p v)) = ω (π p) (Ψ (Coinvariants.mk _ v))
        rw [← coinvariantsQuotRep_apply_mk π hπ τ p v]
        exact IntertwiningMap.isIntertwining (coinvariantsQuotRep π hπ τ) ω Ψ (π p) _ }
  map_add' _ _ := IntertwiningMap.ext (Coinvariants.hom_ext (LinearMap.ext fun _ ↦ rfl))
  map_smul' _ _ := IntertwiningMap.ext (Coinvariants.hom_ext (LinearMap.ext fun _ ↦ rfl))
  left_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := IntertwiningMap.ext (Coinvariants.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- Evaluation of `Representation.coinvariantsInflHomEquiv` on a coinvariant class. -/
@[simp, grind =]
theorem coinvariantsInflHomEquiv_apply_mk (π : P →* L) (hπ : Function.Surjective π)
    (τ : Representation k P V) (ω : Representation k L W)
    (Φ : IntertwiningMap τ (ω.comp π)) (v : V) :
    coinvariantsInflHomEquiv π hπ τ ω Φ (Coinvariants.mk (τ.comp π.ker.subtype) v) = Φ v := by rfl

/-- Evaluation of `(Representation.coinvariantsInflHomEquiv π hπ τ ω).symm`. -/
@[simp, grind =]
theorem coinvariantsInflHomEquiv_symm_apply (π : P →* L) (hπ : Function.Surjective π)
    (τ : Representation k P V) (ω : Representation k L W)
    (Ψ : IntertwiningMap (coinvariantsQuotRep π hπ τ) ω) (v : V) :
    (coinvariantsInflHomEquiv π hπ τ ω).symm Ψ v =
      Ψ (Coinvariants.mk (τ.comp π.ker.subtype) v) := by rfl

end CoinvariantsInflEquiv

/-! ### 5. Krull intersection specialization theorem -/

section KrullSpecialization

variable {A R G V : Type*} [CommRing A] [CommRing R] [Algebra R A] [Group G]
  [AddCommGroup V] [Module A V] [Module R V] [IsScalarTower R A V]

/-- Every element of `I • ⊤` is sent back into `I • ⊤` by `ρ g`. -/
theorem apply_mem_ideal_smul_top (I : Ideal A) (ρ : Representation A G V) (g : G)
    {v : V} (hv : v ∈ (I • (⊤ : Submodule A V))) : ρ g v ∈ (I • (⊤ : Submodule A V)) :=
  (Submodule.smul_le.mpr fun _ ha _ _ ↦ by
    rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top :
    I • (⊤ : Submodule A V) ≤ (I • (⊤ : Submodule A V)).comap (ρ g)) hv

/-- The specialized `R`-representation of `G` on the quotient `V ⧸ (I • ⊤)` induced by an
`A`-representation `ρ` and an ideal `I : Ideal A`. -/
@[expose] def specializationRep (I : Ideal A) (ρ : Representation A G V) :
    Representation R G (V ⧸ (I • (⊤ : Submodule A V))) where
  toFun g := (Submodule.mapQ (I • ⊤) (I • ⊤) (ρ g)
    (fun _ hv ↦ apply_mem_ideal_smul_top I ρ g hv)).restrictScalars R
  map_one' := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
    change Submodule.Quotient.mk (ρ 1 v) = Submodule.Quotient.mk v; rw [map_one, one_apply_eq_self]
  map_mul' g₁ g₂ := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
    change Submodule.Quotient.mk (ρ (g₁ * g₂) v) = Submodule.Quotient.mk (ρ g₁ (ρ g₂ v))
    rw [map_mul, mul_apply_eq_comp]

/-- Definitional unfolding of `Representation.specializationRep`. -/
theorem specializationRep_def (I : Ideal A) (ρ : Representation A G V) (g : G) :
    specializationRep (R := R) I ρ g =
      (Submodule.mapQ (I • ⊤) (I • ⊤) (ρ g)
        (fun _ hv ↦ apply_mem_ideal_smul_top I ρ g hv)).restrictScalars R := rfl

/-- Evaluation of `Representation.specializationRep` on a quotient class. -/
@[simp, grind =]
theorem specializationRep_apply_mk (I : Ideal A) (ρ : Representation A G V) (g : G) (v : V) :
    specializationRep (R := R) I ρ g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (ρ g v) := rfl

end KrullSpecialization

section KrullSpecializationTheorem

variable {A R G V : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [Field R] [Algebra R A] [Group G] [AddCommGroup V] [Module A V] [Module R V]
  [IsScalarTower R A V]

/-- Krull intersection specialization theorem: if `A` is a Noetherian integral domain with an
`R`-algebra evaluation `ev : A →ₐ[R] R` to a field `R`, and there exists a nonzero `A`-linear
`G`-equivariant form `J` from `ρ` into the `A`-valued twist of `η : G →* Rˣ`, then there exists a
nonzero `R`-linear `G`-equivariant form from `specializationRep (RingHom.ker ev.toRingHom) ρ` into
`charTwist η (trivial R G R)`. -/
theorem exists_nonzero_specialization_hom_of_ne_zero (ev : A →ₐ[R] R) (η : G →* Rˣ)
    (ρ : Representation A G V)
    (J : IntertwiningMap ρ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp η) (trivial A G A)))
    (hJ : J ≠ 0) :
    ∃ J₀ : IntertwiningMap (specializationRep (R := R) (RingHom.ker ev.toRingHom) ρ)
      (charTwist η (trivial R G R)), J₀ ≠ 0 := by
  classical
  let 𝔪 : Ideal A := RingHom.ker ev.toRingHom
  have h𝔪_ne_top : 𝔪 ≠ ⊤ := fun htop ↦
    one_ne_zero (map_one ev ▸ RingHom.mem_ker.mp (htop.symm ▸ Submodule.mem_top : (1 : A) ∈ 𝔪))
  have hkrull : ⨅ n : ℕ, 𝔪 ^ n = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain 𝔪 h𝔪_ne_top
  obtain ⟨v₁, hv₁⟩ : ∃ v : V, J v ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; exact hJ (IntertwiningMap.ext (LinearMap.ext hall))
  have hex_n : ∃ n : ℕ, ¬ (∀ v : V, J v ∈ 𝔪 ^ n) := by_contra fun hall ↦ by
    push Not at hall
    have hmem : J v₁ ∈ ⨅ n : ℕ, 𝔪 ^ n := (Submodule.mem_iInf _).mpr fun n ↦ hall n v₁
    rw [hkrull, Submodule.mem_bot] at hmem; exact hv₁ hmem
  let m : ℕ := Nat.find hex_n
  have hm_spec : ¬ (∀ v : V, J v ∈ 𝔪 ^ m) := Nat.find_spec hex_n
  have hm_pos : 0 < m := by_contra fun h0 ↦ hm_spec fun v ↦ by
    rw [Nat.eq_zero_of_not_pos h0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  let r : ℕ := m - 1; have hr_succ : r + 1 = m := Nat.sub_add_cancel hm_pos
  have h_in : ∀ v : V, J v ∈ 𝔪 ^ r := by_contra fun hnot ↦ Nat.find_min hex_n (by omega) hnot
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, J v₀ ∉ 𝔪 ^ (r + 1) := by push Not at hm_spec; rwa [hr_succ]
  let Φ : V →ₗ[A] A ⧸ (𝔪 ^ (r + 1)) := (Submodule.mkQ (𝔪 ^ (r + 1))).comp J.toLinearMap
  have hker : 𝔪 • (⊤ : Submodule A V) ≤ LinearMap.ker Φ := Submodule.smul_le.mpr fun a ha v _ ↦ by
    change Submodule.Quotient.mk (J (a • v)) = (0 : A ⧸ (𝔪 ^ (r + 1)))
    rw [Submodule.Quotient.mk_eq_zero, map_smul, smul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul ha (h_in v)
  let Φbar : (V ⧸ (𝔪 • (⊤ : Submodule A V))) →ₗ[R] (A ⧸ (𝔪 ^ (r + 1))) :=
    (Submodule.liftQ (𝔪 • ⊤) Φ hker).restrictScalars R
  have hw₀_ne : Φbar (Submodule.Quotient.mk v₀) ≠ 0 := by
    change Submodule.Quotient.mk (J v₀) ≠ (0 : A ⧸ (𝔪 ^ (r + 1)))
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : (A ⧸ (𝔪 ^ (r + 1))) →ₗ[R] R,
      φ (Φbar (Submodule.Quotient.mk v₀)) ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; apply hw₀_ne
    apply Module.Basis.eval_injective (Module.Basis.ofVectorSpace R (A ⧸ (𝔪 ^ (r + 1))))
    ext φ; simp [hall φ]
  let J₀ : IntertwiningMap (specializationRep (R := R) 𝔪 ρ) (charTwist η (trivial R G R)) :=
    { toLinearMap := φ.comp Φbar
      isIntertwining' g := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
        simp only [LinearMap.comp_apply, specializationRep_apply_mk, charTwist_apply_apply,
          trivial_apply]
        change φ (Submodule.mkQ (𝔪 ^ (r + 1)) (J (ρ g v))) =
          (η g : R) • φ (Submodule.mkQ (𝔪 ^ (r + 1)) (J v))
        have hJg : J (ρ g v) = (η g : R) • J v := by
          rw [Algebra.smul_def]
          simpa only [charTwist_apply_apply, trivial_apply, LinearMap.id_apply,
            MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass, smul_eq_mul] using
            IntertwiningMap.isIntertwining _ _ J g v
        rw [hJg, LinearMap.map_smul_of_tower, map_smul] }
  exact ⟨J₀, fun h0 ↦ hφ (congrFun (congrArg DFunLike.coe h0) (Submodule.Quotient.mk v₀))⟩

end KrullSpecializationTheorem

/-! ### 6. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- Domain-authentic `[Nontrivial]` witness for the Krull specialization theorem on
`A = Polynomial ℚ` at `0` with nontrivial group `G = ℤˣ` and multiplication-by-`X` form `J`
(which vanishes modulo `ker (aeval 0)` so the Krull exponent `r = 1` is genuinely used). -/
theorem exists_nonzero_specialization_hom_polynomial_rat :
    let η : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ : ℤ →* ℚ)
    let ev : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval 0
    let ρ : Representation (Polynomial ℚ) ℤˣ (Polynomial ℚ) :=
      charTwist ((Units.map (algebraMap ℚ (Polynomial ℚ) : ℚ →* Polynomial ℚ)).comp η)
        (trivial (Polynomial ℚ) ℤˣ (Polynomial ℚ))
    ∃ J₀ : IntertwiningMap (specializationRep (R := ℚ) (RingHom.ker ev.toRingHom) ρ)
      (charTwist η (trivial ℚ ℤˣ ℚ)), J₀ ≠ 0 := by
  intro η ev ρ
  let J : IntertwiningMap ρ ρ :=
    { toLinearMap := LinearMap.mulLeft (Polynomial ℚ) Polynomial.X
      isIntertwining' g := LinearMap.ext fun p ↦ by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ρ, charTwist_apply_apply,
          trivial_apply, smul_eq_mul]; ring }
  exact exists_nonzero_specialization_hom_of_ne_zero ev η ρ J fun h0 ↦ by
    have h1 : Polynomial.X * (1 : Polynomial ℚ) = 0 := congrFun (congrArg DFunLike.coe h0) 1
    simp at h1
end Witnesses
end Representation
namespace Topology

/-- Domain-authentic `[Nontrivial]` witness for `Topology.exists_adapted_open_prefix_ordering` on
`ℚ` stratified into `{0}`, `(0, ∞)`, and `(-∞, 0)`. -/
theorem exists_adapted_open_prefix_ordering_rat :
    let O : Fin 3 → Set ℚ := fun i ↦ match i with | 0 => {0} | 1 => Set.Ioi 0 | 2 => Set.Iio 0
    ∃ (e : Fin 3 ≃ Fin 3) (a : Fin 3),
      e a = 1 ∧
      (∀ k : Fin 4, IsOpen (⋃ (j : Fin 3) (_ : j.1 < k.1), O (e j))) ∧
      (⋃ (j : Fin 3) (_ : j.1 < a.castSucc.1), O (e j)) = (closure (O 1))ᶜ ∧
      (⋃ (j : Fin 3) (_ : j.1 < a.succ.1), O (e j)) = (closure (O 1) \ O 1)ᶜ ∧
      (∀ j : Fin 3, a < j → O (e j) ⊆ closure (O 1) \ O 1) := by
  intro O
  refine exists_adapted_open_prefix_ordering O (fun i j hij ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    | 0, 1 | 0, 2 => exact Set.disjoint_singleton_left.mpr (by simp [O])
    | 1, 0 | 2, 0 => exact Set.disjoint_singleton_right.mpr (by simp [O])
    | 1, 2 => exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Set.mem_Ioi.mp h1) (Set.mem_Iio.mp h2)
    | 2, 1 => exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Set.mem_Ioi.mp h2) (Set.mem_Iio.mp h1))
    (by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact (lt_trichotomy x 0).elim (fun h ↦ ⟨2, h⟩) fun h ↦
          h.elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩)
    (fun | 0 => ⟨0, rfl⟩ | 1 => ⟨1, Set.mem_Ioi.mpr one_pos⟩
         | 2 => ⟨-1, Set.mem_Iio.mpr (neg_lt_zero.mpr one_pos)⟩)
    (fun | 0 => isClosed_singleton.isLocallyClosed | 1 => isOpen_Ioi.isLocallyClosed
         | 2 => isOpen_Iio.isLocallyClosed)
    (fun i j ⟨x, hi, hj⟩ ↦ by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact subset_closure
      | 1, 0 =>
        simp only [O, closure_singleton, Set.mem_singleton_iff] at hj; subst hj
        exact (lt_irrefl (0 : ℚ) (Set.mem_Ioi.mp hi)).elim
      | 2, 0 =>
        simp only [O, closure_singleton, Set.mem_singleton_iff] at hj; subst hj
        exact (lt_irrefl (0 : ℚ) (Set.mem_Iio.mp hi)).elim
      | 0, 1 => simp only [O, closure_Ioi]; exact Set.singleton_subset_iff.mpr (le_refl (0 : ℚ))
      | 2, 1 =>
        simp only [O, closure_Ioi] at hj
        exact (not_lt_of_ge (Set.mem_Ici.mp hj) (Set.mem_Iio.mp hi)).elim
      | 0, 2 => simp only [O, closure_Iio]; exact Set.singleton_subset_iff.mpr (le_refl (0 : ℚ))
      | 1, 2 =>
        simp only [O, closure_Iio] at hj
        exact (not_lt_of_ge (Set.mem_Iic.mp hj) (Set.mem_Ioi.mp hi)).elim) 1
end Topology
