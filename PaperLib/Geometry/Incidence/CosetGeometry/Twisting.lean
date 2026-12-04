module

public import PaperLib.Geometry.Incidence.CosetGeometry.CoxeterHypertope
public import PaperLib.Geometry.Incidence.CosetGeometry.HypertopeCGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.Set.Finite.Basic

/-!
# General Twisting of Coset Geometries

This module develops the general twisting construction `T(α, β)` of Leemans, Piedade, and
Tranchida for compatible actions on coset geometries, proves the parabolic intersection formula
and preservation of regular hypertopes and finiteness under orbit-intersection admissibility,
constructs the twisted C-group with explicit distinguished involutions, and establishes
normal-closure invariance and quotient admissibility.

## Main declarations

* `PaperLib.DiagramGeometry.CosetGeometry.CompatibleAction`: compatibility
  `(α.parabolic k).map (φ b) = α.parabolic (perm b k)` of an automorphism action
  `φ : B →* MulAut A` and a permutation action `perm : B →* Equiv.Perm K`.
* `PaperLib.DiagramGeometry.CosetGeometry.PermOrbit`,
  `PaperLib.DiagramGeometry.CosetGeometry.PermOrbit.mk`: the orbit quotient `K / B` of a
  permutation representation `perm : B →* Equiv.Perm K`.
* `PaperLib.DiagramGeometry.CosetGeometry.orbitImage`,
  `PaperLib.DiagramGeometry.CosetGeometry.OrbitIntersectionAdmissible`,
  `PaperLib.DiagramGeometry.CosetGeometry.orbitIntersectionAdmissible_quotient`: the orbit image
  `B_{I \ M} · rep ω`, the orbit-intersection property
  `O_ω(M) ∩ O_ω(N) = O_ω(M ∩ N)`, and its verification for flag-transitive coset actions
  `B ⧸ β.parabolic i₀`.
* `PaperLib.DiagramGeometry.CosetGeometry.twist`,
  `PaperLib.DiagramGeometry.CosetGeometry.twist_subParabolic`,
  `PaperLib.DiagramGeometry.CosetGeometry.isFlagTransitive_twist`: the twisted coset geometry
  `T(α, β)` over `SemidirectProduct A B φ`, its parabolic intersection formula, and preservation
  of flag-transitivity.
* `PaperLib.DiagramGeometry.CosetGeometry.twistCGroup`,
  `PaperLib.DiagramGeometry.CosetGeometry.isRegularHypertope_twist_of_ker`,
  `PaperLib.DiagramGeometry.CosetGeometry.isRegularHypertope_twist`,
  `PaperLib.DiagramGeometry.CosetGeometry.finite_twist_iff_of_ker`,
  `PaperLib.DiagramGeometry.CosetGeometry.finite_twist_iff`: the C-group of distinguished
  involutions of `T(α, β)`, preservation of regular hypertopes, and the finiteness equivalence.
* `PaperLib.DiagramGeometry.CosetGeometry.normalClosure_invariant`,
  `PaperLib.DiagramGeometry.CosetGeometry.quotientBy`,
  `PaperLib.DiagramGeometry.CosetGeometry.quotientActionHom`,
  `PaperLib.DiagramGeometry.CosetGeometry.compatibleAction_quotientBy`: normal-closure invariance
  under group automorphism actions and compatibility of quotient coset geometries `α / N`.
-/

public section

open scoped Pointwise

namespace PaperLib.DiagramGeometry

namespace CosetGeometry

section SemidirectSubgroup

private def semidirectSubgroup {A B : Type*} [Group A] [Group B] (φ : B →* MulAut A)
    (H_A : Subgroup A) (H_B : Subgroup B)
    (hnorm : ∀ b ∈ H_B, H_A.map (φ b).toMonoidHom ≤ H_A) :
    Subgroup (SemidirectProduct A B φ) where
  carrier := {x : SemidirectProduct A B φ | x.left ∈ H_A ∧ x.right ∈ H_B}
  one_mem' := ⟨H_A.one_mem, H_B.one_mem⟩
  mul_mem' {x y} hx hy := ⟨H_A.mul_mem hx.1 (hnorm x.right hx.2 ⟨y.left, hy.1, rfl⟩),
    H_B.mul_mem hx.2 hy.2⟩
  inv_mem' {x} hx := ⟨hnorm x.right⁻¹ (H_B.inv_mem hx.2) ⟨x.left⁻¹, H_A.inv_mem hx.1, rfl⟩,
    H_B.inv_mem hx.2⟩

@[simp] private lemma mem_semidirectSubgroup_iff {A B : Type*} [Group A] [Group B]
    (φ : B →* MulAut A) (H_A : Subgroup A) (H_B : Subgroup B)
    (hnorm : ∀ b ∈ H_B, H_A.map (φ b).toMonoidHom ≤ H_A) (x : SemidirectProduct A B φ) :
    x ∈ semidirectSubgroup φ H_A H_B hnorm ↔ x.left ∈ H_A ∧ x.right ∈ H_B :=
  Iff.rfl

end SemidirectSubgroup

section ComapSurjective

/-- If `f : G₁ →* G₂` is surjective and pulls back the parabolics of `γ₂` to those of `γ₁`,
then `γ₁` and `γ₂` have equivalent underlying incidence geometries. -/
noncomputable def equivOfComapParabolic {G₁ G₂ I : Type*} [Group G₁] [Group G₂]
    (γ₁ : CosetGeometry G₁ I) (γ₂ : CosetGeometry G₂ I)
    (f : G₁ →* G₂) (hf : Function.Surjective f)
    (hpar : ∀ i : I, γ₁.parabolic i = (γ₂.parabolic i).comap f) :
    γ₁.toIncidenceGeometry.Equiv γ₂.toIncidenceGeometry := by
  classical
  let cosetEquiv : ∀ i : I, (G₁ ⧸ γ₁.parabolic i) ≃ (G₂ ⧸ γ₂.parabolic i) := fun i ↦
    Equiv.ofBijective
      (Quotient.lift (fun g : G₁ ↦ (f g : G₂ ⧸ γ₂.parabolic i)) fun g₁ g₂ h ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ γ₁.parabolic i := (QuotientGroup.leftRel_apply).mp h
        rw [hpar i, Subgroup.mem_comap, map_mul, map_inv] at hmem
        exact QuotientGroup.eq.mpr hmem)
      ⟨by
          intro q₁ q₂ hq
          obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
          obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
          change (f g₁ : G₂ ⧸ γ₂.parabolic i) = (f g₂ : G₂ ⧸ γ₂.parabolic i) at hq
          rw [QuotientGroup.eq] at hq ⊢
          rw [hpar i, Subgroup.mem_comap, map_mul, map_inv]
          exact hq,
        by
          intro q
          obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨g₁, rfl⟩ := hf g₂
          exact ⟨(g₁ : G₁ ⧸ γ₁.parabolic i), rfl⟩⟩
  have hce_mk : ∀ (i : I) (g : G₁),
      cosetEquiv i (g : G₁ ⧸ γ₁.parabolic i) = (f g : G₂ ⧸ γ₂.parabolic i) :=
    fun _ _ ↦ rfl
  exact
    { toEquiv := Equiv.sigmaCongrRight cosetEquiv
      typeEquiv := Equiv.refl I
      type_apply := fun _ ↦ rfl
      inc_iff := fun {x y} ↦ by
        obtain ⟨i, q₁⟩ := x
        obtain ⟨j, q₂⟩ := y
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        change γ₂.toIncidenceGeometry.inc ⟨i, cosetEquiv i (g₁ : G₁ ⧸ γ₁.parabolic i)⟩
            ⟨j, cosetEquiv j (g₂ : G₁ ⧸ γ₁.parabolic j)⟩ ↔ _
        rw [hce_mk, hce_mk, toIncidenceGeometry_inc_iff, toIncidenceGeometry_inc_iff]
        constructor
        · rintro ⟨w₂, hw₁, hw₂⟩
          obtain ⟨w₁, rfl⟩ := hf w₂
          exact ⟨w₁, (cosetEquiv i).injective (by simpa [hce_mk] using hw₁),
            (cosetEquiv j).injective (by simpa [hce_mk] using hw₂)⟩
        · rintro ⟨w₁, hw₁, hw₂⟩
          exact ⟨f w₁, by simpa [hce_mk] using congrArg (cosetEquiv i) hw₁,
            by simpa [hce_mk] using congrArg (cosetEquiv j) hw₂⟩ }

/-- Under a surjective homomorphism pulling back parabolics, `γ₁` is flag-transitive if and only
if `γ₂` is flag-transitive. -/
theorem isFlagTransitive_iff_of_comap_parabolic {G₁ G₂ I : Type*} [Group G₁] [Group G₂]
    (γ₁ : CosetGeometry G₁ I) (γ₂ : CosetGeometry G₂ I)
    (f : G₁ →* G₂) (hf : Function.Surjective f)
    (hpar : ∀ i : I, γ₁.parabolic i = (γ₂.parabolic i).comap f) :
    γ₁.IsFlagTransitive ↔ γ₂.IsFlagTransitive := by
  let e := equivOfComapParabolic γ₁ γ₂ f hf hpar
  have he_mk : ∀ (i : I) (g : G₁),
      e ⟨i, (g : G₁ ⧸ γ₁.parabolic i)⟩ = ⟨i, (f g : G₂ ⧸ γ₂.parabolic i)⟩ :=
    fun _ _ ↦ rfl
  have he_act : ∀ (g : G₁) (x : γ₁.Element),
      e (γ₁.leftActionHom g x) = γ₂.leftActionHom (f g) (e x) := by
    intro g ⟨i, q⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    change e ⟨i, ((g * h : G₁) : G₁ ⧸ γ₁.parabolic i)⟩ =
      γ₂.leftActionHom (f g) (e ⟨i, (h : G₁ ⧸ γ₁.parabolic i)⟩)
    rw [he_mk, he_mk, leftActionHom_apply]
    exact Sigma.ext rfl (heq_of_eq (by rw [map_mul]; rfl))
  have he_base : ∀ J : Set I, e '' γ₁.baseFlag J = γ₂.baseFlag J := by
    intro J
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_baseFlag_iff] at hx
      rcases x with ⟨i, q⟩
      simp only at hx
      rw [hx.2, he_mk, mem_baseFlag_iff, map_one]
      exact ⟨hx.1, rfl⟩
    · intro hy
      rw [mem_baseFlag_iff] at hy
      rcases y with ⟨i, q⟩
      simp only at hy
      refine ⟨⟨i, ((1 : G₁) : G₁ ⧸ γ₁.parabolic i)⟩, ⟨hy.1, rfl⟩, ?_⟩
      rw [he_mk, map_one, hy.2]
  rw [isFlagTransitive_iff_forall_type_flag, isFlagTransitive_iff_forall_type_flag]
  constructor
  · intro h1 J F hF htype
    have himg : e '' (e.symm '' F) = F := by
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [e.apply_symm_apply] at hy; exact hy ▸ hz,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    have hF₁ : γ₁.toIncidenceGeometry.IsFlag (e.symm '' F) := by
      rw [← e.isFlag_image, himg]
      exact hF
    have htype₁ : γ₁.toIncidenceGeometry.type '' (e.symm '' F) = J := by
      have h1' : e.typeEquiv '' (γ₁.toIncidenceGeometry.type '' (e.symm '' F)) =
          γ₂.toIncidenceGeometry.type '' (e '' (e.symm '' F)) := (e.type_image _).symm
      rw [himg, htype] at h1'
      simpa [e, equivOfComapParabolic] using h1'
    obtain ⟨g, hg⟩ := h1 J (e.symm '' F) hF₁ htype₁
    refine ⟨f g, ?_⟩
    rw [← he_base J]
    have hcomm : γ₂.leftActionHom (f g) '' (e '' γ₁.baseFlag J) =
        e '' (γ₁.leftActionHom g '' γ₁.baseFlag J) := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨γ₁.leftActionHom g x, ⟨x, hx, rfl⟩, he_act g x⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, (he_act g x).symm⟩
    rw [hcomm, hg, himg]
  · intro h2 J F hF htype
    have hF₂ : γ₂.toIncidenceGeometry.IsFlag (e '' F) := e.isFlag_image.mpr hF
    have htype₂ : γ₂.toIncidenceGeometry.type '' (e '' F) = J := by
      rw [e.type_image, htype]
      simp [e, equivOfComapParabolic]
    obtain ⟨g₂, hg₂⟩ := h2 J (e '' F) hF₂ htype₂
    obtain ⟨g₁, rfl⟩ := hf g₂
    refine ⟨g₁, ?_⟩
    rw [← he_base J] at hg₂
    have hcomm : γ₂.leftActionHom (f g₁) '' (e '' γ₁.baseFlag J) =
        e '' (γ₁.leftActionHom g₁ '' γ₁.baseFlag J) := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨γ₁.leftActionHom g₁ x, ⟨x, hx, rfl⟩, he_act g₁ x⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, (he_act g₁ x).symm⟩
    rw [hcomm] at hg₂
    ext x
    constructor
    · intro hx
      have hx' : e x ∈ e '' F := hg₂ ▸ Set.mem_image_of_mem e hx
      obtain ⟨y, hy, hyx⟩ := hx'
      exact e.toEquiv.injective hyx ▸ hy
    · intro hx
      have hx' : e x ∈ e '' (γ₁.leftActionHom g₁ '' γ₁.baseFlag J) :=
        hg₂.symm ▸ Set.mem_image_of_mem e hx
      obtain ⟨y, hy, hyx⟩ := hx'
      exact e.toEquiv.injective hyx ▸ hy

/-- Under a surjective homomorphism pulling back parabolics, `γ₁` is a regular hypertope if and
only if `γ₂` is a regular hypertope. -/
theorem isRegularHypertope_iff_of_comap_parabolic {G₁ G₂ I : Type*} [Group G₁] [Group G₂]
    (γ₁ : CosetGeometry G₁ I) (γ₂ : CosetGeometry G₂ I)
    (f : G₁ →* G₂) (hf : Function.Surjective f)
    (hpar : ∀ i : I, γ₁.parabolic i = (γ₂.parabolic i).comap f) :
    γ₁.IsRegularHypertope ↔ γ₂.IsRegularHypertope := by
  let e := equivOfComapParabolic γ₁ γ₂ f hf hpar
  rw [isRegularHypertope_iff, isRegularHypertope_iff,
    isFlagTransitive_iff_of_comap_parabolic γ₁ γ₂ f hf hpar,
    e.isThin_iff, e.isResiduallyConnected_iff]

end ComapSurjective

section GeneralTwisting

/-- A **compatible action** of a group `B` on a coset geometry `α : CosetGeometry A K` consists
of an action `φ : B →* MulAut A` by group automorphisms and a permutation action
`perm : B →* Equiv.Perm K` such that `(α.parabolic k).map (φ b) = α.parabolic (perm b k)`. -/
def CompatibleAction {A B K : Type*} [Group A] [Group B] (α : CosetGeometry A K)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) : Prop :=
  ∀ (b : B) (k : K), (α.parabolic k).map (φ b).toMonoidHom = α.parabolic (perm b k)

/-- Unfolding characterization of `CompatibleAction`. -/
theorem compatibleAction_iff {A B K : Type*} [Group A] [Group B] (α : CosetGeometry A K)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) :
    CompatibleAction α φ perm ↔
      ∀ (b : B) (k : K), (α.parabolic k).map (φ b).toMonoidHom = α.parabolic (perm b k) :=
  Iff.rfl

/-- Compatibility of `(φ, perm)` extends to arbitrary parabolic intersections `α.subParabolic S`. -/
theorem CompatibleAction.map_subParabolic {A B K : Type*} [Group A] [Group B]
    {α : CosetGeometry A K} {φ : B →* MulAut A} {perm : B →* Equiv.Perm K}
    (hcompat : CompatibleAction α φ perm) (b : B) (S : Set K) :
    (α.subParabolic S).map (φ b).toMonoidHom = α.subParabolic (perm b '' S) := by
  ext a
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_subParabolic_iff, Set.mem_image]
  constructor
  · rintro ⟨a₀, ha₀, rfl⟩ _ ⟨k, hkS, rfl⟩
    have hmem : (φ b) a₀ ∈ (α.parabolic k).map (φ b).toMonoidHom :=
      Subgroup.mem_map.mpr ⟨a₀, ha₀ k hkS, rfl⟩
    rwa [hcompat b k] at hmem
  · intro ha
    refine ⟨(φ b)⁻¹ a, fun k hkS ↦ ?_, by simp⟩
    have hmem : a ∈ (α.parabolic k).map (φ b).toMonoidHom :=
      (hcompat b k).symm ▸ ha (perm b k) ⟨k, hkS, rfl⟩
    obtain ⟨a₀, ha₀, ha0_eq⟩ := Subgroup.mem_map.mp hmem
    have heq : (φ b)⁻¹ a = a₀ := by
      rw [← ha0_eq]
      simp
    exact heq ▸ ha₀

/-- The quotient type `K / B` of `B`-orbits under a permutation representation
`perm : B →* Equiv.Perm K`. -/
def PermOrbit {B K : Type*} [Group B] (perm : B →* Equiv.Perm K) : Type _ :=
  let _ : MulAction B K := MulAction.compHom K perm
  MulAction.orbitRel.Quotient B K

/-- Canonical orbit quotient map `K → PermOrbit perm`. -/
def PermOrbit.mk {B K : Type*} [Group B] (perm : B →* Equiv.Perm K) (k : K) :
    PermOrbit perm :=
  let _ : MulAction B K := MulAction.compHom K perm
  Quotient.mk (MulAction.orbitRel B K) k

/-- Orbit representatives are invariant under the `B`-action. -/
@[simp] theorem PermOrbit.mk_perm {B K : Type*} [Group B] (perm : B →* Equiv.Perm K)
    (b : B) (k : K) : PermOrbit.mk perm (perm b k) = PermOrbit.mk perm k := by
  let _ : MulAction B K := MulAction.compHom K perm
  exact Quotient.sound ⟨b, rfl⟩

/-- Two elements have the same orbit class if and only if they lie in the same `B`-orbit. -/
theorem PermOrbit.mk_eq_iff {B K : Type*} [Group B] (perm : B →* Equiv.Perm K) {k₁ k₂ : K} :
    PermOrbit.mk perm k₁ = PermOrbit.mk perm k₂ ↔ ∃ b : B, perm b k₂ = k₁ := by
  let _ : MulAction B K := MulAction.compHom K perm
  exact Quotient.eq

/-- Surjectivity of `PermOrbit.mk perm`. -/
theorem PermOrbit.mk_surjective {B K : Type*} [Group B] (perm : B →* Equiv.Perm K) :
    Function.Surjective (PermOrbit.mk perm) :=
  Quotient.mk_surjective

/-- Finiteness of `PermOrbit perm` when `K` is finite. -/
theorem PermOrbit.finite {B K : Type*} [Group B] (perm : B →* Equiv.Perm K) [Finite K] :
    Finite (PermOrbit perm) :=
  Finite.of_surjective _ (PermOrbit.mk_surjective perm)

/-- The parabolic orbit image `O_ω(M) = B_{I \ M} · rep ω` attached to an orbit `ω`, a choice of
orbit representatives `rep`, and a subset `M ⊆ I`. -/
def orbitImage {B I K : Type*} [Group B] (β : CosetGeometry B I)
    (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (ω : PermOrbit perm) (M : Set I) : Set K :=
  {k : K | ∃ b ∈ β.subParabolic Mᶜ, perm b (rep ω) = k}

/-- Membership characterization in `orbitImage`. -/
theorem mem_orbitImage_iff {B I K : Type*} [Group B] (β : CosetGeometry B I)
    (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (ω : PermOrbit perm) (M : Set I) (k : K) :
    k ∈ orbitImage β perm rep ω M ↔ ∃ b ∈ β.subParabolic Mᶜ, perm b (rep ω) = k :=
  Iff.rfl

/-- Orbit-intersection admissibility `O_ω(M) ∩ O_ω(N) = O_ω(M ∩ N)` for every orbit `ω` and all
subsets `M, N ⊆ I`. -/
def OrbitIntersectionAdmissible {B I K : Type*} [Group B] (β : CosetGeometry B I)
    (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K) : Prop :=
  ∀ (ω : PermOrbit perm) (M N : Set I),
    orbitImage β perm rep ω M ∩ orbitImage β perm rep ω N =
      orbitImage β perm rep ω (M ∩ N)

/-- Unfolding characterization of `OrbitIntersectionAdmissible`. -/
theorem orbitIntersectionAdmissible_iff {B I K : Type*} [Group B] (β : CosetGeometry B I)
    (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K) :
    OrbitIntersectionAdmissible β perm rep ↔
      ∀ (ω : PermOrbit perm) (M N : Set I),
        orbitImage β perm rep ω M ∩ orbitImage β perm rep ω N =
          orbitImage β perm rep ω (M ∩ N) :=
  Iff.rfl

/-- For a finite subset `J ⊆ I`, orbit-intersection admissibility implies that an element `k` of
orbit `ω` belongs to `B_i · rep ω` for all `i ∈ J` if and only if it belongs to `B_J · rep ω`. -/
theorem OrbitIntersectionAdmissible.forall_parabolic_iff_subParabolic {B I K : Type*} [Group B]
    {β : CosetGeometry B I} {perm : B →* Equiv.Perm K} {rep : PermOrbit perm → K}
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    {J : Set I} (hJ : J.Finite) {ω : PermOrbit perm} {k : K}
    (hkω : PermOrbit.mk perm k = ω) :
    (∀ i ∈ J, ∃ b ∈ β.parabolic i, perm b (rep ω) = k) ↔
      ∃ b ∈ β.subParabolic J, perm b (rep ω) = k := by
  classical
  have hfin : ∀ S : Finset I,
      (∀ i ∈ S, ∃ b ∈ β.parabolic i, perm b (rep ω) = k) ↔
        ∃ b ∈ β.subParabolic (S : Set I), perm b (rep ω) = k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.coe_empty,
        subParabolic_empty, Subgroup.mem_top, true_and, true_iff]
      have heq : PermOrbit.mk perm k = PermOrbit.mk perm (rep ω) := hkω.trans (hrep ω).symm
      exact (PermOrbit.mk_eq_iff perm).mp heq
    | @insert i S _ ih =>
      constructor
      · intro h
        have hi : k ∈ orbitImage β perm rep ω {i}ᶜ := by
          rw [mem_orbitImage_iff, compl_compl, subParabolic_singleton]
          exact h i (Finset.mem_insert_self i S)
        have hS : k ∈ orbitImage β perm rep ω (S : Set I)ᶜ := by
          rw [mem_orbitImage_iff, compl_compl]
          exact ih.mp fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
        have hinter : k ∈ orbitImage β perm rep ω ({i}ᶜ ∩ (S : Set I)ᶜ) := by
          rw [← horb ω {i}ᶜ (S : Set I)ᶜ]
          exact ⟨hi, hS⟩
        rw [mem_orbitImage_iff, Set.compl_inter, compl_compl, compl_compl,
          Set.singleton_union, ← Finset.coe_insert] at hinter
        exact hinter
      · rintro ⟨b, hb, rfl⟩ j hj
        exact ⟨b, (β.mem_subParabolic_iff.mp hb) j hj, rfl⟩
  simpa only [Set.Finite.mem_toFinset, Set.Finite.coe_toFinset] using hfin hJ.toFinset

/-- For any flag-transitive coset geometry `β` and base type `i₀ : I`, the left-multiplication
action of `B` on `B ⧸ β.parabolic i₀` satisfies `OrbitIntersectionAdmissible` with respect to the
identity coset. -/
theorem orbitIntersectionAdmissible_quotient {B I : Type*} [Group B] (β : CosetGeometry B I)
    (hft : β.IsFlagTransitive) (i₀ : I) :
    let perm : B →* Equiv.Perm (B ⧸ β.parabolic i₀) :=
      MulAction.toPermHom B (B ⧸ β.parabolic i₀)
    OrbitIntersectionAdmissible β perm
      (fun _ ↦ ((1 : B) : B ⧸ β.parabolic i₀)) := by
  intro perm ω M N
  ext q
  simp only [Set.mem_inter_iff, mem_orbitImage_iff]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hperm_one : ∀ b : B, perm b ((1 : B) : B ⧸ β.parabolic i₀) = (b : B ⧸ β.parabolic i₀) := by
    intro b
    change ((b * 1 : B) : B ⧸ β.parabolic i₀) = _
    rw [mul_one]
  have hmem : ∀ S : Set I,
      (∃ b ∈ β.subParabolic S, perm b ((1 : B) : B ⧸ β.parabolic i₀) =
        (g : B ⧸ β.parabolic i₀)) ↔
        g ∈ (β.subParabolic S : Set B) * β.parabolic i₀ := by
    intro S
    constructor
    · rintro ⟨b, hb, hbg⟩
      rw [hperm_one] at hbg
      have h2 : b⁻¹ * g ∈ β.parabolic i₀ := QuotientGroup.eq.mp hbg
      exact ⟨b, hb, b⁻¹ * g, h2, mul_inv_cancel_left b g⟩
    · rintro ⟨b, hb, h, hh, rfl⟩
      refine ⟨b, hb, ?_⟩
      rw [hperm_one, QuotientGroup.eq]
      simpa using hh
  rw [hmem Mᶜ, hmem Nᶜ, hmem (M ∩ N)ᶜ]
  have hmul := β.isFlagTransitive_mp hft Mᶜ {i₀} Nᶜ
  rw [subParabolic_singleton, ← subParabolic_union, ← Set.compl_inter] at hmul
  exact Set.ext_iff.mp hmul g

variable {A B I K : Type*} [Group A] [Group B] (α : CosetGeometry A K) (β : CosetGeometry B I)

/-- The **twisted coset geometry** `T(α, β)` over `A ⋊_φ B` with type set `I ⊕ PermOrbit perm`. -/
def twist (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (rep : PermOrbit perm → K) (hcompat : CompatibleAction α φ perm) :
    CosetGeometry (SemidirectProduct A B φ) (I ⊕ PermOrbit perm) where
  parabolic
    | Sum.inl i =>
      { carrier := {x : SemidirectProduct A B φ |
          x.left ∈ α.subParabolic
            {k : K | ∃ b ∈ β.parabolic i, ∃ ω : PermOrbit perm, perm b (rep ω) = k}ᶜ ∧
          x.right ∈ β.parabolic i}
        one_mem' := ⟨(α.subParabolic _).one_mem, (β.parabolic i).one_mem⟩
        mul_mem' := fun {x y} hx hy ↦ by
          have hnorm : ∀ b ∈ β.parabolic i,
              (α.subParabolic
                {k : K | ∃ b₀ ∈ β.parabolic i, ∃ ω : PermOrbit perm, perm b₀ (rep ω) = k}ᶜ).map
                (φ b).toMonoidHom ≤
                α.subParabolic
                  {k : K | ∃ b₀ ∈ β.parabolic i, ∃ ω : PermOrbit perm, perm b₀ (rep ω) = k}ᶜ := by
            intro b hb
            rw [hcompat.map_subParabolic b]
            refine α.subParabolic_mono fun k hk ↦ ?_
            refine ⟨(perm b)⁻¹ k, fun ⟨b₀, hb₀, ω, hbk⟩ ↦
              hk ⟨b * b₀, (β.parabolic i).mul_mem hb hb₀, ω, ?_⟩, (perm b).apply_symm_apply k⟩
            rw [perm.map_mul, Equiv.Perm.mul_apply, hbk]
            exact (perm b).apply_symm_apply k
          exact ⟨(α.subParabolic _).mul_mem hx.1 (hnorm x.right hx.2 ⟨y.left, hy.1, rfl⟩),
            (β.parabolic i).mul_mem hx.2 hy.2⟩
        inv_mem' := fun {x} hx ↦ by
          have hnorm : ∀ b ∈ β.parabolic i,
              (α.subParabolic
                {k : K | ∃ b₀ ∈ β.parabolic i, ∃ ω : PermOrbit perm, perm b₀ (rep ω) = k}ᶜ).map
                (φ b).toMonoidHom ≤
                α.subParabolic
                  {k : K | ∃ b₀ ∈ β.parabolic i, ∃ ω : PermOrbit perm, perm b₀ (rep ω) = k}ᶜ := by
            intro b hb
            rw [hcompat.map_subParabolic b]
            refine α.subParabolic_mono fun k hk ↦ ?_
            refine ⟨(perm b)⁻¹ k, fun ⟨b₀, hb₀, ω, hbk⟩ ↦
              hk ⟨b * b₀, (β.parabolic i).mul_mem hb hb₀, ω, ?_⟩, (perm b).apply_symm_apply k⟩
            rw [perm.map_mul, Equiv.Perm.mul_apply, hbk]
            exact (perm b).apply_symm_apply k
          exact ⟨hnorm x.right⁻¹ ((β.parabolic i).inv_mem hx.2)
            ⟨x.left⁻¹, (α.subParabolic _).inv_mem hx.1, rfl⟩,
            (β.parabolic i).inv_mem hx.2⟩ }
    | Sum.inr ω =>
      { carrier := {x : SemidirectProduct A B φ |
          x.left ∈ α.subParabolic {k : K | PermOrbit.mk perm k = ω}}
        one_mem' := (α.subParabolic _).one_mem
        mul_mem' := fun {x y} hx hy ↦ by
          have hnorm : ∀ b : B,
              (α.subParabolic {k : K | PermOrbit.mk perm k = ω}).map (φ b).toMonoidHom ≤
                α.subParabolic {k : K | PermOrbit.mk perm k = ω} := by
            intro b
            rw [hcompat.map_subParabolic b]
            refine α.subParabolic_mono fun k hk ↦ ?_
            refine ⟨(perm b)⁻¹ k, ?_, (perm b).apply_symm_apply k⟩
            have h1 : PermOrbit.mk perm ((perm b)⁻¹ k) = PermOrbit.mk perm k := by
              have h2 := PermOrbit.mk_perm perm b⁻¹ k
              simpa [map_inv] using h2
            exact h1.trans hk
          exact (α.subParabolic _).mul_mem hx (hnorm x.right ⟨y.left, hy, rfl⟩)
        inv_mem' := fun {x} hx ↦ by
          have hnorm : ∀ b : B,
              (α.subParabolic {k : K | PermOrbit.mk perm k = ω}).map (φ b).toMonoidHom ≤
                α.subParabolic {k : K | PermOrbit.mk perm k = ω} := by
            intro b
            rw [hcompat.map_subParabolic b]
            refine α.subParabolic_mono fun k hk ↦ ?_
            refine ⟨(perm b)⁻¹ k, ?_, (perm b).apply_symm_apply k⟩
            have h1 : PermOrbit.mk perm ((perm b)⁻¹ k) = PermOrbit.mk perm k := by
              have h2 := PermOrbit.mk_perm perm b⁻¹ k
              simpa [map_inv] using h2
            exact h1.trans hk
          exact hnorm x.right⁻¹ ⟨x.left⁻¹, (α.subParabolic _).inv_mem hx, rfl⟩ }

/-- Membership characterization for `Sum.inl i` parabolics in `twist α β`. -/
theorem mem_twist_parabolic_inl_iff (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (rep : PermOrbit perm → K) (hcompat : CompatibleAction α φ perm) (i : I)
    (x : SemidirectProduct A B φ) :
    x ∈ (twist α β φ perm rep hcompat).parabolic (Sum.inl i) ↔
      x.left ∈ α.subParabolic
          {k : K | ∃ b ∈ β.parabolic i, ∃ ω : PermOrbit perm, perm b (rep ω) = k}ᶜ ∧
        x.right ∈ β.parabolic i :=
  Iff.rfl

/-- Membership characterization for `Sum.inr ω` parabolics in `twist α β`. -/
@[simp] theorem mem_twist_parabolic_inr_iff (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (rep : PermOrbit perm → K) (hcompat : CompatibleAction α φ perm) (ω : PermOrbit perm)
    (x : SemidirectProduct A B φ) :
    x ∈ (twist α β φ perm rep hcompat).parabolic (Sum.inr ω) ↔
      x.left ∈ α.subParabolic {k : K | PermOrbit.mk perm k = ω} :=
  Iff.rfl

private def twistParabolicCarrier (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (rep : PermOrbit perm → K) (hcompat : CompatibleAction α φ perm)
    (_hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (J : Set I) (U : Set (PermOrbit perm)) : Subgroup (SemidirectProduct A B φ) :=
  semidirectSubgroup φ
    (α.subParabolic
      {k : K | ∃ ω ∉ U, ∃ b ∈ β.subParabolic J, perm b (rep ω) = k}ᶜ)
    (β.subParabolic J)
    (fun b hb ↦ by
      rw [hcompat.map_subParabolic b]
      refine α.subParabolic_mono fun k hk ↦ ?_
      refine ⟨(perm b)⁻¹ k, fun ⟨ω, hω, b₀, hb₀, hbk⟩ ↦ ?_, (perm b).apply_symm_apply k⟩
      exact hk ⟨ω, hω, b * b₀, (β.subParabolic J).mul_mem hb hb₀, by
        rw [perm.map_mul, Equiv.Perm.mul_apply, hbk]
        exact (perm b).apply_symm_apply k⟩)

/-- Parabolic subgroup intersections in the twisted coset geometry `T(α, β)` under
orbit-intersection admissibility. -/
theorem twist_subParabolic [Finite I]
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (rep : PermOrbit perm → K) (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (J : Set I) (U : Set (PermOrbit perm)) (x : SemidirectProduct A B φ) :
    x ∈ (twist α β φ perm rep hcompat).subParabolic (Sum.inl '' J ∪ Sum.inr '' U) ↔
      x.left ∈ α.subParabolic {k : K | ∃ ω ∉ U, ∃ b ∈ β.subParabolic J, perm b (rep ω) = k}ᶜ ∧
        x.right ∈ β.subParabolic J := by
  have hfinJ : J.Finite := Set.toFinite J
  rw [mem_subParabolic_iff]
  constructor
  · intro hx
    refine ⟨(α.mem_subParabolic_iff).mpr fun k hk ↦ ?_,
      (β.mem_subParabolic_iff).mpr fun i hiJ ↦
        ((mem_twist_parabolic_inl_iff α β φ perm rep hcompat i x).mp
          (hx (Sum.inl i) (Or.inl ⟨i, hiJ, rfl⟩))).2⟩
    set ω : PermOrbit perm := PermOrbit.mk perm k
    by_cases hωU : ω ∈ U
    · exact (α.mem_subParabolic_iff.mp
        ((mem_twist_parabolic_inr_iff α β φ perm rep hcompat ω x).mp
          (hx (Sum.inr ω) (Or.inr ⟨ω, hωU, rfl⟩)))) k rfl
    · have hk_not : ¬ (∃ b ∈ β.subParabolic J, perm b (rep ω) = k) :=
        fun ⟨b, hbJ, hbk⟩ ↦ hk ⟨ω, hωU, b, hbJ, hbk⟩
      have hk_not_all : ¬ (∀ i ∈ J, ∃ b ∈ β.parabolic i, perm b (rep ω) = k) := by
        rwa [horb.forall_parabolic_iff_subParabolic hrep hfinJ rfl]
      push Not at hk_not_all
      obtain ⟨i, hiJ, hki⟩ := hk_not_all
      have hk_compl : k ∈ {m : K | ∃ b ∈ β.parabolic i, ∃ ω' : PermOrbit perm,
          perm b (rep ω') = m}ᶜ := by
        rintro ⟨b, hbi, ω', rfl⟩
        have hω' : ω' = ω := by
          have h1 : PermOrbit.mk perm (perm b (rep ω')) = ω' := by
            rw [PermOrbit.mk_perm, hrep ω']
          exact h1.symm
        exact hki b hbi (hω' ▸ rfl)
      exact (α.mem_subParabolic_iff.mp
        ((mem_twist_parabolic_inl_iff α β φ perm rep hcompat i x).mp
          (hx (Sum.inl i) (Or.inl ⟨i, hiJ, rfl⟩))).1) k hk_compl
  · rintro ⟨hxL, hxR⟩ (i | ω) hmem
    · rcases hmem with ⟨i', hi', hEq⟩ | ⟨_, _, hEq⟩
      · obtain rfl := Sum.inl.inj hEq
        rw [mem_twist_parabolic_inl_iff]
        refine ⟨(α.mem_subParabolic_iff).mpr fun k hk ↦
            (α.mem_subParabolic_iff.mp hxL) k fun ⟨ω, _, b, hbJ, hbk⟩ ↦
              hk ⟨b, (β.mem_subParabolic_iff.mp hbJ) i' hi', ω, hbk⟩,
          (β.mem_subParabolic_iff.mp hxR) i' hi'⟩
      · exact absurd hEq Sum.inr_ne_inl
    · rcases hmem with ⟨_, _, hEq⟩ | ⟨ω', hω', hEq⟩
      · exact absurd hEq Sum.inl_ne_inr
      · obtain rfl := Sum.inr.inj hEq
        rw [mem_twist_parabolic_inr_iff]
        refine (α.mem_subParabolic_iff).mpr fun k hk ↦
          (α.mem_subParabolic_iff.mp hxL) k fun ⟨ω'', hω'', b, _, hbk⟩ ↦ ?_
        have h1 : PermOrbit.mk perm (perm b (rep ω'')) = ω'' := by
          rw [PermOrbit.mk_perm, hrep ω'']
        have h2 : PermOrbit.mk perm (perm b (rep ω'')) = ω' := by
          rw [hbk]
          exact hk
        exact hω'' ((h1.symm.trans h2).symm ▸ hω')

/-- The twisted coset geometry `T(α, β)` is flag-transitive whenever `α` and `β` are
flag-transitive and orbit-intersection admissibility holds. -/
theorem isFlagTransitive_twist [Finite I] [Finite K]
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (rep : PermOrbit perm → K) (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hftα : α.IsFlagTransitive) (hftβ : β.IsFlagTransitive) :
    (twist α β φ perm rep hcompat).IsFlagTransitive := by
  classical
  have : Finite (PermOrbit perm) := PermOrbit.finite perm
  rw [isFlagTransitive_iff_mul_inter]
  intro H₁ H₂ H₃
  set J₁ : Set I := Sum.inl ⁻¹' H₁
  set U₁ : Set (PermOrbit perm) := Sum.inr ⁻¹' H₁
  set J₂ : Set I := Sum.inl ⁻¹' H₂
  set U₂ : Set (PermOrbit perm) := Sum.inr ⁻¹' H₂
  set J₃ : Set I := Sum.inl ⁻¹' H₃
  set U₃ : Set (PermOrbit perm) := Sum.inr ⁻¹' H₃
  have hH_decomp : ∀ H : Set (I ⊕ PermOrbit perm),
      Sum.inl '' (Sum.inl ⁻¹' H) ∪ Sum.inr '' (Sum.inr ⁻¹' H) = H := by
    intro H
    ext (i | ω) <;> simp
  have hS : ∀ (J : Set I) (U : Set (PermOrbit perm)),
      (twist α β φ perm rep hcompat).subParabolic (Sum.inl '' J ∪ Sum.inr '' U) =
        twistParabolicCarrier α β φ perm rep hcompat hrep J U := by
    intro J U
    ext x
    rw [twist_subParabolic α β φ perm rep hcompat hrep horb J U x]
    rfl
  set P₁ := twistParabolicCarrier α β φ perm rep hcompat hrep J₁ U₁
  set P₂ := twistParabolicCarrier α β φ perm rep hcompat hrep J₂ U₂
  set P₃ := twistParabolicCarrier α β φ perm rep hcompat hrep J₃ U₃
  have hP1 : (twist α β φ perm rep hcompat).subParabolic H₁ = P₁ := by
    rw [← hH_decomp H₁, hS]
  have hP2 : (twist α β φ perm rep hcompat).subParabolic H₂ = P₂ := by
    rw [← hH_decomp H₂, hS]
  have hP3 : (twist α β φ perm rep hcompat).subParabolic H₃ = P₃ := by
    rw [← hH_decomp H₃, hS]
  have hP13 : P₁ ⊓ P₃ =
      twistParabolicCarrier α β φ perm rep hcompat hrep (J₁ ∪ J₃) (U₁ ∪ U₃) := by
    rw [← hP1, ← hP3, ← subParabolic_union]
    have heq : H₁ ∪ H₃ = Sum.inl '' (J₁ ∪ J₃) ∪ Sum.inr '' (U₁ ∪ U₃) := by
      ext (i | ω) <;> simp [J₁, J₃, U₁, U₃]
    rw [heq, hS]
  have hβ_eq : ((β.subParabolic J₁ : Set B) * β.subParabolic J₂) ∩
      ((β.subParabolic J₃ : Set B) * β.subParabolic J₂) =
      (β.subParabolic (J₁ ∪ J₃) : Set B) * β.subParabolic J₂ := by
    have h1 := (β.isFlagTransitive_iff_mul_inter).mp hftβ J₁ J₂ J₃
    rwa [subParabolic_union]
  set S₁ : Set K := {k : K | ∃ ω ∉ U₁, ∃ b ∈ β.subParabolic J₁, perm b (rep ω) = k}ᶜ
  set S₂ : Set K := {k : K | ∃ ω ∉ U₂, ∃ b ∈ β.subParabolic J₂, perm b (rep ω) = k}ᶜ
  set S₃ : Set K := {k : K | ∃ ω ∉ U₃, ∃ b ∈ β.subParabolic J₃, perm b (rep ω) = k}ᶜ
  set S₁₃ : Set K :=
    {k : K | ∃ ω ∉ U₁ ∪ U₃, ∃ b ∈ β.subParabolic (J₁ ∪ J₃), perm b (rep ω) = k}ᶜ
  have hS13_eq : S₁₃ = S₁ ∪ S₃ := by
    ext k
    simp only [S₁₃, S₁, S₃, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
    rw [← not_and_or]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨ω, hω, b, hb, hbk⟩
      have hω' : ω ∉ U₁ ∧ ω ∉ U₃ := by
        simpa [Set.mem_union, not_or] using hω
      exact ⟨⟨ω, hω'.1, b, β.subParabolic_mono Set.subset_union_left hb, hbk⟩,
        ⟨ω, hω'.2, b, β.subParabolic_mono Set.subset_union_right hb, hbk⟩⟩
    · rintro ⟨⟨ω₁, hω₁, b₁, hb₁, rfl⟩, ⟨ω₃, hω₃, b₃, hb₃, h13⟩⟩
      have hω13 : ω₁ = ω₃ := by
        have ha : PermOrbit.mk perm (perm b₁ (rep ω₁)) = ω₁ := by
          rw [PermOrbit.mk_perm, hrep ω₁]
        have hb : PermOrbit.mk perm (perm b₁ (rep ω₁)) = ω₃ := by
          rw [← h13, PermOrbit.mk_perm, hrep ω₃]
        exact ha.symm.trans hb
      subst hω13
      have hmem1 : perm b₁ (rep ω₁) ∈ orbitImage β perm rep ω₁ J₁ᶜ := by
        rw [mem_orbitImage_iff, compl_compl]
        exact ⟨b₁, hb₁, rfl⟩
      have hmem3 : perm b₁ (rep ω₁) ∈ orbitImage β perm rep ω₁ J₃ᶜ := by
        rw [mem_orbitImage_iff, compl_compl]
        exact ⟨b₃, hb₃, h13⟩
      have hmem13 : perm b₁ (rep ω₁) ∈ orbitImage β perm rep ω₁ (J₁ᶜ ∩ J₃ᶜ) := by
        rw [← horb ω₁ J₁ᶜ J₃ᶜ]
        exact ⟨hmem1, hmem3⟩
      rw [mem_orbitImage_iff, Set.compl_inter, compl_compl, compl_compl] at hmem13
      obtain ⟨b, hb, hbk⟩ := hmem13
      exact ⟨ω₁, fun h ↦ h.elim hω₁ hω₃, b, hb, hbk⟩
  have hnorm_inv : ∀ (J : Set I) (U : Set (PermOrbit perm)) (b : B), b ∈ β.subParabolic J →
      (α.subParabolic {k : K | ∃ ω ∉ U, ∃ x ∈ β.subParabolic J, perm x (rep ω) = k}ᶜ).map
          (φ b).toMonoidHom =
        α.subParabolic {k : K | ∃ ω ∉ U, ∃ x ∈ β.subParabolic J, perm x (rep ω) = k}ᶜ := by
    intro J U b hb
    rw [hcompat.map_subParabolic b]
    congr 1
    ext k
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k₀, hk₀, rfl⟩ ⟨ω, hω, x, hx, hkx⟩
      exact hk₀ ⟨ω, hω, b⁻¹ * x, (β.subParabolic J).mul_mem
        ((β.subParabolic J).inv_mem hb) hx, by
          have h2 : perm b (perm (b⁻¹ * x) (rep ω)) = perm b k₀ := by
            rw [← Equiv.Perm.mul_apply, ← perm.map_mul, mul_inv_cancel_left]
            exact hkx
          exact (perm b).injective h2⟩
    · intro hk
      refine ⟨(perm b)⁻¹ k, fun ⟨ω, hω, x, hx, hkx⟩ ↦ hk ⟨ω, hω, b * x,
        (β.subParabolic J).mul_mem hb hx, by
          rw [perm.map_mul, Equiv.Perm.mul_apply, hkx]
          exact (perm b).apply_symm_apply k⟩,
        (perm b).apply_symm_apply k⟩
  rw [hP1, hP2, hP3, hP13]
  refine Set.Subset.antisymm ?_ ?_
  · intro x ⟨hx12, hx32⟩
    obtain ⟨u₁, hu₁, v₁, hv₁, hx₁⟩ := hx12
    obtain ⟨u₃, hu₃, v₃, hv₃, hx₃⟩ := hx32
    have hR1 : x.right ∈ (β.subParabolic J₁ : Set B) * β.subParabolic J₂ :=
      ⟨u₁.right, hu₁.2, v₁.right, hv₁.2, by rw [← hx₁]; rfl⟩
    have hR3 : x.right ∈ (β.subParabolic J₃ : Set B) * β.subParabolic J₂ :=
      ⟨u₃.right, hu₃.2, v₃.right, hv₃.2, by rw [← hx₃]; rfl⟩
    have hR13 : x.right ∈ (β.subParabolic (J₁ ∪ J₃) : Set B) * β.subParabolic J₂ :=
      hβ_eq ▸ ⟨hR1, hR3⟩
    obtain ⟨b₁₃, hb₁₃, b₂, hb₂, hbEq⟩ := hR13
    have hb1_mem2 : b₁₃⁻¹ * u₁.right ∈ β.subParabolic J₂ := by
      have hEq2 : b₁₃⁻¹ * u₁.right = b₂ * v₁.right⁻¹ := by
        have h1 : b₁₃ * b₂ = u₁.right * v₁.right := hbEq.trans (by rw [← hx₁]; rfl)
        calc b₁₃⁻¹ * u₁.right
            = b₁₃⁻¹ * (u₁.right * v₁.right) * v₁.right⁻¹ := by simp [mul_assoc]
          _ = b₁₃⁻¹ * (b₁₃ * b₂) * v₁.right⁻¹ := by rw [← h1]
          _ = b₂ * v₁.right⁻¹ := by simp
      rw [hEq2]
      exact (β.subParabolic J₂).mul_mem hb₂ ((β.subParabolic J₂).inv_mem hv₁.2)
    have hb3_mem2 : b₁₃⁻¹ * u₃.right ∈ β.subParabolic J₂ := by
      have hEq2 : b₁₃⁻¹ * u₃.right = b₂ * v₃.right⁻¹ := by
        have h1 : b₁₃ * b₂ = u₃.right * v₃.right := hbEq.trans (by rw [← hx₃]; rfl)
        calc b₁₃⁻¹ * u₃.right
            = b₁₃⁻¹ * (u₃.right * v₃.right) * v₃.right⁻¹ := by simp [mul_assoc]
          _ = b₁₃⁻¹ * (b₁₃ * b₂) * v₃.right⁻¹ := by rw [← h1]
          _ = b₂ * v₃.right⁻¹ := by simp
      rw [hEq2]
      exact (β.subParabolic J₂).mul_mem hb₂ ((β.subParabolic J₂).inv_mem hv₃.2)
    let y : A := (φ b₁₃)⁻¹ x.left
    have hy1 : y ∈ (α.subParabolic S₁ : Set A) * α.subParabolic S₂ := by
      have hL1 : x.left = u₁.left * φ u₁.right v₁.left := by rw [← hx₁]; rfl
      have hy_eq : y = (φ b₁₃)⁻¹ u₁.left * φ (b₁₃⁻¹ * u₁.right) v₁.left := by
        simp [y, hL1, map_mul, map_inv]
      refine ⟨(φ b₁₃)⁻¹ u₁.left, ?_, φ (b₁₃⁻¹ * u₁.right) v₁.left, ?_, hy_eq.symm⟩
      · have hinv := hnorm_inv J₁ U₁ b₁₃⁻¹
          ((β.subParabolic J₁).inv_mem (β.subParabolic_mono Set.subset_union_left hb₁₃))
        rw [← hinv]
        exact Subgroup.mem_map.mpr ⟨u₁.left, hu₁.1, by simp [map_inv]⟩
      · rw [← hnorm_inv J₂ U₂ (b₁₃⁻¹ * u₁.right) hb1_mem2]
        exact Subgroup.mem_map.mpr ⟨v₁.left, hv₁.1, rfl⟩
    have hy3 : y ∈ (α.subParabolic S₃ : Set A) * α.subParabolic S₂ := by
      have hL3 : x.left = u₃.left * φ u₃.right v₃.left := by rw [← hx₃]; rfl
      have hy_eq : y = (φ b₁₃)⁻¹ u₃.left * φ (b₁₃⁻¹ * u₃.right) v₃.left := by
        simp [y, hL3, map_mul, map_inv]
      refine ⟨(φ b₁₃)⁻¹ u₃.left, ?_, φ (b₁₃⁻¹ * u₃.right) v₃.left, ?_, hy_eq.symm⟩
      · have hinv := hnorm_inv J₃ U₃ b₁₃⁻¹
          ((β.subParabolic J₃).inv_mem (β.subParabolic_mono Set.subset_union_right hb₁₃))
        rw [← hinv]
        exact Subgroup.mem_map.mpr ⟨u₃.left, hu₃.1, by simp [map_inv]⟩
      · rw [← hnorm_inv J₂ U₂ (b₁₃⁻¹ * u₃.right) hb3_mem2]
        exact Subgroup.mem_map.mpr ⟨v₃.left, hv₃.1, rfl⟩
    have hα_eq : ((α.subParabolic S₁ : Set A) * α.subParabolic S₂) ∩
        ((α.subParabolic S₃ : Set A) * α.subParabolic S₂) =
        (α.subParabolic (S₁ ∪ S₃) : Set A) * α.subParabolic S₂ := by
      have h1 := (α.isFlagTransitive_iff_mul_inter).mp hftα S₁ S₂ S₃
      rwa [subParabolic_union]
    have hy13 : y ∈ (α.subParabolic S₁₃ : Set A) * α.subParabolic S₂ := by
      rw [hS13_eq, ← hα_eq]
      exact ⟨hy1, hy3⟩
    obtain ⟨a₁₃, ha₁₃, a₂, ha₂, haEq⟩ := hy13
    have ha₁₃' : φ b₁₃ a₁₃ ∈ α.subParabolic S₁₃ := by
      rw [← hnorm_inv (J₁ ∪ J₃) (U₁ ∪ U₃) b₁₃ hb₁₃]
      exact Subgroup.mem_map.mpr ⟨a₁₃, ha₁₃, rfl⟩
    refine ⟨⟨φ b₁₃ a₁₃, b₁₃⟩, ⟨ha₁₃', hb₁₃⟩, ⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, ?_⟩
    ext
    · change φ b₁₃ a₁₃ * φ b₁₃ a₂ = x.left
      have haEq' : a₁₃ * a₂ = y := haEq
      rw [← map_mul, haEq']
      simp [y]
    · exact hbEq
  · intro x hx13
    obtain ⟨u, hu, v, hv, rfl⟩ := hx13
    have hS1_sub : S₁ ⊆ S₁₃ := by rw [hS13_eq]; exact Set.subset_union_left
    have hS3_sub : S₃ ⊆ S₁₃ := by rw [hS13_eq]; exact Set.subset_union_right
    exact ⟨⟨u, ⟨α.subParabolic_mono hS1_sub hu.1, β.subParabolic_mono Set.subset_union_left hu.2⟩,
        v, hv, rfl⟩,
      ⟨u, ⟨α.subParabolic_mono hS3_sub hu.1, β.subParabolic_mono Set.subset_union_right hu.2⟩,
        v, hv, rfl⟩⟩

end GeneralTwisting

section TwistedCGroup

variable {A B I K : Type*} [Group A] [Group B]

/-- Under a compatible action on `Cα.toCosetGeometry` (over a finite type set `K`), `φ b` maps
the distinguished generator `Cα.gen k` to `Cα.gen (perm b k)`. -/
theorem compatibleAction_map_gen [Finite K] {Cα : CGroup A K}
    {φ : B →* MulAut A} {perm : B →* Equiv.Perm K}
    (hcompat : CompatibleAction Cα.toCosetGeometry φ perm) (b : B) (k : K) :
    φ b (Cα.gen k) = Cα.gen (perm b k) := by
  have hmap := hcompat.map_subParabolic b {k}ᶜ
  have himg : perm b '' ({k}ᶜ : Set K) = {perm b k}ᶜ := by
    ext m
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hxk, rfl⟩ heq
      exact hxk ((perm b).injective heq)
    · intro hm
      refine ⟨(perm b)⁻¹ m, fun heq ↦ hm ?_, (perm b).apply_symm_apply m⟩
      rw [← heq]
      exact ((perm b).apply_symm_apply m).symm
  rw [himg, Cα.subParabolic_toCosetGeometry, Cα.subParabolic_toCosetGeometry,
    compl_compl, compl_compl] at hmap
  have hmem : φ b (Cα.gen k) ∈ Cα.parabolic {perm b k} := by
    rw [← hmap]
    exact Subgroup.mem_map.mpr ⟨Cα.gen k, Cα.gen_mem_parabolic (Set.mem_singleton k), rfl⟩
  have hne : φ b (Cα.gen k) ≠ 1 := fun h1 ↦ Cα.gen_ne_one k ((φ b).injective (by simpa using h1))
  exact ((Cα.mem_parabolic_singleton_iff (perm b k) _).mp hmem).resolve_left hne

private lemma twistCGroup_closure [Finite I] [Finite K] (Cα : CGroup A K) (Cβ : CGroup B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction Cα.toCosetGeometry φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible Cβ.toCosetGeometry perm rep)
    (M : Set (I ⊕ PermOrbit perm)) :
    Subgroup.closure
        ((fun
          | Sum.inl i => SemidirectProduct.inr (φ := φ) (Cβ.gen i)
          | Sum.inr ω => SemidirectProduct.inl (φ := φ) (Cα.gen (rep ω))) '' M) =
      (twist Cα.toCosetGeometry Cβ.toCosetGeometry φ perm rep hcompat).subParabolic Mᶜ := by
  let g : I ⊕ PermOrbit perm → SemidirectProduct A B φ
    | Sum.inl i => SemidirectProduct.inr (Cβ.gen i)
    | Sum.inr ω => SemidirectProduct.inl (Cα.gen (rep ω))
  let J : Set I := Sum.inl ⁻¹' Mᶜ
  let U : Set (PermOrbit perm) := Sum.inr ⁻¹' Mᶜ
  have hMc : Mᶜ = Sum.inl '' J ∪ Sum.inr '' U := by
    ext (i | ω) <;> simp [J, U]
  let S : Set K :=
    {k : K | ∃ ω ∉ U, ∃ b ∈ Cβ.toCosetGeometry.subParabolic J, perm b (rep ω) = k}
  have hsub : ∀ x : SemidirectProduct A B φ,
      x ∈ (twist Cα.toCosetGeometry Cβ.toCosetGeometry φ perm rep hcompat).subParabolic Mᶜ ↔
        x.left ∈ Cα.parabolic S ∧ x.right ∈ Cβ.parabolic Jᶜ := by
    intro x
    rw [hMc, twist_subParabolic _ _ φ perm rep hcompat hrep horb J U x,
      Cα.subParabolic_toCosetGeometry, compl_compl]
    have hR : x.right ∈ Cβ.toCosetGeometry.subParabolic J ↔ x.right ∈ Cβ.parabolic Jᶜ := by
      rw [Cβ.subParabolic_toCosetGeometry]
    exact and_congr Iff.rfl hR
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨z, hzM, rfl⟩
    rw [SetLike.mem_coe, hsub]
    rcases z with i | ω
    · refine ⟨(Cα.parabolic S).one_mem, ?_⟩
      have hi : i ∈ Jᶜ := by
        change Sum.inl i ∉ Mᶜ
        simpa using hzM
      exact Cβ.gen_mem_parabolic hi
    · have hω : ω ∉ U := by
        change Sum.inr ω ∉ Mᶜ
        simpa using hzM
      refine ⟨Cα.gen_mem_parabolic ⟨ω, hω, 1,
        (Cβ.toCosetGeometry.subParabolic J).one_mem, by simp⟩, (Cβ.parabolic Jᶜ).one_mem⟩
  · intro x hx
    rw [hsub] at hx
    have hinr : ∀ b ∈ Cβ.parabolic Jᶜ,
        SemidirectProduct.inr (φ := φ) b ∈ Subgroup.closure (g '' M) := by
      intro b hb
      rw [Cβ.parabolic_def] at hb
      induction hb using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have hiM : Sum.inl i ∈ M := by
          have : Sum.inl i ∉ Mᶜ := hi
          simpa using this
        exact Subgroup.subset_closure ⟨Sum.inl i, hiM, rfl⟩
      | one =>
        simp
      | mul y₁ y₂ _ _ ih₁ ih₂ =>
        simpa [map_mul] using (Subgroup.closure (g '' M)).mul_mem ih₁ ih₂
      | inv y _ ih =>
        simpa [map_inv] using (Subgroup.closure (g '' M)).inv_mem ih
    have hinl : ∀ a ∈ Cα.parabolic S,
        SemidirectProduct.inl (φ := φ) a ∈ Subgroup.closure (g '' M) := by
      intro a ha
      rw [Cα.parabolic_def] at ha
      induction ha using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨k, ⟨ω, hω, b, hb, rfl⟩, rfl⟩ := hy
        have hconj : SemidirectProduct.inl (φ := φ) (Cα.gen (perm b (rep ω))) =
            SemidirectProduct.inr b * SemidirectProduct.inl (Cα.gen (rep ω)) *
              (SemidirectProduct.inr b)⁻¹ := by
          ext
          · simp [compatibleAction_map_gen hcompat b (rep ω)]
          · simp
        rw [hconj]
        have hb' : b ∈ Cβ.parabolic Jᶜ := by rwa [← Cβ.subParabolic_toCosetGeometry]
        have hωM : Sum.inr ω ∈ M := by
          have : Sum.inr ω ∉ Mᶜ := hω
          simpa using this
        exact (Subgroup.closure (g '' M)).mul_mem
          ((Subgroup.closure (g '' M)).mul_mem (hinr b hb')
            (Subgroup.subset_closure ⟨Sum.inr ω, hωM, rfl⟩))
          ((Subgroup.closure (g '' M)).inv_mem (hinr b hb'))
      | one =>
        simp
      | mul y₁ y₂ _ _ ih₁ ih₂ =>
        simpa [map_mul] using (Subgroup.closure (g '' M)).mul_mem ih₁ ih₂
      | inv y _ ih =>
        simpa [map_inv] using (Subgroup.closure (g '' M)).inv_mem ih
    have hx_eq : x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right := by
      ext <;> simp
    rw [hx_eq]
    exact (Subgroup.closure (g '' M)).mul_mem (hinl x.left hx.1) (hinr x.right hx.2)

/-- The canonical **twisted C-group** on `SemidirectProduct A B φ` over `I ⊕ PermOrbit perm`
attached to two C-groups `Cα` and `Cβ` under an orbit-intersection admissible compatible action,
with distinguished involutions `Sum.inl i ↦ (1, Cβ.gen i)` and
`Sum.inr ω ↦ (Cα.gen (rep ω), 1)`. -/
def twistCGroup [Finite I] [Finite K] (Cα : CGroup A K) (Cβ : CGroup B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction Cα.toCosetGeometry φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible Cβ.toCosetGeometry perm rep) :
    CGroup (SemidirectProduct A B φ) (I ⊕ PermOrbit perm) where
  gen
    | Sum.inl i => SemidirectProduct.inr (Cβ.gen i)
    | Sum.inr ω => SemidirectProduct.inl (Cα.gen (rep ω))
  gen_sq
    | Sum.inl i => by ext <;> simp [Cβ.gen_sq i]
    | Sum.inr ω => by ext <;> simp [Cα.gen_sq (rep ω)]
  gen_ne_one
    | Sum.inl i, h => Cβ.gen_ne_one i (congrArg SemidirectProduct.right h)
    | Sum.inr ω, h => Cα.gen_ne_one (rep ω) (congrArg SemidirectProduct.left h)
  closure_gen := by
    rw [← Set.image_univ, twistCGroup_closure Cα Cβ φ perm rep hcompat hrep horb Set.univ,
      Set.compl_univ, subParabolic_empty]
  parabolic_inf M₁ M₂ := by
    rw [twistCGroup_closure Cα Cβ φ perm rep hcompat hrep horb M₁,
      twistCGroup_closure Cα Cβ φ perm rep hcompat hrep horb M₂,
      twistCGroup_closure Cα Cβ φ perm rep hcompat hrep horb (M₁ ∩ M₂),
      ← subParabolic_union, Set.compl_inter]

/-- Evaluation of `twistCGroup` on `Sum.inl i`. -/
@[simp] theorem twistCGroup_gen_inl [Finite I] [Finite K] (Cα : CGroup A K) (Cβ : CGroup B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction Cα.toCosetGeometry φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible Cβ.toCosetGeometry perm rep) (i : I) :
    (twistCGroup Cα Cβ φ perm rep hcompat hrep horb).gen (Sum.inl i) =
      SemidirectProduct.inr (Cβ.gen i) := by
  rfl

/-- Evaluation of `twistCGroup` on `Sum.inr ω`. -/
@[simp] theorem twistCGroup_gen_inr [Finite I] [Finite K] (Cα : CGroup A K) (Cβ : CGroup B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction Cα.toCosetGeometry φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible Cβ.toCosetGeometry perm rep) (ω : PermOrbit perm) :
    (twistCGroup Cα Cβ φ perm rep hcompat hrep horb).gen (Sum.inr ω) =
      SemidirectProduct.inl (Cα.gen (rep ω)) := by
  rfl

/-- The coset geometry of `twistCGroup Cα Cβ ...` is identically
`twist Cα.toCosetGeometry Cβ.toCosetGeometry ...`. -/
theorem twistCGroup_toCosetGeometry [Finite I] [Finite K] (Cα : CGroup A K) (Cβ : CGroup B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction Cα.toCosetGeometry φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible Cβ.toCosetGeometry perm rep) :
    (twistCGroup Cα Cβ φ perm rep hcompat hrep horb).toCosetGeometry =
      twist Cα.toCosetGeometry Cβ.toCosetGeometry φ perm rep hcompat := by
  change CosetGeometry.mk
      (twistCGroup Cα Cβ φ perm rep hcompat hrep horb).toCosetGeometry.parabolic =
    CosetGeometry.mk (twist Cα.toCosetGeometry Cβ.toCosetGeometry φ perm rep hcompat).parabolic
  congr 1
  funext z
  rw [CGroup.toCosetGeometry_parabolic, CGroup.parabolic_def]
  exact (twistCGroup_closure Cα Cβ φ perm rep hcompat hrep horb {z}ᶜ).trans (by
    rw [compl_compl, subParabolic_singleton])

/-- `twistCGroup Cα Cβ ...` satisfies Tits's flag-transitivity condition whenever `Cα` and `Cβ`
do. -/
theorem twistCGroup_satisfiesFT [Finite I] [Finite K] (Cα : CGroup A K) (Cβ : CGroup B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction Cα.toCosetGeometry φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible Cβ.toCosetGeometry perm rep)
    (hftα : Cα.SatisfiesFT) (hftβ : Cβ.SatisfiesFT) :
    (twistCGroup Cα Cβ φ perm rep hcompat hrep horb).SatisfiesFT := by
  have : Finite (PermOrbit perm) := PermOrbit.finite perm
  rw [← CGroup.isFlagTransitive_toCosetGeometry_iff, twistCGroup_toCosetGeometry]
  exact isFlagTransitive_twist _ _ φ perm rep hcompat hrep horb
    (Cα.isFlagTransitive_toCosetGeometry_iff.mpr hftα)
    (Cβ.isFlagTransitive_toCosetGeometry_iff.mpr hftβ)

/-- For faithful regular hypertopes `α` and `β` of finite rank, the twisted coset geometry
`twist α β` is a faithful regular hypertope. -/
theorem isRegularHypertope_and_isFaithful_twist [Finite I] [Finite K]
    (α : CosetGeometry A K) (β : CosetGeometry B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hα : α.IsRegularHypertope) (hβ : β.IsRegularHypertope)
    (hfaithα : α.IsFaithful) (hfaithβ : β.IsFaithful) :
    (twist α β φ perm rep hcompat).IsRegularHypertope ∧
      (twist α β φ perm rep hcompat).IsFaithful := by
  have : Finite (PermOrbit perm) := PermOrbit.finite perm
  let Cα := α.toCGroup hα hfaithα
  let Cβ := β.toCGroup hβ hfaithβ
  have hCα : Cα.toCosetGeometry = α := α.toCGroup_toCosetGeometry_eq hα hfaithα
  have hCβ : Cβ.toCosetGeometry = β := β.toCGroup_toCosetGeometry_eq hβ hfaithβ
  have hcompat' : CompatibleAction Cα.toCosetGeometry φ perm := hCα.symm ▸ hcompat
  have horb' : OrbitIntersectionAdmissible Cβ.toCosetGeometry perm rep := hCβ.symm ▸ horb
  have hCT_ft : (twistCGroup Cα Cβ φ perm rep hcompat' hrep horb').SatisfiesFT :=
    twistCGroup_satisfiesFT Cα Cβ φ perm rep hcompat' hrep horb'
      (α.toCGroup_satisfiesFT hα hfaithα) (β.toCGroup_satisfiesFT hβ hfaithβ)
  have hCT_eq : (twistCGroup Cα Cβ φ perm rep hcompat' hrep horb').toCosetGeometry =
      twist α β φ perm rep hcompat := by
    rw [twistCGroup_toCosetGeometry]
    change CosetGeometry.mk
        (twist Cα.toCosetGeometry Cβ.toCosetGeometry φ perm rep hcompat').parabolic =
      CosetGeometry.mk (twist α β φ perm rep hcompat).parabolic
    congr 1
    funext z
    rcases z with i | ω
    · ext x
      simp only [mem_twist_parabolic_inl_iff]
      rw [hCα, hCβ]
    · ext x
      simp only [mem_twist_parabolic_inr_iff]
      rw [hCα]
  rw [← hCT_eq]
  exact ⟨(twistCGroup Cα Cβ φ perm rep hcompat' hrep horb').isRegularHypertope_iff.mpr hCT_ft,
    (twistCGroup Cα Cβ φ perm rep hcompat' hrep horb').isFaithful_toCosetGeometry⟩

end TwistedCGroup

section QuotientAndNormalClosure

variable {A B I K : Type*} [Group A] [Group B]

/-- If a subgroup `M ≤ A` is closed under a group automorphism action `φ : B →* MulAut A`,
then its normal closure `Subgroup.normalClosure (M : Set A)` is also closed under `φ`. -/
theorem normalClosure_invariant (φ : B →* MulAut A) (M : Subgroup A)
    (hM : ∀ b : B, M.map (φ b).toMonoidHom = M) (b : B) :
    (Subgroup.normalClosure (M : Set A)).map (φ b).toMonoidHom =
      Subgroup.normalClosure (M : Set A) := by
  have hle : ∀ g : B,
      (Subgroup.normalClosure (M : Set A)).map (φ g).toMonoidHom ≤
        Subgroup.normalClosure (M : Set A) := by
    intro g
    rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.normalClosure_le_normal fun a ha ↦ ?_
    change φ g a ∈ Subgroup.normalClosure (M : Set A)
    have hga : φ g a ∈ M := by
      rw [← hM g]
      exact Subgroup.mem_map.mpr ⟨a, ha, rfl⟩
    exact Subgroup.subset_normalClosure hga
  refine le_antisymm (hle b) ?_
  intro a ha
  refine Subgroup.mem_map.mpr ⟨(φ b)⁻¹ a, ?_, by simp⟩
  have hinv : (φ b⁻¹) a ∈ Subgroup.normalClosure (M : Set A) :=
    hle b⁻¹ (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)
  simpa [map_inv] using hinv

/-- The quotient coset geometry `α / N = (A / N, (A_k N / N)_{k ∈ K})` attached to a normal
subgroup `N ⊴ A`. -/
@[expose] def quotientBy (α : CosetGeometry A K) (N : Subgroup A) [N.Normal] :
    CosetGeometry (A ⧸ N) K where
  parabolic k := (α.parabolic k).map (QuotientGroup.mk' N)

/-- Maximal parabolic subgroups of `α.quotientBy N`. -/
@[simp] theorem quotientBy_parabolic (α : CosetGeometry A K) (N : Subgroup A) [N.Normal] (k : K) :
    (α.quotientBy N).parabolic k = (α.parabolic k).map (QuotientGroup.mk' N) := rfl

/-- The induced action `B →* MulAut (A ⧸ N)` on a quotient by a `φ`-invariant normal subgroup. -/
@[expose] def quotientActionHom (φ : B →* MulAut A) (N : Subgroup A) [N.Normal]
    (hN : ∀ b : B, N.map (φ b).toMonoidHom = N) :
    B →* MulAut (A ⧸ N) where
  toFun b :=
    { toFun := QuotientGroup.map N N (φ b).toMonoidHom
        (by rw [← Subgroup.map_le_iff_le_comap, hN b])
      invFun := QuotientGroup.map N N (φ b⁻¹).toMonoidHom
        (by rw [← Subgroup.map_le_iff_le_comap, hN b⁻¹])
      left_inv := fun q ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (φ b⁻¹ (φ b a)) = QuotientGroup.mk a
        simp
      right_inv := fun q ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (φ b (φ b⁻¹ a)) = QuotientGroup.mk a
        simp
      map_mul' := (QuotientGroup.map N N (φ b).toMonoidHom
        (by rw [← Subgroup.map_le_iff_le_comap, hN b])).map_mul }
  map_one' := by
    ext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (φ 1 a) = QuotientGroup.mk a
    simp
  map_mul' b₁ b₂ := by
    ext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (φ (b₁ * b₂) a) = QuotientGroup.mk (φ b₁ (φ b₂ a))
    simp

/-- Evaluation of `quotientActionHom φ N hN` on cosets `QuotientGroup.mk a`. -/
@[simp] theorem quotientActionHom_mk (φ : B →* MulAut A) (N : Subgroup A) [N.Normal]
    (hN : ∀ b : B, N.map (φ b).toMonoidHom = N) (b : B) (a : A) :
    quotientActionHom φ N hN b (QuotientGroup.mk a) = QuotientGroup.mk (φ b a) := rfl

/-- Compatibility of `(φ, perm)` descends to the quotient coset geometry `α.quotientBy N` for any
`φ`-invariant normal subgroup `N ⊴ A`. -/
theorem compatibleAction_quotientBy (α : CosetGeometry A K)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K)
    (hcompat : CompatibleAction α φ perm) (N : Subgroup A) [N.Normal]
    (hN : ∀ b : B, N.map (φ b).toMonoidHom = N) :
    CompatibleAction (α.quotientBy N) (quotientActionHom φ N hN) perm := by
  intro b k
  ext q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, quotientBy_parabolic,
    QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨_, ⟨a₀, ha₀, rfl⟩, hEq⟩
    refine ⟨φ b a₀, ?_, hEq⟩
    rw [← hcompat b k]
    exact Subgroup.mem_map.mpr ⟨a₀, ha₀, rfl⟩
  · rintro ⟨a₁, ha₁, hEq⟩
    have hmem : a₁ ∈ (α.parabolic k).map (φ b).toMonoidHom := (hcompat b k).symm ▸ ha₁
    obtain ⟨a₀, ha₀, rfl⟩ := Subgroup.mem_map.mp hmem
    exact ⟨QuotientGroup.mk a₀, ⟨a₀, ha₀, rfl⟩, hEq⟩

private lemma twist_regular_and_finite_of_ker [Finite I] [Finite K]
    (α : CosetGeometry A K) (β : CosetGeometry B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hα : α.IsRegularHypertope) (hβ : β.IsRegularHypertope)
    (hker : ∀ b ∈ β.leftActionHom.ker,
      perm b = 1 ∧ ∀ a : A, φ b a * a⁻¹ ∈ α.leftActionHom.ker) :
    (twist α β φ perm rep hcompat).IsRegularHypertope ∧
      (Finite (twist α β φ perm rep hcompat).Element ↔ Finite α.Element ∧ Finite β.Element) := by
  have : Finite (PermOrbit perm) := PermOrbit.finite perm
  let Z : Subgroup A := α.leftActionHom.ker
  let W : Subgroup B := β.leftActionHom.ker
  have hZ_eq : α.subParabolic Set.univ = Z := α.subParabolic_univ_eq_ker hα
  have hZ_inv : ∀ b : B, Z.map (φ b).toMonoidHom = Z := fun b ↦ by
    rw [← hZ_eq, hcompat.map_subParabolic b Set.univ]
    have huniv : perm b '' Set.univ = Set.univ := by
      rw [Set.image_univ, (perm b).surjective.range_eq]
    rw [huniv]
  let φZ : B →* MulAut (A ⧸ Z) := quotientActionHom φ Z hZ_inv
  have hW_ker : W ≤ φZ.ker := by
    intro b hb
    rw [MonoidHom.mem_ker]
    ext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (φ b a) = QuotientGroup.mk a
    rw [QuotientGroup.eq]
    have hmem : φ b a * a⁻¹ ∈ Z := (hker b hb).2 a
    have hconj : a⁻¹ * (φ b a * a⁻¹) * (a⁻¹)⁻¹ ∈ Z :=
      (inferInstance : Z.Normal).conj_mem _ hmem a⁻¹
    simpa [mul_assoc] using Z.inv_mem hconj
  let φbar : (B ⧸ W) →* MulAut (A ⧸ Z) := QuotientGroup.lift W φZ hW_ker
  have hW_perm : W ≤ perm.ker := fun b hb ↦ (hker b hb).1
  let permbar : (B ⧸ W) →* Equiv.Perm K := QuotientGroup.lift W perm hW_perm
  have hφbar_mk : ∀ b : B, φbar (QuotientGroup.mk b) = φZ b := fun _ ↦ rfl
  have hpermbar_mk : ∀ b : B, permbar (QuotientGroup.mk b) = perm b := fun _ ↦ rfl
  have hcompat_bar : CompatibleAction α.quotient φbar permbar := by
    intro qB k
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qB
    rw [hφbar_mk, hpermbar_mk]
    exact compatibleAction_quotientBy α φ perm hcompat Z hZ_inv b k
  let orbEquiv : PermOrbit perm ≃ PermOrbit permbar :=
    { toFun := Quotient.lift (PermOrbit.mk permbar) fun k₁ k₂ ⟨b, hb⟩ ↦
        (PermOrbit.mk_eq_iff permbar).mpr ⟨QuotientGroup.mk b, hb⟩
      invFun := Quotient.lift (PermOrbit.mk perm) fun k₁ k₂ ⟨qB, hqB⟩ ↦ by
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qB
        exact (PermOrbit.mk_eq_iff perm).mpr ⟨b, hqB⟩
      left_inv := fun ω ↦ by obtain ⟨k, rfl⟩ := PermOrbit.mk_surjective perm ω; rfl
      right_inv := fun ω ↦ by obtain ⟨k, rfl⟩ := PermOrbit.mk_surjective permbar ω; rfl }
  let repbar : PermOrbit permbar → K := fun ω ↦ rep (orbEquiv.symm ω)
  have hrepbar : ∀ ω : PermOrbit permbar, PermOrbit.mk permbar (repbar ω) = ω := fun ω ↦ by
    obtain ⟨k, rfl⟩ := PermOrbit.mk_surjective permbar ω
    exact congrArg orbEquiv (hrep (PermOrbit.mk perm k))
  have hsub_quot : ∀ (S : Set I) (b : B),
      QuotientGroup.mk b ∈ β.quotient.subParabolic S ↔ b ∈ β.subParabolic S := by
    intro S b
    simp only [mem_subParabolic_iff, quotient_parabolic, Subgroup.mem_map,
      QuotientGroup.mk'_apply]
    constructor
    · intro h i hiS
      obtain ⟨b₀, hb₀, hEq⟩ := h i hiS
      have hdiff : b₀⁻¹ * b ∈ W := QuotientGroup.eq.mp hEq
      rw [show b = b₀ * (b₀⁻¹ * b) from (mul_inv_cancel_left b₀ b).symm]
      exact (β.parabolic i).mul_mem hb₀ (β.ker_leftActionHom_le_parabolic i hdiff)
    · intro h i hiS
      exact ⟨b, h i hiS, rfl⟩
  have horb_bar : OrbitIntersectionAdmissible β.quotient permbar repbar := by
    intro ω M N
    have heq : ∀ S : Set I,
        orbitImage β.quotient permbar repbar ω S = orbitImage β perm rep (orbEquiv.symm ω) S := by
      intro S
      ext k
      simp only [mem_orbitImage_iff]
      constructor
      · rintro ⟨qB, hqB, hkq⟩
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qB
        exact ⟨b, (hsub_quot Sᶜ b).mp hqB, hkq⟩
      · rintro ⟨b, hb, hkb⟩
        exact ⟨QuotientGroup.mk b, (hsub_quot Sᶜ b).mpr hb, hkb⟩
    rw [heq M, heq N, heq (M ∩ N)]
    exact horb (orbEquiv.symm ω) M N
  have hTbar := isRegularHypertope_and_isFaithful_twist α.quotient β.quotient φbar permbar repbar
    hcompat_bar hrepbar horb_bar
    (α.isRegularHypertope_quotient_iff.mpr hα)
    (β.isRegularHypertope_quotient_iff.mpr hβ)
    α.isFaithful_quotient β.isFaithful_quotient
  have : Finite (PermOrbit permbar) := PermOrbit.finite permbar
  let f : SemidirectProduct A B φ →* SemidirectProduct (A ⧸ Z) (B ⧸ W) φbar :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk x.left, QuotientGroup.mk x.right⟩
      map_one' := by ext <;> rfl
      map_mul' := fun x y ↦ by
        ext
        · change QuotientGroup.mk (x.left * φ x.right y.left) =
            QuotientGroup.mk x.left * φbar (QuotientGroup.mk x.right) (QuotientGroup.mk y.left)
          rw [hφbar_mk, quotientActionHom_mk, QuotientGroup.mk_mul]
        · exact QuotientGroup.mk_mul (N := W) x.right y.right }
  have hf_surj : Function.Surjective f := by
    rintro ⟨qA, qB⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective qA
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qB
    exact ⟨⟨a, b⟩, rfl⟩
  let Tbar_reidx : CosetGeometry (SemidirectProduct (A ⧸ Z) (B ⧸ W) φbar)
      (I ⊕ PermOrbit perm) :=
    { parabolic := fun
        | Sum.inl i => (twist α.quotient β.quotient φbar permbar repbar hcompat_bar).parabolic
            (Sum.inl i)
        | Sum.inr ω => (twist α.quotient β.quotient φbar permbar repbar hcompat_bar).parabolic
            (Sum.inr (orbEquiv ω)) }
  let hreidx_iso :
      Tbar_reidx.Iso (twist α.quotient β.quotient φbar permbar repbar hcompat_bar) :=
    { groupEquiv := MulEquiv.refl _
      typeEquiv := Equiv.sumCongr (Equiv.refl I) orbEquiv
      parabolic_map := fun
        | Sum.inl i => by simp [Tbar_reidx]
        | Sum.inr ω => by simp [Tbar_reidx] }
  have hTbar_rh : Tbar_reidx.IsRegularHypertope := by
    have heq := hreidx_iso.toIncidenceGeometryEquiv
    rw [isRegularHypertope_iff] at hTbar ⊢
    refine ⟨?_, heq.isThin_iff.mpr hTbar.1.2.1, heq.isResiduallyConnected_iff.mpr hTbar.1.2.2⟩
    rw [isFlagTransitive_iff_mul_inter] at hTbar ⊢
    intro H J L
    have hsub_eq : ∀ S : Set (I ⊕ PermOrbit perm),
        Tbar_reidx.subParabolic S =
          (twist α.quotient β.quotient φbar permbar repbar hcompat_bar).subParabolic
            (Equiv.sumCongr (Equiv.refl I) orbEquiv '' S) := by
      intro S
      ext x
      simp only [mem_subParabolic_iff, Set.mem_image]
      constructor
      · rintro hx _ ⟨z | ω, hz, rfl⟩
        · exact hx (Sum.inl z) hz
        · exact hx (Sum.inr ω) hz
      · rintro hx (z | ω) hz
        · exact hx (Sum.inl z) ⟨Sum.inl z, hz, rfl⟩
        · exact hx (Sum.inr (orbEquiv ω)) ⟨Sum.inr ω, hz, rfl⟩
    rw [hsub_eq H, hsub_eq J, hsub_eq L]
    exact hTbar.1.1 _ _ _
  have hsubA : ∀ (S : Set K) (a : A),
      QuotientGroup.mk a ∈ α.quotient.subParabolic S ↔ a ∈ α.subParabolic S := by
    intro S a
    simp only [mem_subParabolic_iff, quotient_parabolic, Subgroup.mem_map,
      QuotientGroup.mk'_apply]
    constructor
    · intro h k hkS
      obtain ⟨a₀, ha₀, hEq⟩ := h k hkS
      have hdiff : a₀⁻¹ * a ∈ Z := QuotientGroup.eq.mp hEq
      rw [show a = a₀ * (a₀⁻¹ * a) from (mul_inv_cancel_left a₀ a).symm]
      exact (α.parabolic k).mul_mem ha₀ (α.ker_leftActionHom_le_parabolic k hdiff)
    · intro h k hkS
      exact ⟨a, h k hkS, rfl⟩
  have hpar_comap : ∀ z : I ⊕ PermOrbit perm,
      (twist α β φ perm rep hcompat).parabolic z = (Tbar_reidx.parabolic z).comap f := by
    intro z
    ext x
    rcases z with i | ω
    · simp only [Subgroup.mem_comap, mem_twist_parabolic_inl_iff, Tbar_reidx, f]
      change (x.left ∈ α.subParabolic _ ∧ x.right ∈ β.parabolic i) ↔
        (QuotientGroup.mk x.left ∈ α.quotient.subParabolic _ ∧
          QuotientGroup.mk x.right ∈ β.quotient.parabolic i)
      have hset : {k : K | ∃ qB ∈ β.quotient.parabolic i, ∃ ω' : PermOrbit permbar,
          permbar qB (repbar ω') = k}ᶜ =
          {k : K | ∃ b ∈ β.parabolic i, ∃ ω' : PermOrbit perm, perm b (rep ω') = k}ᶜ := by
        ext k
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨qB, hqB, ω', hEq⟩
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qB
          have hb : b ∈ β.parabolic i := by
            simpa [subParabolic_singleton] using (hsub_quot {i} b).mp (by simpa using hqB)
          exact ⟨b, hb, orbEquiv.symm ω', hEq⟩
        · rintro ⟨b, hb, ω', hEq⟩
          exact ⟨QuotientGroup.mk b, Subgroup.mem_map.mpr ⟨b, hb, rfl⟩, orbEquiv ω',
            by simpa [repbar, hpermbar_mk] using hEq⟩
      rw [hset, hsubA]
      have hbi : QuotientGroup.mk x.right ∈ β.quotient.parabolic i ↔ x.right ∈ β.parabolic i := by
        simpa [subParabolic_singleton] using hsub_quot {i} x.right
      rw [hbi]
    · simp only [Subgroup.mem_comap, mem_twist_parabolic_inr_iff, Tbar_reidx, f]
      change x.left ∈ α.subParabolic {k : K | PermOrbit.mk perm k = ω} ↔
        QuotientGroup.mk x.left ∈ α.quotient.subParabolic
          {k : K | PermOrbit.mk permbar k = orbEquiv ω}
      have hset : {k : K | PermOrbit.mk permbar k = orbEquiv ω} =
          {k : K | PermOrbit.mk perm k = ω} := by
        ext k
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ orbEquiv.injective h, fun h ↦ congrArg orbEquiv h⟩
      rw [hset, hsubA]
  refine ⟨(isRegularHypertope_iff_of_comap_parabolic _ _ f hf_surj hpar_comap).mpr hTbar_rh, ?_⟩
  let e1 := equivOfComapParabolic _ _ f hf_surj hpar_comap
  let e2 := hreidx_iso.toIncidenceGeometryEquiv
  have hfinT : Finite (twist α β φ perm rep hcompat).Element ↔
      Finite (SemidirectProduct (A ⧸ Z) (B ⧸ W) φbar) := by
    rw [(e1.trans e2).toEquiv.finite_iff,
      (twist α.quotient β.quotient φbar permbar repbar hcompat_bar).finite_element_iff_finite_aut]
    exact ((twist α.quotient β.quotient φbar permbar repbar hcompat_bar).leftActionMulEquiv
      hTbar.1 hTbar.2).symm.toEquiv.finite_iff
  have hfinA : Finite α.Element ↔ Finite (A ⧸ Z) := by
    rw [α.quotientEquiv.toEquiv.finite_iff, α.quotient.finite_element_iff_finite_aut]
    exact (α.quotient.leftActionMulEquiv (α.isRegularHypertope_quotient_iff.mpr hα)
      α.isFaithful_quotient).symm.toEquiv.finite_iff
  have hfinB : Finite β.Element ↔ Finite (B ⧸ W) := by
    rw [β.quotientEquiv.toEquiv.finite_iff, β.quotient.finite_element_iff_finite_aut]
    exact (β.quotient.leftActionMulEquiv (β.isRegularHypertope_quotient_iff.mpr hβ)
      β.isFaithful_quotient).symm.toEquiv.finite_iff
  rw [hfinT, hfinA, hfinB]
  let eProd : SemidirectProduct (A ⧸ Z) (B ⧸ W) φbar ≃ (A ⧸ Z) × (B ⧸ W) :=
    { toFun := fun x ↦ (x.left, x.right)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eProd.finite_iff]
  exact ⟨fun _ ↦
      ⟨Finite.of_surjective (Prod.fst : (A ⧸ Z) × (B ⧸ W) → A ⧸ Z) Prod.fst_surjective,
       Finite.of_surjective (Prod.snd : (A ⧸ Z) × (B ⧸ W) → B ⧸ W) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- General preservation of regular hypertopes under twisting when `β.leftActionHom.ker` acts
trivially on `K` and `A ⧸ α.leftActionHom.ker`. -/
theorem isRegularHypertope_twist_of_ker [Finite I] [Finite K]
    (α : CosetGeometry A K) (β : CosetGeometry B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hα : α.IsRegularHypertope) (hβ : β.IsRegularHypertope)
    (hker : ∀ b ∈ β.leftActionHom.ker,
      perm b = 1 ∧ ∀ a : A, φ b a * a⁻¹ ∈ α.leftActionHom.ker) :
    (twist α β φ perm rep hcompat).IsRegularHypertope :=
  (twist_regular_and_finite_of_ker α β φ perm rep hcompat hrep horb hα hβ hker).1

/-- Preservation of regular hypertopes under general twisting (`thm:twisting-hypertope`):
if `α` and `β` are finite-rank regular hypertopes with `β` faithful and `α` is `(β, φ)`-admissible,
then `twist α β` is a regular hypertope. -/
theorem isRegularHypertope_twist [Finite I] [Finite K]
    (α : CosetGeometry A K) (β : CosetGeometry B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hα : α.IsRegularHypertope) (hβ : β.IsRegularHypertope)
    (hfaithβ : β.IsFaithful) :
    (twist α β φ perm rep hcompat).IsRegularHypertope :=
  isRegularHypertope_twist_of_ker α β φ perm rep hcompat hrep horb hα hβ fun b hb ↦ by
    have hb1 : b = 1 := by
      rw [β.isFaithful_iff_ker_eq_bot.mp hfaithβ] at hb
      exact hb
    subst hb1
    exact ⟨map_one perm, fun a ↦ by simp⟩

/-- Finiteness characterization of general twisting under trivial kernel action:
`T(α, β)` has finitely many elements if and only if both `α` and `β` have finitely many
elements. -/
theorem finite_twist_iff_of_ker [Finite I] [Finite K]
    (α : CosetGeometry A K) (β : CosetGeometry B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hα : α.IsRegularHypertope) (hβ : β.IsRegularHypertope)
    (hker : ∀ b ∈ β.leftActionHom.ker,
      perm b = 1 ∧ ∀ a : A, φ b a * a⁻¹ ∈ α.leftActionHom.ker) :
    Finite (twist α β φ perm rep hcompat).Element ↔ Finite α.Element ∧ Finite β.Element :=
  (twist_regular_and_finite_of_ker α β φ perm rep hcompat hrep horb hα hβ hker).2

/-- Finiteness characterization of general twisting (`thm:twisting-hypertope`):
for regular hypertopes `α` and `β` of finite rank with `β` faithful, `T(α, β)` has finitely many
elements if and only if both `α` and `β` have finitely many elements. -/
theorem finite_twist_iff [Finite I] [Finite K]
    (α : CosetGeometry A K) (β : CosetGeometry B I)
    (φ : B →* MulAut A) (perm : B →* Equiv.Perm K) (rep : PermOrbit perm → K)
    (hcompat : CompatibleAction α φ perm)
    (hrep : ∀ ω : PermOrbit perm, PermOrbit.mk perm (rep ω) = ω)
    (horb : OrbitIntersectionAdmissible β perm rep)
    (hα : α.IsRegularHypertope) (hβ : β.IsRegularHypertope)
    (hfaithβ : β.IsFaithful) :
    Finite (twist α β φ perm rep hcompat).Element ↔ Finite α.Element ∧ Finite β.Element :=
  finite_twist_iff_of_ker α β φ perm rep hcompat hrep horb hα hβ fun b hb ↦ by
    have hb1 : b = 1 := by
      rw [β.isFaithful_iff_ker_eq_bot.mp hfaithβ] at hb
      exact hb
    subst hb1
    exact ⟨map_one perm, fun a ↦ by simp⟩

end QuotientAndNormalClosure

end CosetGeometry

end PaperLib.DiagramGeometry
