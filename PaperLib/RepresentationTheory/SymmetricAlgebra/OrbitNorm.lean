/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Invariant.SeparatingInvariant.Basic
public import PaperLib.RingTheory.GradedAlgebra.MinimalGenerators
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Orbit Norms and Full Group Norms in Graded Invariant Algebras

For a finite group `G` acting multiplicatively on a commutative monoid `S`, there are two natural
multiplicative norms of an element `f : S`:
1. The **orbit norm** `PaperLib.MulDistribMulAction.orbitNorm G f := ∏ m ∈ G • f, m`, taken over
   the distinct `G`-translates of `f`.
2. The **full group norm** `PaperLib.MulDistribMulAction.fullGroupNorm G f := ∏ g : G, g • f`,
   taken over all elements of `G`.

Both norms are `G`-invariant and satisfy `fullGroupNorm G f = orbitNorm G f ^ |Stab_G(f)|`.
When `G` acts homogeneously on a connected `ℕ`-graded algebra `S = ⨁_{d ∈ ℕ} 𝒜_d` over a field
`k`, any positive-degree element `ℓ ∈ S_+` with nontrivial stabilizer (`Stab_G(ℓ) ≠ ⊥`) has
`fullGroupNorm G ℓ = orbitNorm G ℓ ^ |Stab_G(ℓ)| ∈ (S^G_+)^2`; consequently, if `fullGroupNorm G ℓ`
belongs to a homogeneous minimal `k`-algebra generating set of `S^G`, then `Stab_G(ℓ) = ⊥` and
`|G • ℓ| = |G|`. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.MulDistribMulAction.orbitNorm`, `PaperLib.MulDistribMulAction.orbitNorm_def`,
  `PaperLib.MulDistribMulAction.fullGroupNorm`, `PaperLib.MulDistribMulAction.fullGroupNorm_def`.
* `PaperLib.MulDistribMulAction.smul_orbitNorm`, `PaperLib.MulDistribMulAction.smul_fullGroupNorm`,
  `PaperLib.MulDistribMulAction.fullGroupNorm_eq_orbitNorm_pow_card_stabilizer`,
  `PaperLib.MulDistribMulAction.orbitNorm_eq_self_of_fixed`,
  `PaperLib.MulDistribMulAction.orbitNorm_mem_irrelevant`.
* `PaperLib.MulSemiringAction.orbitNorm_mem_fixedPoints`,
  `PaperLib.MulSemiringAction.fullGroupNorm_mem_fixedPoints`,
  `PaperLib.MulSemiringAction.isHomogeneous_orbitNorm`,
  `PaperLib.MulSemiringAction.isHomogeneous_fullGroupNorm`.
* `PaperLib.MulSemiringAction.fullGroupNorm_mem_irrelevant_sq_of_two_le_card_stabilizer`,
  `PaperLib.MulSemiringAction.fullGroupNorm_mem_irrelevant_sq_of_stabilizer_ne_bot`,
  `PaperLib.MulSemiringAction.fullGroupNorm_mem_irrelevant_sq_of_exists_ne_one_smul`,
  `PaperLib.MulSemiringAction.stabilizer_eq_bot_of_mem_isMinimalHomogGenSet_fullGroupNorm`.
* `PaperLib.Representation.equivMvPolynomial_orbitNormSym`.
-/

public section

namespace PaperLib

namespace MulDistribMulAction

/-- Product over the distinct `G`-translates of `f`: `N_G(f) = ∏_{m ∈ G • f} m`. -/
@[expose] noncomputable def orbitNorm (G : Type*) [Group G] [Fintype G] {S : Type*}
    [CommMonoid S] [MulDistribMulAction G S] (f : S) : S :=
  let := Classical.decEq S
  ∏ m ∈ Finset.univ.image (fun g : G ↦ g • f), m

/-- Definitional formula for `PaperLib.MulDistribMulAction.orbitNorm`. -/
theorem orbitNorm_def (G : Type*) [Group G] [Fintype G] {S : Type*} [CommMonoid S]
    [DecidableEq S] [MulDistribMulAction G S] (f : S) :
    orbitNorm G f = ∏ m ∈ Finset.univ.image (fun g : G ↦ g • f), m := by
  dsimp only [orbitNorm]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext m; simp

/-- Product over all group elements of translates of `f`: `∏_{g ∈ G} g • f`. -/
@[expose] def fullGroupNorm (G : Type*) [Group G] [Fintype G] {S : Type*} [CommMonoid S]
    [MulDistribMulAction G S] (f : S) : S :=
  ∏ g : G, g • f

/-- Definitional formula for `PaperLib.MulDistribMulAction.fullGroupNorm`. -/
theorem fullGroupNorm_def (G : Type*) [Group G] [Fintype G] {S : Type*} [CommMonoid S]
    [MulDistribMulAction G S] (f : S) : fullGroupNorm G f = ∏ g : G, g • f := rfl

/-- The orbit norm is invariant under the group action. -/
@[simp] theorem smul_orbitNorm {G S : Type*} [Group G] [Fintype G] [CommMonoid S]
    [MulDistribMulAction G S] (g : G) (f : S) : g • orbitNorm G f = orbitNorm G f := by
  classical
  change (MulDistribMulAction.toMonoidHom S g) (orbitNorm G f) = orbitNorm G f
  rw [orbitNorm_def, map_prod]; simp only [MulDistribMulAction.toMonoidHom_apply]
  have him : ∏ m ∈ Finset.univ.image (fun h : G ↦ h • f), g • m =
      ∏ m ∈ (Finset.univ.image (fun h : G ↦ h • f)).image (fun m : S ↦ g • m), m :=
    (Finset.prod_image (f := id) (g := fun m : S ↦ g • m)
      (fun x _ y _ h ↦ MulAction.injective g h)).symm
  rw [him]; congr 1; ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨g * h, mul_smul g h f⟩
  · rintro ⟨h, rfl⟩; exact ⟨(g⁻¹ * h) • f, ⟨g⁻¹ * h, rfl⟩, by simp [mul_smul]⟩

/-- The full group norm is invariant under the group action. -/
@[simp] theorem smul_fullGroupNorm {G S : Type*} [Group G] [Fintype G] [CommMonoid S]
    [MulDistribMulAction G S] (g : G) (f : S) : g • fullGroupNorm G f = fullGroupNorm G f := by
  change (MulDistribMulAction.toMonoidHom S g) (fullGroupNorm G f) = fullGroupNorm G f
  rw [fullGroupNorm_def, map_prod]
  refine (Finset.prod_congr rfl fun h _ ↦ ?_).trans
    (Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl)
  change g • (h • f) = (g * h) • f; rw [mul_smul]

/-- The full group norm equals the orbit norm raised to the stabilizer order. -/
theorem fullGroupNorm_eq_orbitNorm_pow_card_stabilizer {G S : Type*} [Group G] [Fintype G]
    [CommMonoid S] [MulDistribMulAction G S] (f : S) :
    fullGroupNorm G f = orbitNorm G f ^ Nat.card (MulAction.stabilizer G f) := by
  classical
  rw [fullGroupNorm_def, orbitNorm_def, ← Finset.prod_pow,
    ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (fun g : G ↦ g • f)) (g := fun g : G ↦ g • f)
      (fun g hg ↦ Finset.mem_image_of_mem _ hg)]
  refine Finset.prod_congr rfl fun m hm ↦ ?_; obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.1 hm
  rw [Finset.prod_congr rfl fun x hx ↦ (Finset.mem_filter.1 hx).2, Finset.prod_const]; congr 1
  have heq : (Finset.univ.filter (fun g : G ↦ g • f = g₀ • f)) ≃ MulAction.stabilizer G f :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * g, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        exact (Finset.mem_filter.1 hg).2⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨g₀ * k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [mul_smul, MulAction.mem_stabilizer_iff.1 hk]⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (inv_mul_cancel_left _ _) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq]

/-- On a `G`-fixed element `f`, the orbit norm equals `f`. -/
theorem orbitNorm_eq_self_of_fixed {G S : Type*} [Group G] [Fintype G] [CommMonoid S]
    [MulDistribMulAction G S] {f : S} (hf : ∀ g : G, g • f = f) :
    orbitNorm G f = f := by
  classical
  have him : Finset.univ.image (fun g : G ↦ g • f) = {f} := by
    ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨g, hg⟩ ↦ by rw [← hg, hf g], fun hm ↦ ⟨1, by simp [hm]⟩⟩
  rw [orbitNorm_def, him, Finset.prod_singleton]

/-- The orbit norm of an element in the irrelevant ideal remains in the irrelevant ideal. -/
theorem orbitNorm_mem_irrelevant {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [Group G] [Fintype G]
    [MulDistribMulAction G S] {f : S} (hf : f ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) :
    orbitNorm G f ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  classical
  rw [orbitNorm_def]
  have h1 : f ∈ Finset.univ.image (fun g : G ↦ g • f) :=
    Finset.mem_image.2 ⟨1, Finset.mem_univ 1, one_smul G f⟩
  rw [← Finset.mul_prod_erase _ _ h1]; exact Ideal.mul_mem_right _ _ hf

end MulDistribMulAction

namespace MulSemiringAction

open _root_.PaperLib.MulDistribMulAction

/-- The orbit norm belongs to the invariant subalgebra `S^G`. -/
theorem orbitNorm_mem_fixedPoints {k S G : Type*} [CommSemiring k] [CommSemiring S]
    [Algebra k S] [Group G] [Fintype G] [MulSemiringAction G S]
    [SMulCommClass G k S] (f : S) : orbitNorm G f ∈ FixedPoints.subalgebra k S G :=
  FixedPoints.mem_subalgebra.2 fun g ↦ smul_orbitNorm g f

/-- The full group norm belongs to the invariant subalgebra `S^G`. -/
theorem fullGroupNorm_mem_fixedPoints {k S G : Type*} [CommSemiring k] [CommSemiring S]
    [Algebra k S] [Group G] [Fintype G] [MulSemiringAction G S] [SMulCommClass G k S] (f : S) :
    fullGroupNorm G f ∈ FixedPoints.subalgebra k S G :=
  FixedPoints.mem_subalgebra.2 fun g ↦ smul_fullGroupNorm g f

/-- For a degree-preserving action, the orbit norm of a degree-`d` element is homogeneous of
degree `Nat.card (MulAction.orbit G f) * d`. -/
theorem isHomogeneous_orbitNorm {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [Group G] [Fintype G]
    [MulSemiringAction G S] (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d)
    {d : ℕ} {f : S} (hf : f ∈ 𝒜 d) :
    orbitNorm G f ∈ 𝒜 (Nat.card (MulAction.orbit G f) * d) := by
  classical
  have hmem : ∀ s : Finset S, (∀ m ∈ s, m ∈ 𝒜 d) → ∏ m ∈ s, m ∈ 𝒜 (s.card * d) := fun s ↦ by
    induction s using Finset.induction with
    | empty => intro _; simp [SetLike.one_mem_graded]
    | @insert m s hms ih =>
      intro hs; rw [Finset.prod_insert hms, Finset.card_insert_of_notMem hms, add_mul, one_mul,
        add_comm]
      exact SetLike.mul_mem_graded (hs m (Finset.mem_insert_self m s))
        (ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy))
  have heq : (Finset.univ.image (fun g : G ↦ g • f)) ≃ MulAction.orbit G f :=
    { toFun := fun ⟨m, hm⟩ ↦ ⟨m, let ⟨g, _, hgf⟩ := Finset.mem_image.1 hm; ⟨g, hgf⟩⟩
      invFun := fun ⟨m, hm⟩ ↦ ⟨m, let ⟨g, hgf⟩ := MulAction.mem_orbit_iff.1 hm
        Finset.mem_image.2 ⟨g, Finset.mem_univ g, hgf⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : (Finset.univ.image (fun g : G ↦ g • f)).card = Nat.card (MulAction.orbit G f) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq]
  rw [orbitNorm_def, ← hcard]
  exact hmem _ fun m hm ↦ let ⟨g, _, hgf⟩ := Finset.mem_image.1 hm; hgf ▸ hhom g d f hf

/-- For a degree-preserving action, the full group norm of a degree-`d` element is homogeneous of
degree `Nat.card G * d`. -/
theorem isHomogeneous_fullGroupNorm {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [Group G] [Fintype G]
    [MulSemiringAction G S] (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d)
    {d : ℕ} {f : S} (hf : f ∈ 𝒜 d) : fullGroupNorm G f ∈ 𝒜 (Nat.card G * d) := by
  classical
  have hmem : ∀ s : Finset G, (∏ g ∈ s, g • f) ∈ 𝒜 (s.card * d) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [SetLike.one_mem_graded]
    | @insert g s hgs ih =>
      rw [Finset.prod_insert hgs, Finset.card_insert_of_notMem hgs, add_mul, one_mul, add_comm]
      exact SetLike.mul_mem_graded (hhom g d f hf) ih
  rw [fullGroupNorm_def, Nat.card_eq_fintype_card]; exact hmem Finset.univ

private theorem two_le_card_subgroup_of_ne_one {H : Type*} [Group H] [Finite H]
    (K : Subgroup H) {g : H} (hg1 : g ≠ 1) (hgK : g ∈ K) : 2 ≤ Nat.card K := by
  classical
  have := Fintype.ofFinite K
  have h1lt : 1 < Nat.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨1, ⟨g, hgK⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
  omega

/-- If `f ∈ S_+` has stabilizer of cardinality at least `2`, then `fullGroupNorm G f` lies in
`(S^G_+)^2`. -/
theorem fullGroupNorm_mem_irrelevant_sq_of_two_le_card_stabilizer
    {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [Group G] [Fintype G]
    [MulSemiringAction G S] [SMulCommClass G k S]
    (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d)
    {f : S} (hf : f ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
    (hstab : 2 ≤ Nat.card (MulAction.stabilizer G f)) :
    let := FixedPoints.gradedAlgebra 𝒜 hhom
    (⟨fullGroupNorm G f, fullGroupNorm_mem_fixedPoints f⟩ : FixedPoints.subalgebra k S G) ∈
      (HomogeneousIdeal.irrelevant ((FixedPoints.subalgebra k S G).grading 𝒜)).toIdeal ^ 2 := by
  dsimp only; let := FixedPoints.gradedAlgebra 𝒜 hhom
  set q : FixedPoints.subalgebra k S G := ⟨orbitNorm G f, orbitNorm_mem_fixedPoints f⟩
  have hq :
      q ∈ (HomogeneousIdeal.irrelevant ((FixedPoints.subalgebra k S G).grading 𝒜)).toIdeal := by
    rw [Subalgebra.toIdeal_irrelevant_grading]; exact orbitNorm_mem_irrelevant 𝒜 hf
  have hpow : (⟨fullGroupNorm G f, fullGroupNorm_mem_fixedPoints f⟩ :
      FixedPoints.subalgebra k S G) = q ^ Nat.card (MulAction.stabilizer G f) := by
    ext; exact fullGroupNorm_eq_orbitNorm_pow_card_stabilizer f
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hstab
  rw [hpow, hm, pow_add, sq]; rw [sq]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hq hq)

/-- **General stabilizer obstruction**: if `ℓ ∈ S_+` has nontrivial stabilizer `Stab_G(ℓ) ≠ ⊥`,
then `fullGroupNorm G ℓ = orbitNorm G ℓ ^ |Stab_G(ℓ)| ∈ (S^G_+)^2`. -/
theorem fullGroupNorm_mem_irrelevant_sq_of_stabilizer_ne_bot
    {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [Group G] [Fintype G]
    [MulSemiringAction G S] [SMulCommClass G k S]
    (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d)
    {ℓ : S} (hℓ : ℓ ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
    (hstab : MulAction.stabilizer G ℓ ≠ ⊥) :
    let := FixedPoints.gradedAlgebra 𝒜 hhom
    fullGroupNorm G ℓ = orbitNorm G ℓ ^ Nat.card (MulAction.stabilizer G ℓ) ∧
      (⟨fullGroupNorm G ℓ, fullGroupNorm_mem_fixedPoints ℓ⟩ : FixedPoints.subalgebra k S G) ∈
        (HomogeneousIdeal.irrelevant ((FixedPoints.subalgebra k S G).grading 𝒜)).toIdeal ^ 2 := by
  have hne : ∃ g ∈ MulAction.stabilizer G ℓ, g ≠ 1 := by
    by_contra h; push Not at h
    exact hstab (le_antisymm (fun g hg ↦ Subgroup.mem_bot.2 (h g hg)) bot_le)
  obtain ⟨g, hg, hg1⟩ := hne
  exact ⟨fullGroupNorm_eq_orbitNorm_pow_card_stabilizer ℓ,
    fullGroupNorm_mem_irrelevant_sq_of_two_le_card_stabilizer 𝒜 hhom hℓ
      (two_le_card_subgroup_of_ne_one (MulAction.stabilizer G ℓ) hg1 hg)⟩

/-- Positive-degree version of the stabilizer obstruction: if `ℓ ∈ 𝒜 d` with `0 < d` is fixed by
some `g ≠ 1`, then `fullGroupNorm G ℓ = orbitNorm G ℓ ^ |Stab_G(ℓ)| ∈ (S^G_+)^2`. -/
theorem fullGroupNorm_mem_irrelevant_sq_of_exists_ne_one_smul
    {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [Group G] [Fintype G]
    [MulSemiringAction G S] [SMulCommClass G k S]
    (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d)
    {d : ℕ} (hd : 0 < d) {ℓ : S} (hℓ : ℓ ∈ 𝒜 d) (hex : ∃ g : G, g ≠ 1 ∧ g • ℓ = ℓ) :
    let := FixedPoints.gradedAlgebra 𝒜 hhom
    fullGroupNorm G ℓ = orbitNorm G ℓ ^ Nat.card (MulAction.stabilizer G ℓ) ∧
      (⟨fullGroupNorm G ℓ, fullGroupNorm_mem_fixedPoints ℓ⟩ : FixedPoints.subalgebra k S G) ∈
        (HomogeneousIdeal.irrelevant ((FixedPoints.subalgebra k S G).grading 𝒜)).toIdeal ^ 2 := by
  obtain ⟨g, hg1, hgl⟩ := hex
  exact fullGroupNorm_mem_irrelevant_sq_of_stabilizer_ne_bot 𝒜 hhom
    (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hℓ) fun hbot ↦
      hg1 (Subgroup.mem_bot.1 (hbot ▸ (MulAction.mem_stabilizer_iff.2 hgl)))

/-- **Regular-orbit necessity**: in a connected `ℕ`-graded algebra with homogeneous `G`-action,
if `fullGroupNorm G ℓ` for `ℓ ∈ S_+` belongs to a homogeneous minimal `k`-algebra generating set
of `S^G`, then `Stab_G(ℓ) = ⊥` and `|G • ℓ| = |G|`. -/
theorem stabilizer_eq_bot_of_mem_isMinimalHomogGenSet_fullGroupNorm
    {k S G : Type*} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [Group G] [Fintype G]
    [MulSemiringAction G S] [SMulCommClass G k S]
    (hhom : ∀ (g : G) (d : ℕ) (x : S), x ∈ 𝒜 d → g • x ∈ 𝒜 d)
    (hconn : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    {ℓ : S} (hℓ : ℓ ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
    {s : Set (FixedPoints.subalgebra k S G)}
    (hs : let := FixedPoints.gradedAlgebra 𝒜 hhom
      GradedAlgebra.IsMinimalHomogGenSet ((FixedPoints.subalgebra k S G).grading 𝒜) s)
    (hmem : ⟨fullGroupNorm G ℓ, fullGroupNorm_mem_fixedPoints ℓ⟩ ∈ s) :
    MulAction.stabilizer G ℓ = ⊥ ∧ Nat.card (MulAction.orbit G ℓ) = Nat.card G := by
  let := FixedPoints.gradedAlgebra 𝒜 hhom
  have hstab : MulAction.stabilizer G ℓ = ⊥ := by
    by_contra hne
    have hdec := (fullGroupNorm_mem_irrelevant_sq_of_stabilizer_ne_bot 𝒜 hhom hℓ hne).2
    exact GradedAlgebra.not_mem_isMinimalHomogGenSet_of_isDecomposable
      ((FixedPoints.subalgebra k S G).grading 𝒜) (FixedPoints.connected 𝒜 hconn) hs
      ((GradedAlgebra.isDecomposable_iff _ _).2 hdec) hmem
  have horb : Nat.card (MulAction.orbit G ℓ) = Nat.card G := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G ℓ), hstab]
    exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
  exact ⟨hstab, horb⟩

end MulSemiringAction

namespace Representation

/-- Under `SymmetricAlgebra.equivMvPolynomial b.dualBasis`, `PaperLib.Representation.orbitNormSym`
corresponds to `PaperLib.MulDistribMulAction.fullGroupNorm G` of the coordinate linear form. -/
theorem equivMvPolynomial_orbitNormSym {R G V ι : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommMonoid V] [Module R V] (ρ : _root_.Representation R G V) [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι R V) [MulSemiringAction G (MvPolynomial ι R)]
    (hact : ∀ (g : G) (p : MvPolynomial ι R),
      g • p = PaperLib.Representation.repPolyAction ρ b g p)
    (φ : Module.Dual R V) :
    SymmetricAlgebra.equivMvPolynomial b.dualBasis (PaperLib.Representation.orbitNormSym ρ φ) =
      PaperLib.MulDistribMulAction.fullGroupNorm G (SymmetricAlgebra.equivMvPolynomial b.dualBasis
        (SymmetricAlgebra.ι R (Module.Dual R V) φ)) := by
  rw [PaperLib.Representation.orbitNormSym_def, map_prod,
    PaperLib.MulDistribMulAction.fullGroupNorm_def]
  exact Finset.prod_congr rfl fun g _ ↦ by
    rw [hact, PaperLib.Representation.repPolyAction_equivMvPolynomial]

end Representation

end PaperLib
